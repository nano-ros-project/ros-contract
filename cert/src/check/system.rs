// A system of cases and the streams between them: the port of
// `Check/System.lean`'s `established` and the checker's system output.
//! Format 6: several cores' cases and the streams that release one case's
//! task from another case's task.
//!
//! A task stated `"releases": "stream"` is released by at most one stream;
//! with none its releases stay unproved.
//! The streams that hold are built up from none: in each round a stream
//! holds when its producer's claim is answered `bounded` (with `R`) under
//! the releases of the streams that held the round before, the two tasks
//! have one period, `best + dmin <= R + dmax`, and the consumer's jitter is
//! at least the producer's plus `(R + dmax) - (best + dmin)`. A stream task's
//! releases are proved exactly when its stream holds. The rounds stop when
//! nothing more holds, so a stream whose producer's bound reads its own
//! consumer's releases (a cycle) never holds.

use serde::Deserialize;
use serde_json::{Map, Value, json};

use super::{Answer, Case, Producer};

/// One case's answers: per claimed task, its answer or why the port
/// cannot compute it.
pub type CaseAnswers = Vec<(usize, Result<Answer, String>)>;

/// The format a system line states.
pub const SYSTEM_FORMAT: u64 = 6;

/// The format of a system whose streams are judged jointly: format 6's
/// line, with every stream assumed and the assumption checked.
pub const JOINT_SYSTEM_FORMAT: u64 = 13;

/// One end of a stream: task `task` of case `case`, both indices.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct End {
    pub case: usize,
    pub task: usize,
}

/// A stream: the consumer's releases are the producer's messages, emitted
/// no sooner than `best` after the producer's release and no later than its
/// end, delivered within `[dmin, dmax]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stream {
    pub consumer: End,
    pub producer: End,
    #[serde(default)]
    pub best: u64,
    pub dmin: u64,
    pub dmax: u64,
}

/// A decoded system: its cases (each with its `"stream"` tasks marked) and
/// its streams.
#[derive(Debug, Clone)]
pub struct System {
    /// [`SYSTEM_FORMAT`] or [`JOINT_SYSTEM_FORMAT`].
    pub format: u64,
    pub id: String,
    pub cases: Vec<Case>,
    /// Per case, per task: stated `"stream"`.
    pub stream_tasks: Vec<Vec<bool>>,
    pub streams: Vec<Stream>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSystem {
    format: u64,
    id: String,
    #[serde(default)]
    #[allow(dead_code)]
    producer: Option<Value>,
    cases: Vec<Value>,
    streams: Vec<Stream>,
}

impl System {
    /// Decode one system line. The error names the field; its text is not
    /// meant to match the Lean executable's.
    pub fn parse(line: &str) -> Result<Self, String> {
        let raw: RawSystem = serde_json::from_str(line).map_err(|e| e.to_string())?;
        if raw.format != SYSTEM_FORMAT && raw.format != JOINT_SYSTEM_FORMAT {
            return Err(format!("format {} is not a system", raw.format));
        }
        let mut cases = Vec::with_capacity(raw.cases.len());
        let mut stream_tasks = Vec::with_capacity(raw.cases.len());
        for (c, mut v) in raw.cases.into_iter().enumerate() {
            // A `"stream"` task reads as `"unproved"` to the case decoder,
            // and its releases are decided by its stream.
            let mut marks = Vec::new();
            if let Some(tasks) = v
                .get_mut("facts")
                .and_then(|f| f.get_mut("tasks"))
                .and_then(Value::as_array_mut)
            {
                for t in tasks {
                    let is = t.get("releases").and_then(Value::as_str) == Some("stream");
                    if is {
                        t["releases"] = json!("unproved");
                    }
                    marks.push(is);
                }
            }
            let case = Case::parse(&v.to_string()).map_err(|e| format!("cases[{c}]: {e}"))?;
            stream_tasks.push(marks);
            cases.push(case);
        }
        let mut fed = vec![Vec::new(); cases.len()];
        for (c, m) in stream_tasks.iter().enumerate() {
            fed[c] = vec![0usize; m.len()];
        }
        for (k, s) in raw.streams.iter().enumerate() {
            for (what, e) in [("consumer", s.consumer), ("producer", s.producer)] {
                let n = stream_tasks
                    .get(e.case)
                    .map(Vec::len)
                    .ok_or_else(|| format!("streams[{k}].{what}: no case {}", e.case))?;
                if e.task >= n {
                    return Err(format!(
                        "streams[{k}].{what}: case {} has no task {}",
                        e.case, e.task
                    ));
                }
            }
            if !stream_tasks[s.consumer.case][s.consumer.task] {
                return Err(format!(
                    "streams[{k}].consumer: task {} of case {} is not stated \"stream\"",
                    s.consumer.task, s.consumer.case
                ));
            }
            fed[s.consumer.case][s.consumer.task] += 1;
        }
        for (c, m) in stream_tasks.iter().enumerate() {
            for (t, &is) in m.iter().enumerate() {
                // With no stream its releases stay unproved; with two, which
                // one releases it is not said.
                if is && fed[c][t] > 1 {
                    return Err(format!(
                        "cases[{c}].facts.tasks[{t}]: stated \"stream\" with {} streams, not one",
                        fed[c][t]
                    ));
                }
            }
        }
        Ok(Self {
            format: raw.format,
            id: raw.id,
            cases,
            stream_tasks,
            streams: raw.streams,
        })
    }

    /// The cases with each stream task's releases set from `held`.
    fn with_held(&self, held: &[bool]) -> Vec<Case> {
        let mut cases = self.cases.clone();
        for (k, s) in self.streams.iter().enumerate() {
            let c = &mut cases[s.consumer.case];
            let n = c.facts.tasks.len();
            let rel = c.releases.get_or_insert_with(|| vec![true; n]);
            rel[s.consumer.task] = held[k];
        }
        cases
    }

    /// Whether stream `k` holds, given the producer case's answers.
    fn holds(&self, k: usize, cases: &[Case], answers: &[Vec<(usize, Answer)>]) -> bool {
        let s = &self.streams[k];
        let pc = &cases[s.producer.case];
        let Some(claim) = pc.claims.iter().find(|c| c.task == s.producer.task) else {
            return false;
        };
        let bounded = answers[s.producer.case]
            .iter()
            .any(|(t, a)| *t == s.producer.task && *a == Answer::Bounded);
        if !bounded {
            return false;
        }
        let p = &pc.facts.tasks[s.producer.task].task;
        let q = &cases[s.consumer.case].facts.tasks[s.consumer.task].task;
        let (r, best, dmin, dmax) = (
            u128::from(claim.r),
            u128::from(s.best),
            u128::from(s.dmin),
            u128::from(s.dmax),
        );
        p.period == q.period
            && best + dmin <= r + dmax
            && u128::from(q.jitter) >= u128::from(p.jitter) + (r + dmax) - (best + dmin)
    }

    /// Whether task `t` of case `c` has its releases stated proved (a timer),
    /// not by a stream. `Check.CaseView.stated`.
    fn stated(&self, c: usize, t: usize) -> bool {
        !self.stream_tasks[c][t] && self.cases[c].releases.as_ref().is_none_or(|r| r[t])
    }

    /// `Check.jointOk` (`streamsOk` is folded into it): with every stream assumed, every stream's producer is
    /// answered `bounded` with a positive `R` and its hop passes, and every
    /// stream is anchored (its producer stated proved, or the consumer of an
    /// anchored stream).
    fn joint_ok(&self) -> bool {
        let n = self.streams.len();
        let cases = self.with_held(&vec![true; n]);
        let answers: Vec<Vec<(usize, Answer)>> = cases
            .iter()
            .map(|c| {
                c.check()
                    .into_iter()
                    .filter_map(|(i, a)| a.ok().map(|a| (i, a)))
                    .collect()
            })
            .collect();
        let hops = (0..n).all(|k| {
            let s = &self.streams[k];
            let positive = cases[s.producer.case]
                .claims
                .iter()
                .any(|c| c.task == s.producer.task && c.r > 0);
            positive && self.holds(k, &cases, &answers)
        });
        // Anchored after `n` rounds, from none.
        let mut anchored = vec![false; n];
        for _ in 0..n {
            anchored = (0..n)
                .map(|k| {
                    let p = self.streams[k].producer;
                    self.stated(p.case, p.task)
                        || (0..n).any(|j| anchored[j] && self.streams[j].consumer == p)
                })
                .collect();
        }
        hops && anchored.iter().all(|a| *a)
    }

    /// Each case's answers with the releases `held` gives (a claim the port
    /// cannot compute carries its error).
    fn answers_with(&self, held: &[bool]) -> Vec<CaseAnswers> {
        self.with_held(held)
            .iter()
            .map(|c| {
                c.check()
                    .into_iter()
                    .map(|(i, a)| (i, a.map_err(|e| e.to_string())))
                    .collect()
            })
            .collect()
    }

    /// Format 13: whether the streams hold jointly, and the answers that
    /// gives (with every stream held), or format 6's where they do not.
    #[must_use]
    pub fn check_joint(&self) -> (bool, Vec<CaseAnswers>, Vec<bool>) {
        if self.joint_ok() {
            let held = vec![true; self.streams.len()];
            (true, self.answers_with(&held), held)
        } else {
            let (a, h) = self.check();
            (false, a, h)
        }
    }

    /// Each case's answers (a claim the port cannot compute carries its
    /// error), and which streams hold.
    #[must_use]
    pub fn check(&self) -> (Vec<CaseAnswers>, Vec<bool>) {
        let mut held = vec![false; self.streams.len()];
        loop {
            let cases = self.with_held(&held);
            let answers: Vec<Vec<(usize, Answer)>> = cases
                .iter()
                .map(|c| {
                    c.check()
                        .into_iter()
                        .filter_map(|(i, a)| a.ok().map(|a| (i, a)))
                        .collect()
                })
                .collect();
            let next: Vec<bool> = (0..self.streams.len())
                .map(|k| held[k] || self.holds(k, &cases, &answers))
                .collect();
            if next == held {
                return (self.answers_with(&held), held);
            }
            held = next;
        }
    }

    /// The output lines `rta-check` prints for this system: each case's
    /// answers under its own id, then one `assumed` line per stream that
    /// holds, under the system's id.
    #[must_use]
    pub fn lines(&self) -> Vec<Value> {
        let mut out = Vec::new();
        let (answers, held) = if self.format == JOINT_SYSTEM_FORMAT {
            let (joint, a, h) = self.check_joint();
            out.push(json!({
                "id": self.id,
                "joint": if joint { "holds" } else { "not_shown" },
            }));
            (a, h)
        } else {
            self.check()
        };
        for (case, ans) in self.cases.iter().zip(answers) {
            for (task, a) in ans {
                out.push(match a {
                    Ok(a) => json!({ "id": case.id, "task": task, "answer": a.lean_json() }),
                    Err(e) => json!({ "id": case.id, "task": task, "error": e }),
                });
            }
        }
        for (k, s) in self.streams.iter().enumerate().filter(|(k, _)| held[*k]) {
            let mut assumed = Map::new();
            if s.best > 0 {
                assumed.insert("best".into(), json!(s.best));
            }
            assumed.insert("dmin".into(), json!(s.dmin));
            assumed.insert("dmax".into(), json!(s.dmax));
            out.push(json!({ "id": self.id, "stream": k, "assumed": assumed }));
        }
        out
    }
}

/// A system to write: cases already encoded as format-5 values, the tasks
/// each states `"stream"`, and the streams.
#[derive(Debug, Clone)]
pub struct SystemOut {
    /// [`SYSTEM_FORMAT`] or [`JOINT_SYSTEM_FORMAT`].
    pub format: u64,
    pub id: String,
    pub cases: Vec<Value>,
    pub streams: Vec<Stream>,
}

impl SystemOut {
    /// This system as one line of its format: each consumer task's
    /// `releases` becomes `"stream"`.
    #[must_use]
    pub fn to_line(&self, producer: Producer<'_>) -> String {
        let mut cases = self.cases.clone();
        for s in &self.streams {
            if let Some(t) = cases
                .get_mut(s.consumer.case)
                .and_then(|c| c.get_mut("facts"))
                .and_then(|f| f.get_mut("tasks"))
                .and_then(|t| t.get_mut(s.consumer.task))
            {
                t["releases"] = json!("stream");
            }
        }
        let streams: Vec<Value> = self
            .streams
            .iter()
            .map(|s| {
                let mut o = Map::new();
                o.insert(
                    "consumer".into(),
                    json!({ "case": s.consumer.case, "task": s.consumer.task }),
                );
                o.insert(
                    "producer".into(),
                    json!({ "case": s.producer.case, "task": s.producer.task }),
                );
                o.insert("best".into(), json!(s.best));
                o.insert("dmin".into(), json!(s.dmin));
                o.insert("dmax".into(), json!(s.dmax));
                Value::Object(o)
            })
            .collect();
        json!({
            "format": self.format,
            "id": self.id,
            "producer": { "name": producer.name, "version": producer.version },
            "cases": cases,
            "streams": streams,
        })
        .to_string()
    }
}
