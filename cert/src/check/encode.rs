//! Writing a [`Case`] as one `rta-check` input line, format 5.
//!
//! The certificate a build writes is a list of these lines, one
//! per core, which the Lean `rta-check` decodes. The writer is the
//! inverse of [`Case::parse`] for format 5: every field the parser reads is
//! written, and nothing is written that format 5 does not define, so a line
//! parses back to the same case (tested over the differential's cases).
//!
//! Every optional fact is written as stated or left out, never defaulted:
//! an absent `budgeted` reads as "not stated" to the checker, which answers
//! `unanalysable`, and writing `false` in its place would assert a fact the
//! analysis does not have.

use serde_json::{Map, Value, json};

use super::{Case, Mode, Origin, Protocol, REnds, TailHold};

/// The format [`Case::to_line`] writes.
pub const WRITTEN_FORMAT: u64 = 5;

/// Who wrote a case, the format's `producer`: provenance only, never parsed.
#[derive(Debug, Clone, Copy)]
pub struct Producer<'a> {
    pub name: &'a str,
    pub version: &'a str,
}

/// Why a case cannot be written as format 5.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EncodeError {
    /// Format 5 requires `r_ends`; a case without one is a format 1 to 3
    /// case, which a certificate never states.
    NoREnds,
    /// Format 4 and 5 state tails per task; a per-level tail cost is formats
    /// 2 and 3 only.
    LevelTailCost,
    /// `releases` must name every task when it is stated.
    ReleasesLength { tasks: usize, releases: usize },
}

impl std::fmt::Display for EncodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoREnds => write!(f, "format 5 needs `r_ends`, and the case states none"),
            Self::LevelTailCost => write!(
                f,
                "the case states its tail cost per level, which format 5 cannot carry"
            ),
            Self::ReleasesLength { tasks, releases } => write!(
                f,
                "the case states releases for {releases} task(s) of {tasks}"
            ),
        }
    }
}

impl std::error::Error for EncodeError {}

fn opt_bool(m: &mut Map<String, Value>, key: &str, v: Option<bool>) {
    if let Some(b) = v {
        m.insert(key.to_string(), Value::Bool(b));
    }
}

impl Case {
    /// This case as one `rta-check` input line, format 5 (see the module
    /// docs). `releases` is written on every task when the case states it,
    /// and left out (read as `"proved"`) when it does not.
    pub fn to_line(&self, producer: Producer<'_>) -> Result<String, EncodeError> {
        let r_ends = match self.r_ends.ok_or(EncodeError::NoREnds)? {
            REnds::Tail => "tail",
            REnds::Callback => "callback",
        };
        if self.tail_cost.is_some() {
            return Err(EncodeError::LevelTailCost);
        }
        let f = &self.facts;
        if let Some(r) = &self.releases
            && r.len() != f.tasks.len()
        {
            return Err(EncodeError::ReleasesLength {
                tasks: f.tasks.len(),
                releases: r.len(),
            });
        }
        let tasks: Vec<Value> = f
            .tasks
            .iter()
            .enumerate()
            .map(|(m, t)| {
                let mut o = Map::new();
                let k = &t.task;
                for (key, v) in [
                    ("level", k.level),
                    ("rank", k.rank),
                    ("threshold", k.threshold),
                    ("cost", k.cost),
                    ("period", k.period),
                    ("jitter", k.jitter),
                ] {
                    o.insert(key.to_string(), json!(v));
                }
                opt_bool(&mut o, "budgeted", t.budgeted);
                opt_bool(&mut o, "suspends", t.suspends);
                opt_bool(&mut o, "waits", t.waits);
                opt_bool(&mut o, "bursts", t.bursts);
                if let Some(r) = &self.releases {
                    let basis = if r[m] { "proved" } else { "unproved" };
                    o.insert("releases".to_string(), json!(basis));
                }
                Value::Object(o)
            })
            .collect();

        let mut facts = Map::new();
        facts.insert("tasks".to_string(), Value::Array(tasks));
        opt_bool(&mut facts, "locks", f.locks);
        opt_bool(&mut facts, "tail", f.tail);
        if let Some(slot) = &f.slot {
            facts.insert("slot".to_string(), json!(slot));
        }
        if !f.lock_facts.is_empty() {
            let locks: Vec<Value> = f
                .lock_facts
                .iter()
                .map(|l| {
                    let protocol = match l.protocol {
                        Protocol::Ceiling => "ceiling",
                        Protocol::Inherit => "inherit",
                        Protocol::Plain => "plain",
                    };
                    let takers: Vec<Value> = l
                        .takers
                        .iter()
                        .map(|(task, section)| json!({ "task": task, "section": section }))
                        .collect();
                    json!({ "protocol": protocol, "ceiling": l.ceiling, "takers": takers })
                })
                .collect();
            facts.insert("lock_facts".to_string(), Value::Array(locks));
        }
        opt_bool(&mut facts, "nested", f.nested);
        if let Some(tc) = &self.task_tail {
            let costs: Vec<Value> = (0..f.tasks.len())
                .filter(|&m| tc.of(m) > 0)
                .map(|m| json!({ "task": m, "cost": tc.of(m) }))
                .collect();
            facts.insert("tail_cost".to_string(), Value::Array(costs));
        }
        if let Some(tl) = &self.tail_lock {
            let hold = tl.hold.map(|h| match h {
                TailHold::PerPiece => "per_piece",
                TailHold::WholeTail => "whole_tail",
            });
            facts.insert(
                "tail_lock".to_string(),
                json!({ "lock": tl.lock, "hold": hold, "handoff": tl.handoff }),
            );
        }

        let claims: Vec<Value> = self
            .claims
            .iter()
            .map(|c| {
                json!({
                    "task": c.task,
                    "R": c.r,
                    "found": {
                        "blocking": c.found.blocking,
                        "length": c.found.length,
                        "starts": c.found.starts,
                        "ends": c.found.ends,
                    },
                })
            })
            .collect();
        let origin = match self.origin {
            Origin::Nominal => "nominal",
            Origin::Actual => "actual",
        };
        let check = match self.check {
            Mode::Answer => "answer",
            Mode::AnswerAll => "answerAll",
        };
        let line = json!({
            "format": WRITTEN_FORMAT,
            "id": self.id,
            "producer": { "name": producer.name, "version": producer.version },
            "facts": Value::Object(facts),
            "r_ends": r_ends,
            "origin": origin,
            "check": check,
            "claims": claims,
        });
        Ok(line.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::{Case, check_lines},
        Producer,
    };

    const P: Producer<'static> = Producer {
        name: "cert check encode test",
        version: "1",
    };

    /// Every format 5 case of the differential corpus and of ros-contract's
    /// goldens, written back out, decodes to a case with the same answers,
    /// and writing it again gives the same line.
    #[test]
    fn a_written_case_reads_back_with_the_same_answers() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut seen = 0;
        for file in [
            "tests/data/check/cases.jsonl",
            "../proofs/tests/rta-check-cases.jsonl",
        ] {
            let text = std::fs::read_to_string(root.join(file)).expect(file);
            for line in text.lines().filter(|l| !l.trim().is_empty()) {
                let v: serde_json::Value = serde_json::from_str(line).unwrap();
                if v["format"] != 5 {
                    continue;
                }
                let Ok(case) = Case::parse(line) else {
                    continue;
                };
                let written = case.to_line(P).expect("a format 5 case writes");
                let again = Case::parse(&written).expect("the written line decodes");
                assert_eq!(
                    again.to_line(P).unwrap(),
                    written,
                    "{file}: writing is not stable for {}",
                    case.id
                );
                assert_eq!(
                    check_lines(&written),
                    check_lines(line),
                    "{file}: answers differ after writing {}",
                    case.id
                );
                seen += 1;
            }
        }
        assert!(seen >= 200, "only {seen} format 5 cases were written");
    }
}
