//! The proved check of a response-time bound, in Rust: a port of
//! `RlmProofs.Check.answer` and `answerAll` (`proofs/RlmProofs/Check/Response.lean`),
//! and of `answerTail` and `answerAllTail` (`proofs/RlmProofs/Check/Tail.lean`),
//! which charge a pass's own tail to the jobs before it. Built with the
//! `check` feature.
//!
//! An analysis searches for each callback's longest busy period and for when
//! each of its jobs starts and ends. The check does not repeat that search:
//! it is handed those numbers ([`Found`]) and the facts the analysis states
//! of the core ([`CoreFacts`]), and tests the inequalities of `Rta.Solves`
//! once. The `answer_sound` theorem is what a passed test means: every job of
//! the callback is done within `R` of the release the claim counts from, in
//! every run that obeys the executor's rules.
//!
//! Three answers ([`Answer`]):
//! - **bounded**: the numbers pass.
//! - **unanalysable**: a premise of the theorem is broken or not stated
//!   ([`Why`]). No numbers would help, so none are read. A premise nobody
//!   states counts as broken.
//! - **not shown**: the numbers fail the test. That is no proof that the
//!   callback is late.
//!
//! Numbers larger than needed pass, so an analysis may charge more than the
//! theorem's model does.
//!
//! The port is literal: each function is the Lean definition of the same
//! name, in the same order, with Lean's truncating natural subtraction. It
//! departs from Lean in one place only: Lean's naturals are unbounded and
//! these are `u128`, so a computation that would overflow answers
//! [`CheckError::TooLarge`] instead of an answer. That needs inputs past
//! about 2^60, and it is never a pass.
//!
//! [`CheckError::TooLarge`] is an error, never an [`Answer`]: a claim the port
//! cannot compute is refused with that reason, and never reads as
//! `not_shown`.
//!
//! The case format ([`Case`]) is `proofs/docs/rta-check-format.md`, formats
//! 1 to 5 for one core, 6 for a system ([`System`]) and 13 for a system whose
//! streams are judged jointly. [`check_lines`] reads those lines and prints
//! what `rta-check` prints for them; the other formats are refused.
//!
//! The port and the Lean checker live in one repository, ros-contract, and
//! are kept equal there: the tests run the port on the checker's own golden
//! cases (`proofs/tests/rta-check-cases.jsonl`) and on generated cases whose
//! Lean answers are committed beside them (`cert/tests/data/check/`, whose
//! README says how to remake them). A change to the Lean check is ported in
//! the same change.

/// The `rta-check` case format versions [`Case::parse`] reads. Version 2
/// adds `facts.tail_cost`; version 3 adds `facts.lock_facts` and
/// `facts.nested`; version 4 states each task's own tail cost, the lock the
/// tails run under (`facts.tail_lock`) and where `R` ends (`r_ends`);
/// version 5 adds each task's `releases`. Any other version is refused,
/// never read as one of these.
pub const CASE_FORMATS: [u64; 6] = [1, 2, 3, 4, 5, 23];

use serde::Deserialize;
use serde_json::{Value, json};

mod encode;
pub use encode::{EncodeError, Producer, WRITTEN_FORMAT};
mod system;
pub use system::{End, JOINT_SYSTEM_FORMAT, SYSTEM_FORMAT, Stream, System, SystemOut};

/// One task of a core, `Rta.Task`. A lower `level` is more urgent; `rank`
/// orders the tasks of one level, lower first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub struct Task {
    pub level: u64,
    pub rank: u64,
    /// The level its jobs hold once started.
    pub threshold: u64,
    /// The longest its jobs run, kernel overheads included.
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
}

/// What an analysis states of one task. `None` is not stated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TaskFacts {
    pub task: Task,
    /// Whether a budget holds the task back.
    pub budgeted: Option<bool>,
    /// Whether its jobs wait mid-run.
    pub suspends: Option<bool>,
    /// Whether one of its jobs can wait one more pass of its level.
    pub waits: Option<bool>,
    /// Whether one dispatch can run several of its jobs in a row.
    pub bursts: Option<bool>,
}

/// How a lock treats the jobs that wait for it, `Check.Protocol`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Protocol {
    /// Immediate priority ceiling, or SRP: a job that takes the lock runs at
    /// its ceiling until it lets it go (on Linux, `PTHREAD_PRIO_PROTECT` with
    /// the ceiling set to the most urgent taker's priority).
    Ceiling,
    /// Priority inheritance: a holder runs at the level of the most urgent
    /// job it keeps waiting (`PTHREAD_PRIO_INHERIT`). Its ceiling, as stated,
    /// is the most urgent level of any taker.
    Inherit,
    /// A plain lock: a holder keeps its own level, so a job of a middle level
    /// can keep a more urgent one waiting without bound. Judged only when
    /// every taker is on one level ([`LockFacts::ceiling_in`]).
    Plain,
}

/// One lock of a core, `Check.LockFacts`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockFacts {
    pub protocol: Protocol,
    /// Its ceiling: a level at least as urgent as every task that takes it.
    pub ceiling: u64,
    /// Each task that takes it (an index into [`CoreFacts::tasks`]), with the
    /// longest it holds it, kernel overheads included; `None` is not stated.
    /// The largest hold time seen in runs is evidence about the lock, not a
    /// bound on it, and is not a section.
    pub takers: Vec<(usize, Option<u64>)>,
}

impl LockFacts {
    /// `LockFacts.oneLevel`: the one level every taker is on; `None` for a
    /// lock with no taker, or with takers on two levels or more.
    #[must_use]
    pub fn one_level(&self, tasks: &[TaskFacts]) -> Option<u64> {
        let level = |m: usize| tasks.get(m).map(|t| t.task.level);
        let first = level(self.takers.first()?.0)?;
        self.takers
            .iter()
            .all(|p| level(p.0) == Some(first))
            .then_some(first)
    }

    /// `LockFacts.ceilingIn`: the ceiling the check analyses the lock with.
    /// A plain lock whose takers are all on one level `l` is analysed as a
    /// ceiling lock at `l`, its stated ceiling not read; every other lock
    /// keeps its stated one.
    #[must_use]
    pub fn ceiling_in(&self, tasks: &[TaskFacts]) -> u64 {
        match (self.protocol, self.one_level(tasks)) {
            (Protocol::Plain, Some(l)) => l,
            _ => self.ceiling,
        }
    }
}

/// What an analysis states of one core, `Check.CoreFacts`.
///
/// `tasks` must hold **everything that runs on the core**, not only its
/// callbacks: the backend's tasks, interrupt handlers, the kernel's tick and
/// the session drain are tasks too. The check cannot see that one is missing,
/// and without it a `bounded` answer can be false.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreFacts {
    pub tasks: Vec<TaskFacts>,
    /// Whether tasks share a lock. `Some(true)` is judged only with
    /// `lock_facts`.
    pub locks: Option<bool>,
    /// Whether a pass does work of its own after its callbacks.
    pub tail: Option<bool>,
    /// The queue each task is served from: tasks with one slot are the
    /// arrival streams of one callback. Unstated, any two tasks of a level may
    /// share one, and the level is refused. When stated, one entry per task.
    pub slot: Option<Vec<u64>>,
    /// The core's locks, each with its protocol, its ceiling and each taker's
    /// longest section. Empty: none stated.
    pub lock_facts: Vec<LockFacts>,
    /// Whether a job ever takes a lock while it holds another. Nested
    /// sections chain blocking, and no rule covers them.
    pub nested: Option<bool>,
}

/// What the analysis found for one callback, `Check.Found`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
pub struct Found {
    /// It covers every task that may block.
    pub blocking: u64,
    /// The longest busy period.
    pub length: u64,
    /// The start and the end of each job of the busy period. A missing one
    /// reads as 0, as in Lean.
    pub starts: Vec<u64>,
    pub ends: Vec<u64>,
}

/// The release a bound counts from, `Check.Origin`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Origin {
    /// The nominal release, the one a producer usually reports from.
    Nominal,
    /// The actual release, up to the jitter later than the nominal one.
    Actual,
}

/// Why a callback has no answer, `Check.Why`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Why {
    /// A budget holds a task of the core back, or nobody says none does.
    Budget,
    /// A task of the core waits mid-run, or nobody says none does.
    Suspension,
    /// Tasks share a lock the levels do not account for.
    Lock,
    /// A pass does work of its own after its callbacks.
    Tail,
    /// On its level, one dispatch of a callback can take several messages.
    Burst,
    /// On its level, tasks may share a queue, and which do is not stated.
    Queue,
    /// A period of 0, a threshold less urgent than its level, or tasks of one
    /// queue that differ in level or rank.
    Invalid,
    /// A task of the claim's level or a more urgent one has releases nobody
    /// proved keep its period and jitter.
    Releases,
}

impl Why {
    /// The Lean constructor's name, as `rta-check` prints it.
    #[must_use]
    pub fn lean_name(self) -> &'static str {
        match self {
            Self::Budget => "budget",
            Self::Suspension => "suspension",
            Self::Lock => "lock",
            Self::Tail => "tail",
            Self::Burst => "burst",
            Self::Queue => "queue",
            Self::Invalid => "invalid",
            Self::Releases => "releases",
        }
    }
}

/// The check's answer, `Check.Answer`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Answer {
    Bounded,
    Unanalysable(Why),
    NotShown,
}

impl Answer {
    /// The answer as `rta-check` prints it.
    #[must_use]
    pub fn lean_json(self) -> Value {
        match self {
            Self::Bounded => json!("bounded"),
            Self::NotShown => json!("not_shown"),
            Self::Unanalysable(w) => json!({ "unanalysable": w.lean_name() }),
        }
    }
}

/// The check could not be computed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckError {
    /// A number grew past `u128`, where Lean's naturals do not stop.
    TooLarge,
    /// `i` names no task of the core.
    NoTask(usize, usize),
    /// `slot` does not have one entry per task.
    SlotLength(usize, usize),
    /// A lock names a taker that is no task of the core.
    NoTaker(usize, usize),
    /// `answer_all` was not given one `Found` and one bound per task.
    Claims(usize, usize, usize),
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooLarge => {
                write!(
                    f,
                    "the numbers are too large to check (a sum or product passed 2^128)"
                )
            }
            Self::NoTask(i, n) => write!(f, "task {i} is not a task of the core ({n} tasks)"),
            Self::SlotLength(s, n) => write!(f, "the queue list has {s} entries for {n} tasks"),
            Self::NoTaker(i, n) => {
                write!(
                    f,
                    "a lock's taker {i} is not a task of the core ({n} tasks)"
                )
            }
            Self::Claims(found, bounds, n) => {
                write!(f, "{found} findings and {bounds} bounds for {n} tasks")
            }
        }
    }
}

impl std::error::Error for CheckError {}

type Calc<T> = Result<T, CheckError>;

fn add(a: u128, b: u128) -> Calc<u128> {
    a.checked_add(b).ok_or(CheckError::TooLarge)
}

fn mul(a: u128, b: u128) -> Calc<u128> {
    a.checked_mul(b).ok_or(CheckError::TooLarge)
}

/// `Rta.eta`: the most jobs of a task with period `t` and jitter `j` released
/// in a window of `d`. `t` is positive (`core` checks it).
fn eta(t: u128, j: u128, d: u128) -> Calc<u128> {
    Ok(add(add(d, j)?, t - 1)? / t)
}

/// A core whose numbers make one (`Rta.Core`): every period positive, every
/// threshold no less urgent than its level.
struct Core<'a> {
    task: &'a [TaskFacts],
    /// `Core.critical`'s source: `criticalOf` reads the stated locks.
    locks: &'a [LockFacts],
    /// `Core.inherit`, `inheritOf`.
    inherit: bool,
}

impl Core<'_> {
    fn t(&self, m: usize) -> &Task {
        &self.task[m].task
    }

    fn n(&self) -> usize {
        self.task.len()
    }

    /// `Rta.demand`.
    fn demand(&self, m: usize, d: u128) -> Calc<u128> {
        let t = self.t(m);
        mul(
            eta(u128::from(t.period), u128::from(t.jitter), d)?,
            u128::from(t.cost),
        )
    }

    /// `Rta.before`: `m` is ahead of `i` on its core.
    fn before(&self, i: usize, m: usize) -> bool {
        let (ti, tm) = (self.t(i), self.t(m));
        m != i && (tm.level < ti.level || tm.level == ti.level && tm.rank <= ti.rank)
    }

    /// `Rta.competes`.
    fn competes(&self, i: usize, m: usize) -> bool {
        m == i || self.before(i, m)
    }

    /// `Rta.preempts`.
    fn preempts(&self, i: usize, m: usize) -> bool {
        m != i && self.t(m).level < self.t(i).threshold
    }

    /// `Check.criticalOf` (`Core.critical`): the longest section of task `m`
    /// on a lock whose ceiling is level `l` or more urgent; 0 for none.
    fn critical(&self, m: usize, l: u64) -> u64 {
        self.locks
            .iter()
            .filter(|k| k.ceiling_in(self.task) <= l)
            .flat_map(|k| {
                k.takers
                    .iter()
                    .filter(|p| p.0 == m)
                    .map(|p| p.1.unwrap_or(0))
            })
            .fold(0, u64::max)
    }

    /// `Rta.behindTask`: `m` comes after `i` by level and rank.
    fn behind_task(&self, i: usize, m: usize) -> bool {
        let (ti, tm) = (self.t(i), self.t(m));
        ti.level < tm.level || ti.level == tm.level && ti.rank < tm.rank
    }

    /// `Rta.share`: what a job of `m`, behind `i`'s, can run of `i`'s busy
    /// interval having started before it.
    fn share(&self, i: usize, m: usize) -> u128 {
        let (ti, tm) = (self.t(i), self.t(m));
        u128::from(if tm.threshold <= ti.level {
            tm.cost
        } else {
            self.critical(m, ti.level)
        })
    }

    /// `Rta.sameComp`.
    fn same_comp(&self, i: usize, p: usize) -> bool {
        self.competes(i, p) && self.t(p).level == self.t(i).level
    }

    /// `Rta.sumOver`.
    fn sum_over(&self, k: impl Fn(usize) -> bool, g: impl Fn(usize) -> Calc<u128>) -> Calc<u128> {
        let mut s = 0u128;
        for m in 0..self.n() {
            if k(m) {
                s = add(s, g(m)?)?;
            }
        }
        Ok(s)
    }

    /// `Rta.passCount`.
    fn pass_count(&self, i: usize, l: u128, m: usize) -> Calc<u128> {
        let (ti, tm) = (self.t(i), self.t(m));
        if tm.level == ti.level && ti.rank < tm.rank {
            let jobs = self.sum_over(
                |p| self.competes(i, p),
                |p| {
                    let tp = self.t(p);
                    eta(u128::from(tp.period), u128::from(tp.jitter), l)
                },
            )?;
            mul(add(1, jobs)?, u128::from(tm.cost))
        } else {
            Ok(0)
        }
    }

    /// `Rta.passCountLevel`.
    fn pass_count_level(&self, i: usize, l: u128, m: usize) -> Calc<u128> {
        let (ti, tm) = (self.t(i), self.t(m));
        if tm.level == ti.level && ti.rank < tm.rank {
            let jobs = self.sum_over(
                |p| self.same_comp(i, p),
                |p| {
                    let tp = self.t(p);
                    eta(u128::from(tp.period), u128::from(tp.jitter), l)
                },
            )?;
            mul(add(1, mul(2, jobs)?)?, u128::from(tm.cost))
        } else {
            Ok(0)
        }
    }

    /// `Rta.passCountMin`, for every task `m`.
    fn pass_count_min(&self, i: usize, l: u128) -> Calc<Vec<u128>> {
        (0..self.n())
            .map(|m| {
                Ok(self
                    .pass_count(i, l, m)?
                    .min(self.pass_count_level(i, l, m)?))
            })
            .collect()
    }

    /// `Check.solves`: the inequalities of `Rta.SolvesShared` with the count
    /// `x`, and the bound `r`.
    fn solves(&self, i: usize, x: &[u128], w: &Found, o: Origin, r: u128) -> Calc<bool> {
        self.solves_up_to(i, x, w, o, r, u128::from(self.t(i).cost))
    }

    // `Check/OwnTailBursts.lean`.
    /// `Check.finishAt`: the finish of a job of task `m` that starts by `s`,
    /// at `x`: its cost and what preempts it, released after `s`. Lean's
    /// subtraction of naturals stops at 0, and so does this one.
    fn finish_at(&self, m: usize, s: u128, x: u128) -> Calc<u128> {
        let pre = self.sum_over(
            |p| self.preempts(m, p),
            |p| {
                Ok(self
                    .demand(p, x)?
                    .saturating_sub(self.demand(p, add(s, 1)?)?))
            },
        )?;
        add(add(s, u128::from(self.t(m).cost))?, pre)
    }

    /// `Check.tailEnd`: the end of job `q` of task `m`, its whole job, from
    /// the numbers `w` found for the end of its callback: that end raised
    /// until the finish holds with the task's cost (`settle`, at most
    /// `length + s + cost + 1` steps).
    fn tail_end(&self, m: usize, w: &Found, q: usize) -> Calc<u128> {
        let s = u128::from(w.starts.get(q).copied().unwrap_or(0));
        let steps = add(
            add(add(u128::from(w.length), s)?, u128::from(self.t(m).cost))?,
            1,
        )?;
        let mut x = u128::from(w.ends.get(q).copied().unwrap_or(0));
        let mut k = 0u128;
        while k < steps {
            let g = self.finish_at(m, s, x)?;
            if g <= x {
                return Ok(x);
            }
            x = g;
            k += 1;
        }
        Ok(x)
    }

    /// `Check.tailFound` and `Check.tailBound`: `w` with each end moved to the
    /// end of the job, and the bound to the end of the job those ends give,
    /// from the nominal release.
    fn tail_found(&self, m: usize, w: &Found) -> Calc<(Found, u128)> {
        let t = *self.t(m);
        let jobs = eta(
            u128::from(t.period),
            u128::from(t.jitter),
            u128::from(w.length),
        )?;
        let mut ends = Vec::new();
        let mut bound = 0u128;
        let mut q = 0u128;
        while q < jobs {
            let qi = usize::try_from(q).map_err(|_| CheckError::TooLarge)?;
            let e = self.tail_end(m, w, qi)?;
            let late = add(e, u128::from(t.jitter))?.saturating_sub(mul(q, u128::from(t.period))?);
            bound = bound.max(late);
            ends.push(u64::try_from(e).map_err(|_| CheckError::TooLarge)?);
            q += 1;
        }
        Ok((
            Found {
                blocking: w.blocking,
                length: w.length,
                starts: w.starts.clone(),
                ends,
            },
            bound,
        ))
    }

    /// `Check.solvesUpTo`: [`Core::solves`] with `p` in place of the task's
    /// cost in the finish only. Every earlier job of the task still counts at
    /// the task's cost.
    fn solves_up_to(
        &self,
        i: usize,
        x: &[u128],
        w: &Found,
        o: Origin,
        r: u128,
        p: u128,
    ) -> Calc<bool> {
        let s = |q: usize| u128::from(w.starts.get(q).copied().unwrap_or(0));
        let f = |q: usize| u128::from(w.ends.get(q).copied().unwrap_or(0));
        let t = *self.t(i);
        let (blocking, length) = (u128::from(w.blocking), u128::from(w.length));
        let cost = u128::from(t.cost);
        if length == 0 {
            return Ok(false);
        }
        // Every task that may block is covered by `blocking`.
        for m in 0..self.n() {
            let tm = self.t(m);
            let blocks = tm.threshold <= t.level
                && (t.level < tm.level || t.level == tm.level && t.rank < tm.rank);
            if blocks && tm.cost > w.blocking {
                return Ok(false);
            }
        }
        // Every task behind that blocks only from inside a critical section
        // is covered too, by its longest section on a lock whose ceiling is
        // this level or more urgent.
        for m in 0..self.n() {
            let lock_blocks = t.level < self.t(m).threshold && self.behind_task(i, m);
            if lock_blocks && self.critical(m, t.level) > w.blocking {
                return Ok(false);
            }
        }
        // Under priority inheritance several jobs behind can block, one per
        // task: the blocking covers their sum.
        if self.inherit
            && self.sum_over(|m| self.behind_task(i, m), |m| Ok(self.share(i, m)))? > blocking
        {
            return Ok(false);
        }
        let total_x = x.iter().try_fold(0u128, |a, &b| add(a, b))?;
        let busy = add(
            add(blocking, total_x)?,
            self.sum_over(|m| self.competes(i, m), |m| self.demand(m, length))?,
        )?;
        if busy > length {
            return Ok(false);
        }
        let jobs = eta(u128::from(t.period), u128::from(t.jitter), length)?;
        // Lean checks every q below `jobs`. Past the last listed job a start
        // and an end read as 0, so every later q has the same start and end
        // conditions with a larger q * cost (which only fails sooner), and a
        // `covers` that is the same or easier: the first such q decides them
        // all.
        let listed = w.starts.len().max(w.ends.len()) as u128;
        let last = jobs.min(add(listed, 1)?);
        let mut q = 0u128;
        while q < last {
            let qi = usize::try_from(q).map_err(|_| CheckError::TooLarge)?;
            let (sq, fq) = (s(qi), f(qi));
            let start_bound = add(
                add(add(blocking, total_x)?, mul(q, cost)?)?,
                self.sum_over(|m| self.before(i, m), |m| self.demand(m, add(sq, 1)?))?,
            )?;
            if start_bound > sq {
                return Ok(false);
            }
            let end_bound = add(
                add(sq, p)?,
                self.sum_over(
                    |m| self.preempts(i, m),
                    |m| {
                        Ok(self
                            .demand(m, fq)?
                            .saturating_sub(self.demand(m, add(sq, 1)?)?))
                    },
                )?,
            )?;
            if end_bound > fq {
                return Ok(false);
            }
            if !covers(o, &t, r, q, fq)? {
                return Ok(false);
            }
            q += 1;
        }
        Ok(true)
    }
}

/// `Check.covers`: `r` covers job `q` of a busy period, which ends `f` after
/// the period starts.
fn covers(o: Origin, t: &Task, r: u128, q: u128, f: u128) -> Calc<bool> {
    let qt = mul(q, u128::from(t.period))?;
    Ok(match o {
        Origin::Nominal => add(f, u128::from(t.jitter))? <= add(r, qt)?,
        Origin::Actual => f <= add(r, qt.saturating_sub(u128::from(t.jitter)))?,
    })
}

impl CoreFacts {
    fn check_shape(&self) -> Calc<()> {
        let n = self.tasks.len();
        if let Some(s) = &self.slot
            && s.len() != n
        {
            return Err(CheckError::SlotLength(s.len(), n));
        }
        // Lean's takers are `Fin n`: one past the core cannot be stated.
        for k in &self.lock_facts {
            if let Some(&(m, _)) = k.takers.iter().find(|p| p.0 >= n) {
                return Err(CheckError::NoTaker(m, n));
            }
        }
        Ok(())
    }

    /// `Check.allPlainOneLevel`: every lock is plain with all its takers on
    /// one level.
    fn all_plain_one_level(&self) -> bool {
        self.lock_facts
            .iter()
            .all(|k| k.protocol == Protocol::Plain && k.one_level(&self.tasks).is_some())
    }

    /// `Check.locksJudged`: the locks are stated, each under a ceiling
    /// protocol or priority inheritance with a ceiling at least as urgent as
    /// every taker, or plain with every taker on one level, and every taker's
    /// section stated; none nested, unless every lock is plain on one level.
    /// There no taker ever waits for a lock, whatever it holds while it asks,
    /// so a nested section only lengthens the section around it, which the
    /// stated section must then include.
    fn locks_judged(&self) -> bool {
        self.locks == Some(true)
            && !self.lock_facts.is_empty()
            && (self.nested == Some(false)
                || self.nested == Some(true) && self.all_plain_one_level())
            && self.lock_facts.iter().all(|k| {
                (matches!(k.protocol, Protocol::Ceiling | Protocol::Inherit)
                    || k.protocol == Protocol::Plain && k.one_level(&self.tasks).is_some())
                    && k.takers
                        .iter()
                        .all(|&(m, s)| s.is_some() && k.ceiling_in(&self.tasks) <= self.level(m))
            })
    }

    /// `Check.locksOk`: no lock, or locks the check judges.
    fn locks_ok(&self) -> bool {
        self.locks == Some(false) || self.locks_judged()
    }

    /// `Check.inheritOf`: some lock is priority-inheriting.
    fn inherit_of(&self) -> bool {
        self.lock_facts
            .iter()
            .any(|k| k.protocol == Protocol::Inherit)
    }

    pub(crate) fn level(&self, m: usize) -> u64 {
        self.tasks[m].task.level
    }

    /// `Check.shares`: another task has the level of `i`.
    fn shares(&self, i: usize) -> bool {
        (0..self.tasks.len()).any(|m| m != i && self.level(m) == self.level(i))
    }

    /// `Check.noneOn`: `p` is stated false of every task that shares level `l`.
    fn none_on(&self, p: impl Fn(&TaskFacts) -> Option<bool>, l: u64) -> bool {
        (0..self.tasks.len())
            .all(|m| self.level(m) != l || p(&self.tasks[m]) == Some(false) || !self.shares(m))
    }

    /// `Check.CoreFacts.slotFn`: each task's queue, its own where none is
    /// stated.
    fn slot_fn(&self, m: usize) -> u64 {
        match &self.slot {
            Some(s) => s[m],
            None => m as u64,
        }
    }

    /// `Check.sharedSlotOn`: two tasks of level `l` share a queue.
    fn shared_slot_on(&self, l: u64) -> bool {
        let n = self.tasks.len();
        (0..n).any(|p| {
            (0..n).any(|q| {
                p != q
                    && self.level(p) == l
                    && self.level(q) == l
                    && self.slot_fn(p) == self.slot_fn(q)
            })
        })
    }

    /// `Check.calm`: no task of level `l` waits one more pass.
    pub(crate) fn calm(&self, l: u64) -> bool {
        self.none_on(|t| t.waits, l) && !self.shared_slot_on(l)
    }

    /// `Check.slotsValid`: the tasks of one queue share a level and a rank.
    fn slots_valid(&self) -> bool {
        let n = self.tasks.len();
        (0..n).all(|p| {
            (0..n).all(|q| {
                self.slot_fn(p) != self.slot_fn(q)
                    || (self.tasks[p].task.level == self.tasks[q].task.level
                        && self.tasks[p].task.rank == self.tasks[q].task.rank)
            })
        })
    }

    /// `Check.orderly`: no task of level `l` breaks its rank order.
    fn orderly(&self, l: u64) -> bool {
        self.none_on(|t| t.bursts, l) && self.calm(l)
    }

    /// The premises every answer needs, in `excluded`'s order.
    fn excluded_common(&self, i: usize) -> Option<Why> {
        if !self.tasks.iter().all(|t| t.budgeted == Some(false)) {
            Some(Why::Budget)
        } else if !self.tasks.iter().all(|t| t.suspends == Some(false)) {
            Some(Why::Suspension)
        } else if !self.locks_ok() {
            Some(Why::Lock)
        } else if self.tail != Some(false) {
            Some(Why::Tail)
        } else if self.slot.is_none() && self.shares(i) {
            Some(Why::Queue)
        } else if !self.slots_valid() {
            Some(Why::Invalid)
        } else {
            None
        }
    }

    /// `Check.excluded`: why task `i` cannot be judged by [`answer`].
    fn excluded(&self, i: usize) -> Option<Why> {
        self.excluded_common(i)
            .or_else(|| (!self.none_on(|t| t.bursts, self.level(i))).then_some(Why::Burst))
    }

    /// `Check.CoreFacts.core?`.
    fn core(&self) -> Option<Core<'_>> {
        self.tasks
            .iter()
            .all(|t| t.task.period > 0 && t.task.threshold <= t.task.level)
            .then_some(Core {
                task: &self.tasks,
                locks: &self.lock_facts,
                inherit: self.inherit_of(),
            })
    }

    /// `Check.behindCount`.
    fn behind_count(&self, c: &Core<'_>, i: usize, l: u64) -> Calc<Vec<u128>> {
        if self.orderly(self.level(i)) {
            Ok(vec![0; self.tasks.len()])
        } else {
            c.pass_count_min(i, u128::from(l))
        }
    }

    /// `Check.burstCount`.
    fn burst_count(&self, c: &Core<'_>, m: usize, l: u64) -> Calc<Vec<u128>> {
        if self.calm(self.level(m)) {
            Ok(vec![0; self.tasks.len()])
        } else {
            c.pass_count_min(m, u128::from(l))
        }
    }

    /// `Check.burstLevelPasses`: on level `l`, every task passes from the
    /// nominal release, and every one that may burst responds within less
    /// than its period.
    fn burst_level_passes(&self, c: &Core<'_>, w: &[Found], r: &[u64], l: u64) -> Calc<bool> {
        for m in 0..self.tasks.len() {
            if self.level(m) != l {
                continue;
            }
            let x = self.burst_count(c, m, w[m].length)?;
            let passes = c.solves(m, &x, &w[m], Origin::Nominal, u128::from(r[m]))?
                && (self.tasks[m].bursts == Some(false) || r[m] < self.tasks[m].task.period);
            if !passes {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl CoreFacts {
    /// `Check.burstersDone`: on level `l`, every task that may burst has its
    /// bound to the end of its job, derived from its own claim's numbers
    /// ([`Core::tail_found`]), checked from the nominal release and strictly
    /// below its period.
    fn bursters_done(&self, c: &Core<'_>, w: &[Found], l: u64) -> Calc<bool> {
        for (m, wm) in w.iter().enumerate().take(self.tasks.len()) {
            if self.level(m) != l || self.tasks[m].bursts == Some(false) {
                continue;
            }
            let x = self.burst_count(c, m, wm.length)?;
            let (found, bound) = c.tail_found(m, wm)?;
            if !(c.solves(m, &x, &found, Origin::Nominal, bound)?
                && bound < u128::from(self.tasks[m].task.period))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `Check.answerAllUpTo`: [`answer_all`] with the finish of task `i`'s job
/// asked for `p` units of service only. On a level with a burst, every
/// burster must be done before its next message ([`CoreFacts::bursters_done`])
/// and task `i`'s own finish is checked with the burst count.
fn answer_all_up_to(
    f: &CoreFacts,
    w: &[Found],
    o: Origin,
    r: &[u64],
    p: u64,
    i: usize,
) -> Result<Answer, CheckError> {
    if let Some(why) = f.excluded_common(i) {
        return Ok(Answer::Unanalysable(why));
    }
    let Some(c) = f.core() else {
        return Ok(Answer::Unanalysable(Why::Invalid));
    };
    let (r, p) = (u128::from(r[i]), u128::from(p));
    let pass = if f.none_on(|t| t.bursts, f.level(i)) {
        let x = f.behind_count(&c, i, w[i].length)?;
        c.solves_up_to(i, &x, &w[i], o, r, p)?
    } else {
        f.bursters_done(&c, w, f.level(i))? && {
            let x = f.burst_count(&c, i, w[i].length)?;
            c.solves_up_to(i, &x, &w[i], o, r, p)?
        }
    };
    Ok(if pass {
        Answer::Bounded
    } else {
        Answer::NotShown
    })
}

/// `Check.answerUpTo`: [`answer`] with the finish of task `i`'s job asked
/// for `p` units of service only.
fn answer_up_to(
    f: &CoreFacts,
    i: usize,
    w: &Found,
    o: Origin,
    r: u64,
    p: u64,
) -> Result<Answer, CheckError> {
    if let Some(why) = f.excluded(i) {
        return Ok(Answer::Unanalysable(why));
    }
    let Some(c) = f.core() else {
        return Ok(Answer::Unanalysable(Why::Invalid));
    };
    let x = f.behind_count(&c, i, w.length)?;
    Ok(
        if c.solves_up_to(i, &x, w, o, u128::from(r), u128::from(p))? {
            Answer::Bounded
        } else {
            Answer::NotShown
        },
    )
}

/// **The check**, `Check.answer`: does `r` bound task `i`'s response from the
/// release `o` names? A level where a callback may burst is
/// [`Why::Burst`] here; [`answer_all`] judges it.
pub fn answer(f: &CoreFacts, i: usize, w: &Found, o: Origin, r: u64) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    if let Some(why) = f.excluded(i) {
        return Ok(Answer::Unanalysable(why));
    }
    let Some(c) = f.core() else {
        return Ok(Answer::Unanalysable(Why::Invalid));
    };
    let x = f.behind_count(&c, i, w.length)?;
    Ok(if c.solves(i, &x, w, o, u128::from(r))? {
        Answer::Bounded
    } else {
        Answer::NotShown
    })
}

/// **The check of every task's claim**, `Check.answerAll`, answered for task
/// `i`: `w[m]` and `r[m]` are task `m`'s. On a level with a burst every claim
/// is checked from the nominal release, which bounds the actual one too.
pub fn answer_all(
    f: &CoreFacts,
    w: &[Found],
    o: Origin,
    r: &[u64],
    i: usize,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    let n = f.tasks.len();
    if w.len() != n || r.len() != n {
        return Err(CheckError::Claims(w.len(), r.len(), n));
    }
    if i >= n {
        return Err(CheckError::NoTask(i, n));
    }
    if let Some(why) = f.excluded_common(i) {
        return Ok(Answer::Unanalysable(why));
    }
    let Some(c) = f.core() else {
        return Ok(Answer::Unanalysable(Why::Invalid));
    };
    let pass = if f.none_on(|t| t.bursts, f.level(i)) {
        let x = f.behind_count(&c, i, w[i].length)?;
        c.solves(i, &x, &w[i], o, u128::from(r[i]))?
    } else {
        f.burst_level_passes(&c, w, r, f.level(i))?
    };
    Ok(if pass {
        Answer::Bounded
    } else {
        Answer::NotShown
    })
}

// ---------------------------------------------------------------------------
// A pass's own tail, charged to the jobs before it: `Check/Tail.lean`.

/// Each level's tail cost, the `tc` of `Check.answerTail`: the most a pass of
/// that level costs after its last callback, kernel overheads included. A
/// level it does not list costs 0, which says its passes have no tail.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TailCost {
    costs: Vec<(u64, u64)>,
}

impl TailCost {
    /// The costs, one `(level, cost)` per level. A level listed twice is
    /// refused, as `rta-check` refuses it.
    pub fn new(costs: Vec<(u64, u64)>) -> Result<Self, String> {
        for (k, (l, _)) in costs.iter().enumerate() {
            if costs[..k].iter().any(|(m, _)| m == l) {
                return Err(format!("level {l} already has a tail cost"));
            }
        }
        Ok(Self { costs })
    }

    /// Level `l`'s tail cost; 0 for a level not listed.
    #[must_use]
    pub fn of(&self, l: u64) -> u64 {
        self.costs
            .iter()
            .find(|(m, _)| *m == l)
            .map_or(0, |(_, c)| *c)
    }
}

impl CoreFacts {
    /// `CoreFacts.withTail`: the same core with each level's tail charged to
    /// its tasks' costs (`tailed`), and so with no tail left over. A cost
    /// past `u64` is [`CheckError::TooLarge`], where Lean's naturals go on.
    pub fn with_tail(&self, tc: &TailCost) -> Result<Self, CheckError> {
        let mut f = self.clone();
        for t in &mut f.tasks {
            t.task.cost = t
                .task
                .cost
                .checked_add(tc.of(t.task.level))
                .ok_or(CheckError::TooLarge)?;
        }
        f.tail = Some(false);
        Ok(f)
    }

    /// `tailLevelsHold`: every task of a level with a tail cost has its
    /// threshold at its level, so the level a tail holds is its own.
    #[must_use]
    pub fn tail_levels_hold(&self, tc: &TailCost) -> bool {
        self.tasks
            .iter()
            .all(|t| tc.of(t.task.level) == 0 || t.task.threshold == t.task.level)
    }
}

/// **The check with tails**, `Check.answerTail`: a stated tail
/// (`tail = Some(true)`) with its cost is charged to the jobs before it; with
/// no cost, or on a level a task holds above, it stays [`Why::Tail`]. In
/// every other case it is [`answer`]. `answerTail_sound` is what a
/// `bounded` means: every job, its tail included, is done within `r`, given
/// the premises `Check/Tail.lean` states (a tail runs on its pass's worker
/// right after the last callback, holds that job's level, costs at most its
/// level's cost, and a pass that ran no callback has none).
pub fn answer_tail(
    f: &CoreFacts,
    tc: Option<&TailCost>,
    i: usize,
    w: &Found,
    o: Origin,
    r: u64,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tail_levels_hold(t) {
                answer(&f.with_tail(t)?, i, w, o, r)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer(f, i, w, o, r),
    }
}

/// [`answer_all`] with tails, `Check.answerAllTail`, as [`answer_tail`] is
/// [`answer`] with them.
pub fn answer_all_tail(
    f: &CoreFacts,
    tc: Option<&TailCost>,
    w: &[Found],
    o: Origin,
    r: &[u64],
    i: usize,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tail_levels_hold(t) {
                answer_all(&f.with_tail(t)?, w, o, r, i)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer_all(f, w, o, r, i),
    }
}

// ---------------------------------------------------------------------------
// Each task's own tail, and a bound to the end of the callback:
// `Check/OwnTail.lean`.

/// Each task's own tail cost, the `tc : Fin n → Nat` of `Check/OwnTail.lean`:
/// the tail a job of the task causes (its component's tick plus the
/// executor's hold work), kernel overheads included. One entry per task of
/// the core; 0 says its jobs cause no tail.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TaskTail {
    costs: Vec<u64>,
}

impl TaskTail {
    /// The costs, one per task, in task order.
    #[must_use]
    pub fn new(costs: Vec<u64>) -> Self {
        Self { costs }
    }

    /// Task `m`'s tail cost; 0 past the list.
    #[must_use]
    pub fn of(&self, m: usize) -> u64 {
        self.costs.get(m).copied().unwrap_or(0)
    }
}

/// The event a bound `R` ends at (rta-check format 4's `r_ends`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum REnds {
    /// The end of the job's tail: [`answer_task_tail`].
    Tail,
    /// The end of the callback, the event deadlines are usually reported on:
    /// [`answer_own_tail`].
    Callback,
}

/// How the executor holds its lock over a tail, `Check.TailHold`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum TailHold {
    /// The lock is let go after each piece of the tail.
    #[serde(rename = "per_piece")]
    PerPiece,
    /// The lock is held over the whole tail.
    #[serde(rename = "whole_tail")]
    WholeTail,
}

/// The lock a core's tails run under, `Check.TailLock`: one executor's lock,
/// shared by the levels it serves, stated as one of
/// [`CoreFacts::lock_facts`] with its ceiling at the most urgent level that
/// shares it and each task whose jobs cause a tail among its takers. `None`
/// is not stated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TailLock {
    /// Its place in [`CoreFacts::lock_facts`].
    pub lock: usize,
    pub hold: Option<TailHold>,
    /// Whether letting the lock go hands it to the most urgent job that waits
    /// for it.
    pub handoff: Option<bool>,
}

impl CoreFacts {
    /// `tailLockOk`: every task with a tail cost is a taker of the tail lock
    /// with a stated section, holds its ceiling (as urgent as its threshold
    /// or more) while it runs its tail, and that section covers its longest
    /// hold: per piece with a handoff, the hold work plus one piece, as
    /// stated; otherwise the callback in progress and the whole tail (task
    /// `m`'s cost plus its tail cost). `hold` and `handoff` must be stated.
    #[must_use]
    pub fn tail_lock_ok(&self, tc: &TaskTail, tl: &TailLock) -> bool {
        let (Some(k), Some(hold), Some(handoff)) =
            (self.lock_facts.get(tl.lock), tl.hold, tl.handoff)
        else {
            return false;
        };
        self.tasks.iter().enumerate().all(|(m, t)| {
            tc.of(m) == 0
                || match k.takers.iter().find(|p| p.0 == m).and_then(|p| p.1) {
                    None => false,
                    Some(sec) => {
                        k.ceiling_in(&self.tasks) <= t.task.threshold
                            && (hold == TailHold::PerPiece && handoff
                                || u128::from(t.task.cost) + u128::from(tc.of(m))
                                    <= u128::from(sec))
                    }
                }
        })
    }

    /// `tailsHeld`: each tail at its own task's level ([`Self::task_tails_hold`]),
    /// or, where the tails' lock is stated, under it ([`Self::tail_lock_ok`]).
    #[must_use]
    pub fn tails_held(&self, tc: &TaskTail, tl: Option<&TailLock>) -> bool {
        match tl {
            None => self.task_tails_hold(tc),
            Some(tl) => self.tail_lock_ok(tc, tl),
        }
    }

    /// `CoreFacts.withTaskTail`: each task's own tail charged to its cost,
    /// and so no tail left over. A cost past `u64` is
    /// [`CheckError::TooLarge`].
    pub fn with_task_tail(&self, tc: &TaskTail) -> Result<Self, CheckError> {
        let mut f = self.clone();
        for (m, t) in f.tasks.iter_mut().enumerate() {
            t.task.cost = t
                .task
                .cost
                .checked_add(tc.of(m))
                .ok_or(CheckError::TooLarge)?;
        }
        f.tail = Some(false);
        Ok(f)
    }

    /// `taskTailsHold`: every task with a tail cost has its threshold at its
    /// level, so the level its tail holds is its own.
    #[must_use]
    pub fn task_tails_hold(&self, tc: &TaskTail) -> bool {
        self.tasks
            .iter()
            .enumerate()
            .all(|(m, t)| tc.of(m) == 0 || t.task.threshold == t.task.level)
    }
}

/// **The check with each task's own tail, `R` to the end of the tail**,
/// `Check.answerTaskTail`: [`answer_tail`] with the cost per task.
pub fn answer_task_tail(
    f: &CoreFacts,
    tc: Option<&TaskTail>,
    tl: Option<&TailLock>,
    i: usize,
    w: &Found,
    o: Origin,
    r: u64,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tails_held(t, tl) {
                answer(&f.with_task_tail(t)?, i, w, o, r)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer(f, i, w, o, r),
    }
}

/// [`answer_all`] with each task's own tail, `R` to the end of the tail,
/// `Check.answerAllTaskTail`.
pub fn answer_all_task_tail(
    f: &CoreFacts,
    tc: Option<&TaskTail>,
    tl: Option<&TailLock>,
    w: &[Found],
    o: Origin,
    r: &[u64],
    i: usize,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tails_held(t, tl) {
                answer_all(&f.with_task_tail(t)?, w, o, r, i)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer_all(f, w, o, r, i),
    }
}

/// **The check with each task's own tail, `R` to the end of the callback**,
/// `Check.answerOwnTail`. Every job that can delay task `i`'s carries its
/// tail, earlier jobs of `i` included; `i`'s own finish asks only for its
/// callback's cost. A level whose callbacks may burst is [`Why::Burst`].
/// `answerOwnTail_sound` is what a `bounded` means, given the premises
/// `Check/OwnTail.lean` states (`TailSplit`).
pub fn answer_own_tail(
    f: &CoreFacts,
    tc: Option<&TaskTail>,
    tl: Option<&TailLock>,
    i: usize,
    w: &Found,
    o: Origin,
    r: u64,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    if i >= f.tasks.len() {
        return Err(CheckError::NoTask(i, f.tasks.len()));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tails_held(t, tl) {
                answer_up_to(&f.with_task_tail(t)?, i, w, o, r, f.tasks[i].task.cost)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer(f, i, w, o, r),
    }
}

/// [`answer_own_tail`] over the whole core, `Check.answerAllOwnTail`: with a
/// tail charged it is [`answer_own_tail`] claim by claim (a level with a burst
/// refused); with no tail it is [`answer_all`].
pub fn answer_all_own_tail(
    f: &CoreFacts,
    tc: Option<&TaskTail>,
    tl: Option<&TailLock>,
    w: &[Found],
    o: Origin,
    r: &[u64],
    i: usize,
) -> Result<Answer, CheckError> {
    f.check_shape()?;
    let n = f.tasks.len();
    if w.len() != n || r.len() != n {
        return Err(CheckError::Claims(w.len(), r.len(), n));
    }
    if i >= n {
        return Err(CheckError::NoTask(i, n));
    }
    match (f.tail, tc) {
        (Some(true), Some(t)) => {
            if f.tails_held(t, tl) {
                // A level with a burst is judged here.
                answer_all_up_to(&f.with_task_tail(t)?, w, o, r, f.tasks[i].task.cost, i)
            } else {
                Ok(Answer::Unanalysable(Why::Tail))
            }
        }
        _ => answer_all(f, w, o, r, i),
    }
}

// ---------------------------------------------------------------------------
// The case format of `proofs/docs/rta-check-format.md`, formats 1 to 5.

/// One task of a case: its `Task` and its stated facts.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseTask {
    level: u64,
    rank: u64,
    threshold: u64,
    cost: u64,
    period: u64,
    jitter: u64,
    #[serde(default)]
    budgeted: Option<bool>,
    #[serde(default)]
    suspends: Option<bool>,
    #[serde(default)]
    waits: Option<bool>,
    #[serde(default)]
    bursts: Option<bool>,
    /// Format 5: `"proved"` or `"unproved"`; absent or `null` is proved.
    #[serde(default)]
    releases: Option<String>,
    /// Format 5 and up: a timer its executor
    /// may arm late. Absent or `null` states nothing.
    #[serde(default)]
    set_late: Option<SetLate>,
}

/// `set_late`: the section the executor runs at the timer's level before it
/// arms the next release, and the timer's jitter without that lateness.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct SetLate {
    section: u64,
    base_jitter: u64,
}

/// `Check.SetLate.lateness`: the least positive `L` with
/// `s + Σ eta(T, J, L) · C <= L` over `loads` (cost, period, jitter), if it
/// is below `period`. Each step that does not stop raises `L` by at least
/// one, so the loop ends at the period or a fixed point.
fn set_late_lateness(s: u64, period: u64, loads: &[(u64, u64, u64)]) -> Calc<Option<u128>> {
    let (s, p) = (u128::from(s), u128::from(period));
    let mut l = s.max(1);
    loop {
        if p <= l {
            return Ok(None);
        }
        let mut w = s;
        for &(c, t, j) in loads {
            w = add(
                w,
                mul(eta(u128::from(t), u128::from(j), l)?, u128::from(c))?,
            )?;
        }
        if w <= l {
            return Ok(Some(l));
        }
        l = w;
    }
}

/// `Check.SetLate.setLateOk`: every more urgent load has a positive period,
/// the lateness exists below the timer's period, and its stated jitter
/// covers `base_jitter` plus the lateness.
fn set_late_ok(loads: &[(u64, u64, u64)], period: u64, sl: SetLate, jitter: u64) -> Calc<bool> {
    if loads.iter().any(|&(_, t, _)| t == 0) {
        return Ok(false);
    }
    Ok(match set_late_lateness(sl.section, period, loads)? {
        Some(l) => add(u128::from(sl.base_jitter), l)? <= u128::from(jitter),
        None => false,
    })
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseFacts {
    tasks: Vec<CaseTask>,
    #[serde(default)]
    locks: Option<bool>,
    #[serde(default)]
    tail: Option<bool>,
    #[serde(default)]
    slot: Option<Vec<u64>>,
    /// Format 2: each level's tail cost.
    #[serde(default)]
    tail_cost: Option<Vec<CaseTailCost>>,
    /// Format 3: the core's locks.
    #[serde(default)]
    lock_facts: Option<Vec<CaseLock>>,
    /// Format 3: whether a section ever nests inside another.
    #[serde(default)]
    nested: Option<bool>,
    /// Format 4: the lock the tails run under.
    #[serde(default)]
    tail_lock: Option<CaseTailLock>,
    /// Format 23: every budget of the core is enforced.
    #[serde(default)]
    budget_enforced: Option<bool>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseTailLock {
    lock: usize,
    #[serde(default)]
    hold: Option<TailHold>,
    #[serde(default)]
    handoff: Option<bool>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseLock {
    protocol: Protocol,
    ceiling: u64,
    takers: Vec<CaseTaker>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseTaker {
    task: usize,
    #[serde(default)]
    section: Option<u64>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseTailCost {
    /// Formats 2 and 3: the level the cost is of.
    #[serde(default)]
    level: Option<u64>,
    /// Format 4: the task the cost is of.
    #[serde(default)]
    task: Option<usize>,
    cost: u64,
}

/// One claim of a case: a task, its bound and what the analysis found.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub task: usize,
    #[serde(rename = "R")]
    pub r: u64,
    pub found: Found,
}

/// Which checker a case asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Mode {
    #[serde(rename = "answer")]
    Answer,
    #[serde(rename = "answerAll")]
    AnswerAll,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCase {
    format: u64,
    id: String,
    #[serde(default)]
    #[allow(dead_code)]
    producer: Option<Value>,
    facts: CaseFacts,
    /// Format 4: the event `R` ends at, `"tail"` or `"callback"`.
    #[serde(default)]
    r_ends: Option<String>,
    origin: Origin,
    check: Mode,
    claims: Vec<Claim>,
}

/// One case: a core's facts and the claims to check on it.
#[derive(Debug, Clone)]
pub struct Case {
    pub id: String,
    pub facts: CoreFacts,
    /// Each level's tail cost, when the case states one (formats 2 and 3).
    pub tail_cost: Option<TailCost>,
    /// Each task's own tail cost, when the case states one (format 4).
    pub task_tail: Option<TaskTail>,
    /// The lock the tails run under, when the case names one (format 4).
    pub tail_lock: Option<TailLock>,
    /// Where `R` ends (format 4; `None` before it).
    pub r_ends: Option<REnds>,
    /// Each task's releases proved, in task order (format 5; `None` before
    /// it, when every answer is as format 4 gives it).
    pub releases: Option<Vec<bool>>,
    pub origin: Origin,
    pub check: Mode,
    pub claims: Vec<Claim>,
    /// Format 23: every budget stated enforced, so each task is read with
    /// `budgeted` cleared and a `bounded` answer echoes it.
    pub enforced: bool,
}

impl Case {
    /// Decode one case line. The error names the field, as `rta-check`'s does;
    /// its text is not meant to match the Lean executable's.
    pub fn parse(line: &str) -> Result<Self, String> {
        let raw: RawCase = serde_json::from_str(line).map_err(|e| e.to_string())?;
        if !CASE_FORMATS.contains(&raw.format) {
            return Err(format!(
                "format {} is not one of {CASE_FORMATS:?}, the rta-check formats this port reads",
                raw.format
            ));
        }
        // Format 1 has no tail cost: a case that names one is refused rather
        // than read as format 2.
        let n = raw.facts.tasks.len();
        // Format 4 states each task's own tail; formats 2 and 3 each level's.
        let (tail_cost, task_tail) = match raw.facts.tail_cost {
            None => (None, None),
            Some(_) if raw.format < 2 => {
                return Err(
                    "facts.tail_cost: format 1 has no tail cost; state format 2".to_string()
                );
            }
            Some(v) if raw.format >= 4 => {
                let mut costs = vec![0u64; n];
                let mut named = vec![false; n];
                for (x, e) in v.into_iter().enumerate() {
                    if e.level.is_some() {
                        return Err(format!(
                            "facts.tail_cost[{x}].level: format 4 states each task's tail, as \"task\""
                        ));
                    }
                    let t = e
                        .task
                        .ok_or_else(|| format!("facts.tail_cost[{x}].task: missing"))?;
                    if t >= n {
                        return Err(format!("facts.tail_cost[{x}].task: {t} is not < {n}"));
                    }
                    if std::mem::replace(&mut named[t], true) {
                        return Err(format!(
                            "facts.tail_cost[{x}].task: task {t} already has a tail cost"
                        ));
                    }
                    costs[t] = e.cost;
                }
                (None, Some(TaskTail::new(costs)))
            }
            Some(v) => {
                let mut costs = Vec::with_capacity(v.len());
                for (x, e) in v.into_iter().enumerate() {
                    if e.task.is_some() {
                        return Err(format!(
                            "facts.tail_cost[{x}].task: formats 2 and 3 state each level's tail; state format 4"
                        ));
                    }
                    let l = e
                        .level
                        .ok_or_else(|| format!("facts.tail_cost[{x}].level: missing"))?;
                    costs.push((l, e.cost));
                }
                (
                    Some(TailCost::new(costs).map_err(|e| format!("facts.tail_cost: {e}"))?),
                    None,
                )
            }
        };
        let r_ends = match (raw.r_ends.as_deref(), raw.format >= 4) {
            (None, false) => None,
            (None, true) => return Err("r_ends: missing".to_string()),
            (Some(_), false) => {
                return Err("r_ends: formats 1 to 3 have no r_ends; state format 4".to_string());
            }
            (Some("tail"), true) => Some(REnds::Tail),
            (Some("callback"), true) => Some(REnds::Callback),
            (Some(_), true) => return Err("r_ends: not \"tail\" or \"callback\"".to_string()),
        };
        // Formats 1 and 2 have no lock facts: a case that names them is
        // refused rather than read as format 3.
        if raw.format < 3 {
            if raw.facts.lock_facts.is_some() {
                return Err(
                    "facts.lock_facts: formats 1 and 2 have no lock facts; state format 3"
                        .to_string(),
                );
            }
            if raw.facts.nested.is_some() {
                return Err(
                    "facts.nested: formats 1 and 2 have no lock facts; state format 3".to_string(),
                );
            }
        }
        // Lock facts beside `"locks": false` say two
        // things at once, and are refused rather than read either way.
        if raw.facts.locks == Some(false)
            && raw.facts.lock_facts.as_ref().is_some_and(|l| !l.is_empty())
        {
            return Err(
                "facts.lock_facts: listed while \"locks\" is false; a core that \
                        shares no lock has no lock facts"
                    .to_string(),
            );
        }
        let mut lock_facts = Vec::new();
        for (k, l) in raw.facts.lock_facts.into_iter().flatten().enumerate() {
            let mut takers = Vec::with_capacity(l.takers.len());
            for (y, p) in l.takers.into_iter().enumerate() {
                if p.task >= n {
                    return Err(format!(
                        "facts.lock_facts[{k}].takers[{y}].task: {} is not < {n}",
                        p.task
                    ));
                }
                takers.push((p.task, p.section));
            }
            lock_facts.push(LockFacts {
                protocol: l.protocol,
                ceiling: l.ceiling,
                takers,
            });
        }
        let tail_lock = match raw.facts.tail_lock {
            None => None,
            Some(_) if raw.format < 4 => {
                return Err(
                    "facts.tail_lock: formats 1 to 3 have no tail lock; state format 4".to_string(),
                );
            }
            Some(t) => {
                if t.lock >= lock_facts.len() {
                    return Err(format!(
                        "facts.tail_lock.lock: {} is not < {}, the number of lock_facts",
                        t.lock,
                        lock_facts.len()
                    ));
                }
                Some(TailLock {
                    lock: t.lock,
                    hold: t.hold,
                    handoff: t.handoff,
                })
            }
        };
        if let Some(s) = &raw.facts.slot
            && s.len() != n
        {
            return Err(format!("facts.slot: {} entries for {n} tasks", s.len()));
        }
        let mut seen = vec![false; n];
        for (k, c) in raw.claims.iter().enumerate() {
            if c.task >= n {
                return Err(format!("claims[{k}].task: {} is not < {n}", c.task));
            }
            if std::mem::replace(&mut seen[c.task], true) {
                return Err(format!(
                    "claims[{k}].task: a second claim for task {}",
                    c.task
                ));
            }
        }
        // Format 23: every budget stated enforced; the claims are then
        // answered with every budget cleared (`CoreFacts.unbudgeted`).
        if raw.facts.budget_enforced.is_some() && raw.format != 23 {
            return Err(format!(
                "facts.budget_enforced: format {} has no budget enforcement; state format 23",
                raw.format
            ));
        }
        let enforced = raw.facts.budget_enforced == Some(true);
        if enforced && (raw.check == Mode::AnswerAll || r_ends == Some(REnds::Callback)) {
            return Err(
                "facts.budget_enforced: judged with check \"answer\" and r_ends \"tail\" only"
                    .to_string(),
            );
        }
        if raw.check == Mode::AnswerAll && seen.iter().any(|s| !s) {
            return Err("answerAll needs a claim for every task".to_string());
        }
        // Format 5: whether each task's releases are proved. Formats 1 to 4
        // have no such field, so one that names it is refused rather than
        // read as proved.
        let mut releases = Vec::with_capacity(n);
        for (m, t) in raw.facts.tasks.iter().enumerate() {
            releases.push(match t.releases.as_deref() {
                None => true,
                Some(_) if raw.format < 5 => {
                    return Err(format!(
                        "facts.tasks[{m}].releases: formats 1 to 4 have no releases; state format 5"
                    ));
                }
                Some("proved") => true,
                Some("unproved") => false,
                Some(_) => {
                    return Err(format!(
                        "facts.tasks[{m}].releases: not \"proved\" or \"unproved\""
                    ));
                }
            });
        }
        // A timer armed late states
        // `set_late`, and its stated jitter must already cover the lateness,
        // checked against the more urgent tasks' stated jitters.
        for (m, me) in raw.facts.tasks.iter().enumerate() {
            let Some(sl) = me.set_late else { continue };
            let p = format!("facts.tasks[{m}].set_late.");
            if raw.format < 5 {
                return Err(format!("facts.tasks[{m}].set_late: read from format 5"));
            }
            let mut loads = Vec::new();
            for (i, t) in raw.facts.tasks.iter().enumerate() {
                if t.level < me.level {
                    if t.bursts == Some(true) {
                        return Err(format!(
                            "{p}section: more urgent task {i} bursts, so its arrivals in a window are not stated"
                        ));
                    }
                    loads.push((t.cost, t.period, t.jitter));
                }
            }
            // Lean's numbers are unbounded; one past u128 is refused here.
            let ok = set_late_ok(&loads, me.period, sl, me.jitter)
                .map_err(|_| format!("{p}section: the numbers are too large to check"))?;
            if !ok {
                return Err(format!(
                    "{p}section: not shown that the timer is armed within its jitter; with section {} and base_jitter {}, either the lateness reaches the period {} or base_jitter plus the lateness exceeds the stated jitter {}",
                    sl.section, sl.base_jitter, me.period, me.jitter
                ));
            }
        }
        let tasks = raw
            .facts
            .tasks
            .into_iter()
            .map(|t| TaskFacts {
                task: Task {
                    level: t.level,
                    rank: t.rank,
                    threshold: t.threshold,
                    cost: t.cost,
                    period: t.period,
                    jitter: t.jitter,
                },
                budgeted: if enforced { Some(false) } else { t.budgeted },
                suspends: t.suspends,
                waits: t.waits,
                bursts: t.bursts,
            })
            .collect();
        Ok(Self {
            enforced,
            id: raw.id,
            facts: CoreFacts {
                tasks,
                locks: raw.facts.locks,
                tail: raw.facts.tail,
                slot: raw.facts.slot,
                lock_facts,
                nested: raw.facts.nested,
            },
            tail_cost,
            task_tail,
            tail_lock,
            r_ends,
            releases: (raw.format >= 5).then_some(releases),
            origin: raw.origin,
            check: raw.check,
            claims: raw.claims,
        })
    }

    /// Check every claim, in input order: `(task, answer)`. Format 5 answers
    /// through [`with_releases`].
    pub fn check(&self) -> Vec<(usize, Result<Answer, CheckError>)> {
        let answers = self.check_format_4();
        match &self.releases {
            None => answers,
            Some(rel) => answers
                .into_iter()
                .map(|(i, a)| (i, a.map(|a| with_releases(&self.facts, rel, i, a))))
                .collect(),
        }
    }

    fn check_format_4(&self) -> Vec<(usize, Result<Answer, CheckError>)> {
        match self.check {
            Mode::Answer => self
                .claims
                .iter()
                .map(|c| {
                    let (f, i, w, o, r) = (&self.facts, c.task, &c.found, self.origin, c.r);
                    let (tt, tl) = (self.task_tail.as_ref(), self.tail_lock.as_ref());
                    (
                        i,
                        match self.r_ends {
                            None => answer_tail(f, self.tail_cost.as_ref(), i, w, o, r),
                            Some(REnds::Tail) => answer_task_tail(f, tt, tl, i, w, o, r),
                            Some(REnds::Callback) => answer_own_tail(f, tt, tl, i, w, o, r),
                        },
                    )
                })
                .collect(),
            Mode::AnswerAll => {
                let n = self.facts.tasks.len();
                let mut w = vec![Found::default(); n];
                let mut r = vec![0; n];
                for c in &self.claims {
                    w[c.task] = c.found.clone();
                    r[c.task] = c.r;
                }
                self.claims
                    .iter()
                    .map(|c| {
                        let (f, i, o) = (&self.facts, c.task, self.origin);
                        let (tt, tl) = (self.task_tail.as_ref(), self.tail_lock.as_ref());
                        (
                            i,
                            match self.r_ends {
                                None => answer_all_tail(f, self.tail_cost.as_ref(), &w, o, &r, i),
                                Some(REnds::Tail) => answer_all_task_tail(f, tt, tl, &w, o, &r, i),
                                Some(REnds::Callback) => {
                                    answer_all_own_tail(f, tt, tl, &w, o, &r, i)
                                }
                            },
                        )
                    })
                    .collect()
            }
        }
    }
}

// On a level that is not calm the check counts passes
// (`Rta.passCountMin`), and a claim must carry that count.
/// The least claim the check of a case accepts for task `i`: the smallest
/// numbers the inequalities of `solves` hold for, with the count the check
/// itself uses for `i`'s level (none on a calm, burst-free level; the pass
/// count otherwise), each task's own tail charged where the case states
/// one, and `R` from the case's origin. `None` when the busy period does not
/// close below `horizon`, or a number does not fit. Where a burst level's
/// check also asks `R` below the period, the caller's answer says so.
#[must_use]
pub fn least_claim(case: &Case, i: usize, horizon: u64) -> Option<Claim> {
    let f = match (case.facts.tail, case.task_tail.as_ref()) {
        (Some(true), Some(tt)) => case.facts.with_task_tail(tt).ok()?,
        _ => case.facts.clone(),
    };
    // `R` to the end of the callback asks the finish for its own cost only;
    // to the end of the tail, for the cost with its tail.
    let own = match case.r_ends {
        Some(REnds::Callback) => case.facts.tasks.get(i)?.task.cost,
        _ => f.tasks.get(i)?.task.cost,
    };
    let c = f.core()?;
    let l = f.level(i);
    let count = |len: u64| -> Option<Vec<u128>> {
        if f.none_on(|t| t.bursts, l) {
            f.behind_count(&c, i, len).ok()
        } else {
            f.burst_count(&c, i, len).ok()
        }
    };
    let t = f.tasks[i].task;
    // The least blocking `solves` accepts: every task behind on the level
    // that may block, every section behind on a lock as urgent, and their sum
    // under inheritance.
    let mut blocking = 0u64;
    for m in 0..f.tasks.len() {
        let tm = f.tasks[m].task;
        let blocks = tm.threshold <= t.level
            && (t.level < tm.level || t.level == tm.level && t.rank < tm.rank);
        if blocks {
            blocking = blocking.max(tm.cost);
        }
        if t.level < tm.threshold && c.behind_task(i, m) {
            blocking = blocking.max(c.critical(m, t.level));
        }
    }
    if c.inherit {
        let sum = c
            .sum_over(|m| c.behind_task(i, m), |m| Ok(c.share(i, m)))
            .ok()?;
        blocking = blocking.max(u64::try_from(sum).ok()?);
    }
    let b = u128::from(blocking);
    // The length: blocking, the count at that length, and the demand of
    // every task competing with `i`, to a fixed point.
    let mut len = b.max(1);
    let length = loop {
        let x: u128 = count(u64::try_from(len).ok()?)?.iter().sum();
        let next = b
            + x
            + c.sum_over(|m| c.competes(i, m), |m| c.demand(m, len))
                .ok()?;
        let next = next.max(1);
        if next > u128::from(horizon) {
            return None;
        }
        if next <= len {
            break len;
        }
        len = next;
    };
    let total_x: u128 = count(u64::try_from(length).ok()?)?.iter().sum();
    let jobs = eta(u128::from(t.period), u128::from(t.jitter), length).ok()?;
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    let mut r = 0u128;
    for q in 0..jobs {
        let base = b + total_x + q * u128::from(t.cost);
        let mut s = base;
        loop {
            let next = base
                + c.sum_over(|m| c.before(i, m), |m| c.demand(m, s + 1))
                    .ok()?;
            if next > u128::from(horizon) {
                return None;
            }
            if next <= s {
                break;
            }
            s = next;
        }
        let mut e = s + u128::from(own);
        loop {
            let pre = c
                .sum_over(
                    |m| c.preempts(i, m),
                    |m| Ok(c.demand(m, e)?.saturating_sub(c.demand(m, s + 1)?)),
                )
                .ok()?;
            let next = s + u128::from(own) + pre;
            if next > u128::from(horizon) {
                return None;
            }
            if next <= e {
                break;
            }
            e = next;
        }
        let qt = q * u128::from(t.period);
        // On a level with a burst `answerAll` checks every claim from the
        // nominal release, whatever the case's origin.
        let origin = if f.none_on(|t| t.bursts, l) {
            case.origin
        } else {
            Origin::Nominal
        };
        let late = match origin {
            Origin::Nominal => (e + u128::from(t.jitter)).saturating_sub(qt),
            Origin::Actual => e.saturating_sub(qt.saturating_sub(u128::from(t.jitter))),
        };
        r = r.max(late);
        starts.push(u64::try_from(s).ok()?);
        ends.push(u64::try_from(e).ok()?);
    }
    Some(Claim {
        task: i,
        r: u64::try_from(r).ok()?,
        found: Found {
            blocking,
            length: u64::try_from(length).ok()?,
            starts,
            ends,
        },
    })
}

/// `Check.withReleases` (format 5): the answer `a` of a check of task `i`, with each
/// task's releases stated (`rel`). `invalid` first, then `releases` when a
/// task of `i`'s level or a more urgent one is unproved, then `a`. A less
/// urgent task refuses nothing: it holds `i` up only by blocking.
#[must_use]
pub fn with_releases(f: &CoreFacts, rel: &[bool], i: usize, a: Answer) -> Answer {
    if !f.slots_valid() || f.core().is_none() {
        return Answer::Unanalysable(Why::Invalid);
    }
    let level = f.level(i);
    let kept = f
        .tasks
        .iter()
        .zip(rel)
        .all(|(t, &r)| r || t.task.level > level);
    if kept {
        a
    } else {
        Answer::Unanalysable(Why::Releases)
    }
}

/// Check a whole `rta-check` input, one output line per claim (or one
/// `error` line per case that does not decode), in `rta-check`'s output
/// format. A claim the port cannot compute prints `{"id","task","error"}`.
#[must_use]
pub fn check_lines(input: &str) -> Vec<Value> {
    let mut out = Vec::new();
    for line in input.lines().filter(|l| !l.trim().is_empty()) {
        // Format 6: a system of cases and streams.
        let format = serde_json::from_str::<Value>(line)
            .ok()
            .and_then(|v| v.get("format").and_then(Value::as_u64));
        if format == Some(SYSTEM_FORMAT) || format == Some(JOINT_SYSTEM_FORMAT) {
            match System::parse(line) {
                Ok(s) => out.extend(s.lines()),
                Err(e) => {
                    let id = serde_json::from_str::<Value>(line)
                        .ok()
                        .and_then(|v| v.get("id").cloned())
                        .unwrap_or(Value::Null);
                    out.push(json!({ "id": id, "error": e }));
                }
            }
            continue;
        }
        match Case::parse(line) {
            Err(e) => {
                let id = serde_json::from_str::<Value>(line)
                    .ok()
                    .and_then(|v| v.get("id").cloned())
                    .unwrap_or(Value::Null);
                out.push(json!({ "id": id, "error": e }));
            }
            Ok(case) => {
                for (task, a) in case.check() {
                    out.push(match a {
                        Ok(a) if case.enforced && a == Answer::Bounded => json!({
                            "id": case.id, "task": task, "answer": a.lean_json(),
                            "assumed": { "budget_enforced": true }
                        }),
                        Ok(a) => json!({ "id": case.id, "task": task, "answer": a.lean_json() }),
                        Err(e) => json!({ "id": case.id, "task": task, "error": e.to_string() }),
                    });
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests;
