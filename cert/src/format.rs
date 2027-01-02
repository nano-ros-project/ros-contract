//! The case shapes of `rta-check`, one struct per JSON object the format
//! document defines. Field names are the document's keys; where Rust
//! spells a key differently (`R`, `K`, `in`) a serde rename keeps the key.
//!
//! The structs read and write the JSON only. Which keys a format admits,
//! and which it requires, is checked by [`crate::Line::to_line`] and
//! [`crate::Line::parse`]: one struct serves the formats that share a
//! shape (formats 1 to 5 share [`CoreFacts`], formats 9, 12, 15, 16 and 17
//! share [`Cluster`]), so a key that only a later format defines is an
//! `Option` here and refused there.
//!
//! No struct denies unknown keys. The checker ignores a key it does not
//! read, so a key unknown to the format document is ignored here too, and
//! is not written back. A key the document defines, stated in a format that
//! does not define it, is refused by the format's rules instead.
//!
//! `null` and an absent key both mean "not stated", as in the checker; both
//! read as `None`, and `None` is written as an absent key.

use serde::{Deserialize, Serialize};

/// Where a case came from. Provenance only: the checker never reads it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Producer {
    pub name: String,
    pub version: String,
}

// ---------------------------------------------------------------------------
// Formats 1 to 5 and 8: one core.

/// A response-time case on one core, formats 1 to 5. Format 8 (a claim
/// with a `twca` block) is [`TwcaCase`]; a system holds format 5 cases.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoreCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub facts: CoreFacts,
    pub origin: Origin,
    pub check: Check,
    /// Formats 4 and up, and required there.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub r_ends: Option<REnds>,
    pub claims: Vec<CoreClaim>,
}

/// A deadline-miss case on one core, format 8: format 5 with an optional
/// `twca` block on any claim.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TwcaCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub facts: CoreFacts,
    pub origin: Origin,
    pub check: Check,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub r_ends: Option<REnds>,
    pub claims: Vec<TwcaClaim>,
}

/// What an analysis states of one core (`CoreFacts`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoreFacts {
    pub tasks: Vec<CoreTask>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub locks: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tail: Option<bool>,
    /// One entry per task.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<Vec<u64>>,
    /// Formats 2 and 3 list it per level, formats 4 and up per task.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tail_cost: Option<TailCosts>,
    /// Formats 3 and up.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lock_facts: Option<Vec<LockFacts>>,
    /// Formats 3 and up.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nested: Option<bool>,
    /// Formats 4 and up.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tail_lock: Option<TailLock>,
    /// Format 23: every budget of the core is enforced.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub budget_enforced: Option<bool>,
}

/// One task of a core.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoreTask {
    pub level: u64,
    pub rank: u64,
    pub threshold: u64,
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub budgeted: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suspends: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub waits: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bursts: Option<bool>,
    /// Formats 5 and up. Absent is `"proved"` to the checker; `"stream"`
    /// only in a system's case.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub releases: Option<Releases>,
    /// Formats 5 and up: a timer its executor may arm late.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub set_late: Option<SetLate>,
    /// Format 19, on a cache stream's reader: its tick gap.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timer: Option<Timer>,
}

/// A cache reader's ticks (format 19): consecutive nominal releases at most
/// `max_gap` apart, the first within `max_gap` of the start, in reference
/// time (a drifting clock included).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Timer {
    pub max_gap: u64,
}

/// Whether a task's (or a pool entry's) releases are proved to keep its
/// period and jitter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Releases {
    Proved,
    Unproved,
    /// Released by a stream: in a system (format 6, 7, 10, 13) proved by
    /// a stream that holds; in a pool (format 11) stated with `from`.
    Stream,
}

/// A timer armed late: the section before the executor arms it, and the
/// jitter it has without that lateness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SetLate {
    pub section: u64,
    pub base_jitter: u64,
}

/// `facts.tail_cost`: per level in formats 2 and 3, per task from format 4.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum TailCosts {
    PerLevel(Vec<LevelTailCost>),
    PerTask(Vec<TaskTailCost>),
}

impl TailCosts {
    pub fn is_empty(&self) -> bool {
        match self {
            TailCosts::PerLevel(v) => v.is_empty(),
            TailCosts::PerTask(v) => v.is_empty(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LevelTailCost {
    pub level: u64,
    pub cost: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaskTailCost {
    pub task: u64,
    pub cost: u64,
}

/// One lock the core's tasks share (formats 3 and up).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockFacts {
    pub protocol: LockProtocol,
    pub ceiling: u64,
    pub takers: Vec<Taker>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LockProtocol {
    Ceiling,
    Inherit,
    Plain,
}

/// A task that takes a lock, with its longest section when stated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Taker {
    pub task: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub section: Option<u64>,
}

/// The executor's lock the tails run under (formats 4 and up).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TailLock {
    /// A place in `lock_facts`.
    pub lock: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hold: Option<TailHold>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub handoff: Option<bool>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TailHold {
    PerPiece,
    WholeTail,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Origin {
    Nominal,
    Actual,
}

/// Which checker answers the case.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Check {
    #[serde(rename = "answer")]
    Answer,
    /// Needs a claim for every task of the core.
    #[serde(rename = "answerAll")]
    AnswerAll,
}

/// Where `R` ends (formats 4 and up).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum REnds {
    Tail,
    Callback,
}

/// A response-time claim on one task of a core.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoreClaim {
    pub task: u64,
    #[serde(rename = "R")]
    pub r: u64,
    pub found: Found,
}

/// A format 8 claim: a [`CoreClaim`] with an optional `twca` block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TwcaClaim {
    pub task: u64,
    #[serde(rename = "R")]
    pub r: u64,
    pub found: Found,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub twca: Option<TwcaBlock>,
}

/// What the search found for a claim (`Found`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Found {
    pub blocking: u64,
    pub length: u64,
    pub starts: Vec<u64>,
    pub ends: Vec<u64>,
}

/// A typical worst-case analysis block (format 8).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TwcaBlock {
    /// The overload tasks, by index.
    pub over: Vec<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub omega: Option<Vec<Omega>>,
    /// Absent is false to the checker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub periodic: Option<bool>,
    pub deadline: u64,
    pub miss: Miss,
    /// One weight per task.
    pub y: Vec<u64>,
    pub s: u64,
}

/// A stated `Ω` for one overload task.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Omega {
    pub task: u64,
    #[serde(rename = "K")]
    pub k: u64,
    pub value: u64,
}

/// The miss target, copied from the contract's `miss` key.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Miss {
    pub max: u64,
    #[serde(rename = "in")]
    pub in_: u64,
    pub max_consecutive: u64,
}

// ---------------------------------------------------------------------------
// Formats 6, 7, 10 and 13: a system.

/// A system of format 5 cases and the streams between them: format 6;
/// format 7 adds `routes`, format 10 `chains`; format 13 judges the
/// streams jointly and has neither.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SystemCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub cases: Vec<CoreCase>,
    pub streams: Vec<Stream>,
    /// Formats 7 and 10.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub routes: Option<Vec<Route>>,
    /// Format 10.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub chains: Option<Vec<Chain>>,
    /// Format 19: streams into a cache, each read by a timer task.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_streams: Option<Vec<CacheStream>>,
    /// Format 22: streams into a callback whose releases are stated, each
    /// crossed by a route as a curve hop.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub curve_streams: Option<Vec<CurveStream>>,
    /// Format 21: stream trees, chains of message-released tasks on one
    /// core counted per root release.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trees: Option<Vec<Tree>>,
}

/// A stream tree (format 21): a root task stated `"proved"` and the streams
/// that carry its chains. Its members are the root and each listed
/// stream's consumer, all on one case, each released only by its parent.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tree {
    pub root: TaskRef,
    pub streams: Vec<u64>,
    /// Stated, never checked: each member job sends at most one message to
    /// each child. Must be `true`; absent reads `false` and is refused.
    #[serde(default)]
    pub one_message_per_job: bool,
}

/// A stream into a cache that a timer task reads (format 19). It releases
/// nothing; `endpoint` names the reader's cache, one writer each.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheStream {
    pub consumer: TaskRef,
    pub producer: TaskRef,
    pub best: u64,
    pub dmin: u64,
    pub dmax: u64,
    pub endpoint: String,
}

/// A stream into a consumer whose releases are stated by its own period
/// and jitter (format 22). Only `dmax` is charged, so nothing else is
/// stated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CurveStream {
    pub consumer: TaskRef,
    pub producer: TaskRef,
    pub dmax: u64,
}

/// One hop of a format 19, 20 or 22 route.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Hop {
    /// A releasing stream, by index in `streams`.
    Stream(u64),
    /// A cache stream, by index in `cache_streams`.
    Cache(u64),
    /// Format 22: a curve stream, by index in `curve_streams`.
    Curve(u64),
}

/// A task of a system: its case and its place in that case.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TaskRef {
    pub case: u64,
    pub task: u64,
}

/// A stream from a producer task to the consumer task it releases.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stream {
    pub consumer: TaskRef,
    pub producer: TaskRef,
    /// The producer's best case, 0 where none.
    pub best: u64,
    pub dmin: u64,
    pub dmax: u64,
}

/// A route: its first task, the streams it crosses in order, its bound.
/// In format 19 a route may list `hops` instead of `streams`; it is then
/// written with `hops` and no `streams`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct Route {
    pub start: TaskRef,
    #[serde(default)]
    pub streams: Vec<u64>,
    pub bound: u64,
    /// Format 18: a stream into the first task, whose `dmax` the check adds;
    /// the route is then bounded from that stream's producer's emit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<u64>,
    /// Format 19: the hops, each a releasing stream or a cache stream.
    #[serde(default)]
    pub hops: Option<Vec<Hop>>,
    /// Format 20: the route starts at its first task, a watchdog, detecting
    /// that a stream fell silent.
    #[serde(default)]
    pub silence: Option<Silence>,
}

/// A silence start (format 20).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Silence {
    /// The silent stream, by index in `streams`; its consumer records arrivals.
    pub stream: u64,
    /// The watchdog's timeout.
    pub timeout: u64,
    /// The allowance before the first arrival; absent is 0.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allowance: Option<u64>,
    pub clock: SilenceClock,
}

/// The watchdog's clock: drift `drift/per`, granularity `granularity`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SilenceClock {
    pub drift: u64,
    pub per: u64,
    pub granularity: u64,
}

impl Serialize for Route {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut m = s.serialize_map(None)?;
        m.serialize_entry("start", &self.start)?;
        match &self.hops {
            Some(h) => m.serialize_entry("hops", h)?,
            None => m.serialize_entry("streams", &self.streams)?,
        }
        m.serialize_entry("bound", &self.bound)?;
        if let Some(e) = self.entry {
            m.serialize_entry("entry", &e)?;
        }
        if let Some(sl) = &self.silence {
            m.serialize_entry("silence", sl)?;
        }
        m.end()
    }
}

/// A chain of routes joined by external legs (format 10).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Chain {
    /// Routes and external legs alternating, starting and ending with a
    /// route.
    pub legs: Vec<Leg>,
    pub bound: u64,
    /// Format 18: a stream into the first route's first task.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Leg {
    #[serde(rename = "route")]
    Route(RouteSeg),
    #[serde(rename = "external")]
    External(ExternalLeg),
}

/// A route inside a chain: format 7's route without a bound.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteSeg {
    pub start: TaskRef,
    pub streams: Vec<u64>,
}

/// A stated leg through a node with no case of its own.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternalLeg {
    /// For the reader; the checker does not read it.
    pub from_out: String,
    pub bound: u64,
}

impl SystemCase {
    /// Appends a route. The format must admit routes (7 or 10), or
    /// [`crate::Line::to_line`] refuses the line.
    pub fn add_route(&mut self, route: Route) {
        self.routes.get_or_insert_with(Vec::new).push(route);
    }

    /// Appends a chain. The format must be 10 or 18, or
    /// [`crate::Line::to_line`] refuses the line.
    pub fn add_chain(&mut self, chain: Chain) {
        self.chains.get_or_insert_with(Vec::new).push(chain);
    }

    /// The `R` claimed for a task of the system, if its case claims one.
    pub fn claimed(&self, end: TaskRef) -> Option<u64> {
        let case = self.cases.get(usize::try_from(end.case).ok()?)?;
        case.claims.iter().find(|c| c.task == end.task).map(|c| c.r)
    }

    /// The total the document defines for a route: the claimed `R` of each
    /// task on it plus each stream's `dmax`. `None` when the walk does not
    /// go through: a stream that does not exist, a stream whose producer
    /// is not the task before it, or a task with no claim. This is the
    /// sum only. Whether the route is certified also needs each task
    /// answered `bounded` and each stream holding, which only the checker
    /// answers.
    pub fn route_total(&self, start: TaskRef, streams: &[u64]) -> Option<u64> {
        let mut at = start;
        let mut total = self.claimed(at)?;
        for &s in streams {
            let st = self.streams.get(usize::try_from(s).ok()?)?;
            if st.producer != at {
                return None;
            }
            at = st.consumer;
            total = total.checked_add(st.dmax)?.checked_add(self.claimed(at)?)?;
        }
        Some(total)
    }

    /// A format 18 route's total: its entry stream's `dmax` plus
    /// [`Self::route_total`]. `None` also when the entry stream does not
    /// exist or is not into `start`. Whether the entry holds only the
    /// checker answers.
    pub fn route_entry_total(&self, entry: u64, start: TaskRef, streams: &[u64]) -> Option<u64> {
        let st = self.streams.get(usize::try_from(entry).ok()?)?;
        if st.consumer != start {
            return None;
        }
        st.dmax.checked_add(self.route_total(start, streams)?)
    }

    /// The total the document defines for a chain: its routes' totals plus
    /// its external legs' bounds, plus its entry stream's `dmax` in format
    /// 18; `None` when a route's total is, the legs do not alternate, or the
    /// entry is not a stream into the first route's first task.
    pub fn chain_total(&self, chain: &Chain) -> Option<u64> {
        let mut total: u64 = match (chain.entry, chain.legs.first()) {
            (None, _) => 0,
            (Some(e), Some(Leg::Route(r))) => {
                let st = self.streams.get(usize::try_from(e).ok()?)?;
                if st.consumer != r.start {
                    return None;
                }
                st.dmax
            }
            (Some(_), _) => return None,
        };
        for (k, leg) in chain.legs.iter().enumerate() {
            let add = match (k % 2, leg) {
                (0, Leg::Route(r)) => self.route_total(r.start, &r.streams)?,
                (1, Leg::External(e)) => e.bound,
                _ => return None,
            };
            total = total.checked_add(add)?;
        }
        if chain.legs.len() % 2 == 1 {
            Some(total)
        } else {
            None
        }
    }

    /// The same system as a format 13 line: its cases and streams, judged
    /// jointly, without routes or chains (format 13 has neither).
    pub fn joint(&self) -> SystemCase {
        SystemCase {
            format: 13,
            routes: None,
            chains: None,
            ..self.clone()
        }
    }
}

// ---------------------------------------------------------------------------
// Formats 9, 12, 15 and 16: a cluster under global fixed priority.

/// Threads on `cpus` identical CPUs under global fixed priority: format 9;
/// format 12 adds interrupt sources, format 15 non-preemptive sections and
/// spin locks, format 16 suspension locks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub facts: ClusterFacts,
    pub claims: Vec<ClusterClaim>,
}

impl ClusterCase {
    /// A cluster case from its parts, as stated. Computes nothing: the
    /// claims are the producer's, and [`crate::Line::to_line`] checks the
    /// shape.
    pub fn new(
        format: u64,
        id: impl Into<String>,
        producer: Option<Producer>,
        cluster: Cluster,
        tasks: Vec<LevelTask>,
        claims: Vec<ClusterClaim>,
    ) -> Self {
        ClusterCase {
            format,
            id: id.into(),
            producer,
            facts: ClusterFacts { cluster, tasks },
            claims,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterFacts {
    pub cluster: Cluster,
    pub tasks: Vec<LevelTask>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cluster {
    /// At least 1.
    pub cpus: u64,
    pub policy: Policy,
    /// The dispatch lag; absent is 0 to the checker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lag: Option<u64>,
    /// Formats 12 and 15 to 17, and required there (possibly empty).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub irq: Option<Vec<IrqSource>>,
    /// Formats 12 and 15 to 17.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub no_midrun_migration: Option<bool>,
    /// Formats 12 and 15 to 17; `true` needs `no_midrun_migration: true`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub moves_on_events: Option<bool>,
    /// Formats 15 to 17.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub locks: Option<Vec<ClusterLock>>,
    /// Formats 15 to 17.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hold_resumes_on_event: Option<bool>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Policy {
    GlobalFixedPriority,
}

/// One interrupt source of a cluster (format 12 and up).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrqSource {
    pub name: String,
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
    #[serde(rename = "R")]
    pub r: u64,
    /// The CPUs it can interrupt; absent is every CPU.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cpus: Option<Vec<u64>>,
}

/// A thread of a cluster at its priority `level`, smaller more urgent.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LevelTask {
    pub level: u64,
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
    /// Formats 15 to 17: the longest non-preemptive section; absent is 0
    /// to the checker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub np: Option<u64>,
    /// Formats 15 to 17; must be `false` when `requests` is not empty.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nests: Option<bool>,
    /// Formats 15 to 17.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requests: Option<Vec<LockRequest>>,
}

impl LevelTask {
    /// A format 9 or 12 task: no sections and no requests.
    pub fn new(level: u64, cost: u64, period: u64, jitter: u64) -> Self {
        LevelTask {
            level,
            cost,
            period,
            jitter,
            np: None,
            nests: None,
            requests: None,
        }
    }
}

/// A task's requests per job on one lock.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockRequest {
    pub lock: String,
    pub count: u64,
    /// The longest critical section.
    pub hold: u64,
}

/// A lock of a cluster (formats 15 to 17).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterLock {
    pub name: String,
    pub protocol: ClusterLockProtocol,
    /// Required for a `fifo_suspend` or `pi` lock.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub implementation: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ClusterLockProtocol {
    /// A FIFO spin lock, spun on and held non-preemptively.
    FifoSpin,
    /// A FIFO suspension lock whose holder is boosted (formats 16 and 17).
    FifoSuspend,
    /// A priority-inheritance mutex (format 17); a request's `hold` is the
    /// holder's service in one hold.
    Pi,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterClaim {
    pub task: u64,
    #[serde(rename = "R")]
    pub r: u64,
    /// Formats 12 and 15 to 17, with `no_midrun_migration: true`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub migrations: Option<u64>,
}

// ---------------------------------------------------------------------------
// Format 11: a pool of workers.

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub facts: PoolFacts,
    pub claim: PoolClaim,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolFacts {
    pub pool: Pool,
    pub jobs: Vec<PoolJob>,
    pub above: Vec<AboveLoad>,
}

/// The pool's executor and the platform premises it states.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Pool {
    pub thread: String,
    pub set: Vec<u64>,
    pub wake: u64,
    pub handoff: u64,
    /// Only `"work-conserving"` is analysed; another word answers
    /// `{"unknown": "dispatch"}`, it is no refusal.
    pub dispatch: String,
    pub pinned_by: PinnedBy,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fifo: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub set_fixed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub throttling: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub confined: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suspends: Option<bool>,
}

/// The executor and the test that pin its dispatch rule.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinnedBy {
    pub executor: String,
    pub version: String,
    pub distro: String,
    pub test: String,
}

/// A callback the pool runs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolJob {
    pub task: String,
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
    /// Absent is `"unproved"` to the checker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub releases: Option<Releases>,
    /// The sender, with `releases: "stream"` only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    /// At least 1; absent is 1 to the checker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub burst: Option<u64>,
}

/// A thread or load of the pool's set at the pool's priority or above.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AboveLoad {
    pub name: String,
    pub cpu: u64,
    pub cost: u64,
    pub period: u64,
    pub jitter: u64,
    pub priority: Priority,
    /// Required for an `"equal"` entry, and only there.
    #[serde(rename = "R", default, skip_serializing_if = "Option::is_none")]
    pub r: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub releases: Option<Releases>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub from: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub burst: Option<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Priority {
    Above,
    Equal,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolClaim {
    #[serde(rename = "R")]
    pub r: u64,
}

// ---------------------------------------------------------------------------
// Format 14: a core below a pool.

/// A format 5 core on one CPU of a format 11 pool's set, below the pool.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BelowCase {
    pub format: u64,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub producer: Option<Producer>,
    pub cpu: u64,
    pub pool: PoolCase,
    pub core: CoreCase,
}
