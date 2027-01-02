//! The lines `rta-check` prints: one per claim, plus a system's joint,
//! stream, route and chain lines, a pool's job lines, a claim's `twca`
//! line, and an `error` line for a case that does not decode.
//!
//! The checker writes these, so the reader is strict: every line struct
//! denies unknown keys, and a line that matches no shape is an error. A
//! new answer shape is then a visible change, never a silently dropped
//! key.

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{
    error::ParseError,
    format::{ExternalLeg, Omega, PinnedBy, TaskRef},
};

/// One output line.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum Answer {
    /// A claim on a core, a cluster, or a core below a pool.
    Claim(ClaimLine),
    /// A job of a pool (format 11).
    Job(JobLine),
    /// A claim's `twca` block (format 8).
    Twca(TwcaLine),
    /// The joint judgement of a format 13 system.
    Joint(JointLine),
    /// A stream that holds, and what it takes on trust (formats 6 and up).
    Stream(StreamLine),
    /// A route (formats 7 and 10).
    Route(RouteLine),
    /// A chain (format 10).
    Chain(ChainLine),
    /// A stream tree's judgement (format 21).
    Tree(TreeLine),
    /// A member of a stream tree that holds, and its bound (format 21).
    TreeMember(TreeMemberLine),
    /// A case that did not decode; its claims are not checked.
    Error(ErrorLine),
}

impl Answer {
    /// Reads one output line. The shape is picked by the key that only it
    /// has (`error`, `joint`, `stream`, `route`, `chain`, `job`, `twca`,
    /// `tree`, and `tree` with `member`),
    /// and otherwise is a claim's.
    pub fn parse(line: &str) -> Result<Answer, ParseError> {
        let v: Value =
            serde_json::from_str(line.trim()).map_err(|e| ParseError::NotJson(e.to_string()))?;
        let Some(o) = v.as_object() else {
            return Err(ParseError::Shape("an answer is a JSON object".into()));
        };
        let has = |k: &str| o.contains_key(k);
        let shape = |e: serde_json::Error| ParseError::Shape(e.to_string());
        Ok(if has("error") {
            Answer::Error(serde_json::from_value(v).map_err(shape)?)
        } else if has("joint") && !has("task") {
            Answer::Joint(serde_json::from_value(v).map_err(shape)?)
        } else if has("stream") {
            Answer::Stream(serde_json::from_value(v).map_err(shape)?)
        } else if has("route") {
            Answer::Route(serde_json::from_value(v).map_err(shape)?)
        } else if has("tree") && has("member") {
            Answer::TreeMember(serde_json::from_value(v).map_err(shape)?)
        } else if has("tree") {
            Answer::Tree(serde_json::from_value(v).map_err(shape)?)
        } else if has("chain") {
            Answer::Chain(serde_json::from_value(v).map_err(shape)?)
        } else if has("job") {
            Answer::Job(serde_json::from_value(v).map_err(shape)?)
        } else if has("twca") {
            Answer::Twca(serde_json::from_value(v).map_err(shape)?)
        } else {
            Answer::Claim(serde_json::from_value(v).map_err(shape)?)
        })
    }

    /// The `id` the line answers for; `None` only on an `error` line for
    /// a line that was not JSON or had no `id`.
    pub fn id(&self) -> Option<&str> {
        match self {
            Answer::Claim(l) => Some(&l.id),
            Answer::Job(l) => Some(&l.id),
            Answer::Twca(l) => Some(&l.id),
            Answer::Joint(l) => Some(&l.id),
            Answer::Stream(l) => Some(&l.id),
            Answer::Route(l) => Some(&l.id),
            Answer::Chain(l) => Some(&l.id),
            Answer::Tree(l) => Some(&l.id),
            Answer::TreeMember(l) => Some(&l.id),
            Answer::Error(l) => l.id.as_deref(),
        }
    }
}

/// Every line of one run of the checker, in order.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Answers(pub Vec<Answer>);

impl Answers {
    /// Reads the checker's whole output, one answer per non-empty line.
    /// An error names the line, counted from 1.
    pub fn parse(text: &str) -> Result<Answers, ParseError> {
        let mut out = Vec::new();
        for (k, l) in text.lines().enumerate() {
            if l.trim().is_empty() {
                continue;
            }
            let a = Answer::parse(l).map_err(|e| match e {
                ParseError::NotJson(m) => ParseError::NotJson(format!("line {}: {m}", k + 1)),
                ParseError::Shape(m) => ParseError::Shape(format!("line {}: {m}", k + 1)),
                r @ ParseError::Refused(_) => r,
            })?;
            out.push(a);
        }
        Ok(Answers(out))
    }

    pub fn iter(&self) -> std::slice::Iter<'_, Answer> {
        self.0.iter()
    }

    /// Whether every case decoded: no `error` line.
    pub fn all_decoded(&self) -> bool {
        !self.0.iter().any(|a| matches!(a, Answer::Error(_)))
    }
}

impl<'a> IntoIterator for &'a Answers {
    type Item = &'a Answer;
    type IntoIter = std::slice::Iter<'a, Answer>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

// ---------------------------------------------------------------------------
// Claim lines.

/// `{"id", "task", "answer"}`, with `assumed` on a `bounded` cluster
/// claim (formats 12, 15, 16) or a `bounded` claim below a pool (format
/// 14).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClaimLine {
    pub id: String,
    pub task: u64,
    pub answer: Verdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<ClaimAssumed>,
}

/// A claim's (or a pool job's) answer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Verdict {
    /// `"bounded"`, `"not_shown"`, `"lag_exceeds"`, `"irq_exceeds"`,
    /// `"held_exceeds"`.
    Word(Word),
    /// A core's refusal, by the `Why` it names.
    Unanalysable { unanalysable: Why },
    /// A cluster claim answered by the claim at fault, `k`.
    Joint { joint: u64 },
    /// A cluster claim whose task `m` at or above it has no claim.
    Unclaimed { unclaimed: u64 },
    /// No bound shown, for a reason that is not a core's refusal.
    Unknown { unknown: Unknown },
    /// A claim below a pool that is not `bounded`.
    Pool { pool: Box<Verdict> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Word {
    Bounded,
    NotShown,
    LagExceeds,
    IrqExceeds,
    HeldExceeds,
}

/// The `Why` of an `unanalysable` answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Why {
    Budget,
    Suspension,
    Lock,
    Tail,
    Burst,
    Queue,
    Invalid,
    Releases,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Unknown {
    Named(UnknownName),
    Unanalysable { unanalysable: Why },
}

/// A cluster with no CPU, a pool's dispatch, or the pool premise that is
/// absent or broken.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnknownName {
    NoCpus,
    Dispatch,
    Fifo,
    SetFixed,
    Throttling,
    Confined,
    Suspends,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ClaimAssumed {
    Below(BelowAssumed),
    Cluster(ClusterAssumed),
    /// Format 23: the budget enforcement a `bounded` core claim assumed.
    Budget(BudgetAssumed),
}

/// `{"budget_enforced": true}`, on a `bounded` format 23 claim.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetAssumed {
    pub budget_enforced: bool,
}

/// What a `bounded` cluster claim takes on trust.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClusterAssumed {
    /// Each interrupt source's stated response bound.
    pub irq: Vec<NamedBound>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub no_midrun_migration: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub migrations: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub moves_on_events: Option<bool>,
    /// Formats 15 to 17: the cluster's locks.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub locks: Option<Vec<LockEcho>>,
    /// Formats 15 to 17: the claim's `B_k`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub np_block: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hold_resumes_on_event: Option<bool>,
}

/// A name and its stated response bound `R`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NamedBound {
    pub name: String,
    #[serde(rename = "R")]
    pub r: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockEcho {
    pub name: String,
    pub protocol: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub implementation: Option<String>,
}

/// What a `bounded` claim below a pool takes on trust (format 14).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BelowAssumed {
    pub cpu: u64,
    #[serde(rename = "pool_R")]
    pub pool_r: u64,
    pub pool: PoolAssumed,
}

// ---------------------------------------------------------------------------
// Pool job lines.

/// `{"id", "job", "task", "answer"}`, with `R`, `from_nominal` and
/// `assumed` when `bounded` (format 11).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JobLine {
    pub id: String,
    pub job: u64,
    pub task: String,
    pub answer: Verdict,
    #[serde(rename = "R", default, skip_serializing_if = "Option::is_none")]
    pub r: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub from_nominal: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<PoolAssumed>,
}

/// What a `bounded` pool takes on trust.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PoolAssumed {
    pub dispatch: String,
    pub pinned_by: PinnedBy,
    pub wake: u64,
    pub handoff: u64,
    pub premises: Premises,
    /// Each `"equal"` entry's `R`.
    pub above_bounds: Vec<NamedBound>,
    /// Each `"stream"` entry and its sender.
    pub streams: Vec<StreamEcho>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Premises {
    pub fifo: bool,
    pub set_fixed: bool,
    pub throttling: bool,
    pub confined: bool,
    pub suspends: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StreamEcho {
    pub task: String,
    pub from: String,
}

// ---------------------------------------------------------------------------
// twca lines (format 8).

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwcaLine {
    pub id: String,
    pub task: u64,
    pub twca: TwcaVerdict,
    /// With `certified` and `exceeds`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dmm_in: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dmm_consecutive: Option<u64>,
    /// With `certified`, when any `Ω` was stated.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<TwcaAssumed>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum TwcaVerdict {
    Word(CertWord),
    Unknown { unknown: TwcaUnknown },
}

/// `"certified"` or `"exceeds"`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CertWord {
    Certified,
    Exceeds,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum TwcaUnknown {
    Named(TwcaUnknownName),
    Unanalysable { unanalysable: Why },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TwcaUnknownName {
    SporadicClaim,
    OverBelowLevel,
    NoLmax,
    BoxTooLarge,
    CombinationFails,
    Passes,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwcaAssumed {
    pub omega: Vec<Omega>,
}

// ---------------------------------------------------------------------------
// System lines: joint, streams, routes, chains.

/// `{"id", "joint"}`, the first line of a format 13 system.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JointLine {
    pub id: String,
    pub joint: JointVerdict,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JointVerdict {
    Holds,
    NotShown,
}

/// `{"id", "tree", "holds"}`: a stream tree of a format 21 system. Where
/// it holds, `R` is the largest member bound and `assumed` echoes the
/// stated premise.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TreeLine {
    pub id: String,
    pub tree: u64,
    pub holds: bool,
    #[serde(rename = "R", default, skip_serializing_if = "Option::is_none")]
    pub r: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<TreeAssumed>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TreeAssumed {
    pub one_message_per_job: bool,
}

/// `{"id", "tree", "member", "R"}`: a member of a tree that holds. Its job
/// of root job `k` ends by root job `k`'s release plus `R`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TreeMemberLine {
    pub id: String,
    pub tree: u64,
    pub member: TaskRef,
    #[serde(rename = "R")]
    pub r: u64,
}

/// A stream that holds, under the system's `id`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StreamLine {
    pub id: String,
    pub stream: u64,
    pub assumed: StreamAssumed,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StreamAssumed {
    /// Only where above 0.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub best: Option<u64>,
    pub dmin: u64,
    pub dmax: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RouteLine {
    pub id: String,
    pub route: u64,
    pub answer: RouteVerdict,
    /// With `certified` and `exceeds`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub total: Option<u64>,
    /// With `certified`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<RouteAssumed>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum RouteVerdict {
    Word(CertWord),
    Unknown { unknown: RouteWhy },
}

/// The first fault a route's walk meets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RouteWhy {
    NotBounded(TaskRef),
    NoStream(u64),
    NotFrom {
        stream: u64,
        task: TaskRef,
    },
    NotHeld(u64),
    /// Format 18: the route's entry stream is at fault.
    Entry(EntryWhy),
    /// Format 19: no cache stream has the index.
    NoCache(u64),
    /// Format 19: the cache stream's producer is not the task before it.
    CacheNotFrom {
        cache: u64,
        task: TaskRef,
    },
    /// Format 19: the cache's reader states no proved releases, tick gap
    /// and positive period.
    NotTimer(TaskRef),
    /// Format 19: the cache's arrivals are not shown in emission order.
    OutOfOrder(u64),
    /// Format 20: the route's silence start is at fault.
    Silence(SilenceWhy),
    /// Format 22: no curve stream has the index.
    NoCurve(u64),
    /// Format 22: the curve stream's producer is not the task before it.
    CurveNotFrom {
        curve: u64,
        task: TaskRef,
    },
    /// Format 22: the curve hop's consumer does not state its releases.
    NotStated(TaskRef),
    /// Format 22: a cache hop after a curve hop.
    CacheAfterCurve(u64),
}

/// Why a format 20 silence start has no answer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SilenceWhy {
    NoStream(u64),
    NotBounded(TaskRef),
    NotTimer(TaskRef),
    BadClock,
}

/// A format 20 silence start, echoed under `assumed`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SilenceEcho {
    pub stream: u64,
    pub timeout: u64,
    pub allowance: u64,
}

/// A format 22 curve hop's envelope premise, echoed under `assumed`: the
/// consumer's stated releases count the producer's messages.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnvelopeEcho {
    pub curve: u64,
    pub consumer: TaskRef,
    pub counts: TaskRef,
}

/// A format 22 curve hop's sending premise, echoed under `assumed`: the
/// producer's first job that reads the change sends on the hop.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SendsEcho {
    pub curve: u64,
    pub producer: TaskRef,
}

/// A format 19 cache reader's stated tick gap, echoed under `assumed`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TimerEcho {
    pub case: u64,
    pub task: u64,
    pub max_gap: u64,
}

/// Why a format 18 entry stream does not serve its route or chain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EntryWhy {
    NoStream(u64),
    NotInto { stream: u64, task: TaskRef },
    NotHeld(u64),
}

/// A chain whose entry stream is at fault (format 18).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntryUnknown {
    pub entry: EntryWhy,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RouteAssumed {
    pub lossless: Vec<u64>,
    /// Format 19: the route's cache streams.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lossless_cache: Option<Vec<u64>>,
    /// Format 19: each cache reader's tick gap.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timers: Option<Vec<TimerEcho>>,
    /// Format 19: `"arrival_before_read"`, the tie premise.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tie: Option<String>,
    /// Format 20: the silence start.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub silence: Option<SilenceEcho>,
    /// Format 20: the watchdog's clock.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock: Option<crate::format::SilenceClock>,
    /// Format 22: the route's curve hops, each losing and coalescing no
    /// message.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lossless_curve: Option<Vec<u64>>,
    /// Format 22: each curve hop's consumer envelope.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub envelope: Option<Vec<EnvelopeEcho>>,
    /// Format 22: each curve hop's producer sends on the change.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sends_on_change: Option<Vec<SendsEcho>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainLine {
    pub id: String,
    pub chain: u64,
    pub answer: ChainVerdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub total: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumed: Option<ChainAssumed>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ChainVerdict {
    Word(CertWord),
    Unknown { unknown: ChainUnknown },
    UnknownEntry { unknown: EntryUnknown },
}

/// The first route of a chain at fault, counted from 0, and why.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainUnknown {
    pub segment: u64,
    pub why: RouteWhy,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChainAssumed {
    pub lossless: Vec<u64>,
    /// Each external leg, stated and never checked.
    pub legs: Vec<ExternalLeg>,
}

// ---------------------------------------------------------------------------
// Error lines.

/// A case that does not decode. `id` is the case's, or `null` where the
/// line was not JSON or had none.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorLine {
    pub id: Option<String>,
    pub error: String,
}
