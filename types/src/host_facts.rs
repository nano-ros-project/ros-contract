//! Host facts in the platform file: `requires.<target>` and
//! `measured.<target>` (docs/design/host-facts.md).
//!
//! A response-time bound rests on facts about the platform as well as the
//! contract. `requires.<target>` states **premises** the platform must meet:
//! they are checked and cited, never charged. `measured.<target>` states the
//! **terms** an analysis charges, each in one of four classes (blocking and
//! release latency, interfering work, overheads, supply).
//!
//! ```yaml
//! requires:
//!   host:
//!     cores: host
//!     rt_cores: [2, 3]
//!     tick_us: none
//!     linux: { preempt_rt: true, kernel: ">= 6.12" }
//! measured:
//!   host:
//!     kernel_release_latency:
//!       { max: 80us, source: measured, n: 86400000, run: "rtla timerlat 24h" }
//!     overheads:
//!       context_switch: { included_in: kernel_release_latency, run: "a switch is in each sample" }
//! ```
//!
//! The vocabulary is closed: every key has a stable id ([`HOST_FACTS`]) that a
//! certificate cites, and an unknown key is refused. Each term carries its
//! own provenance ([`Term`]); the bound it must state follows the safe
//! direction of its [`Role`]: a cost states `max`, a spacing states `min`.
//! Unstated never means 0.
//!
//! # Reserved names
//!
//! The target is a key chosen by the author (`host` on play_launch's Linux
//! target, the board's name on nano-ros). So that a user's board name
//! rarely collides with a key rlm adds later, a new host category goes inside
//! a target section (`measured.<target>.callbacks`, say) or into an existing
//! one. The direct children of `measured:` that are not targets
//! ([`RESERVED`]) are entity measurements and cannot name a target in either
//! section. A new reserved name comes only with a CHANGELOG entry and a
//! refusal of the target it now excludes (`discovery`, v0.3.70).

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use serde::{
    Deserialize, Serialize,
    de::{self, Deserializer, MapAccess, Visitor},
    ser::{SerializeMap, Serializer},
};

use crate::duration::Duration;

/// Keys of `measured:` that are not targets. No target may take one of these
/// names, in `measured:` or in `requires:`. A name is added only with a
/// CHANGELOG entry and that refusal (`discovery`, v0.3.70).
pub const RESERVED: &[&str] = &["links", "timers", "paths", "ages", "discovery"];

/// What an analysis does with a host fact: the shape it must have and the
/// bound it must state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// A premise in `requires.<target>`: checked against a probe and cited,
    /// never charged.
    Premise,
    /// A duration that delays (a handler, a latency, a hold time, a budget).
    /// The safe bound is the largest value, so `max` is required.
    Cost,
    /// A gap between events (`min_interarrival`, `window`, `period`). The
    /// safe bound is the smallest gap, so `min` is required.
    Spacing,
    /// A plain resource fact with no provenance (a partition's cores).
    Resource,
    /// A group whose members carry the roles (interrupt rows, interfering
    /// work, a supply): cited by its id, its members by their own.
    Group,
}

/// One host fact: its stable id, where it sits under the target section, and
/// its role.
#[derive(Clone, Copy, Debug)]
pub struct HostFact {
    /// The id a certificate cites. Permanent once tagged.
    pub id: &'static str,
    /// `requires.<target>.<path>` or `measured.<target>.<path>`; `[]` marks a
    /// row of a list, `<level>` a key chosen by the author.
    pub path: &'static str,
    pub role: Role,
}

const fn fact(id: &'static str, path: &'static str, role: Role) -> HostFact {
    HostFact { id, path, role }
}

/// Every host fact, its id and its role: the one table the parser, the
/// checker and both realizers read (host-facts.md sections 2 and 3).
pub const HOST_FACTS: &[HostFact] = &[
    // requires.<target>: common keys (2.1)
    fact("R.cores", "requires.cores", Role::Premise),
    fact("R.rt_cores", "requires.rt_cores", Role::Premise),
    fact(
        "R.priority_levels",
        "requires.priority_levels",
        Role::Premise,
    ),
    fact("R.tick_us", "requires.tick_us", Role::Premise),
    fact("R.preemptive", "requires.preemptive", Role::Premise),
    // executor and kernel capabilities (2.2)
    fact(
        "R.cap.budgets",
        "requires.capabilities.budgets",
        Role::Premise,
    ),
    fact(
        "R.cap.sporadic_server",
        "requires.capabilities.sporadic_server",
        Role::Premise,
    ),
    fact(
        "R.cap.arrival_waits_pass",
        "requires.capabilities.arrival_waits_pass",
        Role::Premise,
    ),
    // Linux (2.3)
    fact("R.linux.kernel", "requires.linux.kernel", Role::Premise),
    fact(
        "R.linux.preempt_rt",
        "requires.linux.preempt_rt",
        Role::Premise,
    ),
    fact("R.linux.governor", "requires.linux.governor", Role::Premise),
    fact("R.linux.memlock", "requires.linux.memlock", Role::Premise),
    fact("R.linux.swap", "requires.linux.swap", Role::Premise),
    fact(
        "R.linux.interrupts_off_rt_cores",
        "requires.linux.interrupts_off_rt_cores",
        Role::Premise,
    ),
    fact(
        "R.linux.rt_throttle",
        "requires.linux.rt_throttle",
        Role::Premise,
    ),
    // blocking and release latency (3.1)
    fact(
        "M.kernel_release_latency",
        "measured.kernel_release_latency",
        Role::Cost,
    ),
    fact("M.kernel_blocking", "measured.kernel_blocking", Role::Cost),
    fact(
        "M.interrupts_off_max",
        "measured.interrupts_off_max",
        Role::Cost,
    ),
    fact(
        "M.middleware_locks",
        "measured.middleware_locks",
        Role::Cost,
    ),
    fact("M.dispatch_lag", "measured.dispatch_lag", Role::Cost),
    // the envelope the middleware transport's cost was measured in (since
    // v0.3.94): two bounds with one provenance, the group's
    fact(
        "M.middleware_transport",
        "measured.middleware_transport",
        Role::Group,
    ),
    fact(
        "M.middleware_transport.max_message",
        "measured.middleware_transport.max_message",
        Role::Resource,
    ),
    fact(
        "M.middleware_transport.max_rate",
        "measured.middleware_transport.max_rate",
        Role::Resource,
    ),
    // interfering work (3.2)
    fact("M.interrupts", "measured.interrupts[]", Role::Group),
    fact(
        "M.interrupts.handler",
        "measured.interrupts[].handler",
        Role::Cost,
    ),
    fact(
        "M.interrupts.min_interarrival",
        "measured.interrupts[].min_interarrival",
        Role::Spacing,
    ),
    fact(
        "M.interrupts.response",
        "measured.interrupts[].response",
        Role::Cost,
    ),
    fact(
        "M.middleware_threads",
        "measured.middleware_threads",
        Role::Group,
    ),
    fact(
        "M.parameter_services",
        "measured.parameter_services",
        Role::Group,
    ),
    fact(
        "M.middleware_threads.cost",
        "measured.middleware_threads.cost",
        Role::Cost,
    ),
    fact(
        "M.middleware_threads.min_interarrival",
        "measured.middleware_threads.min_interarrival",
        Role::Spacing,
    ),
    fact(
        "M.middleware_threads.jitter",
        "measured.middleware_threads.jitter",
        Role::Cost,
    ),
    fact(
        "M.middleware_threads.window",
        "measured.middleware_threads.window",
        Role::Spacing,
    ),
    fact(
        "M.parameter_services.cost",
        "measured.parameter_services.cost",
        Role::Cost,
    ),
    fact(
        "M.parameter_services.min_interarrival",
        "measured.parameter_services.min_interarrival",
        Role::Spacing,
    ),
    fact(
        "M.parameter_services.jitter",
        "measured.parameter_services.jitter",
        Role::Cost,
    ),
    fact(
        "M.parameter_services.window",
        "measured.parameter_services.window",
        Role::Spacing,
    ),
    // middleware threads stated as tasks (rlm #171): `<rmw>` names the RMW
    // implementation, `<role>` a role the realizer chooses
    fact(
        "M.middleware_tasks",
        "measured.middleware_tasks.<rmw>.<role>",
        Role::Group,
    ),
    fact(
        "M.middleware_tasks.count",
        "measured.middleware_tasks.<rmw>.<role>.count",
        Role::Resource,
    ),
    fact(
        "M.middleware_tasks.cost",
        "measured.middleware_tasks.<rmw>.<role>.cost",
        Role::Cost,
    ),
    fact(
        "M.middleware_tasks.releases.period",
        "measured.middleware_tasks.<rmw>.<role>.releases.period",
        Role::Spacing,
    ),
    fact(
        "M.middleware_tasks.releases.jitter",
        "measured.middleware_tasks.<rmw>.<role>.releases.jitter",
        Role::Cost,
    ),
    fact(
        "M.middleware_tasks.extra.period",
        "measured.middleware_tasks.<rmw>.<role>.releases.extra.period",
        Role::Spacing,
    ),
    fact(
        "M.middleware_tasks.extra.jitter",
        "measured.middleware_tasks.<rmw>.<role>.releases.extra.jitter",
        Role::Cost,
    ),
    // the middleware's lock facts per RMW (rlm #250): a lock keyed by its
    // `<library>+<site>`, its takers by role
    fact(
        "M.middleware_lock_sites",
        "measured.middleware_lock_sites.<rmw>",
        Role::Group,
    ),
    fact(
        "M.middleware_lock_sites.section",
        "measured.middleware_lock_sites.<rmw>.locks.<key>.takers.<role>.section",
        Role::Cost,
    ),
    // overheads (3.3)
    fact("M.ovh.release", "measured.overheads.release", Role::Cost),
    fact(
        "M.ovh.scheduling",
        "measured.overheads.scheduling",
        Role::Cost,
    ),
    fact(
        "M.ovh.context_switch",
        "measured.overheads.context_switch",
        Role::Cost,
    ),
    fact(
        "M.ovh.tick_handler",
        "measured.overheads.tick_handler",
        Role::Cost,
    ),
    fact(
        "M.ovh.interrupt",
        "measured.overheads.interrupt",
        Role::Cost,
    ),
    fact("M.ovh.ipi", "measured.overheads.ipi", Role::Cost),
    fact("M.ovh.crpd", "measured.overheads.crpd", Role::Cost),
    fact(
        "M.ovh.monitor_check",
        "measured.overheads.monitor_check",
        Role::Cost,
    ),
    fact(
        "M.ovh.pass_chores",
        "measured.overheads.pass_chores",
        Role::Cost,
    ),
    fact(
        "M.ovh.idle_poll",
        "measured.overheads.idle_poll",
        Role::Cost,
    ),
    // supply (3.4)
    fact(
        "M.reservation_partition",
        "measured.reservation_partition",
        Role::Resource,
    ),
    fact("M.supply", "measured.supply.<level>", Role::Group),
    // clock agreement (5, rlm #108): this target's clock against the far end
    // of a link it judges
    fact("M.clock_offset", "measured.clock_offset.<link>", Role::Cost),
    // a silence's detection (rlm #177): the monitor's lags and this
    // target's own clock error
    fact(
        "M.monitor.credit_lag",
        "measured.monitor.credit_lag",
        Role::Cost,
    ),
    fact(
        "M.monitor.check_latency",
        "measured.monitor.check_latency",
        Role::Cost,
    ),
    fact("M.clock.drift", "measured.clock.drift", Role::Cost),
    fact("M.clock.cost_skew", "measured.clock.cost_skew", Role::Cost),
    fact(
        "M.clock.granularity",
        "measured.clock.granularity",
        Role::Cost,
    ),
    fact(
        "M.supply.budget",
        "measured.supply.<level>.budget",
        Role::Cost,
    ),
    fact(
        "M.supply.period",
        "measured.supply.<level>.period",
        Role::Spacing,
    ),
];

/// The table row for an id.
pub fn by_id(id: &str) -> Option<&'static HostFact> {
    HOST_FACTS.iter().find(|f| f.id == id)
}

/// The table row for a path (as [`HostFact::path`] spells it).
pub fn by_path(path: &str) -> Option<&'static HostFact> {
    HOST_FACTS.iter().find(|f| f.path == path)
}

fn role_of(path: &str) -> Role {
    by_path(path)
        .unwrap_or_else(|| panic!("host fact `{path}` is not in HOST_FACTS"))
        .role
}

// ───────────────────────────── requires ─────────────────────────────

/// `requires.<target>` (host-facts.md section 2). Every key is optional;
/// absent means unstated, never a default.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Requires {
    /// R.cores: the cores the image may use.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cores: Option<Cores>,
    /// R.rt_cores: the cores the real-time work runs on, kept for it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rt_cores: Option<Vec<u32>>,
    /// R.priority_levels: distinct priorities the scheduler offers the plan.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub priority_levels: Option<u32>,
    /// R.tick_us: the scheduler tick, or a tickless target.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tick_us: Option<Tick>,
    /// R.preemptive: a more urgent task preempts at once.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub preemptive: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub capabilities: Option<Capabilities>,
    /// `requires.host.linux`: Linux-only premises.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linux: Option<LinuxRequires>,
}

/// R.cores: a count, or `host` (all the probe finds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cores {
    Count(u32),
    Host,
}

impl Serialize for Cores {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Cores::Count(n) => s.serialize_u32(*n),
            Cores::Host => s.serialize_str("host"),
        }
    }
}

impl<'de> Deserialize<'de> for Cores {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = Cores;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a number of cores, or `host`")
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<Cores, E> {
                match u32::try_from(v) {
                    Ok(n) if n > 0 => Ok(Cores::Count(n)),
                    _ => Err(E::custom(format!(
                        "`cores: {v}`: a count of at least 1, or `host`"
                    ))),
                }
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<Cores, E> {
                match u64::try_from(v) {
                    Ok(u) => self.visit_u64(u),
                    Err(_) => Err(E::custom(format!(
                        "`cores: {v}`: a count of at least 1, or `host`"
                    ))),
                }
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<Cores, E> {
                match v {
                    "host" => Ok(Cores::Host),
                    _ => Err(E::custom(format!(
                        "`cores: {v}`: a count of at least 1, or `host`"
                    ))),
                }
            }
        }
        d.deserialize_any(V)
    }
}

/// R.tick_us: a duration (a bare integer is read in microseconds, the unit
/// the key's name states), or `none` for a tickless target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tick {
    Period(Duration),
    None,
}

impl Serialize for Tick {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Tick::Period(d) => d.serialize(s),
            Tick::None => s.serialize_str("none"),
        }
    }
}

impl<'de> Deserialize<'de> for Tick {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = Tick;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a duration (`1ms`, or a bare number of microseconds), or `none`")
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<Tick, E> {
                let us = i64::try_from(v).map_err(|_| E::custom("`tick_us` is too large"))?;
                if us == 0 {
                    return Err(E::custom(
                        "`tick_us: 0`: write `none` for a tickless target",
                    ));
                }
                Ok(Tick::Period(Duration::from_micros(us)))
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<Tick, E> {
                match u64::try_from(v) {
                    Ok(u) => self.visit_u64(u),
                    Err(_) => Err(E::custom(format!("`tick_us: {v}` is negative"))),
                }
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<Tick, E> {
                if v == "none" {
                    return Ok(Tick::None);
                }
                let d: Duration = v.parse().map_err(E::custom)?;
                if d.as_nanos() <= 0 {
                    return Err(E::custom(format!(
                        "`tick_us: {v}`: a tick is positive; write `none` for a tickless target"
                    )));
                }
                Ok(Tick::Period(d))
            }
        }
        d.deserialize_any(V)
    }
}

/// `requires.<target>.capabilities` (2.2): what the platform does. They
/// decide which analysis applies and charge nothing.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Capabilities {
    /// R.cap.budgets: a task's CPU time can be capped.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub budgets: Option<bool>,
    /// R.cap.sporadic_server: budgets replenish as a sporadic server.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sporadic_server: Option<bool>,
    /// R.cap.arrival_waits_pass: an arrival waits for the executor's next
    /// pass rather than being taken at once.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arrival_waits_pass: Option<bool>,
}

/// `requires.<target>.linux` (2.3).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinuxRequires {
    /// R.linux.kernel: a version range, `">= 6.12"`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel: Option<VersionRange>,
    /// R.linux.preempt_rt: `/sys/kernel/realtime` reads 1.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub preempt_rt: Option<bool>,
    /// R.linux.governor: the cpufreq governor on `rt_cores`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub governor: Option<Governor>,
    /// R.linux.memlock: the hard RLIMIT_MEMLOCK real-time nodes start under.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memlock: Option<Memlock>,
    /// R.linux.swap.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub swap: Option<Swap>,
    /// R.linux.interrupts_off_rt_cores: no device interrupt runs on
    /// `rt_cores`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interrupts_off_rt_cores: Option<bool>,
    /// R.linux.rt_throttle: `off`, or the throttle's (before 6.12) or the
    /// fair server's (after) runtime and period.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rt_throttle: Option<RtThrottle>,
}

/// A comparison against a kernel version: `">= 6.12"`, `"6.12.8"` (equal).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VersionRange {
    pub op: VersionOp,
    /// Major, minor, patch; a part not written is 0 and compares as such.
    pub version: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VersionOp {
    Ge,
    Gt,
    Le,
    Lt,
    Eq,
}

impl VersionOp {
    fn symbol(self) -> &'static str {
        match self {
            VersionOp::Ge => ">=",
            VersionOp::Gt => ">",
            VersionOp::Le => "<=",
            VersionOp::Lt => "<",
            VersionOp::Eq => "=",
        }
    }
}

impl VersionRange {
    /// Whether a kernel release (`6.12.8-rt5`, `5.15.148-tegra`) satisfies
    /// this range. Only the leading numeric `major.minor.patch` is read.
    pub fn admits(&self, release: &str) -> Option<bool> {
        let have = leading_version(release)?;
        let want = &self.version;
        let n = have.len().max(want.len());
        let part = |v: &[u32], i: usize| v.get(i).copied().unwrap_or(0);
        let ord = (0..n)
            .map(|i| part(&have, i).cmp(&part(want, i)))
            .find(|o| o.is_ne())
            .unwrap_or(std::cmp::Ordering::Equal);
        use std::cmp::Ordering::*;
        Some(match self.op {
            VersionOp::Ge => ord != Less,
            VersionOp::Gt => ord == Greater,
            VersionOp::Le => ord != Greater,
            VersionOp::Lt => ord == Less,
            VersionOp::Eq => ord == Equal,
        })
    }
}

fn leading_version(s: &str) -> Option<Vec<u32>> {
    let numeric: String = s
        .trim()
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == '.')
        .collect();
    let parts: Vec<u32> = numeric
        .trim_end_matches('.')
        .split('.')
        .map(|p| p.parse().ok())
        .collect::<Option<_>>()?;
    (!parts.is_empty() && parts.len() <= 3).then_some(parts)
}

impl std::str::FromStr for VersionRange {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        let t = s.trim();
        let (op, rest) = [
            (">=", VersionOp::Ge),
            ("<=", VersionOp::Le),
            ("==", VersionOp::Eq),
            (">", VersionOp::Gt),
            ("<", VersionOp::Lt),
            ("=", VersionOp::Eq),
        ]
        .iter()
        .find_map(|(p, op)| t.strip_prefix(p).map(|r| (*op, r)))
        .unwrap_or((VersionOp::Eq, t));
        let rest = rest.trim();
        let bad = || {
            format!(
                "`kernel: {s}`: one comparison and a version of up to three numbers, \
                 e.g. `\">= 6.12\"` or `\"5.15.148\"`"
            )
        };
        if rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit() || c == '.') {
            return Err(bad());
        }
        let version = leading_version(rest).ok_or_else(bad)?;
        if version
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(".")
            != rest
        {
            return Err(bad());
        }
        Ok(VersionRange { op, version })
    }
}

impl fmt::Display for VersionRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let v: Vec<String> = self.version.iter().map(|p| p.to_string()).collect();
        write!(f, "{} {}", self.op.symbol(), v.join("."))
    }
}

impl Serialize for VersionRange {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&self.to_string())
    }
}

impl<'de> Deserialize<'de> for VersionRange {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = VersionRange;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a kernel version range in quotes, e.g. `\">= 6.12\"`")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<VersionRange, E> {
                v.parse().map_err(E::custom)
            }
            fn visit_f64<E: de::Error>(self, v: f64) -> Result<VersionRange, E> {
                Err(E::custom(format!(
                    "`kernel: {v}` is a number, and `6.10` would read as `6.1`: quote it, `\"= {v}\"`"
                )))
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<VersionRange, E> {
                self.visit_str(&v.to_string())
            }
        }
        d.deserialize_any(V)
    }
}

/// R.linux.governor: the cpufreq governors of mainline Linux.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Governor {
    Performance,
    Powersave,
    Schedutil,
    Ondemand,
    Conservative,
    Userspace,
}

/// R.linux.memlock: `unlimited`, or a number of bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memlock {
    Unlimited,
    Bytes(u64),
}

impl Serialize for Memlock {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Memlock::Unlimited => s.serialize_str("unlimited"),
            Memlock::Bytes(b) => s.serialize_u64(*b),
        }
    }
}

impl<'de> Deserialize<'de> for Memlock {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = Memlock;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("`unlimited` or a number of bytes")
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<Memlock, E> {
                Ok(Memlock::Bytes(v))
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<Memlock, E> {
                u64::try_from(v)
                    .map(Memlock::Bytes)
                    .map_err(|_| E::custom(format!("`memlock: {v}` is negative")))
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<Memlock, E> {
                match v {
                    "unlimited" => Ok(Memlock::Unlimited),
                    _ => Err(E::custom(format!(
                        "`memlock: {v}`: `unlimited` or a number of bytes"
                    ))),
                }
            }
        }
        d.deserialize_any(V)
    }
}

/// R.linux.swap. A YAML 1.1 reader may hand `off` over as `false`; both
/// spellings are one value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Swap {
    Off,
    On,
}

impl Serialize for Swap {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(match self {
            Swap::Off => "off",
            Swap::On => "on",
        })
    }
}

impl<'de> Deserialize<'de> for Swap {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = Swap;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("`off` or `on`")
            }
            fn visit_bool<E: de::Error>(self, v: bool) -> Result<Swap, E> {
                Ok(if v { Swap::On } else { Swap::Off })
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<Swap, E> {
                match v {
                    "off" => Ok(Swap::Off),
                    "on" => Ok(Swap::On),
                    _ => Err(E::custom(format!("`swap: {v}`: `off` or `on`"))),
                }
            }
        }
        d.deserialize_any(V)
    }
}

/// R.linux.rt_throttle: `off`, or `{ runtime, period }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtThrottle {
    Off,
    Limit { runtime: Duration, period: Duration },
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RtLimit {
    runtime: Duration,
    period: Duration,
}

impl Serialize for RtThrottle {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            RtThrottle::Off => s.serialize_str("off"),
            RtThrottle::Limit { runtime, period } => RtLimit {
                runtime: *runtime,
                period: *period,
            }
            .serialize(s),
        }
    }
}

impl<'de> Deserialize<'de> for RtThrottle {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = RtThrottle;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("`off` or `{ runtime, period }`")
            }
            fn visit_bool<E: de::Error>(self, v: bool) -> Result<RtThrottle, E> {
                if v {
                    Err(E::custom("`rt_throttle`: `off` or `{ runtime, period }`"))
                } else {
                    Ok(RtThrottle::Off)
                }
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<RtThrottle, E> {
                match v {
                    "off" => Ok(RtThrottle::Off),
                    _ => Err(E::custom(format!(
                        "`rt_throttle: {v}`: `off` or `{{ runtime, period }}`"
                    ))),
                }
            }
            fn visit_map<A: MapAccess<'de>>(self, m: A) -> Result<RtThrottle, A::Error> {
                let l = RtLimit::deserialize(de::value::MapAccessDeserializer::new(m))?;
                if l.runtime > l.period || l.period.as_nanos() <= 0 {
                    return Err(de::Error::custom(
                        "`rt_throttle`: `runtime` is at most `period`, and `period` is positive",
                    ));
                }
                Ok(RtThrottle::Limit {
                    runtime: l.runtime,
                    period: l.period,
                })
            }
        }
        d.deserialize_any(V)
    }
}

// ───────────────────────────── provenance ─────────────────────────────

/// Where a term comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Source {
    /// Observed on the target: `n` and `run` say how.
    Measured,
    /// A datasheet, a vendor, an analysed bound, a configured value: `run`
    /// names the reference.
    Stated,
}

/// Where a term was measured (host-facts.md section 4). Every condition is
/// a premise: a probe that contradicts one leaves the term unverified for
/// that run.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Conditions {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub runner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub commit: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub build: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cpu: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock_hz: Option<u64>,
}

/// One host term with its provenance: `{ max, min?, source, n?, run,
/// conditions?, configured? }`.
///
/// Which bound is required depends on the term's [`Role`], so a term is
/// checked where it sits ([`Term::check`]), never on its own: a cost states
/// `max`, a spacing states `min`, and the opposite alone is refused.
/// `source` is required here; rlm's older [`crate::measured::Observed`]
/// keeps it optional for compatibility.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Term {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max: Option<Duration>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min: Option<Duration>,
    pub source: Source,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub n: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub run: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub conditions: Option<Conditions>,
    /// What guarantees the bound when it is configured rather than observed
    /// (rlm K32): such a term has no `n`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub configured: Option<String>,
}

impl Term {
    /// The bound the analysis charges: `max` for a cost, `min` for a
    /// spacing. `None` only for a term that failed [`Term::check`].
    pub fn bound(&self, role: Role) -> Option<Duration> {
        match role {
            Role::Spacing => self.min,
            _ => self.max,
        }
    }

    /// Check this term as the fact at `path` (a [`HOST_FACTS`] path). `at`
    /// is where it is written, for the message.
    pub fn check(&self, path: &str, at: &str) -> Result<(), String> {
        let role = role_of(path);
        match role {
            Role::Cost if self.max.is_none() => {
                return Err(format!(
                    "`{at}` is a cost, so it states `max` (the safe bound is the largest value){}",
                    if self.min.is_some() {
                        "; a cost with only `min` is refused"
                    } else {
                        ""
                    }
                ));
            }
            Role::Spacing if self.min.is_none() => {
                return Err(format!(
                    "`{at}` is a spacing, so it states `min` (the safe bound is the smallest gap){}",
                    if self.max.is_some() {
                        "; a spacing with only `max` is refused"
                    } else {
                        ""
                    }
                ));
            }
            Role::Cost | Role::Spacing => {}
            _ => unreachable!("`{path}` is not a term"),
        }
        if let (Some(min), Some(max)) = (self.min, self.max)
            && min > max
        {
            return Err(format!("`{at}`: `min` ({min}) is above `max` ({max})"));
        }
        for d in [self.min, self.max].into_iter().flatten() {
            if d.as_nanos() < 0 {
                return Err(format!("`{at}`: a duration is not negative ({d})"));
            }
        }
        if role == Role::Spacing && self.min.is_some_and(|d| d.as_nanos() == 0) {
            return Err(format!("`{at}`: a spacing of 0 bounds nothing"));
        }
        if self.configured.is_none() && self.run.is_none() {
            return Err(format!(
                "`{at}` states no `run`: a measured term names the run, a stated one its reference"
            ));
        }
        if self.source == Source::Measured && self.configured.is_none() && self.n.is_none() {
            return Err(format!("`{at}` is `source: measured`, so it states `n`"));
        }
        if self.configured.is_some() && self.n.is_some() {
            return Err(format!("`{at}` is `configured`, so it has no `n`"));
        }
        Ok(())
    }
}

// ───────────────────────────── measured ─────────────────────────────

/// `measured.<target>` (host-facts.md section 3): the terms an analysis
/// charges on this target.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostTerms {
    /// M.kernel_release_latency: charged as release jitter.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_release_latency: Option<Term>,
    /// M.kernel_blocking: blocking, once per job.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_blocking: Option<Term>,
    /// M.interrupts_off_max: blocking, once per job.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interrupts_off_max: Option<Term>,
    /// M.middleware_locks: blocking, only under a protocol that bounds it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub middleware_locks: Option<Term>,
    /// M.dispatch_lag (since v0.3.87, rlm #151): Δ, the longest a released
    /// job may wait while a CPU of its cluster idles or runs less urgent
    /// work, after one of its events (global scheduling's push and pull).
    /// Unstated: no global-scheduling bound can be stated on this target,
    /// since 0 would claim work conservation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dispatch_lag: Option<Term>,
    /// M.middleware_transport (since v0.3.94): the largest message and the
    /// highest per-topic rate the middleware transport's cost was measured
    /// for. The cost and latency the plan assumes for the transport hold
    /// only up to these bounds: a real-time topic beyond either is outside
    /// what was measured, and the realizer flags it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub middleware_transport: Option<MiddlewareTransportBounds>,
    /// M.interrupts: each row a sporadic task above every level.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interrupts: Vec<InterruptSource>,
    /// M.middleware_threads.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub middleware_threads: Option<Work>,
    /// M.parameter_services.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter_services: Option<Work>,
    /// M.middleware_tasks (rlm #171): `<rmw>` -> `<role>` -> a middleware
    /// thread stated as a task of its process's level, replacing that
    /// process's share of `middleware_threads`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub middleware_tasks: BTreeMap<String, BTreeMap<String, MiddlewareTask>>,
    /// M.middleware_lock_sites (rlm #250): `<rmw>` -> the facts a
    /// single-level lock rests on for that RMW's middleware locks: their
    /// protocol and what makes it true, nesting, the build they were
    /// measured on, and each lock's takers by role. Where this and the bare
    /// `middleware_locks` are both stated, a consumer reads this and ignores
    /// the bare term, with a warning.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub middleware_lock_sites: BTreeMap<String, MiddlewareLockSites>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub overheads: Option<Overheads>,
    /// M.reservation_partition.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reservation_partition: Option<Partition>,
    /// M.supply: `<level>` -> the server it runs under.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub supply: BTreeMap<String, Supply>,
    /// M.clock_offset: `<link>` -> the most this target's clock and the
    /// clock at the far end of the link can differ (rlm #108). Unstated:
    /// the two clocks are not known to agree, and only arrivals can be
    /// timed across the link.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub clock_offset: BTreeMap<String, Term>,
    /// M.monitor (rlm #177): how late this target's silence monitor sees
    /// what it judges.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub monitor: Option<MonitorLags>,
    /// M.clock (rlm #177): this target's own clock against real time.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock: Option<ClockError>,
}

/// `measured.<target>.monitor` (rlm #177): the lags a silence monitor adds
/// to a subscriber's `max_outage` before it can report.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MonitorLags {
    /// κ: the longest from an on-time take to the monitor crediting it
    /// (nano-ros credits at the end of the executor pass).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub credit_lag: Option<Term>,
    /// λ: the longest from a subscriber's window closing to its check
    /// running, for a detector that is not itself an analysed path of the
    /// node (nano-ros: the wake latency plus a pass in flight). A watchdog
    /// that is a polled timer path states 0: its wait is the reaction hop's.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_latency: Option<Term>,
}

/// `measured.<target>.clock` (rlm #177).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClockError {
    /// The most the clock gains or loses per second of real time, as a
    /// duration (50us is 50 ppm), slewing included: a clock the system
    /// slews (Linux `CLOCK_MONOTONIC` under NTP or chrony) can move at the
    /// slew limit, not only at its residual error (play_launch #707). Less
    /// than 1s.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub drift: Option<Term>,
    /// The clock's reading step: a reading is the true local time
    /// truncated by at most this much.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub granularity: Option<Term>,
    /// M.clock.cost_skew (play_launch #680): the most the clock costs are
    /// measured on (a thread CPU-time clock) and this clock can differ in
    /// rate, per second, as `drift` is. A stated term names the
    /// configuration that bounds it (chrony `maxslewrate`, a fixed tick); a
    /// measured one gives its window. Unstated, a case in this clock cannot
    /// use costs from the other without an assumption that names both.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cost_skew: Option<Term>,
}

/// One interrupt source: a sporadic task above every level. `name` is
/// opaque per target, unique within it and stable: a certificate cites the
/// row by name.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InterruptSource {
    pub name: String,
    pub handler: Term,
    pub min_interarrival: Term,
    /// How the image holds this source to its stated rate (since v0.3.72):
    /// `monitor` counts its arrivals at run time against the rate;
    /// `{ enforce: defer }` throttles, holding the line until the rate
    /// allows; `{ enforce: drop }` coalesces or drops beyond the rate,
    /// counted. Absent: the stated rate is not checked.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ceiling: Option<crate::types::ArrivalCeiling>,
    /// The CPUs this source can interrupt, as configured (since v0.3.87):
    /// `/proc/irq/*/smp_affinity` or `irqaffinity=` on Linux, the IRQ
    /// routing on a board. Absent: every CPU of the target.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cpus: Option<Vec<u32>>,
    /// M.interrupts.response (since v0.3.87): the longest from the source's
    /// arrival to its handler's end, other handlers included. Absent: the
    /// handler cost, which holds only where handlers do not nest.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub response: Option<Term>,
}

/// A count of bytes, written `38B`, `4KiB` or `1MiB` (binary multiples;
/// since v0.3.94). Read by the one byte-size grammar: a whole number, an
/// optional ASCII space and `B`, `KiB` or `MiB`. Written back in the largest
/// of the three units that divides it exactly (`1024B` is `1KiB`, `1536B`
/// stays `1536B`, 0 is `0B`), so a written size reads back the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ByteSize(pub u64);

impl ByteSize {
    /// The count of bytes.
    pub const fn bytes(self) -> u64 {
        self.0
    }

    /// The canonical spelling: the largest unit that divides it exactly.
    pub fn canonical(self) -> String {
        let n = self.0;
        if n == 0 {
            return "0B".to_string();
        }
        crate::parse::BYTE_UNITS
            .iter()
            .find(|(_, scale)| n.is_multiple_of(*scale))
            .map(|(unit, scale)| format!("{}{unit}", n / scale))
            .unwrap_or_else(|| format!("{n}B"))
    }
}

impl fmt::Display for ByteSize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.canonical())
    }
}

impl std::str::FromStr for ByteSize {
    type Err = String;
    fn from_str(s: &str) -> Result<ByteSize, String> {
        crate::parse::parse_byte_size_literal(s).map(ByteSize)
    }
}

impl Serialize for ByteSize {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&self.canonical())
    }
}

impl<'de> Deserialize<'de> for ByteSize {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = ByteSize;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a byte size with a unit, such as `38B` or `4KiB`")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<ByteSize, E> {
                v.parse().map_err(E::custom)
            }
            // A bare number is the mistake the unit exists to catch.
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<ByteSize, E> {
                Err(E::custom(format!(
                    "`{v}` has no unit -- write `{v}B` (or B, KiB or MiB)"
                )))
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<ByteSize, E> {
                Err(E::custom(format!(
                    "`{v}` is not a byte size; write a whole number with a unit, such as `38B`"
                )))
            }
            fn visit_f64<E: de::Error>(self, v: f64) -> Result<ByteSize, E> {
                Err(E::custom(format!(
                    "`{v}` is not a whole number of bytes; write a whole number of B, KiB or \
                     MiB (`1536B`, not `1.5KiB`)"
                )))
            }
        }
        d.deserialize_any(V)
    }
}

/// A frequency read by the one rate grammar (`50Hz`, `1kHz`), in Hz.
struct RateLiteral(f64);

impl<'de> Deserialize<'de> for RateLiteral {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = RateLiteral;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a frequency with a unit, such as `50Hz`")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<RateLiteral, E> {
                crate::parse::parse_rate_literal(v, "max_rate")
                    .map(RateLiteral)
                    .map_err(E::custom)
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<RateLiteral, E> {
                Err(E::custom(format!(
                    "`max_rate: {v}` has no unit -- write `max_rate: {v}Hz` (or kHz)"
                )))
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<RateLiteral, E> {
                Err(E::custom(format!(
                    "`max_rate: {v}` has no unit -- write `max_rate: {v}Hz` (or kHz)"
                )))
            }
            fn visit_f64<E: de::Error>(self, v: f64) -> Result<RateLiteral, E> {
                Err(E::custom(format!(
                    "`max_rate: {v}` has no unit -- write `max_rate: {v}Hz` (or kHz)"
                )))
            }
        }
        d.deserialize_any(V)
    }
}

fn serialize_hz<S: Serializer>(hz: &f64, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&format!("{hz}Hz"))
}

/// `measured.<target>.middleware_transport` (since v0.3.94): the envelope
/// the middleware transport's cost was measured in. The cost and latency the
/// plan assumes for the transport hold only up to these bounds; a real-time
/// topic whose message is larger, or whose rate is higher, is outside what
/// was measured, and the realizer flags it. Both bounds are required, and
/// the provenance follows a [`Term`]'s rules: `run` always, `n` with
/// `source: measured`. It has no `configured` (an envelope is what was
/// measured, never a configured guarantee) and no `conditions`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "RawMiddlewareTransportBounds")]
pub struct MiddlewareTransportBounds {
    /// The largest message the transport's cost was measured for.
    pub max_message: ByteSize,
    /// The highest per-topic rate measured, Hz (written `max_rate: 50Hz`).
    #[serde(rename = "max_rate", serialize_with = "serialize_hz")]
    pub max_rate_hz: f64,
    pub source: Source,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub n: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub run: Option<String>,
}

impl MiddlewareTransportBounds {
    /// Check the bounds and their provenance, as written at `at`
    /// (`measured.<target>.middleware_transport`): the same provenance rules
    /// as [`Term::check`].
    pub fn check(&self, at: &str) -> Result<(), String> {
        if self.max_message.0 == 0 {
            return Err(format!(
                "`{at}.max_message` is 0B: a transport measured for no message bounds nothing"
            ));
        }
        if self.run.is_none() {
            return Err(format!(
                "`{at}` states no `run`: measured bounds name the run, stated ones their reference"
            ));
        }
        if self.source == Source::Measured && self.n.is_none() {
            return Err(format!("`{at}` is `source: measured`, so it states `n`"));
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawMiddlewareTransportBounds {
    max_message: Option<ByteSize>,
    max_rate: Option<RateLiteral>,
    source: Source,
    n: Option<u64>,
    run: Option<String>,
}

impl TryFrom<RawMiddlewareTransportBounds> for MiddlewareTransportBounds {
    type Error = String;
    fn try_from(r: RawMiddlewareTransportBounds) -> Result<Self, String> {
        let both = "`middleware_transport` states both bounds, `max_message` (a byte size, \
                    such as `38B`) and `max_rate` (a frequency, such as `50Hz`)";
        let (Some(max_message), Some(max_rate)) = (r.max_message, r.max_rate) else {
            return Err(both.to_string());
        };
        Ok(MiddlewareTransportBounds {
            max_message,
            max_rate_hz: max_rate.0,
            source: r.source,
            n: r.n,
            run: r.run,
        })
    }
}

/// The level interfering work runs at: `all` (above every level), `own`
/// (play_launch: the level of the thread it delays) or a level by name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Above {
    All,
    Own,
    Level(String),
}

impl Serialize for Above {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(match self {
            Above::All => "all",
            Above::Own => "own",
            Above::Level(l) => l,
        })
    }
}

impl<'de> Deserialize<'de> for Above {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = Above;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("`all`, `own`, or a level")
            }
            fn visit_u64<E: de::Error>(self, v: u64) -> Result<Above, E> {
                Ok(Above::Level(v.to_string()))
            }
            fn visit_i64<E: de::Error>(self, v: i64) -> Result<Above, E> {
                Ok(Above::Level(v.to_string()))
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<Above, E> {
                match v.trim() {
                    "" => Err(E::custom("`above`: `all`, `own`, or a level")),
                    "all" => Ok(Above::All),
                    "own" => Ok(Above::Own),
                    l => Ok(Above::Level(l.to_string())),
                }
            }
        }
        d.deserialize_any(V)
    }
}

/// `middleware_threads` / `parameter_services` (3.2): sporadic when the
/// arrival is known, rate-limited otherwise.
// A platform file holds a handful of these, parsed once: boxing buys nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged, try_from = "RawWork")]
pub enum Work {
    /// `{ cost, min_interarrival, jitter, above }`. An absent `jitter` is
    /// missing, not 0.
    Sporadic {
        cost: Term,
        min_interarrival: Term,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        jitter: Option<Term>,
        above: Above,
    },
    /// `{ cost, window, above }`: at most `cost` of CPU time in any window of
    /// length `window`.
    RateLimited {
        cost: Term,
        window: Term,
        above: Above,
    },
}

impl Work {
    /// The level it runs at.
    pub fn above(&self) -> &Above {
        match self {
            Work::Sporadic { above, .. } | Work::RateLimited { above, .. } => above,
        }
    }

    /// The sporadic task this work fits: `(cost, period, jitter)`. A
    /// rate-limited form fits `(cost, window, window - cost)`, a consequence
    /// of its definition (the cost may come at the end of one window and
    /// again at the start of the next), never an assumption. `jitter` is
    /// `None` when a sporadic form leaves it unstated: missing, not 0.
    pub fn as_task(&self) -> (Duration, Duration, Option<Duration>) {
        match self {
            Work::Sporadic {
                cost,
                min_interarrival,
                jitter,
                ..
            } => (
                cost.max.unwrap_or_default(),
                min_interarrival.min.unwrap_or_default(),
                jitter.as_ref().and_then(|j| j.max),
            ),
            Work::RateLimited { cost, window, .. } => {
                let c = cost.max.unwrap_or_default();
                let w = window.min.unwrap_or_default();
                (
                    c,
                    w,
                    Some(Duration::from_nanos(w.as_nanos() - c.as_nanos())),
                )
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawWork {
    cost: Option<Term>,
    min_interarrival: Option<Term>,
    jitter: Option<Term>,
    window: Option<Term>,
    above: Option<Above>,
}

impl TryFrom<RawWork> for Work {
    type Error = String;
    fn try_from(r: RawWork) -> Result<Work, String> {
        let forms = "the sporadic form is `{ cost, min_interarrival, jitter, above }`, \
                     the rate-limited form `{ cost, window, above }`";
        let cost = r
            .cost
            .ok_or_else(|| format!("interfering work states `cost`: {forms}"))?;
        let above = r
            .above
            .ok_or_else(|| format!("interfering work states `above`: {forms}"))?;
        match (r.window, r.min_interarrival) {
            (Some(window), None) if r.jitter.is_none() => Ok(Work::RateLimited {
                cost,
                window,
                above,
            }),
            (None, Some(min_interarrival)) => Ok(Work::Sporadic {
                cost,
                min_interarrival,
                jitter: r.jitter,
                above,
            }),
            (None, None) => Err(format!(
                "interfering work states `min_interarrival` or `window`: {forms}"
            )),
            _ => Err(format!("one form, not both: {forms}")),
        }
    }
}

/// One middleware thread role stated as a task (rlm #171):
/// `measured.<target>.middleware_tasks.<rmw>.<role>`.
///
/// Each of the `count` threads `match` finds is a task of its process's
/// level on that CPU, with these facts, in place of that process's share of
/// `middleware_threads`. It is named among the takers of the process's
/// middleware locks, under protocol `plain` (the single-level plain lock of
/// rlm #138). A different thread count at run time is a violated premise.
/// Every duration is a [`Term`] with its own provenance; a measured `cost`
/// or `extra` has a callback budget's standing, not a proof's.
///
/// The realizer observes, and echoes, four premises this rests on; none is
/// parsed: no blocking or suspending call while a middleware lock is held;
/// every thread seen taking the lock is a stated task; every taker is pinned
/// to that CPU at the process's level; each hold begins and ends inside one
/// job.
///
/// Grammar only for now: the check, derive and certificate semantics come
/// later. A realizer states either this or `middleware_threads` for a
/// process's threads; stating both double-counts, which is pessimistic, not
/// unsound, and is not refused.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MiddlewareTask {
    /// How the realizer finds the thread(s).
    #[serde(rename = "match")]
    pub matcher: ThreadMatch,
    /// M.middleware_tasks.count: the most threads that match in any one
    /// process using the RMW, at least 1. Each process is charged that many
    /// tasks with the same facts.
    pub count: u32,
    /// What one job is.
    pub unit: JobUnit,
    /// M.middleware_tasks.cost, a cost: the CPU time of one job.
    pub cost: Term,
    /// How jobs are released.
    pub releases: TaskReleases,
}

/// `measured.<target>.middleware_lock_sites.<rmw>` (rlm #250): the facts a
/// single-level lock (#138) rests on, for one RMW's middleware locks.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MiddlewareLockSites {
    /// The locks' protocol, and what makes it true.
    pub protocol: LockProtocolFact,
    /// Whether a thread takes one of these locks while holding another.
    /// Absent: unknown, and a certificate states no single-level lock.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nested: Option<bool>,
    /// The build the lock keys were read from. A `<library>+<site>` key is
    /// stable only within one build, so a realizer that finds a different
    /// library at run time treats these facts as unknown.
    pub build: LockBuild,
    /// `<library>+<site>` -> the lock.
    pub locks: BTreeMap<String, MiddlewareLockSite>,
}

/// `protocol` of a middleware lock table: a fact of the target, since it is
/// the mutex implementation the binary links.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockProtocolFact {
    pub value: MiddlewareLockProtocol,
    /// `"stock"`, where the value comes from the libraries' own source at
    /// the stated build, or the name and version of the interposer that
    /// makes it true. That an interposer is loaded is a premise the run
    /// observes.
    pub by: String,
}

/// The protocol of a middleware lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MiddlewareLockProtocol {
    /// A plain mutex (stock Fast DDS, Cyclone DDS, rcl and rmw).
    Plain,
    /// A priority ceiling.
    Ceiling,
    /// A stack resource policy.
    Stack,
    /// Priority inheritance.
    Inherit,
    /// No lock protocol at all.
    None,
}

/// `build` of a middleware lock table: the libraries the keys were read on.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockBuild {
    /// The RMW's version.
    pub version: String,
    /// A content hash of the libraries the keys name.
    pub hash: String,
}

/// One middleware lock: its ceiling and its takers.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MiddlewareLockSite {
    /// Under protocol `ceiling` only; absent, its most urgent taker's.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ceiling: Option<u32>,
    /// A role -> its hold. A role is `executor` (the process's executor
    /// thread) or a role of `middleware_tasks.<rmw>`; the realizer expands
    /// it per process.
    pub takers: BTreeMap<String, LockTaker>,
}

/// One taker of a middleware lock.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LockTaker {
    /// The longest the role holds the lock, a cost term.
    pub section: Term,
}

impl MiddlewareLockSites {
    /// The rules beyond the shape, as written at `at`
    /// (`measured.<target>.middleware_lock_sites.<rmw>`): `by` and the
    /// build named, at least one lock, each with a taker, every taker
    /// `executor` or a role `has_role` knows (the RMW's `middleware_tasks`),
    /// each section a cost term, and a ceiling only under `ceiling`.
    pub fn check(&self, at: &str, has_role: impl Fn(&str) -> bool) -> Result<(), String> {
        const P: &str = "measured.middleware_lock_sites.<rmw>.locks.<key>.takers.<role>.section";
        if self.protocol.by.trim().is_empty() {
            return Err(format!(
                "`{at}.protocol.by` is empty: say \"stock\" or name the interposer"
            ));
        }
        if self.build.version.trim().is_empty() || self.build.hash.trim().is_empty() {
            return Err(format!(
                "`{at}.build` needs a version and a hash: a lock key is stable only within one build"
            ));
        }
        if self.locks.is_empty() {
            return Err(format!("`{at}.locks` states no lock: drop the table"));
        }
        for (key, lock) in &self.locks {
            let here = format!("{at}.locks.{key}");
            if key.trim().is_empty() {
                return Err(format!("`{at}.locks` names an empty lock key"));
            }
            if lock.ceiling.is_some() && self.protocol.value != MiddlewareLockProtocol::Ceiling {
                return Err(format!(
                    "`{here}.ceiling` is stated under a protocol other than `ceiling`"
                ));
            }
            if lock.takers.is_empty() {
                return Err(format!(
                    "`{here}.takers` is empty: a lock nobody takes states nothing"
                ));
            }
            for (role, t) in &lock.takers {
                if role != "executor" && !has_role(role) {
                    return Err(format!(
                        "`{here}.takers.{role}` is neither `executor` nor a role of this RMW's \
                         `middleware_tasks`"
                    ));
                }
                t.section
                    .check(P, &format!("{here}.takers.{role}.section"))?;
            }
        }
        Ok(())
    }
}

/// `match` of a middleware task: how its threads are found. Only `comm`
/// (the thread's name) for now.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ThreadMatch {
    pub comm: String,
}

/// What one job of a middleware task is. A thread that fits neither is not
/// stated, and a lock it takes stays unanalysable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JobUnit {
    /// From one return of the thread's blocking receive to its next call.
    Receive,
    /// One wake-up of a timed wait.
    Timer,
}

/// `releases` of a middleware task: exactly one of two forms.
// A platform file holds a handful of these, parsed once: boxing buys nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(try_from = "RawReleases")]
pub enum TaskReleases {
    /// `{ per_message: true, extra? }`: a job per message the thread's
    /// receive returns, every message and not only contracted topics. The
    /// realizer derives the contracted part from the contract's rates into
    /// the process; `extra` allows for traffic no contract states
    /// (discovery, builtins). Without `extra` the task's release is
    /// unbounded for that traffic.
    PerMessage { extra: Option<ReleaseAllowance> },
    /// `{ period, jitter }`: a timed thread. M.middleware_tasks.releases.period
    /// is a spacing, M.middleware_tasks.releases.jitter a cost.
    Timed { period: Term, jitter: Term },
}

/// `releases.extra`: the allowance for traffic no contract states.
/// M.middleware_tasks.extra.period is a spacing,
/// M.middleware_tasks.extra.jitter a cost.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReleaseAllowance {
    pub period: Term,
    pub jitter: Term,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawReleases {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    per_message: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    extra: Option<ReleaseAllowance>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    period: Option<Term>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    jitter: Option<Term>,
}

impl TryFrom<RawReleases> for TaskReleases {
    type Error = String;
    fn try_from(r: RawReleases) -> Result<TaskReleases, String> {
        let forms = "`releases` is `{ per_message: true, extra? }` or, for a timed thread, \
                     `{ period, jitter }`";
        match (r.per_message, r.period, r.jitter) {
            (Some(true), None, None) => Ok(TaskReleases::PerMessage { extra: r.extra }),
            (Some(true), _, _) => Err(format!("one form, not both: {forms}")),
            (Some(false), _, _) => Err(format!("`per_message: false` states no release: {forms}")),
            (None, _, _) if r.extra.is_some() => Err(format!(
                "`extra` goes with `per_message: true`; a timed thread states no `extra`: {forms}"
            )),
            (None, Some(period), Some(jitter)) => Ok(TaskReleases::Timed { period, jitter }),
            (None, None, None) => Err(format!("`releases` states a form: {forms}")),
            (None, _, _) => Err(format!(
                "a timed thread states both `period` and `jitter`: {forms}"
            )),
        }
    }
}

impl Serialize for TaskReleases {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            TaskReleases::PerMessage { extra } => RawReleases {
                per_message: Some(true),
                extra: extra.clone(),
                period: None,
                jitter: None,
            },
            TaskReleases::Timed { period, jitter } => RawReleases {
                per_message: None,
                extra: None,
                period: Some(period.clone()),
                jitter: Some(jitter.clone()),
            },
        }
        .serialize(s)
    }
}

impl MiddlewareTask {
    /// The rules beyond the shape, as written at `at`
    /// (`measured.<target>.middleware_tasks.<rmw>.<role>`): each term's
    /// bound and provenance ([`Term::check`]), a named thread and a count
    /// of at least 1.
    pub fn check(&self, at: &str) -> Result<(), String> {
        const P: &str = "measured.middleware_tasks.<rmw>.<role>";
        if self.matcher.comm.trim().is_empty() {
            return Err(format!("`{at}.match.comm` is empty: it names no thread"));
        }
        if self.count == 0 {
            return Err(format!(
                "`{at}.count` is 0: a role no thread matches states nothing; drop it"
            ));
        }
        self.cost
            .check(&format!("{P}.cost"), &format!("{at}.cost"))?;
        match &self.releases {
            TaskReleases::PerMessage { extra: None } => {}
            TaskReleases::PerMessage { extra: Some(x) } => {
                x.period.check(
                    &format!("{P}.releases.extra.period"),
                    &format!("{at}.releases.extra.period"),
                )?;
                x.jitter.check(
                    &format!("{P}.releases.extra.jitter"),
                    &format!("{at}.releases.extra.jitter"),
                )?;
            }
            TaskReleases::Timed { period, jitter } => {
                period.check(
                    &format!("{P}.releases.period"),
                    &format!("{at}.releases.period"),
                )?;
                jitter.check(
                    &format!("{P}.releases.jitter"),
                    &format!("{at}.releases.jitter"),
                )?;
            }
        }
        Ok(())
    }
}

/// `measured.<target>.overheads` (3.3): each a duration charged per
/// mechanism, or covered by another term.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Overheads {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scheduling: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub context_switch: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tick_handler: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub interrupt: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ipi: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crpd: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub monitor_check: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pass_chores: Option<Overhead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub idle_poll: Option<Overhead>,
}

impl Overheads {
    /// `(key, entry)` for each stated overhead, in table order.
    pub fn entries(&self) -> Vec<(&'static str, &Overhead)> {
        [
            ("release", &self.release),
            ("scheduling", &self.scheduling),
            ("context_switch", &self.context_switch),
            ("tick_handler", &self.tick_handler),
            ("interrupt", &self.interrupt),
            ("ipi", &self.ipi),
            ("crpd", &self.crpd),
            ("monitor_check", &self.monitor_check),
            ("pass_chores", &self.pass_chores),
            ("idle_poll", &self.idle_poll),
        ]
        .into_iter()
        .filter_map(|(k, v)| v.as_ref().map(|v| (k, v)))
        .collect()
    }
}

/// One overhead: a charged term, or `{ included_in, run }` where the
/// measuring method provably includes it in another term of the same
/// target. Anything else left unstated is missing; inclusion is never
/// assumed.
// A platform file holds a handful of these, parsed once: boxing buys nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged, try_from = "RawOverhead")]
pub enum Overhead {
    Included { included_in: String, run: String },
    Term(Term),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawOverhead {
    included_in: Option<String>,
    max: Option<Duration>,
    min: Option<Duration>,
    source: Option<Source>,
    n: Option<u64>,
    run: Option<String>,
    conditions: Option<Conditions>,
    configured: Option<String>,
}

impl TryFrom<RawOverhead> for Overhead {
    type Error = String;
    fn try_from(r: RawOverhead) -> Result<Overhead, String> {
        if let Some(included_in) = r.included_in {
            if r.max.is_some()
                || r.min.is_some()
                || r.source.is_some()
                || r.n.is_some()
                || r.conditions.is_some()
                || r.configured.is_some()
            {
                return Err(format!(
                    "`included_in: {included_in}` takes only `run`: an overhead is either charged \
                     or covered by another term, not both"
                ));
            }
            let run = r.run.filter(|s| !s.trim().is_empty()).ok_or_else(|| {
                format!(
                    "`included_in: {included_in}` states `run`, saying why the measuring method \
                     includes this overhead"
                )
            })?;
            return Ok(Overhead::Included { included_in, run });
        }
        let source = r.source.ok_or_else(|| {
            "an overhead states `source` (`measured` or `stated`), or `included_in` another term"
                .to_string()
        })?;
        Ok(Overhead::Term(Term {
            max: r.max,
            min: r.min,
            source,
            n: r.n,
            run: r.run,
            conditions: r.conditions,
            configured: r.configured,
        }))
    }
}

/// M.reservation_partition: the cores of the root domain that
/// `SCHED_DEADLINE` threads share (Linux).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Partition {
    pub cores: u32,
}

/// M.supply: a server a level runs under.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Supply {
    pub budget: Term,
    pub period: Term,
}

/// The single terms of a target section, by key: what `included_in` may
/// name besides another overhead.
const SINGLE_TERMS: &[&str] = &[
    "kernel_release_latency",
    "kernel_blocking",
    "interrupts_off_max",
    "middleware_locks",
    "dispatch_lag",
];

impl HostTerms {
    /// ε of a link, ms: the stated bound on the offset between this
    /// target's clock and the far end's (M.clock_offset). `None`: the clocks
    /// are not known to agree.
    pub fn clock_offset_ms(&self, link: &str) -> Option<f64> {
        self.clock_offset
            .get(link)
            .and_then(|t| t.bound(Role::Cost))
            .map(|d| d.as_millis_f64())
    }

    /// The silence-detection facts this target states (rlm #177), for
    /// [`crate::consequence::detection_charge`]: each `None` where unstated.
    pub fn silence_facts(&self) -> crate::consequence::SilenceFacts {
        let ms = |t: Option<&Term>| {
            t.and_then(|t| t.bound(Role::Cost))
                .map(|d| d.as_millis_f64())
        };
        let mon = self.monitor.as_ref();
        let clk = self.clock.as_ref();
        crate::consequence::SilenceFacts {
            credit_lag_ms: ms(mon.and_then(|m| m.credit_lag.as_ref())),
            check_latency_ms: ms(mon.and_then(|m| m.check_latency.as_ref())),
            drift_ms_per_s: ms(clk.and_then(|c| c.drift.as_ref())),
            granularity_ms: ms(clk.and_then(|c| c.granularity.as_ref())),
        }
    }

    fn single(&self, key: &str) -> Option<&Term> {
        match key {
            "kernel_release_latency" => self.kernel_release_latency.as_ref(),
            "kernel_blocking" => self.kernel_blocking.as_ref(),
            "interrupts_off_max" => self.interrupts_off_max.as_ref(),
            "middleware_locks" => self.middleware_locks.as_ref(),
            "dispatch_lag" => self.dispatch_lag.as_ref(),
            _ => None,
        }
    }

    /// Every rule a target section must meet beyond its shape: each term's
    /// bound and provenance, unique interrupt names, and `included_in`
    /// naming a stated term of the same target with no cycle.
    pub fn validate(&self, target: &str) -> Result<(), String> {
        let at = |rest: &str| format!("measured.{target}.{rest}");
        for key in SINGLE_TERMS {
            if let Some(t) = self.single(key) {
                t.check(&format!("measured.{key}"), &at(key))?;
            }
        }
        if let Some(b) = &self.middleware_transport {
            b.check(&at("middleware_transport"))?;
        }
        let mut names = BTreeSet::new();
        for (i, row) in self.interrupts.iter().enumerate() {
            if row.name.trim().is_empty() {
                return Err(format!(
                    "`{}` has an empty `name`",
                    at(&format!("interrupts[{i}]"))
                ));
            }
            if !names.insert(row.name.as_str()) {
                return Err(format!(
                    "`{}`: two interrupt rows are named `{}`; a certificate cites a row by its name",
                    at("interrupts"),
                    row.name
                ));
            }
            let here = at(&format!("interrupts[{}]", row.name));
            row.handler
                .check("measured.interrupts[].handler", &format!("{here}.handler"))?;
            row.min_interarrival.check(
                "measured.interrupts[].min_interarrival",
                &format!("{here}.min_interarrival"),
            )?;
            if let Some(r) = &row.response {
                r.check(
                    "measured.interrupts[].response",
                    &format!("{here}.response"),
                )?;
            }
            if row.cpus.as_ref().is_some_and(|c| c.is_empty()) {
                return Err(format!(
                    "`{here}.cpus` is empty: a source that can interrupt no CPU is not a source; drop the row"
                ));
            }
        }
        for (key, work) in [
            ("middleware_threads", &self.middleware_threads),
            ("parameter_services", &self.parameter_services),
        ] {
            let Some(work) = work else { continue };
            let here = at(key);
            match work {
                Work::Sporadic {
                    cost,
                    min_interarrival,
                    jitter,
                    ..
                } => {
                    cost.check(&format!("measured.{key}.cost"), &format!("{here}.cost"))?;
                    min_interarrival.check(
                        &format!("measured.{key}.min_interarrival"),
                        &format!("{here}.min_interarrival"),
                    )?;
                    if let Some(j) = jitter {
                        j.check(&format!("measured.{key}.jitter"), &format!("{here}.jitter"))?;
                    }
                }
                Work::RateLimited { cost, window, .. } => {
                    cost.check(&format!("measured.{key}.cost"), &format!("{here}.cost"))?;
                    window.check(&format!("measured.{key}.window"), &format!("{here}.window"))?;
                    if cost.max > window.min {
                        return Err(format!(
                            "`{here}`: `cost` is more than its `window` can hold"
                        ));
                    }
                }
            }
        }
        for (rmw, roles) in &self.middleware_tasks {
            if rmw.trim().is_empty() {
                return Err(format!("`{}` names an empty RMW", at("middleware_tasks")));
            }
            if roles.is_empty() {
                return Err(format!(
                    "`{}` states no role: drop it, or state its threads",
                    at(&format!("middleware_tasks.{rmw}"))
                ));
            }
            for (role, task) in roles {
                if role.trim().is_empty() {
                    return Err(format!(
                        "`{}` names an empty role",
                        at(&format!("middleware_tasks.{rmw}"))
                    ));
                }
                task.check(&at(&format!("middleware_tasks.{rmw}.{role}")))?;
            }
        }
        for (rmw, sites) in &self.middleware_lock_sites {
            if rmw.trim().is_empty() {
                return Err(format!(
                    "`{}` names an empty RMW",
                    at("middleware_lock_sites")
                ));
            }
            let roles = self.middleware_tasks.get(rmw);
            sites.check(&at(&format!("middleware_lock_sites.{rmw}")), |r| {
                roles.is_some_and(|m| m.contains_key(r))
            })?;
        }
        if let Some(p) = &self.reservation_partition
            && p.cores == 0
        {
            return Err(format!("`{}` has no cores", at("reservation_partition")));
        }
        for (level, s) in &self.supply {
            let here = at(&format!("supply.{level}"));
            s.budget
                .check("measured.supply.<level>.budget", &format!("{here}.budget"))?;
            s.period
                .check("measured.supply.<level>.period", &format!("{here}.period"))?;
            if s.budget.max > s.period.min {
                return Err(format!("`{here}`: `budget` is more than its `period`"));
            }
        }
        for (link, t) in &self.clock_offset {
            if link.trim().is_empty() {
                return Err(format!("`{}` names an empty link", at("clock_offset")));
            }
            t.check(
                "measured.clock_offset.<link>",
                &at(&format!("clock_offset.{link}")),
            )?;
        }
        if let Some(m) = &self.monitor {
            for (key, t) in [
                ("credit_lag", &m.credit_lag),
                ("check_latency", &m.check_latency),
            ] {
                if let Some(t) = t {
                    t.check(
                        &format!("measured.monitor.{key}"),
                        &at(&format!("monitor.{key}")),
                    )?;
                }
            }
        }
        if let Some(c) = &self.clock {
            for (key, t) in [
                ("drift", &c.drift),
                ("granularity", &c.granularity),
                ("cost_skew", &c.cost_skew),
            ] {
                if let Some(t) = t {
                    t.check(
                        &format!("measured.clock.{key}"),
                        &at(&format!("clock.{key}")),
                    )?;
                }
            }
            if c.drift
                .as_ref()
                .and_then(|t| t.max)
                .is_some_and(|d| d.as_millis_f64() >= 1000.0)
            {
                return Err(format!(
                    "`{}` is a second or more per second: the clock would not advance",
                    at("clock.drift")
                ));
            }
        }
        if let Some(ovh) = &self.overheads {
            for (key, entry) in ovh.entries() {
                if let Overhead::Term(t) = entry {
                    t.check(
                        &format!("measured.overheads.{key}"),
                        &at(&format!("overheads.{key}")),
                    )?;
                }
            }
            self.check_inclusions(target, ovh)?;
        }
        Ok(())
    }

    /// `included_in` names a term of this target, by key (`kernel_release_latency`,
    /// `overheads.context_switch` or a bare overhead name) or by id; that
    /// term is stated (being inside a missing term is missing), and
    /// following the chain reaches a charged term without a cycle.
    fn check_inclusions(&self, target: &str, ovh: &Overheads) -> Result<(), String> {
        enum Node<'a> {
            Single,
            Overhead(&'a Overhead),
        }
        let entries: BTreeMap<&str, &Overhead> = ovh.entries().into_iter().collect();
        let resolve = |name: &str| -> Result<(String, Node), String> {
            let name = name.trim();
            let key = by_id(name)
                .and_then(|f| f.path.strip_prefix("measured."))
                .unwrap_or(name);
            let bare = key.strip_prefix("overheads.").unwrap_or(key);
            if SINGLE_TERMS.contains(&key) {
                return match self.single(key) {
                    Some(_) => Ok((key.to_string(), Node::Single)),
                    None => Err(format!(
                        "names `{key}`, which `measured.{target}` does not state: inside a missing \
                         term is missing"
                    )),
                };
            }
            if by_path(&format!("measured.overheads.{bare}")).is_some() {
                return match entries.get(bare) {
                    Some(o) => Ok((format!("overheads.{bare}"), Node::Overhead(o))),
                    None => Err(format!(
                        "names `overheads.{bare}`, which `measured.{target}` does not state: inside \
                         a missing term is missing"
                    )),
                };
            }
            Err(format!(
                "names `{name}`, which is no term of `measured.{target}`: one of {}, or an \
                 overhead",
                SINGLE_TERMS.join(", ")
            ))
        };
        for (key, entry) in &entries {
            let Overhead::Included { .. } = entry else {
                continue;
            };
            let start = format!("overheads.{key}");
            let mut seen = vec![start.clone()];
            let mut cur: &Overhead = entry;
            while let Overhead::Included { included_in, .. } = cur {
                let (name, node) = resolve(included_in)
                    .map_err(|e| format!("`measured.{target}.{start}.included_in` {e}"))?;
                if seen.contains(&name) {
                    seen.push(name);
                    return Err(format!(
                        "`measured.{target}.{start}.included_in` is a cycle: {}",
                        seen.join(" -> ")
                    ));
                }
                seen.push(name);
                match node {
                    Node::Single => break,
                    Node::Overhead(o) => cur = o,
                }
            }
        }
        Ok(())
    }
}

/// Deserialize a map keyed by target, refusing a [`RESERVED`] name and
/// validating each section with `check`.
fn target_map<'de, A, T>(
    mut m: A,
    section: &str,
    check: impl Fn(&str, &T) -> Result<(), String>,
) -> Result<BTreeMap<String, T>, A::Error>
where
    A: MapAccess<'de>,
    T: Deserialize<'de>,
{
    let mut out = BTreeMap::new();
    while let Some(target) = m.next_key::<String>()? {
        if RESERVED.contains(&target.as_str()) {
            return Err(de::Error::custom(format!(
                "`{section}.{target}`: `{target}` cannot name a target; {} are reserved",
                RESERVED.join(", ")
            )));
        }
        let v: T = m.next_value()?;
        check(&target, &v).map_err(de::Error::custom)?;
        if out.insert(target.clone(), v).is_some() {
            return Err(de::Error::custom(format!(
                "`{section}.{target}` is stated twice"
            )));
        }
    }
    Ok(out)
}

/// `requires:` in a platform file: `<target>` -> [`Requires`]. A
/// [`RESERVED`] name cannot name a target.
#[derive(Clone, Debug, Default, PartialEq, Serialize)]
#[serde(transparent)]
pub struct RequiresSection(pub BTreeMap<String, Requires>);

impl<'de> Deserialize<'de> for RequiresSection {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = RequiresSection;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("`requires: { <target>: { ... } }`")
            }
            fn visit_map<A: MapAccess<'de>>(self, m: A) -> Result<RequiresSection, A::Error> {
                target_map(m, "requires", |target, r: &Requires| {
                    if let Some(cores) = &r.rt_cores {
                        let mut seen = BTreeSet::new();
                        if let Some(c) = cores.iter().find(|c| !seen.insert(**c)) {
                            return Err(format!(
                                "`requires.{target}.rt_cores` lists core {c} twice"
                            ));
                        }
                    }
                    if r.priority_levels == Some(0) {
                        return Err(format!("`requires.{target}.priority_levels` is at least 1"));
                    }
                    Ok(())
                })
                .map(RequiresSection)
            }
        }
        d.deserialize_map(V)
    }
}

impl RequiresSection {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, target: &str) -> Option<&Requires> {
        self.0.get(target)
    }
}

/// Read the target sections of `measured:` while a caller's visitor walks
/// it: `next_value` for a key that is not one of [`RESERVED`].
pub(crate) fn next_target<'de, A: MapAccess<'de>>(
    m: &mut A,
    target: &str,
) -> Result<HostTerms, A::Error> {
    if let Some(r) = RESERVED
        .iter()
        .find(|r| r.strip_suffix('s') == Some(target))
    {
        return Err(de::Error::custom(format!(
            "`measured.{target}` reads as a target section; did you mean `measured.{r}`?"
        )));
    }
    let terms: HostTerms = m.next_value()?;
    terms.validate(target).map_err(de::Error::custom)?;
    Ok(terms)
}

/// Write `measured:`'s target sections after its reserved keys.
pub(crate) fn serialize_targets<M: SerializeMap>(
    m: &mut M,
    targets: &BTreeMap<String, HostTerms>,
) -> Result<(), M::Error> {
    for (k, v) in targets {
        m.serialize_entry(k, v)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn terms(json: serde_json::Value) -> Result<HostTerms, String> {
        let t: HostTerms = serde_json::from_value(json).map_err(|e| e.to_string())?;
        t.validate("host")?;
        Ok(t)
    }

    #[test]
    fn every_term_path_in_the_validator_is_in_the_table() {
        // role_of panics on a path missing from HOST_FACTS; exercise every
        // path the validator names.
        for p in [
            "measured.kernel_release_latency",
            "measured.kernel_blocking",
            "measured.interrupts_off_max",
            "measured.middleware_locks",
            "measured.interrupts[].handler",
            "measured.interrupts[].min_interarrival",
            "measured.middleware_threads.cost",
            "measured.middleware_threads.min_interarrival",
            "measured.middleware_threads.jitter",
            "measured.middleware_threads.window",
            "measured.parameter_services.cost",
            "measured.parameter_services.min_interarrival",
            "measured.parameter_services.jitter",
            "measured.parameter_services.window",
            "measured.supply.<level>.budget",
            "measured.supply.<level>.period",
            "measured.clock_offset.<link>",
        ] {
            role_of(p);
        }
        for f in HOST_FACTS {
            assert!(f.path.starts_with("requires.") || f.path.starts_with("measured."));
        }
    }

    /// rlm #177: the monitor's lags and the clock's error are stated per
    /// target and read as silence facts.
    #[test]
    fn a_target_states_its_monitor_lags_and_clock_error() {
        let ok = serde_json::json!({
            "monitor": {
                "credit_lag": { "max": "2ms", "source": "stated", "run": "pass bound" },
                "check_latency": { "max": "500us", "source": "measured", "n": 1000, "run": "r" }
            },
            "clock": {
                "drift": { "max": "50us", "source": "stated", "run": "datasheet" },
                "granularity": { "max": "1ms", "source": "stated", "run": "tick" }
            }
        });
        let f = terms(ok).unwrap().silence_facts();
        assert_eq!(f.credit_lag_ms, Some(2.0));
        assert_eq!(f.check_latency_ms, Some(0.5));
        assert_eq!(f.drift_ms_per_s, Some(0.05));
        assert_eq!(f.granularity_ms, Some(1.0));
        assert_eq!(
            terms(serde_json::json!({})).unwrap().silence_facts(),
            Default::default()
        );
        let fast = serde_json::json!({
            "clock": { "drift": { "max": "1s", "source": "stated", "run": "r" } }
        });
        let e = terms(fast).unwrap_err();
        assert!(e.contains("clock.drift"), "{e}");
    }

    #[test]
    fn a_clock_offset_is_a_cost_per_link() {
        let ok = serde_json::json!({
            "clock_offset": { "lan": { "max": "1ms", "source": "measured", "n": 86400,
                "run": "chronyc tracking 24h" } }
        });
        let t = terms(ok).unwrap();
        assert_eq!(t.clock_offset_ms("lan"), Some(1.0));
        assert_eq!(
            t.clock_offset_ms("wan"),
            None,
            "unstated: not known to agree"
        );
        let min_only = serde_json::json!({
            "clock_offset": { "lan": { "min": "1ms", "source": "stated", "run": "r" } }
        });
        let e = terms(min_only).unwrap_err();
        assert!(
            e.contains("clock_offset.lan") && e.contains("is a cost"),
            "{e}"
        );
    }

    #[test]
    fn ids_and_paths_are_unique() {
        let ids: BTreeSet<_> = HOST_FACTS.iter().map(|f| f.id).collect();
        let paths: BTreeSet<_> = HOST_FACTS.iter().map(|f| f.path).collect();
        assert_eq!(ids.len(), HOST_FACTS.len());
        assert_eq!(paths.len(), HOST_FACTS.len());
    }

    #[test]
    fn a_cost_states_max_and_a_spacing_states_min() {
        let ok = serde_json::json!({
            "interrupts": [{ "name": "nvme0q1",
                "handler": { "max": "60us", "source": "measured", "n": 5, "run": "osnoise" },
                "min_interarrival": { "min": "1ms", "source": "stated", "run": "coalescing" } }]
        });
        terms(ok).unwrap();
        let cost_min = serde_json::json!({
            "kernel_blocking": { "min": "5us", "source": "stated", "run": "r" }
        });
        let e = terms(cost_min).unwrap_err();
        assert!(
            e.contains("is a cost") && e.contains("only `min` is refused"),
            "{e}"
        );
        let spacing_max = serde_json::json!({
            "interrupts": [{ "name": "a",
                "handler": { "max": "6us", "source": "stated", "run": "r" },
                "min_interarrival": { "max": "1ms", "source": "stated", "run": "r" } }]
        });
        let e = terms(spacing_max).unwrap_err();
        assert!(
            e.contains("is a spacing") && e.contains("only `max` is refused"),
            "{e}"
        );
    }

    #[test]
    fn a_term_states_its_source_and_a_measured_one_its_n_and_run() {
        let e = serde_json::from_value::<HostTerms>(serde_json::json!({
            "kernel_blocking": { "max": "5us", "run": "r" }
        }))
        .unwrap_err()
        .to_string();
        assert!(e.contains("source"), "{e}");
        let e = terms(serde_json::json!({
            "kernel_blocking": { "max": "5us", "source": "measured", "run": "r" }
        }))
        .unwrap_err();
        assert!(e.contains("states `n`"), "{e}");
        let e = terms(serde_json::json!({
            "kernel_blocking": { "max": "5us", "source": "stated" }
        }))
        .unwrap_err();
        assert!(e.contains("no `run`"), "{e}");
    }

    /// `measured.<target>.middleware_transport` (v0.3.94): both bounds, a
    /// byte size and a frequency, with a term's provenance rules; written
    /// back in canonical form, and read back the same.
    #[test]
    fn a_target_states_the_envelope_its_middleware_transport_was_measured_in() {
        let t = terms(serde_json::json!({
            "middleware_transport": { "max_message": "38B", "max_rate": "50Hz",
                                      "run": "host118 play_log/2026-12-30_18-49-20",
                                      "source": "measured", "n": 1000 }
        }))
        .unwrap();
        let b = t.middleware_transport.as_ref().unwrap();
        assert_eq!(b.max_message, ByteSize(38));
        assert_eq!(b.max_rate_hz, 50.0);
        assert_eq!((b.source, b.n), (Source::Measured, Some(1000)));
        let stated = terms(serde_json::json!({
            "middleware_transport": { "max_message": "4 KiB", "max_rate": "1.5kHz",
                                      "source": "stated", "run": "vendor sheet" }
        }))
        .unwrap();
        let v = serde_json::to_value(&stated).unwrap();
        assert_eq!(
            v["middleware_transport"],
            serde_json::json!({ "max_message": "4KiB", "max_rate": "1500Hz",
                                "source": "stated", "run": "vendor sheet" })
        );
        for h in [&t, &stated] {
            let back: HostTerms = serde_json::from_value(serde_json::to_value(h).unwrap()).unwrap();
            assert_eq!(&back, h);
        }
        let mt = |v: serde_json::Value| {
            terms(serde_json::json!({ "middleware_transport": v })).unwrap_err()
        };
        for (bad, needle) in [
            (
                serde_json::json!({ "max_rate": "50Hz", "source": "stated", "run": "r" }),
                "`middleware_transport` states both bounds, `max_message` (a byte size, such \
                 as `38B`) and `max_rate` (a frequency, such as `50Hz`)",
            ),
            (
                serde_json::json!({ "max_message": "38B", "source": "stated", "run": "r" }),
                "states both bounds",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "50Hz", "run": "r" }),
                "missing field `source`",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "50Hz",
                                    "source": "measured", "run": "r" }),
                "`measured.host.middleware_transport` is `source: measured`, so it states `n`",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "50Hz",
                                    "source": "stated" }),
                "`measured.host.middleware_transport` states no `run`: measured bounds name \
                 the run, stated ones their reference",
            ),
            (
                serde_json::json!({ "max_message": "0B", "max_rate": "50Hz",
                                    "source": "stated", "run": "r" }),
                "`measured.host.middleware_transport.max_message` is 0B: a transport measured \
                 for no message bounds nothing",
            ),
            (
                serde_json::json!({ "max_message": 38, "max_rate": "50Hz",
                                    "source": "stated", "run": "r" }),
                "`38` has no unit -- write `38B` (or B, KiB or MiB)",
            ),
            (
                serde_json::json!({ "max_message": "38kB", "max_rate": "50Hz",
                                    "source": "stated", "run": "r" }),
                "`kB` is not a byte unit; a size is written in B, KiB or MiB",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": 50,
                                    "source": "stated", "run": "r" }),
                "`max_rate: 50` has no unit -- write `max_rate: 50Hz` (or kHz)",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "20ms",
                                    "source": "stated", "run": "r" }),
                "is not a frequency",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "0Hz",
                                    "source": "stated", "run": "r" }),
                "value-range",
            ),
            (
                serde_json::json!({ "max_message": "38B", "max_rate": "50Hz",
                                    "source": "stated", "run": "r", "configured": "x" }),
                "unknown field `configured`",
            ),
        ] {
            let e = mt(bad.clone());
            assert!(e.contains(needle), "{bad}: {e}");
        }
    }

    /// `measured.<target>.middleware_tasks` (rlm #171): both release forms
    /// read, written back and read back the same; every duration is a host
    /// term with its provenance; each malformed value is refused, naming
    /// where.
    #[test]
    fn a_target_states_its_middleware_threads_as_tasks() {
        use serde_json::json;
        fn meas(k: &str, v: &str) -> serde_json::Value {
            serde_json::json!({ k: v, "source": "measured", "n": 5000, "run": "run-7" })
        }
        let recv = || {
            json!({ "match": { "comm": "recvUC" }, "count": 1, "unit": "receive",
                    "cost": meas("max", "40us"),
                    "releases": { "per_message": true,
                                  "extra": { "period": meas("min", "1s"), "jitter": meas("max", "1s") } } })
        };
        let timer = || {
            json!({ "match": { "comm": "tev" }, "count": 2, "unit": "timer",
                    "cost": meas("max", "25us"),
                    "releases": {
                        "period": { "min": "10ms", "source": "stated", "run": "tev's configured period" },
                        "jitter": meas("max", "1ms") } })
        };
        let with = |role: serde_json::Value| json!({ "middleware_tasks": { "rmw_cyclonedds_cpp": { "r": role } } });
        let h = terms(json!({ "middleware_tasks": { "rmw_cyclonedds_cpp": {
            "recv_unicast": recv(), "events": timer() } } }))
        .unwrap();
        let roles = &h.middleware_tasks["rmw_cyclonedds_cpp"];
        let r = &roles["recv_unicast"];
        assert_eq!(r.matcher.comm, "recvUC");
        assert_eq!((r.count, r.unit), (1, JobUnit::Receive));
        assert_eq!(r.cost.bound(Role::Cost), Some(Duration::from_micros(40)));
        assert_eq!(
            (r.cost.source, r.cost.n, r.cost.run.as_deref()),
            (Source::Measured, Some(5000), Some("run-7"))
        );
        let TaskReleases::PerMessage { extra: Some(x) } = &r.releases else {
            panic!("{:?}", r.releases)
        };
        assert_eq!(
            x.period.bound(Role::Spacing),
            Some(Duration::from_micros(1_000_000))
        );
        assert_eq!(
            x.jitter.bound(Role::Cost),
            Some(Duration::from_micros(1_000_000))
        );
        let e = &roles["events"];
        assert_eq!((e.count, e.unit), (2, JobUnit::Timer));
        let TaskReleases::Timed { period, jitter } = &e.releases else {
            panic!("{:?}", e.releases)
        };
        assert_eq!(
            period.bound(Role::Spacing),
            Some(Duration::from_micros(10_000))
        );
        assert_eq!(period.source, Source::Stated);
        assert_eq!(jitter.bound(Role::Cost), Some(Duration::from_micros(1_000)));
        // Without `extra` the release is unbounded for uncontracted traffic,
        // and still accepted.
        let mut bare = recv();
        bare["releases"] = json!({ "per_message": true });
        let b = terms(with(bare)).unwrap();
        assert_eq!(
            b.middleware_tasks["rmw_cyclonedds_cpp"]["r"].releases,
            TaskReleases::PerMessage { extra: None }
        );
        for h in [&h, &b] {
            let back: HostTerms = serde_json::from_value(serde_json::to_value(h).unwrap()).unwrap();
            assert_eq!(&back, h);
        }
        let refused = |edit: &dyn Fn(&mut serde_json::Value), base: serde_json::Value| {
            let mut v = base;
            edit(&mut v);
            terms(with(v)).unwrap_err()
        };
        let at = "measured.host.middleware_tasks.rmw_cyclonedds_cpp.r";
        // An edit to a base role, the base, and what the refusal says.
        type Case<'a> = (
            &'a dyn Fn(&mut serde_json::Value),
            serde_json::Value,
            String,
        );
        let cases: Vec<Case> = vec![
            // a missing field, at each level
            (
                &|v| {
                    v.as_object_mut().unwrap().remove("match");
                },
                recv(),
                "missing field `match`".into(),
            ),
            (
                &|v| {
                    v.as_object_mut().unwrap().remove("count");
                },
                recv(),
                "missing field `count`".into(),
            ),
            (
                &|v| {
                    v.as_object_mut().unwrap().remove("unit");
                },
                recv(),
                "missing field `unit`".into(),
            ),
            (
                &|v| {
                    v.as_object_mut().unwrap().remove("cost");
                },
                recv(),
                "missing field `cost`".into(),
            ),
            (
                &|v| {
                    v.as_object_mut().unwrap().remove("releases");
                },
                recv(),
                "missing field `releases`".into(),
            ),
            (
                &|v| v["match"] = json!({}),
                recv(),
                "missing field `comm`".into(),
            ),
            (
                &|v| v["releases"] = json!({}),
                recv(),
                "`releases` states a form".into(),
            ),
            (
                &|v| {
                    v["releases"].as_object_mut().unwrap().remove("jitter");
                },
                timer(),
                "states both `period` and `jitter`".into(),
            ),
            (
                &|v| {
                    v["releases"]["extra"]
                        .as_object_mut()
                        .unwrap()
                        .remove("jitter");
                },
                recv(),
                "missing field `jitter`".into(),
            ),
            // an unknown field, at each level
            (
                &|v| v["burst"] = json!(2),
                recv(),
                "unknown field `burst`".into(),
            ),
            (
                &|v| v["match"]["tid"] = json!(7),
                recv(),
                "unknown field `tid`".into(),
            ),
            (
                &|v| v["cost"]["value"] = json!("1us"),
                recv(),
                "unknown field `value`".into(),
            ),
            (
                &|v| v["releases"]["window"] = json!("1ms"),
                recv(),
                "unknown field `window`".into(),
            ),
            (
                &|v| v["releases"]["extra"]["source"] = json!("measured"),
                recv(),
                "unknown field `source`".into(),
            ),
            // malformed values
            (
                &|v| v["count"] = json!(0),
                recv(),
                format!("`{at}.count` is 0"),
            ),
            (&|v| v["count"] = json!(-1), recv(), "invalid value".into()),
            (
                &|v| v["unit"] = json!("condvar"),
                recv(),
                "unknown variant `condvar`, expected `receive` or `timer`".into(),
            ),
            (
                &|v| v["match"]["comm"] = json!(" "),
                recv(),
                format!("`{at}.match.comm` is empty"),
            ),
            (
                &|v| v["cost"]["max"] = json!(40),
                recv(),
                "`40` has no unit".into(),
            ),
            (
                &|v| v["cost"]["max"] = json!("-1us"),
                recv(),
                format!("`{at}.cost`: a duration is not negative"),
            ),
            (
                &|v| v["cost"] = json!({ "min": "40us", "source": "stated", "run": "r" }),
                recv(),
                format!("`{at}.cost` is a cost, so it states `max`"),
            ),
            (
                &|v| v["releases"]["period"] = meas("min", "10ms"),
                recv(),
                "one form, not both".into(),
            ),
            (
                &|v| {
                    v["releases"]["per_message"] = json!(true);
                },
                timer(),
                "one form, not both".into(),
            ),
            (
                &|v| v["releases"]["per_message"] = json!(false),
                recv(),
                "`per_message: false` states no release".into(),
            ),
            (
                &|v| {
                    v["releases"]["extra"] =
                        json!({ "period": meas("min", "1s"), "jitter": meas("max", "1s") })
                },
                timer(),
                "`extra` goes with `per_message: true`".into(),
            ),
            (
                &|v| v["releases"]["period"]["min"] = json!("0ms"),
                timer(),
                format!("`{at}.releases.period`: a spacing of 0 bounds nothing"),
            ),
            (
                &|v| v["releases"]["period"] = meas("max", "10ms"),
                timer(),
                format!("`{at}.releases.period` is a spacing, so it states `min`"),
            ),
            (
                &|v| v["releases"]["extra"]["period"]["min"] = json!("0s"),
                recv(),
                format!("`{at}.releases.extra.period`: a spacing of 0 bounds nothing"),
            ),
            // a missing source, and the rest of a term's provenance
            (
                &|v| {
                    v["cost"].as_object_mut().unwrap().remove("source");
                },
                recv(),
                "missing field `source`".into(),
            ),
            (
                &|v| {
                    v["releases"]["extra"]["jitter"]
                        .as_object_mut()
                        .unwrap()
                        .remove("source");
                },
                recv(),
                "missing field `source`".into(),
            ),
            (
                &|v| {
                    v["releases"]["jitter"]
                        .as_object_mut()
                        .unwrap()
                        .remove("source");
                },
                timer(),
                "missing field `source`".into(),
            ),
            (
                &|v| {
                    v["cost"].as_object_mut().unwrap().remove("n");
                },
                recv(),
                format!("`{at}.cost` is `source: measured`, so it states `n`"),
            ),
            (
                &|v| {
                    v["releases"]["extra"]["period"]
                        .as_object_mut()
                        .unwrap()
                        .remove("run");
                },
                recv(),
                format!("`{at}.releases.extra.period` states no `run`"),
            ),
        ];
        for (edit, base, needle) in cases {
            let e = refused(edit, base.clone());
            assert!(e.contains(&needle), "{base}: want `{needle}`, got {e}");
        }
        let e = terms(json!({ "middleware_tasks": { "rmw_cyclonedds_cpp": {} } })).unwrap_err();
        assert!(e.contains("states no role"), "{e}");
    }

    /// `measured.<target>.middleware_lock_sites` (rlm #250) and
    /// `clock.cost_skew` (play_launch #680): read, every taker checked
    /// against the RMW's roles, a ceiling only under `ceiling`, and the
    /// build and `by` required.
    #[test]
    fn a_target_states_its_middleware_lock_sites() {
        use serde_json::json;
        let sec = |v: &str| json!({ "section": { "max": v, "source": "measured", "n": 900, "run": "run-9" } });
        let tasks = json!({ "rmw_cyclonedds_cpp": { "recv_unicast": {
            "match": { "comm": "recvUC" }, "count": 1, "unit": "receive",
            "cost": { "max": "40us", "source": "measured", "n": 5000, "run": "run-7" },
            "releases": { "per_message": true } } } });
        let sites = |takers: serde_json::Value, proto: &str, ceiling: Option<u32>| {
            let mut lock = json!({ "takers": takers });
            if let Some(c) = ceiling {
                lock["ceiling"] = json!(c);
            }
            json!({ "middleware_tasks": tasks.clone(), "middleware_lock_sites": { "rmw_cyclonedds_cpp": {
                "protocol": { "value": proto, "by": "stock" }, "nested": false,
                "build": { "version": "0.10.5", "hash": "sha256:ab12" },
                "locks": { "libddsc.so+0x1a2b3": lock } } },
                "clock": { "cost_skew": { "max": "500us", "source": "stated",
                                          "run": "chrony maxslewrate 500" } } })
        };
        let h = terms(sites(
            json!({ "executor": sec("40us"), "recv_unicast": sec("30us") }),
            "plain",
            None,
        ))
        .unwrap();
        let t = &h.middleware_lock_sites["rmw_cyclonedds_cpp"];
        assert_eq!(t.protocol.value, MiddlewareLockProtocol::Plain);
        assert_eq!(t.nested, Some(false));
        let lock = &t.locks["libddsc.so+0x1a2b3"];
        assert_eq!(
            lock.takers["recv_unicast"].section.bound(Role::Cost),
            Some(Duration::from_micros(30))
        );
        assert_eq!(
            h.clock
                .as_ref()
                .and_then(|c| c.cost_skew.as_ref())
                .and_then(|t| t.bound(Role::Cost)),
            Some(Duration::from_micros(500))
        );
        let e = terms(sites(
            json!({ "recv_multicast": sec("30us") }),
            "plain",
            None,
        ))
        .unwrap_err();
        assert!(e.contains("neither `executor` nor a role"), "{e}");
        let e = terms(sites(json!({ "executor": sec("30us") }), "plain", Some(30))).unwrap_err();
        assert!(e.contains("protocol other than `ceiling`"), "{e}");
        terms(sites(
            json!({ "executor": sec("30us") }),
            "ceiling",
            Some(30),
        ))
        .unwrap();
        let mut no_build = sites(json!({ "executor": sec("30us") }), "plain", None);
        no_build["middleware_lock_sites"]["rmw_cyclonedds_cpp"]["build"]["hash"] = json!("");
        assert!(
            terms(no_build)
                .unwrap_err()
                .contains("needs a version and a hash")
        );
    }

    /// The byte-size grammar: a whole number, an optional ASCII space, and
    /// B, KiB or MiB; written back in the largest unit that divides it.
    #[test]
    fn a_byte_size_is_a_whole_number_of_b_kib_or_mib() {
        for (text, bytes, canon) in [
            ("38B", 38, "38B"),
            ("38 B", 38, "38B"),
            ("0B", 0, "0B"),
            ("4KiB", 4096, "4KiB"),
            ("1024B", 1024, "1KiB"),
            ("1536B", 1536, "1536B"),
            ("1 MiB", 1 << 20, "1MiB"),
            ("2048KiB", 2 << 20, "2MiB"),
            (" 7B ", 7, "7B"),
        ] {
            let b: ByteSize = text.parse().unwrap();
            assert_eq!(b.bytes(), bytes, "{text}");
            assert_eq!(b.to_string(), canon, "{text}");
            assert_eq!(canon.parse::<ByteSize>().unwrap(), b, "{canon}");
        }
        let big = format!("{}B", u64::MAX);
        assert_eq!(big.parse::<ByteSize>().unwrap().bytes(), u64::MAX);
        for (bad, needle) in [
            ("38", "`38` has no unit -- write `38B` (or B, KiB or MiB)"),
            (
                "38kB",
                "`kB` is not a byte unit; a size is written in B, KiB or MiB (`38B`, `4KiB`)",
            ),
            ("38 bytes", "`bytes` is not a byte unit"),
            ("38KB", "`KB` is not a byte unit"),
            ("38Hz", "`Hz` is not a byte unit"),
            ("38 KiB/s", "`KiB/s` is not a byte unit"),
            (
                "1.5KiB",
                "`1.5KiB` is not a whole number of bytes; write a whole number of B, KiB or MiB \
                 (`1536B`, not `1.5KiB`)",
            ),
            ("1e3B", "not a whole number of bytes"),
            ("-1B", "not a whole number of bytes"),
            ("+1B", "not a whole number of bytes"),
            (
                "KiB",
                "`KiB` is not a byte size; write a whole number with a unit, such as `38B`",
            ),
            ("", "is not a byte size"),
            (
                "18446744073709551616B",
                "is too large; a byte size is at most 18446744073709551615B",
            ),
            ("18014398509481984KiB", "is too large"),
            ("38\u{00B5}B", "not a unit prefix"),
            ("38\u{00E9}B", "not ASCII"),
        ] {
            let e = bad.parse::<ByteSize>().unwrap_err();
            assert!(e.contains(needle), "{bad}: {e}");
        }
    }

    #[test]
    fn unknown_keys_are_refused_at_every_level() {
        for bad in [
            serde_json::json!({ "kernel_blockng": {} }),
            serde_json::json!({ "kernel_blocking": { "max": "1us", "source": "stated", "run": "r", "margin": 1 } }),
            serde_json::json!({ "overheads": { "context_swich": { "included_in": "kernel_blocking", "run": "r" } } }),
            serde_json::json!({ "middleware_threads": { "cost": { "max": "1us", "source": "stated", "run": "r" },
                "window": { "min": "1ms", "source": "stated", "run": "r" }, "above": "all", "burst": 2 } }),
            serde_json::json!({ "interrupts": [{ "name": "a", "burst": 1,
                "handler": { "max": "1us", "source": "stated", "run": "r" },
                "min_interarrival": { "min": "1ms", "source": "stated", "run": "r" } }] }),
        ] {
            assert!(
                serde_json::from_value::<HostTerms>(bad.clone()).is_err(),
                "{bad}"
            );
        }
    }

    fn t(v: &str) -> serde_json::Value {
        serde_json::json!({ "max": v, "source": "stated", "run": "r" })
    }
    fn sp(v: &str) -> serde_json::Value {
        serde_json::json!({ "min": v, "source": "stated", "run": "r" })
    }

    #[test]
    fn rate_limited_work_fits_a_task_with_jitter_window_minus_cost() {
        let h = terms(serde_json::json!({
            "middleware_threads": { "cost": t("200us"), "window": sp("10ms"), "above": "all" }
        }))
        .unwrap();
        let w = h.middleware_threads.unwrap();
        assert_eq!(w.above(), &Above::All);
        assert_eq!(
            w.as_task(),
            (
                Duration::from_micros(200),
                Duration::from_micros(10_000),
                Some(Duration::from_micros(9_800))
            )
        );
        let s = terms(serde_json::json!({
            "parameter_services": { "cost": t("100us"), "min_interarrival": sp("100ms"), "above": 3 }
        }))
        .unwrap()
        .parameter_services
        .unwrap();
        assert_eq!(s.above(), &Above::Level("3".into()));
        assert_eq!(s.as_task().2, None, "an absent jitter is missing, not 0");
        let both = serde_json::from_value::<HostTerms>(serde_json::json!({
            "middleware_threads": { "cost": t("1us"), "window": sp("1ms"), "min_interarrival": sp("1ms"), "above": "all" }
        }))
        .unwrap_err()
        .to_string();
        assert!(both.contains("one form, not both"), "{both}");
    }

    #[test]
    fn included_in_names_a_stated_term_of_the_same_target_without_a_cycle() {
        let inc = |to: &str| serde_json::json!({ "included_in": to, "run": "why" });
        terms(serde_json::json!({
            "kernel_release_latency": t("80us"),
            "overheads": { "context_switch": inc("kernel_release_latency"),
                           "scheduling": inc("overheads.context_switch"),
                           "release": inc("M.ovh.scheduling") }
        }))
        .unwrap();
        let e = terms(serde_json::json!({
            "overheads": { "context_switch": inc("kernel_release_latency") }
        }))
        .unwrap_err();
        assert!(e.contains("does not state") && e.contains("missing"), "{e}");
        let e = terms(serde_json::json!({
            "overheads": { "context_switch": inc("scheduling"), "scheduling": inc("context_switch") }
        }))
        .unwrap_err();
        assert!(e.contains("cycle"), "{e}");
        let e = terms(serde_json::json!({
            "overheads": { "context_switch": inc("context_switch") }
        }))
        .unwrap_err();
        assert!(e.contains("cycle"), "{e}");
        let e = terms(serde_json::json!({
            "overheads": { "context_switch": inc("links") }
        }))
        .unwrap_err();
        assert!(e.contains("no term"), "{e}");
        let e = serde_json::from_value::<HostTerms>(serde_json::json!({
            "overheads": { "context_switch": { "included_in": "kernel_blocking" } }
        }))
        .unwrap_err()
        .to_string();
        assert!(e.contains("states `run`"), "{e}");
    }

    /// `interrupts[].ceiling` (v0.3.72): the three forms of an arrival
    /// ceiling, absent when unstated, and a bad value refused.
    #[test]
    fn an_interrupt_states_its_ceiling() {
        use crate::types::{ArrivalCeiling, BeyondCurve};
        let row = |ceiling: Option<serde_json::Value>| {
            let mut r = serde_json::json!({ "name": "a",
                "handler": { "max": "1us", "source": "stated", "run": "r" },
                "min_interarrival": { "min": "1ms", "source": "stated", "run": "r" } });
            if let Some(c) = ceiling {
                r["ceiling"] = c;
            }
            serde_json::from_value::<HostTerms>(serde_json::json!({ "interrupts": [r] }))
                .map(|h| h.interrupts[0].ceiling)
                .map_err(|e| e.to_string())
        };
        assert_eq!(row(None).unwrap(), None);
        assert_eq!(
            row(Some("monitor".into())).unwrap(),
            Some(ArrivalCeiling::Monitor)
        );
        assert_eq!(
            row(Some(serde_json::json!({ "enforce": "defer" }))).unwrap(),
            Some(ArrivalCeiling::Enforce(BeyondCurve::Defer))
        );
        assert_eq!(
            row(Some(serde_json::json!({ "enforce": "drop" }))).unwrap(),
            Some(ArrivalCeiling::Enforce(BeyondCurve::Drop))
        );
        for bad in [
            serde_json::json!("throttle"),
            serde_json::json!({ "enforce": "queue" }),
            serde_json::json!({ "enforce": "drop", "depth": 3 }),
            serde_json::json!(3),
        ] {
            assert!(row(Some(bad.clone())).is_err(), "{bad}");
        }
    }

    #[test]
    fn interrupt_names_are_unique() {
        let row =
            serde_json::json!({ "name": "a", "handler": t("1us"), "min_interarrival": sp("1ms") });
        let e = terms(serde_json::json!({ "interrupts": [row.clone(), row] })).unwrap_err();
        assert!(e.contains("two interrupt rows"), "{e}");
    }

    #[test]
    fn requires_reads_each_premise() {
        let r: RequiresSection = serde_json::from_value(serde_json::json!({
            "host": { "cores": "host", "rt_cores": [2, 3], "priority_levels": 99,
                      "tick_us": 1000, "preemptive": true,
                      "capabilities": { "budgets": true },
                      "linux": { "kernel": ">= 6.12", "preempt_rt": true, "governor": "performance",
                                 "memlock": "unlimited", "swap": "off",
                                 "interrupts_off_rt_cores": true,
                                 "rt_throttle": { "runtime": "950ms", "period": "1s" } } },
            "board": { "cores": 2, "tick_us": "none" }
        }))
        .unwrap();
        let h = r.get("host").unwrap();
        assert_eq!(h.cores, Some(Cores::Host));
        assert_eq!(h.tick_us, Some(Tick::Period(Duration::from_micros(1000))));
        let l = h.linux.as_ref().unwrap();
        assert_eq!(l.kernel.as_ref().unwrap().admits("6.12.8-rt5"), Some(true));
        assert_eq!(
            l.kernel.as_ref().unwrap().admits("5.15.148-tegra"),
            Some(false)
        );
        assert_eq!(r.get("board").unwrap().tick_us, Some(Tick::None));
        for (bad, why) in [
            (serde_json::json!({ "links": {} }), "reserved"),
            (
                serde_json::json!({ "host": { "corse": 2 } }),
                "unknown field",
            ),
            (
                serde_json::json!({ "host": { "linux": { "kernel": "latest" } } }),
                "kernel",
            ),
            (
                serde_json::json!({ "host": { "rt_cores": [1, 1] } }),
                "twice",
            ),
            (serde_json::json!({ "host": { "tick_us": 0 } }), "none"),
        ] {
            let e = serde_json::from_value::<RequiresSection>(bad)
                .unwrap_err()
                .to_string();
            assert!(e.contains(why), "{why}: {e}");
        }
    }

    /// The field table documents exactly the keys these types read: every
    /// key a fully stated value serializes is a row of its context, and
    /// every row of a platform context is such a key.
    #[test]
    fn the_field_table_and_the_types_name_the_same_keys() {
        use crate::field_table::{Context, FIELDS, allowed};
        use serde_json::{Value, json};
        let term = json!({ "max": "2us", "min": "1us", "source": "measured", "n": 3, "run": "r",
            "conditions": { "runner": "a", "commit": "b", "build": "c", "load": "d",
                            "kernel": "e", "cpu": "f", "clock_hz": 1 } });
        let req: RequiresSection = serde_json::from_value(json!({ "host": {
            "cores": 2, "rt_cores": [1], "priority_levels": 9, "tick_us": 1000, "preemptive": true,
            "capabilities": { "budgets": true, "sporadic_server": true, "arrival_waits_pass": false },
            "linux": { "kernel": ">= 6", "preempt_rt": true, "governor": "performance",
                       "memlock": 1, "swap": "off", "interrupts_off_rt_cores": true,
                       "rt_throttle": { "runtime": "1ms", "period": "2ms" } } } }))
        .unwrap();
        let ovh: serde_json::Map<String, Value> = [
            "release",
            "scheduling",
            "context_switch",
            "tick_handler",
            "interrupt",
            "ipi",
            "crpd",
            "monitor_check",
            "pass_chores",
            "idle_poll",
        ]
        .iter()
        .map(|k| (k.to_string(), term.clone()))
        .collect();
        let sp = json!({ "max": "9ms", "min": "8ms", "source": "stated", "run": "r" });
        let h = terms(json!({
            "kernel_release_latency": term, "kernel_blocking": term, "interrupts_off_max": term,
            "middleware_locks": term, "dispatch_lag": term,
            "middleware_transport": { "max_message": "38B", "max_rate": "50Hz",
                                      "source": "measured", "n": 3, "run": "r" },
            "interrupts": [{ "name": "a", "handler": term, "min_interarrival": sp,
                             "ceiling": "monitor", "cpus": [0, 1], "response": term }],
            "middleware_threads": { "cost": term, "min_interarrival": sp, "jitter": term, "above": "all" },
            "parameter_services": { "cost": term, "window": sp, "above": "own" },
            "overheads": Value::Object(ovh),
            "reservation_partition": { "cores": 2 },
            "supply": { "l": { "budget": term, "period": sp } },
            "clock_offset": { "lan": term },
            "middleware_tasks": { "rmw_cyclonedds_cpp": {
                "recv_unicast": { "match": { "comm": "recvUC" }, "count": 1, "unit": "receive",
                    "cost": term,
                    "releases": { "per_message": true, "extra": { "period": sp, "jitter": term } } },
                "events": { "match": { "comm": "tev" }, "count": 1, "unit": "timer",
                    "cost": term, "releases": { "period": sp, "jitter": term } } } },
            "middleware_lock_sites": { "rmw_cyclonedds_cpp": {
                "protocol": { "value": "plain", "by": "stock" }, "nested": false,
                "build": { "version": "0.10.5", "hash": "h" },
                "locks": { "libddsc.so+0x1": { "takers": { "executor": { "section": term } } } } } }
        }))
        .unwrap();
        let r = serde_json::to_value(&req).unwrap();
        let m = serde_json::to_value(&h).unwrap();
        let keys =
            |v: &Value| -> BTreeSet<String> { v.as_object().unwrap().keys().cloned().collect() };
        let task = &m["middleware_tasks"]["rmw_cyclonedds_cpp"];
        let mut releases = keys(&task["recv_unicast"]["releases"]);
        releases.extend(keys(&task["events"]["releases"]));
        let mut sporadic = keys(&m["middleware_threads"]);
        sporadic.extend(keys(&m["parameter_services"]));
        let mut termkeys = keys(&m["kernel_blocking"]);
        // `configured` excludes `n`, and `included_in` is the overhead form:
        // read each from a value of its own.
        let configured: Term = serde_json::from_value(
            json!({ "max": "1us", "source": "stated", "configured": "TSN schedule" }),
        )
        .unwrap();
        termkeys.extend(keys(&serde_json::to_value(&configured).unwrap()));
        let included: Overhead =
            serde_json::from_value(json!({ "included_in": "kernel_blocking", "run": "r" }))
                .unwrap();
        termkeys.extend(keys(&serde_json::to_value(&included).unwrap()));
        let typed: Vec<(Context, BTreeSet<String>)> = vec![
            (Context::HostRequires, keys(&r["host"])),
            (Context::HostCapabilities, keys(&r["host"]["capabilities"])),
            (Context::HostLinux, keys(&r["host"]["linux"])),
            (
                Context::RtThrottle,
                keys(&r["host"]["linux"]["rt_throttle"]),
            ),
            (Context::HostMeasured, keys(&m)),
            (Context::HostTerm, termkeys),
            (
                Context::HostConditions,
                keys(&m["kernel_blocking"]["conditions"]),
            ),
            (Context::HostInterrupt, keys(&m["interrupts"][0])),
            (Context::HostWork, sporadic),
            (Context::HostOverheads, keys(&m["overheads"])),
            (Context::HostPartition, keys(&m["reservation_partition"])),
            (Context::HostSupply, keys(&m["supply"]["l"])),
            (Context::HostTransport, keys(&m["middleware_transport"])),
            (Context::HostMiddlewareTask, keys(&task["recv_unicast"])),
            (Context::HostTaskMatch, keys(&task["recv_unicast"]["match"])),
            (Context::HostTaskReleases, releases),
            (
                Context::HostTaskExtra,
                keys(&task["recv_unicast"]["releases"]["extra"]),
            ),
            // Read by the realization parser, whose unknown-key check takes
            // its keys from these rows; realization.rs tests the values.
            (
                Context::RealizationMiddleware,
                ["transport".to_string()].into_iter().collect(),
            ),
        ];
        let mut covered = BTreeSet::new();
        for (ctx, want) in typed {
            let rows: BTreeSet<String> = allowed(ctx).map(|f| f.key.to_string()).collect();
            assert_eq!(rows, want, "{}", ctx.label());
            covered.insert(ctx);
        }
        for f in FIELDS.iter().filter(|f| f.context.is_platform()) {
            assert!(
                covered.contains(&f.context),
                "{} is not checked",
                f.context.label()
            );
        }
    }

    #[test]
    fn version_ranges() {
        let r: VersionRange = "5.15.148".parse().unwrap();
        assert_eq!(r.op, VersionOp::Eq);
        assert_eq!(r.admits("5.15.148-tegra"), Some(true));
        assert_eq!(r.admits("5.15.149"), Some(false));
        assert_eq!(
            "< 6".parse::<VersionRange>().unwrap().admits("5.19"),
            Some(true)
        );
        assert!(">= 6.x".parse::<VersionRange>().is_err());
        assert!(">= 6.1.2.3".parse::<VersionRange>().is_err());
    }
}
