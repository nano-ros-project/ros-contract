//! Which keys each format admits and requires, and the shape refusals of
//! the checker's decoder (`proofs/RtaCheck.lean`), mirrored.
//!
//! Two modes. [`Mode::Read`] refuses exactly what the decoder refuses for
//! a line's shape. [`Mode::Write`] also refuses a key the format document
//! does not define for the case's format where the decoder merely ignores
//! it (for example `irq` in format 9), so that nothing is written that
//! the document does not define.
//!
//! Not mirrored: refusals that need the checker's arithmetic. The decoder
//! refuses a `set_late` task whose lateness, iterated over the more urgent
//! tasks, reaches the period or is not covered by its jitter
//! (`Check.SetLate.setLateOk`); that is a computation, not a shape, and
//! stays with the checker.

use std::collections::HashSet;

use crate::{error::Refusal, format::*};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Read,
    Write,
}

type R = Result<(), Refusal>;

fn refuse(path: impl Into<String>, reason: impl Into<String>) -> R {
    Err(Refusal::new(path, reason))
}

fn idx(n: usize) -> u64 {
    n as u64
}

fn non_empty(path: &str, s: &str) -> R {
    if s.is_empty() {
        return refuse(path, "empty");
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// One core: formats 1 to 5 and 8.

/// A claim of a core, as the core rules read it.
pub(crate) struct ClaimView<'a> {
    pub task: u64,
    pub twca: Option<&'a TwcaBlock>,
}

pub(crate) struct CoreView<'a> {
    pub format: u64,
    pub facts: &'a CoreFacts,
    pub check: Check,
    pub r_ends: Option<REnds>,
    pub claims: Vec<ClaimView<'a>>,
}

impl<'a> CoreView<'a> {
    pub fn of_core(c: &'a CoreCase) -> Self {
        CoreView {
            format: c.format,
            facts: &c.facts,
            check: c.check,
            r_ends: c.r_ends,
            claims: c
                .claims
                .iter()
                .map(|k| ClaimView {
                    task: k.task,
                    twca: None,
                })
                .collect(),
        }
    }

    pub fn of_twca(c: &'a TwcaCase) -> Self {
        CoreView {
            format: c.format,
            facts: &c.facts,
            check: c.check,
            r_ends: c.r_ends,
            claims: c
                .claims
                .iter()
                .map(|k| ClaimView {
                    task: k.task,
                    twca: k.twca.as_ref(),
                })
                .collect(),
        }
    }
}

/// A core case. `in_system` is true for a case of a format 6, 7, 10 or 13
/// system. `p` prefixes every path (`cases[1].`).
pub(crate) fn core(v: &CoreView<'_>, in_system: bool, p: &str) -> R {
    let fmt = v.format;
    if ![1, 2, 3, 4, 5, 8, 23].contains(&fmt) {
        return refuse(
            format!("{p}format"),
            format!("{fmt} is not a format of one core (1 to 5, 8 or 23)"),
        );
    }
    if in_system && fmt != 5 {
        return refuse(
            format!("{p}format"),
            format!("a case of a system is format 5, not {fmt}"),
        );
    }
    let f = v.facts;
    let n = idx(f.tasks.len());

    // Format 2 lists the tail cost per level; format 4 per task.
    if let Some(tc) = &f.tail_cost {
        let q = format!("{p}facts.tail_cost");
        if fmt == 1 {
            return refuse(q, "format 1 has no tail cost; state format 2");
        }
        match tc {
            TailCosts::PerLevel(v) if fmt < 4 => {
                let mut seen = HashSet::new();
                for (x, e) in v.iter().enumerate() {
                    if !seen.insert(e.level) {
                        return refuse(
                            format!("{q}[{x}].level"),
                            format!("level {} already has a tail cost", e.level),
                        );
                    }
                }
            }
            TailCosts::PerLevel(v) if !v.is_empty() => {
                return refuse(
                    format!("{q}[0].level"),
                    "format 4 states each task's tail, as \"task\"",
                );
            }
            TailCosts::PerLevel(_) => {}
            TailCosts::PerTask(v) if fmt >= 4 => {
                let mut seen = HashSet::new();
                for (x, e) in v.iter().enumerate() {
                    if e.task >= n {
                        return refuse(
                            format!("{q}[{x}].task"),
                            format!("{} is not < {n}", e.task),
                        );
                    }
                    if !seen.insert(e.task) {
                        return refuse(
                            format!("{q}[{x}].task"),
                            format!("task {} already has a tail cost", e.task),
                        );
                    }
                }
            }
            TailCosts::PerTask(_) => {
                return refuse(
                    format!("{q}[0].level"),
                    format!("format {fmt} states the tail cost per level, as \"level\""),
                );
            }
        }
    }

    for (m, t) in f.tasks.iter().enumerate() {
        let q = format!("{p}facts.tasks[{m}].");
        if let Some(rel) = t.releases {
            if fmt < 5 {
                return refuse(
                    format!("{q}releases"),
                    "formats 1 to 4 have no releases; state format 5",
                );
            }
            if rel == Releases::Stream && !in_system {
                return refuse(
                    format!("{q}releases"),
                    "\"stream\" is read only in a system (format 6)",
                );
            }
        }
        if t.set_late.is_some() {
            if fmt < 5 {
                return refuse(format!("{q}set_late"), "read from format 5");
            }
            for (i, o) in f.tasks.iter().enumerate() {
                if o.level < t.level && o.bursts == Some(true) {
                    return refuse(
                        format!("{q}set_late.section"),
                        format!(
                            "more urgent task {i} bursts, so its arrivals in a window are not stated"
                        ),
                    );
                }
            }
        }
    }

    if let Some(s) = &f.slot
        && idx(s.len()) != n
    {
        return refuse(
            format!("{p}facts.slot"),
            format!("{} entries for {n} tasks", s.len()),
        );
    }

    if let Some(lf) = &f.lock_facts {
        if fmt < 3 {
            return refuse(
                format!("{p}facts.lock_facts"),
                "formats 1 and 2 have no lock facts; state format 3",
            );
        }
        for (x, l) in lf.iter().enumerate() {
            for (y, k) in l.takers.iter().enumerate() {
                if k.task >= n {
                    return refuse(
                        format!("{p}facts.lock_facts[{x}].takers[{y}].task"),
                        format!("{} is not < {n}", k.task),
                    );
                }
            }
        }
        if f.locks == Some(false) && !lf.is_empty() {
            return refuse(
                format!("{p}facts.lock_facts"),
                "listed while \"locks\" is false; a core that shares no lock has no lock facts",
            );
        }
    }
    if f.nested.is_some() && fmt < 3 {
        return refuse(
            format!("{p}facts.nested"),
            "formats 1 and 2 have no lock facts; state format 3",
        );
    }

    if let Some(tl) = &f.tail_lock {
        if fmt < 4 {
            return refuse(
                format!("{p}facts.tail_lock"),
                "formats 1 to 3 have no tail lock; state format 4",
            );
        }
        let nl = f.lock_facts.as_ref().map_or(0, Vec::len);
        if tl.lock >= idx(nl) {
            return refuse(
                format!("{p}facts.tail_lock.lock"),
                format!("{} is not < {nl}, the number of lock_facts", tl.lock),
            );
        }
    }

    match (v.r_ends, fmt >= 4) {
        (None, true) => return refuse(format!("{p}r_ends"), "missing"),
        (Some(_), false) => {
            return refuse(
                format!("{p}r_ends"),
                "formats 1 to 3 have no r_ends; state format 4",
            );
        }
        _ => {}
    }

    let mut claimed = HashSet::new();
    for (k, c) in v.claims.iter().enumerate() {
        let q = format!("{p}claims[{k}].");
        if c.task >= n {
            return refuse(format!("{q}task"), format!("{} is not < {n}", c.task));
        }
        if !claimed.insert(c.task) {
            return refuse(
                format!("{q}task"),
                format!("task {} already has a claim", c.task),
            );
        }
        if let Some(b) = c.twca {
            if fmt != 8 {
                return refuse(
                    format!("{q}twca"),
                    format!("format {fmt} has no twca block; state format 8"),
                );
            }
            twca(b, n, &format!("{q}twca."))?;
        }
    }
    // Format 23: every budget stated enforced, judged by `answer` to the
    // tail only (`answerTaskTailRel_budget_sound`).
    if let Some(e) = f.budget_enforced {
        if fmt != 23 {
            return refuse(
                format!("{p}facts.budget_enforced"),
                format!("format {fmt} has no budget enforcement; state format 23"),
            );
        }
        if e && (v.check == Check::AnswerAll || v.r_ends == Some(REnds::Callback)) {
            return refuse(
                format!("{p}facts.budget_enforced"),
                "judged with check \"answer\" and r_ends \"tail\" only",
            );
        }
    }
    if v.check == Check::AnswerAll {
        for m in 0..n {
            if !claimed.contains(&m) {
                return refuse(
                    format!("{p}claims"),
                    format!("answerAll needs a claim for every task, and task {m} has none"),
                );
            }
        }
    }
    Ok(())
}

fn twca(b: &TwcaBlock, n: u64, p: &str) -> R {
    for &o in &b.over {
        if o >= n {
            return refuse(format!("{p}over"), format!("task {o} is not < {n}"));
        }
    }
    if let Some(os) = &b.omega {
        let mut seen = HashSet::new();
        for (k, o) in os.iter().enumerate() {
            let q = format!("{p}omega[{k}].");
            if !b.over.contains(&o.task) {
                return refuse(
                    format!("{q}task"),
                    format!("{} is not an overload task", o.task),
                );
            }
            if !seen.insert(o.task) {
                return refuse(
                    format!("{q}task"),
                    format!("{} already has an omega", o.task),
                );
            }
            if o.k == 0 {
                return refuse(format!("{q}K"), "must be at least 1");
            }
        }
    }
    if idx(b.y.len()) != n {
        return refuse(
            format!("{p}y"),
            format!("{} entries, not one per task ({n})", b.y.len()),
        );
    }
    Ok(())
}

/// The scope of format 21's stream trees. Runs after the streams are read,
/// so every stream's ends are in range and each consumer has one stream.
fn tree_rules(s: &SystemCase, trees: &[Tree]) -> R {
    let mut in_tree: HashSet<TaskRef> = HashSet::new();
    let mut listed: HashSet<u64> = HashSet::new();
    for (i, t) in trees.iter().enumerate() {
        let p = format!("trees[{i}].");
        let Some(case) = usize::try_from(t.root.case)
            .ok()
            .and_then(|c| s.cases.get(c))
        else {
            return refuse(
                format!("{p}root.case"),
                format!("{} is not < {}", t.root.case, s.cases.len()),
            );
        };
        let Some(root) = usize::try_from(t.root.task)
            .ok()
            .and_then(|m| case.facts.tasks.get(m))
        else {
            return refuse(
                format!("{p}root.task"),
                format!("{} is not < {}", t.root.task, case.facts.tasks.len()),
            );
        };
        if root.releases != Some(Releases::Proved) {
            return refuse(format!("{p}root"), "a tree's root is stated \"proved\"");
        }
        if !t.one_message_per_job {
            return refuse(
                format!("{p}one_message_per_job"),
                "a tree states one_message_per_job: true",
            );
        }
        // Members, in the order the streams connect them to the root.
        let mut members = vec![t.root];
        let mut pending: Vec<u64> = Vec::new();
        for (j, &k) in t.streams.iter().enumerate() {
            let Some(st) = usize::try_from(k).ok().and_then(|k| s.streams.get(k)) else {
                return refuse(
                    format!("{p}streams[{j}]"),
                    format!("{k} is not < {}", s.streams.len()),
                );
            };
            if !listed.insert(k) {
                return refuse(
                    format!("{p}streams[{j}]"),
                    format!("stream {k} is in two trees, or twice in one"),
                );
            }
            if st.consumer.case != t.root.case || st.producer.case != t.root.case {
                return refuse(
                    format!("{p}streams[{j}]"),
                    format!(
                        "stream {k} leaves case {}: a tree is on one core",
                        t.root.case
                    ),
                );
            }
            pending.push(k);
        }
        // Connect from the root: a stream joins once its producer is a member.
        loop {
            let before = pending.len();
            pending.retain(|&k| {
                let st = &s.streams[k as usize];
                if members.contains(&st.producer) {
                    members.push(st.consumer);
                    false
                } else {
                    true
                }
            });
            if pending.is_empty() || pending.len() == before {
                break;
            }
        }
        if let Some(&k) = pending.first() {
            return refuse(
                format!("{p}streams"),
                format!(
                    "stream {k}'s producer is not the root or a member reached from it (a tree is connected from its root, without cycles)"
                ),
            );
        }
        if members[1..].contains(&t.root) {
            return refuse(format!("{p}streams"), "a stream into the root is a cycle");
        }
        for m in &members {
            if !in_tree.insert(*m) {
                return refuse(
                    format!("{p}streams"),
                    format!("case {} task {} is a member of two trees", m.case, m.task),
                );
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// A system: formats 6, 7, 10, 13 and 18 to 22.

pub(crate) fn system(s: &SystemCase) -> R {
    let fmt = s.format;
    if ![6, 7, 10, 13, 18, 19, 20, 21, 22].contains(&fmt) {
        return refuse(
            "format",
            format!("a system is format 6, 7, 10, 13, 18, 19, 20, 21 or 22, not {fmt}"),
        );
    }
    // Formats 19, 20 and 22 read sampled hops; 18 to 20 and 22 read entries.
    let sampled = matches!(fmt, 19 | 20 | 22);
    let entries = matches!(fmt, 18..=20 | 22);
    for (c, case) in s.cases.iter().enumerate() {
        core(&CoreView::of_core(case), true, &format!("cases[{c}]."))?;
    }
    let mut consumers = HashSet::new();
    for (k, st) in s.streams.iter().enumerate() {
        let p = format!("streams[{k}].");
        for (key, end) in [("consumer", st.consumer), ("producer", st.producer)] {
            let q = format!("{p}{key}.");
            let Some(case) = usize::try_from(end.case).ok().and_then(|c| s.cases.get(c)) else {
                return refuse(
                    format!("{q}case"),
                    format!("{} is not < {}", end.case, s.cases.len()),
                );
            };
            if end.task >= idx(case.facts.tasks.len()) {
                return refuse(
                    format!("{q}task"),
                    format!("{} is not < {}", end.task, case.facts.tasks.len()),
                );
            }
        }
        let consumer = &s.cases[st.consumer.case as usize].facts.tasks[st.consumer.task as usize];
        if consumer.releases != Some(Releases::Stream) {
            return refuse(
                format!("{p}consumer"),
                format!(
                    "task {} of case {} is not stated \"stream\"",
                    st.consumer.task, st.consumer.case
                ),
            );
        }
        if !consumers.insert(st.consumer) {
            return refuse(
                format!("{p}consumer"),
                format!(
                    "case {} task {} already has a stream",
                    st.consumer.case, st.consumer.task
                ),
            );
        }
    }
    for (c, case) in s.cases.iter().enumerate() {
        for (m, t) in case.facts.tasks.iter().enumerate() {
            if t.timer.is_some() && !sampled {
                return refuse(
                    format!("cases[{c}].facts.tasks[{m}].timer."),
                    ": read only in formats 19, 20 and 22",
                );
            }
        }
    }
    if let Some(cl) = &s.cache_streams {
        if !sampled {
            return refuse("cache_streams", "read only in formats 19, 20 and 22");
        }
        let mut eps: Vec<(TaskRef, &str)> = Vec::new();
        for (k, st) in cl.iter().enumerate() {
            let p = format!("cache_streams[{k}].");
            for (key, end) in [("consumer", st.consumer), ("producer", st.producer)] {
                let q = format!("{p}{key}.");
                let Some(case) = usize::try_from(end.case).ok().and_then(|c| s.cases.get(c)) else {
                    return refuse(
                        format!("{q}case"),
                        format!("{} is not < {}", end.case, s.cases.len()),
                    );
                };
                if end.task >= idx(case.facts.tasks.len()) {
                    return refuse(
                        format!("{q}task"),
                        format!("{} is not < {}", end.task, case.facts.tasks.len()),
                    );
                }
            }
            non_empty(&format!("{p}endpoint"), &st.endpoint)?;
            if eps.contains(&(st.consumer, st.endpoint.as_str())) {
                return refuse(
                    format!("{p}endpoint"),
                    format!(
                        "case {} task {} already reads {} from a cache stream; a cache has one writer",
                        st.consumer.case, st.consumer.task, st.endpoint
                    ),
                );
            }
            eps.push((st.consumer, st.endpoint.as_str()));
        }
    }
    if let Some(kl) = &s.curve_streams {
        if fmt != 22 {
            return refuse("curve_streams", "read only in format 22");
        }
        for (k, st) in kl.iter().enumerate() {
            let p = format!("curve_streams[{k}].");
            for (key, end) in [("consumer", st.consumer), ("producer", st.producer)] {
                let q = format!("{p}{key}.");
                let Some(case) = usize::try_from(end.case).ok().and_then(|c| s.cases.get(c)) else {
                    return refuse(
                        format!("{q}case"),
                        format!("{} is not < {}", end.case, s.cases.len()),
                    );
                };
                if end.task >= idx(case.facts.tasks.len()) {
                    return refuse(
                        format!("{q}task"),
                        format!("{} is not < {}", end.task, case.facts.tasks.len()),
                    );
                }
            }
        }
    }
    if let Some(trees) = &s.trees {
        if fmt != 21 {
            return refuse("trees", "read only in format 21");
        }
        tree_rules(s, trees)?;
    }
    if s.routes.is_some() && !(fmt == 7 || fmt == 10 || entries) {
        return refuse(
            "routes",
            format!("format {fmt} has no routes; state format 7"),
        );
    }
    for (k, r) in s.routes.iter().flatten().enumerate() {
        if r.entry.is_some() && !entries {
            return refuse(
                format!("routes[{k}].entry"),
                "read only in formats 18 to 20 and 22",
            );
        }
        if r.hops.is_some() && !sampled {
            return refuse(
                format!("routes[{k}].hops"),
                "read only in formats 19, 20 and 22",
            );
        }
        for (x, h) in r.hops.iter().flatten().enumerate() {
            if matches!(h, Hop::Curve(_)) && fmt != 22 {
                return refuse(
                    format!("routes[{k}].hops[{x}].curve"),
                    "read only in format 22",
                );
            }
        }
        if r.silence.is_some() {
            if fmt != 20 && fmt != 22 {
                return refuse(
                    format!("routes[{k}].silence"),
                    "read only in formats 20 and 22",
                );
            }
            if r.entry.is_some() {
                return refuse(
                    format!("routes[{k}].silence"),
                    "a route starts at a silence or at an entry, not both",
                );
            }
        }
    }
    if let Some(chains) = &s.chains {
        if fmt != 10 && !entries {
            return refuse(
                "chains",
                format!("format {fmt} has no chains; state format 10"),
            );
        }
        for (k, ch) in chains.iter().enumerate() {
            let p = format!("chains[{k}].");
            if ch.entry.is_some() && !entries {
                return refuse(format!("{p}entry"), "read only in formats 18 to 20 and 22");
            }
            if ch.legs.len() % 2 != 1 {
                return refuse(
                    format!("{p}legs"),
                    "routes and external legs alternate, starting and ending with a route",
                );
            }
            for (x, leg) in ch.legs.iter().enumerate() {
                match (x % 2, leg) {
                    (0, Leg::Route(_)) | (1, Leg::External(_)) => {}
                    (0, _) => return refuse(format!("{p}legs[{x}].route"), "missing"),
                    _ => return refuse(format!("{p}legs[{x}].external"), "missing"),
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// A cluster: formats 9, 12, 15, 16 and 17.

pub(crate) fn cluster(c: &ClusterCase, mode: Mode) -> R {
    let fmt = c.format;
    if ![9, 12, 15, 16, 17].contains(&fmt) {
        return refuse(
            "format",
            format!("a cluster is format 9, 12, 15, 16 or 17, not {fmt}"),
        );
    }
    let irq_fmt = fmt != 9;
    let np_fmt = fmt == 15 || fmt == 16 || fmt == 17;
    let strict = mode == Mode::Write;
    let cl = &c.facts.cluster;
    let p = "facts.cluster.";
    if cl.cpus == 0 {
        return refuse(format!("{p}cpus"), "must be at least 1");
    }

    // Locks, formats 15 to 17. The decoder ignores `locks` in formats 9
    // and 12; the document does not define it there.
    let mut names: Vec<&str> = Vec::new();
    let mut susp: Vec<&str> = Vec::new();
    let mut pi: Vec<&str> = Vec::new();
    if let Some(locks) = &cl.locks {
        if !np_fmt && strict {
            return refuse(
                format!("{p}locks"),
                "locks are read only in formats 15 to 17",
            );
        }
        if np_fmt {
            for (k, l) in locks.iter().enumerate() {
                let q = format!("{p}locks[{k}].");
                non_empty(&format!("{q}name"), &l.name)?;
                if names.contains(&l.name.as_str()) {
                    return refuse(format!("{q}name"), format!("{} is stated twice", l.name));
                }
                match l.protocol {
                    ClusterLockProtocol::FifoSpin => {
                        if strict && l.implementation.is_some() {
                            return refuse(
                                format!("{q}implementation"),
                                "stated only for a fifo_suspend or pi lock",
                            );
                        }
                    }
                    ClusterLockProtocol::FifoSuspend => {
                        if fmt != 16 && fmt != 17 {
                            return refuse(
                                format!("{q}protocol"),
                                "fifo_suspend is read only in formats 16 and 17",
                            );
                        }
                        match &l.implementation {
                            None => return refuse(format!("{q}implementation"), "missing"),
                            Some(i) => non_empty(&format!("{q}implementation"), i)?,
                        }
                        susp.push(&l.name);
                    }
                    ClusterLockProtocol::Pi => {
                        if fmt != 17 {
                            return refuse(format!("{q}protocol"), "pi is read only in format 17");
                        }
                        match &l.implementation {
                            None => return refuse(format!("{q}implementation"), "missing"),
                            Some(i) => {
                                non_empty(&format!("{q}implementation"), i)?;
                                if i.to_lowercase().contains("k_mutex") {
                                    return refuse(
                                        format!("{q}implementation"),
                                        format!(
                                            "{i} is refused; Zephyr's k_mutex is not analysed until its wait-queue order is confirmed from source at the pinned version"
                                        ),
                                    );
                                }
                            }
                        }
                        pi.push(&l.name);
                    }
                }
                names.push(&l.name);
            }
        }
    }
    if !pi.is_empty() && !susp.is_empty() {
        return refuse(
            format!("{p}locks"),
            "a pi lock and a fifo_suspend lock in one cluster are not analysed together",
        );
    }
    if idx(susp.len()) > cl.cpus {
        return refuse(
            format!("{p}locks"),
            format!(
                "{} fifo_suspend locks on {} CPUs; more locks than CPUs is not analysed yet",
                susp.len(),
                cl.cpus
            ),
        );
    }

    let n = idx(c.facts.tasks.len());
    for (m, t) in c.facts.tasks.iter().enumerate() {
        let q = format!("facts.tasks[{m}].");
        if !np_fmt {
            if t.np.is_some() || t.requests.is_some() || t.nests.is_some() {
                return refuse(
                    format!("{q}np"),
                    "np, requests and nests are read only in formats 15 to 17",
                );
            }
            continue;
        }
        if let Some(rs) = &t.requests {
            if !rs.is_empty() && t.nests != Some(false) {
                return refuse(
                    format!("{q}nests"),
                    "a task with lock requests must state nests: false (a nested request is refused)",
                );
            }
            for (k, r) in rs.iter().enumerate() {
                if !names.contains(&r.lock.as_str()) {
                    return refuse(
                        format!("{q}requests[{k}].lock"),
                        format!("{} is not in facts.cluster.locks", r.lock),
                    );
                }
            }
        }
    }

    let mut claimed = HashSet::new();
    let mut migrations = false;
    for (k, cl) in c.claims.iter().enumerate() {
        let q = format!("claims[{k}].");
        if cl.task >= n {
            return refuse(format!("{q}task"), format!("{} is not < {n}", cl.task));
        }
        if !claimed.insert(cl.task) {
            return refuse(
                format!("{q}task"),
                format!("task {} already has a claim", cl.task),
            );
        }
        migrations |= cl.migrations.is_some();
    }

    match &cl.irq {
        None if irq_fmt => return refuse(format!("{p}irq"), "missing"),
        Some(_) if !irq_fmt && strict => {
            return refuse(
                format!("{p}irq"),
                "interrupt sources are read from format 12",
            );
        }
        Some(srcs) if irq_fmt => {
            for (k, s) in srcs.iter().enumerate() {
                let q = format!("{p}irq[{k}].");
                non_empty(&format!("{q}name"), &s.name)?;
                if s.period == 0 {
                    return refuse(format!("{q}period"), "must be positive");
                }
                if s.cost > s.period {
                    return refuse(format!("{q}cost"), "above the period");
                }
                if s.cost > s.r {
                    return refuse(format!("{q}R"), "below the cost");
                }
                for &cpu in s.cpus.iter().flatten() {
                    if cpu >= cl.cpus {
                        return refuse(format!("{q}cpus"), format!("{cpu} is not < {}", cl.cpus));
                    }
                }
            }
        }
        _ => {}
    }

    let no_mid = cl.no_midrun_migration;
    if no_mid.is_some() && !irq_fmt && strict {
        return refuse(format!("{p}no_midrun_migration"), "read from format 12");
    }
    if cl.moves_on_events == Some(true) && no_mid != Some(true) {
        return refuse(
            format!("{p}moves_on_events"),
            "needs no_midrun_migration: true",
        );
    }
    if cl.moves_on_events.is_some() && !irq_fmt {
        return refuse(format!("{p}moves_on_events"), "read only in format 12");
    }
    if migrations {
        if !irq_fmt {
            return refuse("claims", "migrations is read only in formats 12 and 15");
        }
        if no_mid != Some(true) {
            return refuse(
                format!("{p}no_midrun_migration"),
                "a claim states migrations, so it must be true",
            );
        }
    }
    if let Some(r) = cl.hold_resumes_on_event {
        if !np_fmt {
            return refuse(
                format!("{p}hold_resumes_on_event"),
                "read only in formats 15 to 17",
            );
        }
        if r && !susp.is_empty() {
            return refuse(
                format!("{p}hold_resumes_on_event"),
                "refused with a fifo_suspend lock; a job resuming from a lock wait or a boost block resumes at no event",
            );
        }
        if r && !pi.is_empty() {
            return refuse(
                format!("{p}hold_resumes_on_event"),
                "refused with a pi lock; a job granted a lock resumes at no event",
            );
        }
        if r && no_mid != Some(true) {
            return refuse(
                format!("{p}hold_resumes_on_event"),
                "needs no_midrun_migration: true",
            );
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// A pool, format 11, and a core below it, format 14.

pub(crate) fn pool(c: &PoolCase, mode: Mode, p: &str) -> R {
    if c.format != 11 {
        return refuse(
            format!("{p}format"),
            format!("a pool is format 11, not {}", c.format),
        );
    }
    let strict = mode == Mode::Write;
    let pl = &c.facts.pool;
    let pp = format!("{p}facts.pool.");
    non_empty(&format!("{pp}thread"), &pl.thread)?;
    if pl.set.is_empty() {
        return refuse(format!("{pp}set"), "empty");
    }
    non_empty(&format!("{pp}dispatch"), &pl.dispatch)?;
    let pin = &pl.pinned_by;
    for (k, v) in [
        ("executor", &pin.executor),
        ("version", &pin.version),
        ("distro", &pin.distro),
        ("test", &pin.test),
    ] {
        non_empty(&format!("{pp}pinned_by.{k}"), v)?;
    }

    let releases = |q: &str, rel: Option<Releases>, from: &Option<String>| -> R {
        match (rel, from) {
            (Some(Releases::Stream), None) => refuse(format!("{q}from"), "missing"),
            (Some(Releases::Stream), Some(f)) => non_empty(&format!("{q}from"), f),
            // The decoder ignores `from` beside any other releases.
            (_, Some(_)) if strict => {
                refuse(format!("{q}from"), "stated only with releases: \"stream\"")
            }
            _ => Ok(()),
        }
    };

    if c.facts.jobs.is_empty() {
        return refuse(format!("{p}facts.jobs"), "empty");
    }
    for (k, j) in c.facts.jobs.iter().enumerate() {
        let q = format!("{p}facts.jobs[{k}].");
        non_empty(&format!("{q}task"), &j.task)?;
        if j.burst == Some(0) {
            return refuse(format!("{q}burst"), "must be at least 1");
        }
        if j.period == 0 {
            return refuse(format!("{q}period"), "must be positive");
        }
        releases(&q, j.releases, &j.from)?;
    }
    for (k, a) in c.facts.above.iter().enumerate() {
        let q = format!("{p}facts.above[{k}].");
        non_empty(&format!("{q}name"), &a.name)?;
        if !pl.set.contains(&a.cpu) {
            return refuse(
                format!("{q}cpu"),
                format!("{} is not in facts.pool.set", a.cpu),
            );
        }
        if a.period == 0 {
            return refuse(format!("{q}period"), "must be positive");
        }
        if a.burst == Some(0) {
            return refuse(format!("{q}burst"), "must be at least 1");
        }
        releases(&q, a.releases, &a.from)?;
        match a.priority {
            Priority::Equal => {
                let Some(r) = a.r else {
                    return refuse(format!("{q}R"), "missing");
                };
                if a.cost > r {
                    return refuse(format!("{q}R"), "below the cost");
                }
                if a.cost > a.period {
                    return refuse(format!("{q}cost"), "above the period");
                }
                if a.burst.unwrap_or(1) != 1 {
                    return refuse(format!("{q}burst"), "an equal-priority load takes no burst");
                }
            }
            Priority::Above => {
                // The decoder ignores `R` on an "above" entry.
                if a.r.is_some() && strict {
                    return refuse(format!("{q}R"), "stated only for an \"equal\" entry");
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn below(c: &BelowCase, mode: Mode) -> R {
    if c.format != 14 {
        return refuse(
            "format",
            format!("a core below a pool is format 14, not {}", c.format),
        );
    }
    pool(&c.pool, mode, "pool.")?;
    if !c.pool.facts.pool.set.contains(&c.cpu) {
        return refuse("cpu", format!("{} is not in pool.facts.pool.set", c.cpu));
    }
    // The decoder takes any case of one core with format 5's checks
    // (format 5 or 8); the document states the core as format 5.
    if c.core.format != 5 {
        return refuse(
            "core.format",
            format!("the core is a format-5 case, not {}", c.core.format),
        );
    }
    core(&CoreView::of_core(&c.core), false, "core.")?;
    for (m, t) in c.core.facts.tasks.iter().enumerate() {
        if t.level < 1 {
            return refuse(
                format!("core.facts.tasks[{m}].level"),
                "level 0 is the pool's",
            );
        }
        if t.threshold < 1 {
            return refuse(
                format!("core.facts.tasks[{m}].threshold"),
                "level 0 is the pool's",
            );
        }
    }
    for l in c.core.facts.lock_facts.iter().flatten() {
        if l.ceiling < 1 {
            return refuse(
                "core.facts.lock_facts",
                "a ceiling at level 0 is the pool's",
            );
        }
    }
    Ok(())
}
