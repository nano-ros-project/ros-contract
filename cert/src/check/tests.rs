// The examples of `Check/Response.lean` (namespace `ResponseExample`),
// `Check/Tail.lean` (namespace `TailExample`) and `Check/LockExample.lean`,
// each proved there by `decide`, and a differential against
// the Lean `rta-check` on generated cases.

use super::*;

/// `⟨level, rank, threshold, cost, period, jitter⟩`, every premise stated
/// false.
fn t(level: u64, rank: u64, threshold: u64, cost: u64, period: u64, jitter: u64) -> TaskFacts {
    TaskFacts {
        task: Task {
            level,
            rank,
            threshold,
            cost,
            period,
            jitter,
        },
        budgeted: Some(false),
        suspends: Some(false),
        waits: Some(false),
        bursts: Some(false),
    }
}

/// `ResponseExample.facts`: `Rta.Example.core`, nothing excluded.
fn facts() -> CoreFacts {
    CoreFacts {
        tasks: vec![
            t(0, 0, 0, 1, 4, 0),
            t(1, 0, 1, 2, 10, 3),
            t(1, 1, 1, 3, 20, 0),
        ],
        locks: Some(false),
        tail: Some(false),
        slot: Some(vec![0, 1, 2]),
        lock_facts: Vec::new(),
        nested: None,
    }
}

fn fd(blocking: u64, length: u64, starts: &[u64], ends: &[u64]) -> Found {
    Found {
        blocking,
        length,
        starts: starts.to_vec(),
        ends: ends.to_vec(),
    }
}

/// `ResponseExample.found`.
fn found() -> Found {
    fd(3, 10, &[5, 7], &[7, 10])
}

fn with(mut f: CoreFacts, edit: impl Fn(usize, &mut TaskFacts)) -> CoreFacts {
    for (m, t) in f.tasks.iter_mut().enumerate() {
        edit(m, t);
    }
    f
}

use Answer::{Bounded, NotShown, Unanalysable};
use Origin::{Actual, Nominal};

#[test]
fn the_examples_of_answer() {
    let f = facts();
    let a = |f: &CoreFacts, i, w: &Found, o, r| answer(f, i, w, o, r).unwrap();
    assert_eq!(a(&f, 1, &found(), Nominal, 10), Bounded);
    // From the actual release it is shorter: the jitter of 3 is not in it.
    assert_eq!(a(&f, 1, &found(), Actual, 7), Bounded);
    assert_eq!(a(&f, 1, &found(), Actual, 6), NotShown);
    // A bound one too small.
    assert_eq!(a(&f, 1, &found(), Nominal, 9), NotShown);
    // A start before what is ahead of it is done.
    assert_eq!(
        a(&f, 1, &fd(3, 10, &[4, 7], &[7, 10]), Nominal, 10),
        NotShown
    );
    // A second job left out.
    assert_eq!(a(&f, 1, &fd(3, 10, &[5], &[7]), Nominal, 10), NotShown);
    // Larger numbers than needed pass, with a larger bound.
    assert_eq!(
        a(&f, 1, &fd(4, 12, &[7, 9], &[10, 12]), Nominal, 13),
        Bounded
    );
}

#[test]
fn a_callback_that_waits_one_more_pass_is_checked_by_the_pass_count() {
    let waits2 = with(facts(), |m, t| t.waits = Some(m == 2));
    let a = |f: &CoreFacts, i, w: &Found, r| answer(f, i, w, Nominal, r).unwrap();
    // Task 2 may start once more than the 6 competing jobs a busy period of
    // 10 holds, 3 each: no numbers pass task 1.
    assert_eq!(a(&waits2, 1, &found(), 10), NotShown);
    // Task 2 itself has nothing behind it.
    assert_eq!(a(&waits2, 2, &fd(0, 10, &[4], &[7]), 7), Bounded);
    // Task 0 is alone on its level.
    assert_eq!(a(&waits2, 0, &fd(0, 1, &[0], &[1]), 1), Bounded);
    // And a callback alone on its level waits for no other.
    let waits0 = with(facts(), |m, t| t.waits = Some(m == 0));
    assert_eq!(a(&waits0, 0, &fd(0, 1, &[0], &[1]), 1), Bounded);
}

#[test]
fn a_premise_broken_or_unstated_is_unanalysable() {
    let a = |f: &CoreFacts, i, w: &Found, r| answer(f, i, w, Nominal, r).unwrap();
    let bursts2 = with(facts(), |m, t| t.bursts = Some(m == 2));
    assert_eq!(a(&bursts2, 1, &found(), 10), Unanalysable(Why::Burst));
    let mut no_locks = facts();
    no_locks.locks = None;
    assert_eq!(a(&no_locks, 1, &found(), 10), Unanalysable(Why::Lock));
    let mut no_slot = facts();
    no_slot.slot = None;
    assert_eq!(a(&no_slot, 1, &found(), 10), Unanalysable(Why::Queue));
    // Task 0 is alone on its level and shares nothing.
    assert_eq!(a(&no_slot, 0, &fd(0, 1, &[0], &[1]), 1), Bounded);
    // Tasks 1 and 2 of one queue would differ in rank.
    let mut one_queue = facts();
    one_queue.slot = Some(vec![0, 1, 1]);
    assert_eq!(a(&one_queue, 1, &found(), 10), Unanalysable(Why::Invalid));
}

/// `ResponseExample.foundAll`.
fn found_all() -> Vec<Found> {
    vec![fd(0, 1, &[0], &[1]), found(), fd(0, 10, &[4], &[7])]
}

#[test]
fn the_examples_of_answer_all() {
    let bursts2 = with(facts(), |m, t| t.bursts = Some(m == 2));
    let aa = |f: &CoreFacts, r: &[u64], i| answer_all(f, &found_all(), Nominal, r, i).unwrap();
    assert_eq!(aa(&bursts2, &[1, 10, 7], 1), Bounded);
    // Task 2's bound equal to its period is not enough: a message done just
    // as the next arrives lets the same dispatch take that one too.
    assert_eq!(aa(&bursts2, &[1, 10, 20], 1), NotShown);
    // A callback of the level that also waits one more pass: by the pass
    // count, too large here.
    let both = with(facts(), |m, t| {
        t.bursts = Some(m == 2);
        t.waits = Some(m == 1);
    });
    assert_eq!(aa(&both, &[1, 10, 7], 1), NotShown);
}

/// `ResponseExample.slack`.
fn slack() -> CoreFacts {
    let mut f = facts();
    f.tasks = vec![
        t(0, 0, 0, 1, 10, 0),
        t(1, 0, 1, 1, 20, 0),
        t(1, 1, 1, 1, 20, 0),
    ];
    with(f, |m, t| t.bursts = Some(m == 2))
}

#[test]
fn a_burst_level_is_judged_by_the_pass_count_where_a_callback_waits() {
    let w = vec![
        fd(0, 1, &[0], &[1]),
        fd(1, 6, &[5], &[6]),
        fd(0, 3, &[2], &[3]),
    ];
    let bounds = |r2| [1, 6, r2];
    let aa = |f: &CoreFacts, r: &[u64], i| answer_all(f, &w, Nominal, r, i).unwrap();
    assert_eq!(aa(&slack(), &bounds(3), 1), Bounded);
    let waits1 = with(slack(), |m, t| t.waits = Some(m == 1));
    assert_eq!(aa(&waits1, &bounds(3), 1), Bounded);
    assert_eq!(aa(&waits1, &bounds(3), 2), Bounded);
    // Not with task 2's bound at its period.
    assert_eq!(aa(&waits1, &bounds(20), 1), NotShown);
}

#[test]
fn numbers_past_u128_are_too_large_never_a_pass() {
    let mut f = facts();
    for t in &mut f.tasks {
        t.task.cost = u64::MAX;
        t.task.period = 1;
    }
    let w = fd(u64::MAX, u64::MAX, &[u64::MAX], &[u64::MAX]);
    assert_eq!(
        answer(&f, 1, &w, Nominal, u64::MAX),
        Err(CheckError::TooLarge)
    );
}

#[test]
fn a_case_decodes_as_rta_check_reads_it() {
    let line = r#"{"format":1,"id":"x","facts":{"tasks":[{"level":0,"rank":0,"threshold":0,"cost":2,"period":10,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}],"locks":false,"tail":false,"slot":[0]},"origin":"nominal","check":"answer","claims":[{"task":0,"R":2,"found":{"blocking":0,"length":2,"starts":[0],"ends":[2]}}]}"#;
    assert_eq!(
        check_lines(line),
        [json!({"id": "x", "task": 0, "answer": "bounded"})]
    );
    let twice = line.replace(
        r#""claims":[{"task":0,"R":2,"found":{"blocking":0,"length":2,"starts":[0],"ends":[2]}}]"#,
        r#""claims":[{"task":0,"R":2,"found":{"blocking":0,"length":2,"starts":[0],"ends":[2]}},{"task":0,"R":2,"found":{"blocking":0,"length":2,"starts":[0],"ends":[2]}}]"#,
    );
    assert!(check_lines(&twice)[0]["error"].is_string());
    // Formats 2 and 3 read a format 1 case as it was; a format nobody wrote
    // is refused.
    for later in [r#""format":2"#, r#""format":3"#] {
        assert_eq!(
            check_lines(&line.replace(r#""format":1"#, later)),
            [json!({"id": "x", "task": 0, "answer": "bounded"})]
        );
    }
    assert!(check_lines(&line.replace(r#""format":1"#, r#""format":6"#))[0]["error"].is_string());
}

/// The formats the port reads: one core (1 to 5, 23), a system (6) and a system
/// judged jointly (13).
const PORTED: [u64; 8] = [1, 2, 3, 4, 5, 23, SYSTEM_FORMAT, JOINT_SYSTEM_FORMAT];

/// Every `id` a case line names, its own and its inner cases', so the lines
/// the checker prints for it can be told from the next case's.
fn ids_in(v: &Value, out: &mut std::collections::BTreeSet<String>) {
    match v {
        Value::Object(m) => {
            for (k, x) in m {
                if k == "id" {
                    out.insert(x.to_string());
                }
                ids_in(x, out);
            }
        }
        Value::Array(a) => a.iter().for_each(|x| ids_in(x, out)),
        _ => {}
    }
}

/// The golden cases both refuse to decode, where the port's message is its
/// own: the id, and why the wording differs. Only the text may differ; the
/// port must refuse the line too, with one error line under the same id.
const OWN_WORDING: [(&str, &str); 7] = [
    (
        "dup",
        "the port names the second claim, the checker the task's first",
    ),
    (
        "tail-cost-level-twice",
        "the port names the list, the checker the entry",
    ),
    (
        "stream-outside",
        "the port refuses `stream` as an unknown releases value outside a system",
    ),
    (
        "reduction-refused",
        "the port reads no `reduction` key (format 12), so serde refuses it as unknown",
    ),
    (
        "route-format-6",
        "the port reads no `routes` key (format 7), so serde refuses it as unknown",
    ),
    (
        "tree-in-format-13",
        "the port reads no `trees` key (format 21), so serde refuses it as unknown",
    ),
    (
        "twca-format-5",
        "the port reads no `twca` block (format 8), so serde refuses it as unknown",
    ),
];

/// The Lean checker's own goldens (`proofs/tests/rta-check-cases.jsonl`,
/// answered in `rta-check-expected.jsonl`): for every case of a format the
/// port reads, [`check_lines`] prints exactly the lines the checker prints
/// for it, answers, echoes and decode errors alike, except the decode
/// errors of [`OWN_WORDING`], refused by both in words of their own.
///
/// The checker prints each case's lines in case order, and every line
/// carries the `id` of the case or of one of its inner cases. A ported case
/// takes as many expected lines as the port prints; a case of another format
/// is skipped with the expected lines that follow it while their ids are
/// its own. A wrong skip cannot pass: it shifts the next ported case's lines,
/// and the run must end on the last expected line.
#[test]
fn the_port_answers_every_golden_case_exactly_as_the_lean_checker_does() {
    let tests = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../proofs/tests");
    let cases = std::fs::read_to_string(tests.join("rta-check-cases.jsonl"))
        .expect("rta-check-cases.jsonl");
    let expected = std::fs::read_to_string(tests.join("rta-check-expected.jsonl"))
        .expect("rta-check-expected.jsonl");
    let expected: Vec<Value> = expected
        .lines()
        .map(|l| serde_json::from_str(l).expect("an expected line"))
        .collect();
    let (mut compared, mut skipped, mut at, mut worded) = (0usize, 0usize, 0usize, 0usize);
    let mut differ = Vec::new();
    for line in cases.lines().filter(|l| !l.trim().is_empty()) {
        let v: Value = serde_json::from_str(line).expect("a golden case is JSON");
        let id = &v["id"];
        let format = v["format"]
            .as_u64()
            .expect("a golden case states its format");
        if !PORTED.contains(&format) {
            let mut ids = std::collections::BTreeSet::new();
            ids_in(&v, &mut ids);
            while expected
                .get(at)
                .is_some_and(|e| ids.contains(&e["id"].to_string()))
            {
                at += 1;
            }
            skipped += 1;
            continue;
        }
        let ours = check_lines(line);
        let end = (at + ours.len()).min(expected.len());
        let want = &expected[at..end];
        let own = OWN_WORDING.iter().any(|(o, _)| id == *o);
        if own {
            worded += 1;
            let both_refuse =
                |l: &[Value]| l.len() == 1 && l[0]["id"] == *id && l[0]["error"].is_string();
            if !(both_refuse(&ours) && both_refuse(want) && ours.as_slice() != want) {
                differ.push(format!(
                    "{id} (listed as own wording):\n  port: {ours:?}\n  Lean: {want:?}"
                ));
            }
        } else if ours.as_slice() != want {
            differ.push(format!("{id}:\n  port: {ours:?}\n  Lean: {want:?}"));
        }
        at = end;
        compared += 1;
    }
    assert!(
        differ.is_empty(),
        "the port and the Lean checker disagree on {} golden cases:\n{}",
        differ.len(),
        differ.join("\n")
    );
    assert_eq!(at, expected.len(), "expected lines left over");
    assert_eq!(
        worded,
        OWN_WORDING.len(),
        "a listed case is not a golden case"
    );
    assert!(compared >= 100, "only {compared} golden cases compared");
    assert!(
        skipped > 0,
        "no golden case of an unported format was skipped"
    );
}

/// The differential: every case of `tests/data/check/cases.jsonl`,
/// answered by the Lean `rta-check` into `lean-answers.jsonl`, gets the same
/// answer from the port. The README there says how both were made.
#[test]
fn the_port_answers_every_generated_case_as_the_lean_checker_does() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/check");
    let cases = std::fs::read_to_string(dir.join("cases.jsonl")).expect("cases.jsonl");
    let lean = std::fs::read_to_string(dir.join("lean-answers.jsonl")).expect("lean-answers.jsonl");
    let lean: Vec<Value> = lean
        .lines()
        .map(|l| serde_json::from_str(l).expect("a Lean answer line"))
        .collect();
    let ours = check_lines(&cases);
    assert_eq!(ours.len(), lean.len(), "one answer per claim on both sides");
    let mut kinds = std::collections::BTreeMap::<String, usize>::new();
    for (o, l) in ours.iter().zip(&lean) {
        assert_eq!(o, l, "the port and the Lean checker disagree");
        *kinds.entry(l["answer"].to_string()).or_default() += 1;
    }
    // The cases must reach every answer, or the agreement says little.
    for k in [
        "\"bounded\"",
        "\"not_shown\"",
        r#"{"unanalysable":"burst"}"#,
        r#"{"unanalysable":"queue"}"#,
        r#"{"unanalysable":"invalid"}"#,
        r#"{"unanalysable":"tail"}"#,
        r#"{"unanalysable":"releases"}"#,
    ] {
        assert!(
            kinds.get(k).copied().unwrap_or(0) > 0,
            "no case answers {k}: {kinds:?}"
        );
    }
    // And the charged tail (format 2) must reach bounded, not shown and a
    // refused tail on its own, or the agreement says nothing about it.
    let charged: std::collections::BTreeSet<String> = cases
        .lines()
        .filter_map(|l| Case::parse(l).ok())
        .filter(|c| c.tail_cost.is_some() && c.facts.tail == Some(true))
        .map(|c| c.id)
        .collect();
    let mut tail_kinds = std::collections::BTreeMap::<String, usize>::new();
    for l in lean
        .iter()
        .filter(|l| charged.contains(l["id"].as_str().unwrap_or("")))
    {
        *tail_kinds.entry(l["answer"].to_string()).or_default() += 1;
    }
    for k in ["\"bounded\"", "\"not_shown\"", r#"{"unanalysable":"tail"}"#] {
        assert!(
            tail_kinds.get(k).copied().unwrap_or(0) > 0,
            "no charged-tail case answers {k}: {tail_kinds:?}"
        );
    }
    // And the stated locks (format 3) must reach bounded, not shown and a
    // refused lock, under each protocol that can be judged.
    for protocol in [Protocol::Ceiling, Protocol::Inherit] {
        let locked: std::collections::BTreeSet<String> = cases
            .lines()
            .filter_map(|l| Case::parse(l).ok())
            .filter(|c| {
                c.facts.locks == Some(true)
                    && c.facts.lock_facts.iter().any(|k| k.protocol == protocol)
            })
            .map(|c| c.id)
            .collect();
        let mut lock_kinds = std::collections::BTreeMap::<String, usize>::new();
        for l in lean
            .iter()
            .filter(|l| locked.contains(l["id"].as_str().unwrap_or("")))
        {
            *lock_kinds.entry(l["answer"].to_string()).or_default() += 1;
        }
        for k in ["\"bounded\"", "\"not_shown\"", r#"{"unanalysable":"lock"}"#] {
            assert!(
                lock_kinds.get(k).copied().unwrap_or(0) > 0,
                "no {protocol:?} lock case answers {k}: {lock_kinds:?}"
            );
        }
    }
}

// The examples of `Check/Tail.lean` (namespace `TailExample`), each
// proved there by `decide`.
#[test]
fn the_examples_of_answer_tail() {
    let f = CoreFacts {
        tail: Some(true),
        ..facts()
    };
    let at = |tc: Option<&TailCost>, r| answer_tail(&f, tc, 1, &found(), Nominal, r).unwrap();
    // A tail with no cost stays refused.
    assert_eq!(at(None, 10), Unanalysable(Why::Tail));
    // A tail of cost 0 on every level is the core without one.
    let zero = TailCost::new(vec![(0, 0), (1, 0)]).unwrap();
    assert_eq!(at(Some(&zero), 10), Bounded);
    // Unlisted levels cost 0 too.
    assert_eq!(at(Some(&TailCost::default()), 10), Bounded);
    // A tail costs the bound: task 1's numbers, which pass without one, do
    // not pass with a tail of 1 charged to every job.
    let one = TailCost::new(vec![(0, 1), (1, 1)]).unwrap();
    assert_eq!(at(Some(&one), 10), NotShown);
}

#[test]
fn a_tail_cost_is_read_only_where_a_tail_is_stated() {
    let one = TailCost::new(vec![(0, 1), (1, 1)]).unwrap();
    // No tail stated as present: the costs are not read, the answer is
    // `answer`'s.
    for tail in [Some(false), None] {
        let f = CoreFacts { tail, ..facts() };
        assert_eq!(
            answer_tail(&f, Some(&one), 1, &found(), Nominal, 10).unwrap(),
            answer(&f, 1, &found(), Nominal, 10).unwrap()
        );
    }
}

#[test]
fn a_charged_level_whose_task_holds_a_level_above_is_refused() {
    // Task 2 holds level 0 while it runs, so a tail after it would hold
    // level 0 too: not the premise the charge rests on.
    let f = with(
        CoreFacts {
            tail: Some(true),
            ..facts()
        },
        |m, t| {
            if m == 2 {
                t.task.threshold = 0;
            }
        },
    );
    let on_1 = TailCost::new(vec![(1, 1)]).unwrap();
    assert_eq!(
        answer_tail(&f, Some(&on_1), 1, &found(), Nominal, 10).unwrap(),
        Unanalysable(Why::Tail)
    );
    // With level 1 uncharged the level holds no tail, and the hold is not
    // asked.
    let on_0 = TailCost::new(vec![(0, 0)]).unwrap();
    assert_ne!(
        answer_tail(&f, Some(&on_0), 1, &found(), Nominal, 10).unwrap(),
        Unanalysable(Why::Tail)
    );
}

#[test]
fn a_charge_past_u64_is_too_large_never_a_pass() {
    let f = CoreFacts {
        tail: Some(true),
        ..facts()
    };
    let huge = TailCost::new(vec![(1, u64::MAX)]).unwrap();
    assert_eq!(
        answer_tail(&f, Some(&huge), 1, &found(), Nominal, 10),
        Err(CheckError::TooLarge)
    );
}

#[test]
fn a_tail_cost_decodes_only_in_format_2_and_once_per_level() {
    let case = |format: u64, tail_cost: &str| {
        format!(
            r#"{{"format":{format},"id":"t","facts":{{"tasks":[{{"level":0,"rank":0,"threshold":0,"cost":1,"period":4,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}}],"locks":false,"tail":true,"slot":[0]{tail_cost}}},"origin":"nominal","check":"answer","claims":[{{"task":0,"R":2,"found":{{"blocking":0,"length":2,"starts":[0],"ends":[2]}}}}]}}"#
        )
    };
    let c = Case::parse(&case(2, r#","tail_cost":[{"level":0,"cost":1}]"#)).unwrap();
    assert_eq!(c.tail_cost.as_ref().map(|t| t.of(0)), Some(1));
    assert_eq!(c.check()[0].1, Ok(Bounded));
    // A null tail cost is none, in either format.
    assert!(
        Case::parse(&case(1, r#","tail_cost":null"#))
            .unwrap()
            .tail_cost
            .is_none()
    );
    // Format 1 has none to state.
    let e = Case::parse(&case(1, r#","tail_cost":[{"level":0,"cost":1}]"#)).unwrap_err();
    assert!(e.contains("format 1 has no tail cost"), "{e}");
    // A level costed twice.
    let e = Case::parse(&case(
        2,
        r#","tail_cost":[{"level":0,"cost":1},{"level":0,"cost":2}]"#,
    ))
    .unwrap_err();
    assert!(e.contains("level 0 already has a tail cost"), "{e}");
    // Format 3 reads a tail cost as format 2 does.
    let c = Case::parse(&case(3, r#","tail_cost":[{"level":0,"cost":1}]"#)).unwrap();
    assert_eq!(c.tail_cost.as_ref().map(|t| t.of(0)), Some(1));
    // A format this port does not know.
    assert!(Case::parse(&case(5, "")).is_err());
}

// ---------------------------------------------------------------------------
// Lock facts (format 3).

/// `LockExample.facts`: task 1 holds a ceiling-0 lock for at most 2; task 0
/// takes it for no time.
fn lock_facts() -> CoreFacts {
    CoreFacts {
        tasks: vec![t(0, 0, 0, 1, 4, 0), t(1, 0, 1, 3, 4, 0)],
        locks: Some(true),
        tail: Some(false),
        slot: Some(vec![0, 1]),
        lock_facts: vec![LockFacts {
            protocol: Protocol::Ceiling,
            ceiling: 0,
            takers: vec![(0, Some(0)), (1, Some(2))],
        }],
        nested: Some(false),
    }
}

#[test]
fn the_examples_of_lock_example() {
    let f = lock_facts();
    let a = |w: &Found, r| answer(&f, 0, w, Nominal, r).unwrap();
    let w = fd(2, 3, &[2], &[3]);
    assert_eq!(a(&w, 3), Bounded);
    // One less is not shown: the section is charged.
    assert_eq!(a(&w, 2), NotShown);
    // A blocking term below the section is not shown either.
    assert_eq!(a(&fd(1, 3, &[2], &[3]), 3), NotShown);
}

#[test]
fn a_lock_is_judged_only_when_every_premise_of_locks_judged_is_stated() {
    let w = fd(2, 3, &[2], &[3]);
    let a = |f: &CoreFacts| answer(f, 0, &w, Nominal, 3).unwrap();
    let lock = Unanalysable(Why::Lock);
    let mut f = lock_facts();
    f.lock_facts[0].protocol = Protocol::Plain;
    assert_eq!(a(&f), lock, "a plain lock");
    let mut f = lock_facts();
    f.lock_facts[0].takers[1].1 = None;
    assert_eq!(a(&f), lock, "a section not stated");
    for nested in [Some(true), None] {
        let f = CoreFacts {
            nested,
            ..lock_facts()
        };
        assert_eq!(a(&f), lock, "nested {nested:?}");
    }
    let f = CoreFacts {
        lock_facts: Vec::new(),
        ..lock_facts()
    };
    assert_eq!(a(&f), lock, "locks with no lock facts");
    let f = CoreFacts {
        locks: None,
        ..lock_facts()
    };
    assert_eq!(a(&f), lock, "locks not stated");
    // A ceiling less urgent than a taker: task 0 takes a lock of ceiling 1.
    let mut f = lock_facts();
    f.lock_facts[0].ceiling = 1;
    assert_eq!(a(&f), lock, "a ceiling below a taker");
    // `locks = false` needs no lock facts, as before format 3.
    let f = CoreFacts {
        locks: Some(false),
        lock_facts: Vec::new(),
        nested: None,
        ..lock_facts()
    };
    assert_eq!(a(&f), Bounded, "no lock");
}

#[test]
fn a_section_counts_only_on_a_lock_whose_ceiling_is_the_claim_level_or_above() {
    // Task 1's section is on a lock of ceiling 1: it never holds level 0, so
    // task 0 is not blocked by it, and a blocking of 0 passes.
    let mut f = lock_facts();
    f.lock_facts[0].ceiling = 1;
    f.lock_facts[0].takers = vec![(1, Some(2))];
    assert_eq!(
        answer(&f, 0, &fd(0, 1, &[0], &[1]), Nominal, 1).unwrap(),
        Bounded
    );
    // On the ceiling-0 lock it is charged: blocking 0 is not shown.
    assert_eq!(
        answer(&lock_facts(), 0, &fd(0, 1, &[0], &[1]), Nominal, 1).unwrap(),
        NotShown
    );
}

#[test]
fn priority_inheritance_charges_the_sum_of_every_task_behind() {
    // Three levels; tasks 1 and 2 each hold an inheriting lock of ceiling 0
    // for 2. Under a ceiling protocol only one section blocks task 0 (2);
    // under inheritance both can, one per task (4).
    let f = |protocol| CoreFacts {
        tasks: vec![
            t(0, 0, 0, 1, 40, 0),
            t(1, 0, 1, 4, 40, 0),
            t(2, 0, 2, 4, 40, 0),
        ],
        locks: Some(true),
        tail: Some(false),
        slot: Some(vec![0, 1, 2]),
        lock_facts: vec![LockFacts {
            protocol,
            ceiling: 0,
            takers: vec![(0, Some(1)), (1, Some(2)), (2, Some(2))],
        }],
        nested: Some(false),
    };
    let a = |p, b: u64| answer(&f(p), 0, &fd(b, b + 1, &[b], &[b + 1]), Nominal, b + 1).unwrap();
    assert_eq!(a(Protocol::Ceiling, 2), Bounded);
    assert_eq!(a(Protocol::Inherit, 2), NotShown);
    assert_eq!(a(Protocol::Inherit, 4), Bounded);
}

#[test]
fn a_taker_past_the_core_is_an_error_never_an_answer() {
    let mut f = lock_facts();
    f.lock_facts[0].takers.push((2, Some(1)));
    assert_eq!(
        answer(&f, 0, &fd(2, 3, &[2], &[3]), Nominal, 3),
        Err(CheckError::NoTaker(2, 2))
    );
}

#[test]
fn lock_facts_decode_only_in_format_3() {
    let case = |format: u64, extra: &str| {
        format!(
            r#"{{"format":{format},"id":"l","facts":{{"tasks":[{{"level":0,"rank":0,"threshold":0,"cost":1,"period":4,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}},{{"level":1,"rank":0,"threshold":1,"cost":3,"period":4,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}}],"locks":true,"tail":false,"slot":[0,1]{extra}}},"origin":"nominal","check":"answer","claims":[{{"task":0,"R":3,"found":{{"blocking":2,"length":3,"starts":[2],"ends":[3]}}}}]}}"#
        )
    };
    let locks = r#","lock_facts":[{"protocol":"ceiling","ceiling":0,"takers":[{"task":0,"section":0},{"task":1,"section":2}]}],"nested":false"#;
    let c = Case::parse(&case(3, locks)).unwrap();
    assert_eq!(c.facts, lock_facts());
    assert_eq!(c.check()[0].1, Ok(Bounded));
    // Formats 1 and 2 have none to state, nor `nested`.
    for format in [1, 2] {
        let e = Case::parse(&case(format, locks)).unwrap_err();
        assert!(e.contains("formats 1 and 2 have no lock facts"), "{e}");
        let e = Case::parse(&case(format, r#","nested":false"#)).unwrap_err();
        assert!(e.contains("facts.nested"), "{e}");
    }
    // A null section is not stated; a taker past the core is refused.
    let c = Case::parse(&case(
        3,
        r#","lock_facts":[{"protocol":"inherit","ceiling":0,"takers":[{"task":1,"section":null}]}],"nested":false"#,
    ))
    .unwrap();
    assert_eq!(c.facts.lock_facts[0].takers, [(1, None)]);
    assert_eq!(c.check()[0].1, Ok(Unanalysable(Why::Lock)));
    let e = Case::parse(&case(
        3,
        r#","lock_facts":[{"protocol":"ceiling","ceiling":0,"takers":[{"task":2,"section":1}]}]"#,
    ))
    .unwrap_err();
    assert!(e.contains("takers[0].task: 2 is not < 2"), "{e}");
    // A protocol nobody wrote.
    assert!(
        Case::parse(&case(
            3,
            r#","lock_facts":[{"protocol":"spin","ceiling":0,"takers":[]}]"#
        ))
        .is_err()
    );
}

// ---------------------------------------------------------------------------
// Each task's own tail, `R` to the end of the callback (format 4):
// the examples of `Check/OwnTailExample.lean`, each proved
// there by `decide`.

/// `OwnTailExample.facts`: d2 with a tail stated.
fn own_facts() -> CoreFacts {
    CoreFacts {
        tasks: vec![
            t(0, 0, 0, 20, 100, 0),
            t(0, 1, 0, 10, 200, 0),
            t(1, 0, 1, 10, 400, 0),
        ],
        locks: Some(false),
        tail: Some(true),
        slot: Some(vec![0, 1, 2]),
        lock_facts: Vec::new(),
        nested: None,
    }
}

/// `OwnTailExample.tc`: `/x/a`'s component ticks for 30, the others not at
/// all.
fn own_tc() -> TaskTail {
    TaskTail::new(vec![30, 0, 0])
}

/// `OwnTailExample.found`: the fixed points over the charged costs.
fn own_found() -> Vec<Found> {
    vec![
        fd(10, 60, &[10], &[30]),
        fd(0, 60, &[50], &[60]),
        fd(0, 70, &[60], &[70]),
    ]
}

#[test]
fn the_examples_of_answer_own_tail() {
    let (f, tc, w) = (own_facts(), own_tc(), own_found());
    let bound = [90, 60, 70];
    for i in 0..3 {
        assert_eq!(
            answer_own_tail(&f, Some(&tc), None, i, &w[i], Nominal, bound[i]).unwrap(),
            Bounded,
            "task {i}"
        );
        assert_eq!(
            answer_all_own_tail(&f, Some(&tc), None, &w, Nominal, &bound, i).unwrap(),
            Bounded,
            "task {i}, whole core"
        );
    }
    // One below each least R is not shown.
    for (i, r) in [(0, 29), (1, 59), (2, 69)] {
        assert_eq!(
            answer_own_tail(&f, Some(&tc), None, i, &w[i], Nominal, r).unwrap(),
            NotShown,
            "task {i} at {r}"
        );
    }
    // To the end of the tail, `/x/a`'s own job carries its tail, and 30 is
    // not enough.
    assert_eq!(
        answer_task_tail(&f, Some(&tc), None, 0, &w[0], Nominal, 30).unwrap(),
        NotShown
    );
    // A task with a tail that holds a more urgent level than its own is
    // refused.
    let mut held = own_facts();
    held.tasks[2].task.threshold = 0;
    assert_eq!(
        answer_own_tail(
            &held,
            Some(&TaskTail::new(vec![5; 3])),
            None,
            0,
            &w[0],
            Nominal,
            90
        )
        .unwrap(),
        Unanalysable(Why::Tail)
    );
    // With no tail costs, a stated tail stays refused.
    assert_eq!(
        answer_own_tail(&f, None, None, 0, &w[0], Nominal, 90).unwrap(),
        Unanalysable(Why::Tail)
    );
}

// The single claim still refuses a level that bursts, and
// the check over every claim judges it, asking each burster to be done,
// tail included, before its next message.
#[test]
fn a_bound_to_the_callback_on_a_level_that_bursts_is_judged_over_every_claim() {
    let w = own_found();
    let f = with(own_facts(), |m, t| t.bursts = Some(m == 1));
    let bound = [90, 60, 70];
    assert_eq!(
        answer_own_tail(&f, Some(&own_tc()), None, 0, &w[0], Nominal, 90).unwrap(),
        Unanalysable(Why::Burst)
    );
    assert_eq!(
        answer_all_own_tail(&f, Some(&own_tc()), None, &w, Nominal, &bound, 0).unwrap(),
        Bounded
    );
    // A burster whose job, tail included, is not done before its next
    // message leaves the level unshown.
    let tight = with(f.clone(), |m, t| {
        if m == 1 {
            t.task.period = 1;
        }
    });
    assert_eq!(
        answer_all_own_tail(&tight, Some(&own_tc()), None, &w, Nominal, &bound, 0).unwrap(),
        NotShown
    );
}

#[test]
fn a_task_tail_decodes_only_in_format_4_and_needs_r_ends() {
    let case = |format: u64, extra: &str, r_ends: &str| {
        format!(
            r#"{{"format":{format},"id":"o","facts":{{"tasks":[{{"level":0,"rank":0,"threshold":0,"cost":1,"period":10,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}}],"locks":false,"tail":true,"slot":[0]{extra}}}{r_ends},"origin":"nominal","check":"answer","claims":[{{"task":0,"R":1,"found":{{"blocking":0,"length":3,"starts":[0],"ends":[1]}}}}]}}"#
        )
    };
    let tt = r#","tail_cost":[{"task":0,"cost":2}]"#;
    // To the callback, 1 passes; to the tail it does not.
    let c = Case::parse(&case(4, tt, r#","r_ends":"callback""#)).unwrap();
    assert_eq!(c.task_tail.as_ref().map(|t| t.of(0)), Some(2));
    assert_eq!(c.check()[0].1, Ok(Bounded));
    let c = Case::parse(&case(4, tt, r#","r_ends":"tail""#)).unwrap();
    assert_eq!(c.check()[0].1, Ok(NotShown));
    // `r_ends` is required in format 4 and refused before it.
    assert!(
        Case::parse(&case(4, tt, ""))
            .unwrap_err()
            .contains("r_ends: missing")
    );
    assert!(Case::parse(&case(4, tt, r#","r_ends":null"#)).is_err());
    assert!(
        Case::parse(&case(3, "", r#","r_ends":"tail""#))
            .unwrap_err()
            .contains("formats 1 to 3")
    );
    assert!(Case::parse(&case(4, tt, r#","r_ends":"pass""#)).is_err());
    // A level-keyed cost in format 4, a task-keyed one before it, a task
    // past the core and a task named twice are refused.
    let r = r#","r_ends":"tail""#;
    let e = Case::parse(&case(4, r#","tail_cost":[{"level":0,"cost":2}]"#, r)).unwrap_err();
    assert!(e.contains("format 4 states each task's tail"), "{e}");
    assert!(Case::parse(&case(3, tt, "")).is_err());
    let e = Case::parse(&case(4, r#","tail_cost":[{"task":1,"cost":2}]"#, r)).unwrap_err();
    assert!(e.contains("1 is not < 1"), "{e}");
    let e = Case::parse(&case(
        4,
        r#","tail_cost":[{"task":0,"cost":2},{"task":0,"cost":1}]"#,
        r,
    ))
    .unwrap_err();
    assert!(e.contains("already has a tail cost"), "{e}");
}

// The examples of `Check/TailLockExample.lean` (a less
// urgent level's tail run under the executor's lock), each proved there by
// `decide`.

/// `TailLockExample.facts`, with task 1's section on the ceiling-0 lock.
fn tail_lock_facts(section: u64, taker: usize) -> CoreFacts {
    CoreFacts {
        tasks: vec![t(0, 0, 0, 10, 100, 0), t(1, 0, 1, 20, 1000, 0)],
        locks: Some(true),
        tail: Some(true),
        slot: Some(vec![0, 1]),
        lock_facts: vec![LockFacts {
            protocol: Protocol::Ceiling,
            ceiling: 0,
            takers: vec![(taker, Some(section))],
        }],
        nested: Some(false),
    }
}

fn tl(hold: Option<TailHold>, handoff: Option<bool>) -> TailLock {
    TailLock {
        lock: 0,
        hold,
        handoff,
    }
}

#[test]
fn the_examples_of_tail_lock_example() {
    use TailHold::{PerPiece, WholeTail};
    let f = tail_lock_facts(70, 1);
    let tc = TaskTail::new(vec![0, 50]);
    let whole = tl(Some(WholeTail), Some(false));
    let w = [fd(70, 80, &[70], &[80]), fd(0, 80, &[10], &[30])];
    let bound = [80, 30];
    for i in 0..2 {
        assert_eq!(
            answer_all_own_tail(&f, Some(&tc), Some(&whole), &w, Nominal, &bound, i).unwrap(),
            Bounded,
            "task {i}"
        );
    }
    let own = |f: &CoreFacts, l: &TailLock, w: &Found, r| {
        answer_own_tail(f, Some(&tc), Some(l), 0, w, Nominal, r).unwrap()
    };
    // One below `/h/h`'s least bound is not shown: the hold is charged.
    assert_eq!(own(&f, &whole, &w[0], 79), NotShown);
    // To the end of its tail, `/l/l`'s job ends by 80.
    assert_eq!(
        answer_task_tail(
            &f,
            Some(&tc),
            Some(&whole),
            1,
            &fd(0, 80, &[10], &[80]),
            Nominal,
            80
        )
        .unwrap(),
        Bounded
    );
    // A blocking below the hold is not shown.
    assert_eq!(own(&f, &whole, &fd(69, 79, &[69], &[79]), 80), NotShown);
    // Held whole, a section below the callback and the whole tail is refused.
    let f50 = tail_lock_facts(50, 1);
    let w50 = fd(50, 60, &[50], &[60]);
    assert_eq!(own(&f50, &whole, &w50, 60), Unanalysable(Why::Tail));
    // Let go per piece with a handoff, the section is the hold work and one
    // piece, 50 here, and `/h/h`'s bound is 60.
    assert_eq!(
        own(&f50, &tl(Some(PerPiece), Some(true)), &w50, 60),
        Bounded
    );
    // Per piece with no handoff, the whole hold again.
    assert_eq!(
        own(&f50, &tl(Some(PerPiece), Some(false)), &w50, 60),
        Unanalysable(Why::Tail)
    );
    // An unstated handoff, or hold, is a missing fact.
    assert_eq!(
        own(&f, &tl(Some(WholeTail), None), &w[0], 80),
        Unanalysable(Why::Tail)
    );
    assert_eq!(
        own(&f, &tl(None, Some(false)), &w[0], 80),
        Unanalysable(Why::Tail)
    );
    // So is a tail whose task is no taker of the lock.
    assert_eq!(
        own(&tail_lock_facts(0, 0), &whole, &w[0], 80),
        Unanalysable(Why::Tail)
    );
    // Without the tail lock, `/l/l`'s tail holds its own level and blocks
    // nothing above it: the lock's section still does.
    assert_eq!(
        answer_own_tail(&f, Some(&tc), None, 0, &w[0], Nominal, 80).unwrap(),
        Bounded
    );
}

#[test]
fn a_tail_lock_decodes_only_in_format_4_and_names_a_stated_lock() {
    let case = |format: u64, extra: &str| {
        format!(
            r#"{{"format":{format},"id":"tl","facts":{{"tasks":[{{"level":0,"rank":0,"threshold":0,"cost":10,"period":100,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}},{{"level":1,"rank":0,"threshold":1,"cost":20,"period":1000,"jitter":0,"budgeted":false,"suspends":false,"waits":false,"bursts":false}}],"locks":true,"tail":true,"slot":[0,1],"lock_facts":[{{"protocol":"ceiling","ceiling":0,"takers":[{{"task":1,"section":70}}]}}],"nested":false{extra}}},"r_ends":"callback","origin":"nominal","check":"answer","claims":[{{"task":0,"R":80,"found":{{"blocking":70,"length":80,"starts":[70],"ends":[80]}}}}]}}"#
        )
    };
    let tc = r#","tail_cost":[{"task":1,"cost":50}]"#;
    let c = Case::parse(&case(
        4,
        &format!(r#"{tc},"tail_lock":{{"lock":0,"hold":"whole_tail","handoff":false}}"#),
    ))
    .unwrap();
    assert_eq!(
        c.tail_lock,
        Some(tl(Some(TailHold::WholeTail), Some(false)))
    );
    assert_eq!(c.check()[0].1, Ok(Bounded));
    // Null hold and handoff are not stated.
    let c = Case::parse(&case(
        4,
        &format!(r#"{tc},"tail_lock":{{"lock":0,"hold":null}}"#),
    ))
    .unwrap();
    assert_eq!(c.tail_lock, Some(tl(None, None)));
    assert_eq!(c.check()[0].1, Ok(Unanalysable(Why::Tail)));
    // A lock past `lock_facts`, a hold nobody wrote.
    let e = Case::parse(&case(4, &format!(r#"{tc},"tail_lock":{{"lock":1}}"#))).unwrap_err();
    assert!(e.contains("1 is not < 1"), "{e}");
    assert!(
        Case::parse(&case(
            4,
            &format!(r#"{tc},"tail_lock":{{"lock":0,"hold":"half"}}"#)
        ))
        .is_err()
    );
    // Not before format 4 (r_ends is refused there too, so drop the tail).
    let f3 = case(3, r#","tail_lock":{"lock":0}"#).replace(r#""r_ends":"callback","#, "");
    let e = Case::parse(&f3).unwrap_err();
    assert!(e.contains("facts.tail_lock: formats 1 to 3"), "{e}");
}

/// `least_claim` is the check's own fixed point: on every generated case
/// whose claim the check answers `bounded`, the least claim for that task
/// is answered `bounded` too, and claims no more. The cases reach levels
/// that count passes (a task that waits, a shared slot, a burst), so this
/// covers the count the waiting path needs.
#[test]
fn the_least_claim_is_accepted_and_no_larger_than_any_accepted_claim() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/check");
    let cases = std::fs::read_to_string(dir.join("cases.jsonl")).expect("cases.jsonl");
    let (mut tried, mut counted) = (0usize, 0usize);
    for line in cases.lines() {
        let Ok(case) = Case::parse(line) else {
            continue;
        };
        // A level's tail (formats 2 and 3) is not what the certificate states.
        if case.tail_cost.is_some() {
            continue;
        }
        let answers = case.check();
        for (i, a) in answers {
            if a != Ok(Answer::Bounded) {
                continue;
            }
            let stated = case.claims.iter().find(|c| c.task == i).expect("a claim");
            let least = least_claim(&case, i, 1_000_000_000)
                .unwrap_or_else(|| panic!("{}: task {i} has a least claim", case.id));
            assert!(
                least.r <= stated.r,
                "{}: task {i}: least R {} above an accepted {}",
                case.id,
                least.r,
                stated.r
            );
            let mut with = case.clone();
            for c in &mut with.claims {
                if c.task == i {
                    *c = least.clone();
                }
            }
            let got = with
                .check()
                .into_iter()
                .find(|(t, _)| *t == i)
                .map(|(_, a)| a);
            assert_eq!(
                got,
                Some(Ok(Answer::Bounded)),
                "{}: task {i}: {least:?}",
                case.id
            );
            tried += 1;
            if !case.facts.calm(case.facts.level(i)) {
                counted += 1;
            }
        }
    }
    assert!(tried > 500, "{tried}");
    assert!(
        counted > 0,
        "no accepted claim on a level that counts passes"
    );
}
