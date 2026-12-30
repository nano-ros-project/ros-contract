//! The checker's golden cases, read and written back, and its expected
//! output, read.

use std::{collections::HashMap, path::PathBuf};

use ros_launch_manifest_cert::{
    Answer, Answers, Line, ParseError,
    format::{Cluster, ClusterCase, ClusterClaim, LevelTask, LockRequest, Policy},
};
use serde_json::Value;

/// Goldens the checker refuses by computing, not by shape: neither the
/// reader nor the writer can refuse them.
const COMPUTED_REFUSALS: &[(&str, &str)] = &[
    (
        "set-late-one-more",
        "the iterated lateness exceeds the stated jitter (setLateOk)",
    ),
    (
        "set-late-period",
        "the iterated lateness reaches the period (setLateOk)",
    ),
];

fn golden(name: &str) -> String {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../proofs/tests")
        .join(name);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The golden case with this `id`.
fn case(id: &str) -> String {
    golden("rta-check-cases.jsonl")
        .lines()
        .find(|l| serde_json::from_str::<Value>(l).unwrap()["id"] == id)
        .unwrap_or_else(|| panic!("no golden {id}"))
        .to_string()
}

/// Each case's `id` and, where the checker refused it, its error.
fn refused() -> HashMap<String, String> {
    golden("rta-check-expected.jsonl")
        .lines()
        .filter_map(|l| {
            let v: Value = serde_json::from_str(l).unwrap();
            let e = v.get("error")?.as_str()?.to_string();
            Some((v["id"].as_str().unwrap().to_string(), e))
        })
        .collect()
}

/// `null` and an absent key both mean "not stated"; the writer writes
/// neither, so the original is compared with its `null`s removed.
fn strip_nulls(v: Value) -> Value {
    match v {
        Value::Object(o) => Value::Object(
            o.into_iter()
                .filter(|(_, x)| !x.is_null())
                .map(|(k, x)| (k, strip_nulls(x)))
                .collect(),
        ),
        Value::Array(a) => Value::Array(a.into_iter().map(strip_nulls).collect()),
        x => x,
    }
}

#[test]
fn accepted_goldens_round_trip() {
    let refused = refused();
    let mut n = 0;
    for line in golden("rta-check-cases.jsonl").lines() {
        let orig: Value = serde_json::from_str(line).unwrap();
        let id = orig["id"].as_str().unwrap().to_string();
        let id = id.as_str();
        if refused.contains_key(id) {
            continue;
        }
        let parsed = Line::parse(line).unwrap_or_else(|e| panic!("{id}: {e}"));
        assert_eq!(parsed.id(), id);
        assert_eq!(Some(parsed.format()), orig["format"].as_u64(), "{id}");
        let written = parsed.to_line().unwrap_or_else(|e| panic!("{id}: {e}"));
        let back: Value = serde_json::from_str(&written).unwrap();
        assert_eq!(back, strip_nulls(orig), "{id}");
        assert_eq!(Line::parse(&written).unwrap(), parsed, "{id}");
        n += 1;
    }
    let total = golden("rta-check-cases.jsonl").lines().count();
    assert_eq!(n, total - refused.len());
}

#[test]
fn refused_goldens_are_refused() {
    let refused = refused();
    let mut caught = 0;
    let mut computed = Vec::new();
    for line in golden("rta-check-cases.jsonl").lines() {
        let orig: Value = serde_json::from_str(line).unwrap();
        let id = orig["id"].as_str().unwrap();
        let Some(why) = refused.get(id) else { continue };
        let ok = match Line::parse(line) {
            Err(_) => false,
            Ok(l) => l.to_line().is_ok(),
        };
        if COMPUTED_REFUSALS.iter().any(|(c, _)| *c == id) {
            assert!(
                ok,
                "{id} is listed as a computed refusal and is refused by shape"
            );
            computed.push(id.to_string());
        } else {
            assert!(
                !ok,
                "{id}: the checker refuses it ({why}) and this crate does not"
            );
            caught += 1;
        }
    }
    assert_eq!(computed.len(), COMPUTED_REFUSALS.len());
    assert_eq!(caught + computed.len(), refused.len());
}

#[test]
fn every_expected_line_parses() {
    let text = golden("rta-check-expected.jsonl");
    for (k, line) in text.lines().enumerate() {
        Answer::parse(line).unwrap_or_else(|e| panic!("line {}: {e}: {line}", k + 1));
    }
    let all = Answers::parse(&text).unwrap();
    assert_eq!(all.0.len(), text.lines().count());
    assert!(!all.all_decoded());
}

#[test]
fn answer_shapes_in_the_document_but_not_the_goldens() {
    for line in [
        r#"{"id":"c","task":0,"answer":{"unknown":"no_cpus"}}"#,
        r#"{"id":"c","task":0,"answer":"bounded","assumed":{"irq":[],"no_midrun_migration":true,"migrations":1,"moves_on_events":true}}"#,
        r#"{"id":"c","task":0,"answer":"bounded","assumed":{"irq":[],"locks":[{"name":"m","protocol":"fifo_suspend","implementation":"x"}],"np_block":2}}"#,
        r#"{"id":"c","task":2,"twca":{"unknown":"box_too_large"}}"#,
        r#"{"id":"c","task":2,"twca":{"unknown":"no_lmax"}}"#,
        r#"{"id":"c","task":2,"twca":{"unknown":"passes"}}"#,
        r#"{"id":"c","task":0,"answer":{"pool":{"unknown":{"unanalysable":"releases"}}}}"#,
        r#"{"id":"c","task":0,"answer":{"unanalysable":"suspension"}}"#,
        r#"{"id":null,"error":"not JSON: x"}"#,
        r#"{"id":"s","joint":"not_shown"}"#,
    ] {
        Answer::parse(line).unwrap_or_else(|e| panic!("{line}: {e}"));
    }
    assert!(Answer::parse(r#"{"id":"c","task":0,"answer":"bounded","extra":1}"#).is_err());
}

fn cluster12(np: Option<u64>, requests: Option<Vec<LockRequest>>) -> Line {
    let mut t = LevelTask::new(0, 1, 4, 0);
    t.np = np;
    t.requests = requests;
    let cluster = Cluster {
        cpus: 2,
        policy: Policy::GlobalFixedPriority,
        lag: None,
        irq: Some(vec![]),
        no_midrun_migration: None,
        moves_on_events: None,
        locks: None,
        hold_resumes_on_event: None,
    };
    Line::Cluster(ClusterCase::new(
        12,
        "c",
        None,
        cluster,
        vec![t],
        vec![ClusterClaim {
            task: 0,
            r: 1,
            migrations: None,
        }],
    ))
}

#[test]
fn np_and_requests_refused_in_formats_9_and_12() {
    assert!(cluster12(None, None).to_line().is_ok());
    let req = vec![LockRequest {
        lock: "m".into(),
        count: 1,
        hold: 1,
    }];
    for fmt in [9, 12] {
        for (np, rq) in [
            (Some(1), None),
            (None, Some(req.clone())),
            (None, Some(vec![])),
        ] {
            let mut line = cluster12(np, rq);
            let Line::Cluster(c) = &mut line else {
                unreachable!()
            };
            c.format = fmt;
            if fmt == 9 {
                c.facts.cluster.irq = None;
            }
            assert!(line.to_line().is_err(), "format {fmt} wrote np or requests");
        }
        // The same keys read back, including a `null` value, which the
        // checker refuses too.
        let irq = if fmt == 12 { r#","irq":[]"# } else { "" };
        for task in [
            r#"{"level":0,"cost":1,"period":4,"jitter":0,"np":1}"#,
            r#"{"level":0,"cost":1,"period":4,"jitter":0,"requests":[]}"#,
            r#"{"level":0,"cost":1,"period":4,"jitter":0,"np":null}"#,
        ] {
            let line = format!(
                r#"{{"format":{fmt},"id":"c","facts":{{"cluster":{{"cpus":2,"policy":"global_fixed_priority"{irq}}},"tasks":[{task}]}},"claims":[{{"task":0,"R":1}}]}}"#
            );
            assert!(
                matches!(Line::parse(&line), Err(ParseError::Refused(_))),
                "{line}"
            );
        }
    }
}

#[test]
fn set_late_refused_below_format_5() {
    let line = case("set-late-certified");
    let Line::Core(mut c) = Line::parse(&line).unwrap() else {
        panic!("a core case")
    };
    c.format = 4;
    for t in &mut c.facts.tasks {
        t.releases = None;
    }
    let err = Line::Core(c).to_line().unwrap_err();
    assert!(err.to_string().contains("set_late"), "{err}");
}

#[test]
fn system_helpers_read_the_case() {
    let line = case("chain-ext");
    let Line::System(s) = Line::parse(&line).unwrap() else {
        panic!("a system")
    };
    // The checker's totals for chain-ext's routes and chains.
    let expected: Vec<Value> = golden("rta-check-expected.jsonl")
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .filter(|v: &Value| v["id"] == "chain-ext")
        .collect();
    for (k, r) in s.routes.iter().flatten().enumerate() {
        let want = expected
            .iter()
            .find(|v| v["route"] == k as u64)
            .and_then(|v| v["total"].as_u64());
        if let Some(w) = want {
            assert_eq!(s.route_total(r.start, &r.streams), Some(w), "route {k}");
        }
    }
    for (k, c) in s.chains.iter().flatten().enumerate() {
        let want = expected
            .iter()
            .find(|v| v["chain"] == k as u64)
            .and_then(|v| v["total"].as_u64());
        if let Some(w) = want {
            assert_eq!(s.chain_total(c), Some(w), "chain {k}");
        }
    }
    let j = s.joint();
    assert_eq!(j.format, 13);
    assert!(j.routes.is_none() && j.chains.is_none());
    Line::System(j).to_line().unwrap();
}

#[test]
fn entry_totals_match_the_checker() {
    use ros_launch_manifest_cert::Line;
    let cases = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../proofs/tests/rta-check-cases.jsonl"
    ))
    .unwrap();
    for line in cases.lines() {
        let v: serde_json::Value = serde_json::from_str(line).unwrap();
        if v["id"] == "entry-routes" {
            let Line::System(s) = Line::parse(line).unwrap() else {
                panic!()
            };
            let r = &s.routes.as_ref().unwrap()[0];
            assert_eq!(
                s.route_entry_total(r.entry.unwrap(), r.start, &r.streams),
                Some(6)
            );
            let r2 = &s.routes.as_ref().unwrap()[2];
            assert_eq!(
                s.route_entry_total(r2.entry.unwrap(), r2.start, &r2.streams),
                None
            );
        }
        if v["id"] == "entry-chains" {
            let Line::System(s) = Line::parse(line).unwrap() else {
                panic!()
            };
            let chs = s.chains.as_ref().unwrap();
            assert_eq!(s.chain_total(&chs[0]), Some(10));
            assert_eq!(s.chain_total(&chs[3]), Some(12));
        }
    }
}
