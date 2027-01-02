#!/usr/bin/env python3
"""Check docs/design/guarantees.toml against the proof plan and this tree.

The ledger states, for every property in proof-plan.md section 4, how far each
of four kinds of evidence reaches: a Lean proof (`lean`), static analysis
(`static`), runtime enforcement (`runtime`) and runtime monitoring
(`monitor`). This check refuses:

  * a ledger whose property ids differ from the proof plan's, either way;
  * an unknown status, kind or repo, or a malformed pointer;
  * a `done` or `partial` cell with no evidence, or a `planned` or `n/a` cell
    with some;
  * an rlm pointer that does not resolve in this tree;
  * a `lean-decl` the Lean build did not produce, when `--lean-decls` names
    the build's declaration list.

Pointers into play_launch and nano-ros are checked for form only. Each of
those repositories resolves its own pointers against the ledger at the rlm
tag it pins.

It also checks the fact-field table (C1, #33): every key rta-check's decoder
reads (extracted from proofs/RtaCheck.lean) is structural or has a row, and
each row's class holds against the golden corpus:

  * `monitored` names the Lean monitor theorem;
  * `probed` names the realizer checks that probe it at build or launch;
  * `assumed` is labelled either by `echo` (the name appears under `assumed`
    in the goldens' answers for each of its formats) or as an `input` (a
    field of the case, read in each of its formats and echoed in none).

A row's formats are checked against the corpus both ways: each must read
(or echo) the key, and every format that reads or echoes it must be covered.

Usage: scripts/check_guarantees.py [--lean-decls FILE] [--self-test]
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    import tomli as tomllib

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "docs/design/guarantees.toml"
PLAN = ROOT / "docs/design/proof-plan.md"

COLUMNS = ("lean", "static", "runtime", "monitor")
STATUSES = ("done", "partial", "planned", "n/a")
NEEDS_EVIDENCE = ("done", "partial")
REPOS = ("rlm", "play_launch", "nano-ros")
KINDS = ("lean-decl", "rule", "symbol", "monitor-key", "test")

ID_RE = re.compile(r"^[a-z0-9]+(-[a-z0-9]+)*$")
SYMBOL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$")
TEST_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
LEAN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
PLAN_ROW_RE = re.compile(r"^\|\s*(P\d+[a-z]?)\s*\|")

DECODER = ROOT / "proofs/RtaCheck.lean"
CASES = ROOT / "proofs/tests/rta-check-cases.jsonl"
EXPECTED = ROOT / "proofs/tests/rta-check-expected.jsonl"
FACT_CLASSES = ("monitored", "probed", "assumed")
FACT_LABELS = ("echo", "input")
FACT_ROW_KEYS = {"key", "class", "labelled", "formats", "path", "monitor", "probes",
                 "realizer_monitor", "host_fact", "note"}
# How the decoder reads a key: `field`/`nat`/`optBool`/`str`/`end'` with the key
# as the last argument, `getObjVal?`, a `for k in [...]` loop, or a
# `List (String × Bool)` premise list.
_ACCESSOR_RE = re.compile(
    r"\b(?:field|nat|optBool|str|end')\s+"
    r"(?:\(?[A-Za-z_][\w.]*(?:\[[^\]\s]*\])?\)?\s+"
    r"(?:s!\"[^\"]*\"|\"[^\"]*\"|\([^()]*\)|[A-Za-z_][\w.]*)\s+)?"
    r"\"([A-Za-z_]\w*)\"")
_GETOBJ_RE = re.compile(r'getObjVal\?\s+"([A-Za-z_]\w*)"')
_FOR_RE = re.compile(r"for k in \[([^\]]*)\]")
_FLAGS_RE = re.compile(r"List \(String × Bool\)\s*:=\s*\[([^\]]*)\]")

# Rust crates of this workspace; their non-test sources are what an rlm
# `rule` or `symbol` pointer resolves against.
CRATE_DIRS = ("types", "check", "sched", "model", "derive", "route", "conformance", "oracle", "rlx")


def plan_ids(text: str) -> list[str]:
    """The property ids of section 4's table, in order."""
    ids, inside = [], False
    for line in text.splitlines():
        if line.startswith("## "):
            inside = line.startswith("## 4.")
            continue
        if inside:
            m = PLAN_ROW_RE.match(line)
            if m:
                ids.append(m.group(1))
    return ids


TEST_MOD_RE = re.compile(r"#\[cfg\(test\)\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*\{")


def strip_test_modules(text: str) -> str:
    """`text` without its `#[cfg(test)] mod … { … }` blocks.

    Only whole test modules go: a `#[cfg(test)]` on a single item early in a
    file must not hide the file's later non-test items. Braces are counted
    without parsing strings or comments, which is enough for rustfmt'd code.
    """
    out, pos = [], 0
    while (m := TEST_MOD_RE.search(text, pos)) is not None:
        out.append(text[pos:m.start()])
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        pos = i
    out.append(text[pos:])
    return "".join(out)


def rust_sources(root: Path) -> dict[Path, str]:
    """Non-test Rust text per file: tests/ dirs dropped, and each file's
    `#[cfg(test)]` modules removed."""
    out = {}
    for crate in CRATE_DIRS:
        base = root / crate
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.rs")):
            rel = path.relative_to(root)
            if "tests" in rel.parts or "target" in rel.parts:
                continue
            out[rel] = strip_test_modules(path.read_text(encoding="utf-8", errors="replace"))
    return out


ITEM_RE = r"\b(?:fn|struct|enum|const|static|trait|mod|type)\s+{name}\b"


def resolve_rule(ref: str, sources: dict[Path, str]) -> str | None:
    lit = f'"{ref}"'
    if any(lit in text for text in sources.values()):
        return None
    return f"no non-test source spells the rule id {lit}"


def resolve_symbol(ref: str, sources: dict[Path, str]) -> str | None:
    segs = ref.split("::")
    last, quals = segs[-1], segs[:-1]
    item = re.compile(ITEM_RE.format(name=re.escape(last)))
    hits = [p for p, text in sources.items() if item.search(text)]
    if quals:
        def qualifies(p: Path) -> bool:
            text = sources[p]
            stems = {part.removesuffix(".rs") for part in p.parts}
            for q in quals:
                if q in stems:
                    continue
                if re.search(rf"\bimpl\b[^{{;]*\b{re.escape(q)}\b", text):
                    continue
                return False
            return True

        hits = [p for p in hits if qualifies(p)]
    if not hits:
        return f"no item `{last}` defined where `{ref}` says"
    if len(hits) > 1:
        where = ", ".join(str(p) for p in hits[:4])
        return f"`{ref}` names {len(hits)} definitions ({where}); qualify it"
    return None


def decoder_keys(text: str) -> set[str]:
    """The JSON keys rta-check's decoder reads."""
    keys = {m.group(1) for m in _ACCESSOR_RE.finditer(text)}
    keys |= {m.group(1) for m in _GETOBJ_RE.finditer(text)}
    for m in _FOR_RE.finditer(text):
        keys |= set(re.findall(r'"(\w+)"', m.group(1)))
    for m in _FLAGS_RE.finditer(text):
        keys |= set(re.findall(r'"(\w+)"', m.group(1)))
    return keys


def corpus_formats(cases_text: str, expected_text: str) -> tuple[dict, dict, dict]:
    """Per key, the formats whose golden cases carry it; per name, the formats
    whose golden answers echo it under `assumed` at its top level; and per
    name, the formats that echo it at any depth (format 11 echoes its platform
    premises as a nested `premises` object)."""
    import json
    reads: dict[str, set[int]] = {}
    echoes: dict[str, set[int]] = {}
    nested: dict[str, set[int]] = {}
    fmt_of: dict = {}

    def walk(x, f):
        if isinstance(x, dict):
            for k, v in x.items():
                reads.setdefault(k, set()).add(f)
                walk(v, f)
        elif isinstance(x, list):
            for e in x:
                walk(e, f)

    for line in cases_text.splitlines():
        if not line.strip():
            continue
        case = json.loads(line)
        f = case.get("format")
        if isinstance(f, int):
            fmt_of[case.get("id")] = f
            walk(case, f)

    def inner(x, f):
        # every name inside an echoed object, at any depth
        if isinstance(x, dict):
            for k, v in x.items():
                nested.setdefault(k, set()).add(f)
                inner(v, f)

    def echo(x, f):
        if isinstance(x, dict):
            for k, v in x.items():
                if k == "assumed":
                    names = v.keys() if isinstance(v, dict) else [
                        n for e in v for n in (e.keys() if isinstance(e, dict) else [str(e)])]
                    for n in names:
                        echoes.setdefault(n, set()).add(f)
                        nested.setdefault(n, set()).add(f)
                    if isinstance(v, dict):
                        for val in v.values():
                            inner(val, f)
                echo(v, f)
        elif isinstance(x, list):
            for e in x:
                echo(e, f)

    for line in expected_text.splitlines():
        if not line.strip():
            continue
        out = json.loads(line)
        f = fmt_of.get(out.get("id"))
        if f is not None:
            echo(out, f)
    return reads, echoes, nested


def _pointer_errors(tag: str, ev: dict) -> list[str]:
    repo, kind, ref = ev.get("repo"), ev.get("kind"), ev.get("ref", "")
    if set(ev) - {"repo", "kind", "ref"}:
        return [f"{tag}: unknown key(s) {sorted(set(ev) - {'repo', 'kind', 'ref'})}"]
    if repo not in ("play_launch", "nano-ros"):
        return [f"{tag}: a realizer pointer names play_launch or nano-ros"]
    if kind not in ("rule", "symbol", "monitor-key", "test"):
        return [f"{tag}: kind {kind!r} is not rule, symbol, monitor-key or test"]
    form = {"symbol": SYMBOL_RE, "test": TEST_RE}.get(kind, ID_RE)
    if not form.match(ref):
        return [f"{tag}: malformed {kind}"]
    return []


def check_fact_fields(ledger: dict, keys: set[str], reads: dict, echoes: dict,
                      lean_decls: set[str] | None,
                      nested: dict | None = None) -> tuple[list[str], dict]:
    """`echoes` holds the names echoed at the top of `assumed`, which each need
    an echo row; `nested` the names echoed at any depth, which an echo row may
    name and an input row may not (default: `echoes`)."""
    if nested is None:
        nested = echoes
    errors: list[str] = []
    counts = {"echo": 0, "input": 0, "probed": 0, "monitored": 0}
    table = ledger.get("fact_fields", {})
    structural = set(table.get("structural", []))
    rows = ledger.get("fact_field", [])
    if not rows and not structural:
        return errors, counts
    for k in sorted(structural - keys):
        errors.append(f"fact_fields.structural: {k!r} is not a key the decoder reads")
    covered: dict[str, set[int]] = {}
    by_key: dict[str, list[dict]] = {}
    nonecho_keys: set[str] = set()
    for n, row in enumerate(rows):
        key = row.get("key")
        tag = f"fact_field[{n}] {key}"
        extra = set(row) - FACT_ROW_KEYS
        if extra:
            errors.append(f"{tag}: unknown key(s) {sorted(extra)}")
        cls, label = row.get("class"), row.get("labelled")
        formats = row.get("formats")
        if not isinstance(key, str) or not key:
            errors.append(f"{tag}: no key")
            continue
        if cls not in FACT_CLASSES:
            errors.append(f"{tag}: class {cls!r} is not one of {FACT_CLASSES}")
            continue
        if not isinstance(formats, list) or not formats or \
                not all(isinstance(f, int) for f in formats):
            errors.append(f"{tag}: formats must be a non-empty list of format numbers")
            continue
        fs = set(formats)
        if (cls == "assumed") != (label is not None):
            errors.append(f"{tag}: `labelled` is required on an assumed row, and only there")
            continue
        if label is not None and label not in FACT_LABELS:
            errors.append(f"{tag}: labelled {label!r} is not one of {FACT_LABELS}")
            continue
        if (cls == "monitored") != ("monitor" in row):
            errors.append(f"{tag}: `monitor` names a Lean declaration on a monitored row, and only there")
        elif cls == "monitored":
            ref = row["monitor"]
            if not isinstance(ref, str) or not LEAN_RE.match(ref):
                errors.append(f"{tag}: malformed monitor declaration")
            elif lean_decls is not None and ref not in lean_decls:
                errors.append(f"{tag}: the Lean build has no declaration {ref}")
        if (cls == "probed") != bool(row.get("probes")):
            errors.append(f"{tag}: `probes` is required on a probed row, and only there")
        for ev in row.get("probes", []):
            errors += _pointer_errors(f"{tag} probe", ev)
        if "realizer_monitor" in row and label != "input":
            errors.append(f"{tag}: `realizer_monitor` is a note on an input row only")
        for ev in row.get("realizer_monitor", []):
            errors += _pointer_errors(f"{tag} realizer_monitor", ev)
        hf = row.get("host_fact")
        if hf is not None and not (isinstance(hf, str) and hf.startswith("M.")):
            errors.append(f"{tag}: host_fact names an M.* host fact")
        by_key.setdefault(key, []).append(row)
        covered.setdefault(key, set()).update(fs)
        if label == "echo":
            counts["echo"] += 1
            missing = fs - nested.get(key, set())
            if missing:
                errors.append(f"{tag}: labelled by echo, but no golden answer of format(s) "
                              f"{sorted(missing)} echoes it")
            continue
        counts["input" if label == "input" else cls] += 1
        nonecho_keys.add(key)
        if key not in keys:
            errors.append(f"{tag}: not a key the decoder reads")
        missing = fs - reads.get(key, set())
        if missing:
            errors.append(f"{tag}: no golden case of format(s) {sorted(missing)} carries it")
        if label == "input":
            both = fs & nested.get(key, set())
            if both:
                errors.append(f"{tag}: an input row, but golden answers of format(s) {sorted(both)} "
                              "echo it; label those formats by echo")
    # both ways: each decoder key, and each echoed name, is covered
    for k in sorted(keys - structural):
        if k not in by_key:
            errors.append(f"decoder key {k!r}: neither structural nor in a fact_field row")
            continue
        gap = reads.get(k, set()) - covered.get(k, set())
        if gap:
            errors.append(f"decoder key {k!r}: format(s) {sorted(gap)} carry it but no row covers them")
    for name, fs in sorted(echoes.items()):
        rows_e = [r for r in by_key.get(name, []) if r.get("labelled") == "echo"]
        got = set().union(*(set(r["formats"]) for r in rows_e)) if rows_e else set()
        if fs - got:
            errors.append(f"echoed name {name!r}: golden answers of format(s) {sorted(fs - got)} "
                          "echo it but no echo row covers them")
    # a key that means two things in one format needs a path on each row
    for key, rs in by_key.items():
        for i in range(len(rs)):
            for j in range(i + 1, len(rs)):
                if set(rs[i]["formats"]) & set(rs[j]["formats"]) and \
                        not (rs[i].get("path") and rs[j].get("path") and rs[i]["path"] != rs[j]["path"]):
                    errors.append(f"fact_field {key}: two rows share a format; give each a distinct path")
    # the floor: an extractor that finds too little fails rather than passes
    if len(keys) < len(structural | nonecho_keys):
        errors.append(f"decoder key extraction found {len(keys)} keys, fewer than the "
                      f"{len(structural | nonecho_keys)} the table names; the extractor is broken")
    return errors, counts


def check(ledger: dict, plan: list[str], sources: dict[Path, str] | None,
          lean_decls: set[str] | None) -> tuple[list[str], list[str]]:
    errors, notes = [], []
    rows = ledger.get("property", [])
    seen: dict[str, int] = {}
    for row in rows:
        pid = row.get("id", "<missing id>")
        seen[pid] = seen.get(pid, 0) + 1
    for pid, n in seen.items():
        if n > 1:
            errors.append(f"{pid}: {n} rows")
    for pid in plan:
        if pid not in seen:
            errors.append(f"{pid}: in proof-plan section 4 but has no ledger row")
    for pid in seen:
        if pid not in plan:
            errors.append(f"{pid}: has a ledger row but is not in proof-plan section 4")

    unchecked_lean = 0
    for row in rows:
        pid = row.get("id", "<missing id>")
        if not row.get("title"):
            errors.append(f"{pid}: no title")
        extra = set(row) - {"id", "title", *COLUMNS}
        if extra:
            errors.append(f"{pid}: unknown key(s) {sorted(extra)}")
        for col in COLUMNS:
            cell = row.get(col)
            where = f"{pid}.{col}"
            if not isinstance(cell, dict):
                errors.append(f"{where}: missing")
                continue
            extra = set(cell) - {"status", "evidence", "note"}
            if extra:
                errors.append(f"{where}: unknown key(s) {sorted(extra)}")
            status = cell.get("status")
            if status not in STATUSES:
                errors.append(f"{where}: status {status!r} is not one of {STATUSES}")
                continue
            evidence = cell.get("evidence", [])
            if status in NEEDS_EVIDENCE and not evidence:
                errors.append(f"{where}: {status} with no evidence")
            if status not in NEEDS_EVIDENCE and evidence:
                errors.append(f"{where}: {status} but names evidence")
            if status == "partial" and not cell.get("note"):
                errors.append(f"{where}: partial with no note saying what is missing")
            for ev in evidence:
                repo, kind, ref = ev.get("repo"), ev.get("kind"), ev.get("ref", "")
                tag = f"{where} {repo}:{kind}:{ref}"
                if set(ev) - {"repo", "kind", "ref"}:
                    errors.append(f"{tag}: unknown key(s) {sorted(set(ev) - {'repo', 'kind', 'ref'})}")
                if repo not in REPOS:
                    errors.append(f"{tag}: repo is not one of {REPOS}")
                    continue
                if kind not in KINDS:
                    errors.append(f"{tag}: kind is not one of {KINDS}")
                    continue
                if (col == "lean") != (kind == "lean-decl"):
                    errors.append(f"{tag}: the lean column takes lean-decl pointers, and only it does")
                    continue
                if kind == "lean-decl" and repo != "rlm":
                    errors.append(f"{tag}: the Lean proofs live in rlm")
                    continue
                if kind == "monitor-key" and repo == "rlm":
                    errors.append(f"{tag}: rlm runs no monitors")
                    continue
                if kind == "test" and repo == "rlm":
                    errors.append(f"{tag}: cite rlm's own evidence as a rule, symbol or lean-decl")
                    continue
                form = {"lean-decl": LEAN_RE, "symbol": SYMBOL_RE, "test": TEST_RE}.get(kind, ID_RE)
                if not form.match(ref):
                    errors.append(f"{tag}: malformed {kind}")
                    continue
                if repo != "rlm":
                    continue
                if kind == "lean-decl":
                    if lean_decls is None:
                        unchecked_lean += 1
                    elif ref not in lean_decls:
                        errors.append(f"{tag}: the Lean build has no such declaration")
                    continue
                if sources is None:
                    continue
                why = (resolve_rule if kind == "rule" else resolve_symbol)(ref, sources)
                if why:
                    errors.append(f"{tag}: {why}")
    if unchecked_lean:
        notes.append(f"{unchecked_lean} lean-decl pointer(s) not resolved: no --lean-decls given "
                     "(the proofs job resolves them)")
    return errors, notes


def self_test() -> int:
    plan = plan_ids("## 4. Catalogue\n| P1 | a |\n| P2a | b |\n## 5. Next\n| P9 | not here |\n")
    assert plan == ["P1", "P2a"], plan
    planned = {c: {"status": "planned"} for c in COLUMNS}
    good = {"property": [{"id": "P1", "title": "t", **planned},
                         {"id": "P2a", "title": "t", **planned}]}
    src = {Path("check/src/rules/x.rs"): 'impl Rule for X { fn id(&self) -> &str { "x-rule" } }\nfn judge() {}\n',
           Path("check/src/graph.rs"): "pub fn judge() {}\n"}
    cases = []

    def run(ledger, lean=None):
        return check(ledger, plan, src, lean)[0]

    cases.append(("clean", run(good), 0))
    missing = {"property": good["property"][:1]}
    cases.append(("row missing", run(missing), 1))
    extra = {"property": good["property"] + [{"id": "P7", "title": "t", **planned}]}
    cases.append(("row not in plan", run(extra), 1))
    bare = {"property": [dict(good["property"][0], static={"status": "done"}), good["property"][1]]}
    cases.append(("done without evidence", run(bare), 1))
    ok_rule = {"property": [dict(good["property"][0], static={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "rule", "ref": "x-rule"}]}), good["property"][1]]}
    cases.append(("rule resolves", run(ok_rule), 0))
    bad_rule = {"property": [dict(good["property"][0], static={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "rule", "ref": "no-such-rule"}]}), good["property"][1]]}
    cases.append(("rule missing", run(bad_rule), 1))
    amb = {"property": [dict(good["property"][0], static={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "symbol", "ref": "judge"}]}), good["property"][1]]}
    cases.append(("ambiguous symbol", run(amb), 1))
    qual = {"property": [dict(good["property"][0], static={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "symbol", "ref": "graph::judge"}]}), good["property"][1]]}
    cases.append(("qualified symbol", run(qual), 0))
    ext = {"property": [dict(good["property"][0], runtime={"status": "done", "evidence": [
        {"repo": "nano-ros", "kind": "symbol", "ref": "anything::here"}]}), good["property"][1]]}
    cases.append(("external pointer: form only", run(ext), 0))
    ext_test = {"property": [dict(good["property"][0], monitor={"status": "partial", "note": "n", "evidence": [
        {"repo": "play_launch", "kind": "test", "ref": "a_test_name"}]}), good["property"][1]]}
    cases.append(("external test pointer", run(ext_test), 0))
    rlm_test = {"property": [dict(good["property"][0], monitor={"status": "partial", "note": "n", "evidence": [
        {"repo": "rlm", "kind": "test", "ref": "a_test_name"}]}), good["property"][1]]}
    cases.append(("test pointer into rlm", run(rlm_test), 1))
    bad_test = {"property": [dict(good["property"][0], monitor={"status": "partial", "note": "n", "evidence": [
        {"repo": "nano-ros", "kind": "test", "ref": "mod::name"}]}), good["property"][1]]}
    cases.append(("test pointer is a bare name", run(bad_test), 1))
    lean = {"property": [dict(good["property"][0], lean={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "lean-decl", "ref": "RlmProofs.thm"}]}), good["property"][1]]}
    cases.append(("lean decl present", run(lean, {"RlmProofs.thm"}), 0))
    cases.append(("lean decl absent", run(lean, {"RlmProofs.other"}), 1))
    wrongcol = {"property": [dict(good["property"][0], static={"status": "done", "evidence": [
        {"repo": "rlm", "kind": "lean-decl", "ref": "RlmProofs.thm"}]}), good["property"][1]]}
    cases.append(("lean-decl outside lean column", run(wrongcol), 1))
    stripped = strip_test_modules(
        "#[cfg(test)]\nfn helper() {}\nfn kept() {}\n#[cfg(test)]\nmod tests {\n fn gone() { if x { } }\n}\nfn after() {}\n")
    cases.append(("item cfg(test) keeps later items",
                  [] if "fn kept" in stripped and "fn after" in stripped else ["lost"], 0))
    cases.append(("test module dropped", ["kept"] if "fn gone" in stripped else [], 0))
    snippet = ('let a ← nat j "" "cost"\nlet b ← optBool t s!"{p}" "waits"\n'
               'let c ← nat ss[k] p "best"\nmatch o.getObjVal? "releases" with\n'
               'for k in ["executor", "test"] do\n'
               'let flags : List (String × Bool) :=\n  [("fifo", true), ("throttling", false)]\n'
               'out := Json.mkObj [("holds", false)]\n')
    got = decoder_keys(snippet)
    want_keys = {"cost", "waits", "best", "releases", "executor", "test", "fifo", "throttling"}
    cases.append(("decoder keys", [] if got == want_keys else [sorted(got ^ want_keys)], 0))
    reads = {"cost": {1, 2}, "best": {6}, "locks": {1, 15}}
    echoes = {"best": {6}, "lossless": {7}, "locks": {15}}
    keys = {"cost", "best", "locks", "id"}
    base = {"fact_fields": {"structural": ["id"]}, "fact_field": [
        {"key": "cost", "class": "assumed", "labelled": "input", "formats": [1, 2]},
        {"key": "best", "class": "assumed", "labelled": "echo", "formats": [6]},
        {"key": "lossless", "class": "assumed", "labelled": "echo", "formats": [7]},
        {"key": "locks", "class": "assumed", "labelled": "input", "formats": [1]},
        {"key": "locks", "class": "assumed", "labelled": "echo", "formats": [15]}]}

    def ff(ledger, k=keys):
        return check_fact_fields(ledger, k, reads, echoes, None)[0]

    def with_rows(rows):
        return {"fact_fields": base["fact_fields"], "fact_field": rows}

    cases.append(("fact table clean", ff(base), 0))
    cases.append(("decoder key with no row", ff(with_rows(base["fact_field"][1:])), 1))
    cases.append(("format not covered", ff(with_rows([dict(base["fact_field"][0], formats=[1])]
                                                     + base["fact_field"][1:])), 1))
    cases.append(("format that never reads it", ff(with_rows([dict(base["fact_field"][0], formats=[1, 2, 3])]
                                                            + base["fact_field"][1:])), 1))
    cases.append(("echoed name without echo row", ff(with_rows(base["fact_field"][:2] + base["fact_field"][3:])), 1))
    cases.append(("input row that is echoed", ff(with_rows(base["fact_field"][:3] + [
        {"key": "locks", "class": "assumed", "labelled": "input", "formats": [1, 15]},
        base["fact_field"][4]])), 2))
    cases.append(("probed without probes", ff(with_rows([
        {"key": "cost", "class": "probed", "formats": [1, 2]}] + base["fact_field"][1:])), 1))
    cases.append(("probed with a probe", ff(with_rows([
        {"key": "cost", "class": "probed", "formats": [1, 2],
         "probes": [{"repo": "nano-ros", "kind": "symbol", "ref": "a::b"}]}] + base["fact_field"][1:])), 0))
    cases.append(("monitored declaration absent", check_fact_fields(with_rows([
        {"key": "cost", "class": "monitored", "formats": [1, 2], "monitor": "RlmProofs.x"}]
        + base["fact_field"][1:]), keys, reads, echoes, {"RlmProofs.y"})[0], 1))
    cases.append(("clash needs paths", ff(with_rows(base["fact_field"] + [
        {"key": "cost", "class": "assumed", "labelled": "input", "formats": [2]}])), 1))
    cases.append(("clash with paths", ff(with_rows([dict(base["fact_field"][0], path="a.cost")]
        + base["fact_field"][1:] + [
        {"key": "cost", "class": "assumed", "labelled": "input", "formats": [2], "path": "b.cost"}])), 0))
    cases.append(("structural key the decoder does not read",
                  ff({"fact_fields": {"structural": ["id", "nope"]}, "fact_field": base["fact_field"]}), 1))
    cases_t = '{"id": "a", "format": 11, "facts": {"pool": {"confined": true}}}\n'
    answers_t = ('{"id": "a", "task": 0, "answer": "bounded", '
                 '"assumed": {"premises": {"confined": true}, "streams": [0]}}\n')
    r11, e11, n11 = corpus_formats(cases_t, answers_t)
    cases.append(("nested echo seen", [] if n11.get("confined") == {11} and "confined" not in e11
                  and e11.get("premises") == {11} else [str((e11, n11))], 0))
    nested_input = {"fact_fields": {"structural": ["facts", "pool"]}, "fact_field": [
        {"key": "confined", "class": "assumed", "labelled": "input", "formats": [11]},
        {"key": "premises", "class": "assumed", "labelled": "echo", "formats": [11]},
        {"key": "streams", "class": "assumed", "labelled": "echo", "formats": [11]}]}
    cases.append(("input row echoed inside a nested object",
                  check_fact_fields(nested_input, {"facts", "pool", "confined"}, r11, e11, None, n11)[0], 1))
    nested_echo = dict(nested_input, fact_field=[dict(nested_input["fact_field"][0], labelled="echo")]
                       + nested_input["fact_field"][1:])
    cases.append(("nested echo row", check_fact_fields(
        nested_echo, {"facts", "pool", "confined"}, r11, e11, None, n11)[0], 0))
    floor = [e for e in ff(base, set()) if "extractor is broken" in e]
    cases.append(("extractor floor", floor, 1))
    failed = [(name, errs) for name, errs, want in cases if len(errs) != want]
    for name, errs in failed:
        print(f"self-test FAILED: {name}: {errs}")
    if not failed:
        print(f"check_guarantees: self-test OK ({len(cases)} cases)")
    return 1 if failed else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lean-decls", type=Path,
                    help="file listing the Lean build's declaration names, one per line")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if self_test():
        return 1
    with LEDGER.open("rb") as f:
        ledger = tomllib.load(f)
    plan = plan_ids(PLAN.read_text(encoding="utf-8"))
    lean = None
    if args.lean_decls:
        lean = {l.strip() for l in args.lean_decls.read_text().splitlines() if l.strip()}
    errors, notes = check(ledger, plan, rust_sources(ROOT), lean)
    reads, echoes, nested = corpus_formats(CASES.read_text(encoding="utf-8"),
                                           EXPECTED.read_text(encoding="utf-8"))
    ff_errors, ff_counts = check_fact_fields(
        ledger, decoder_keys(DECODER.read_text(encoding="utf-8")), reads, echoes, lean, nested)
    errors += ff_errors
    for n in notes:
        print(f"note: {n}")
    if errors:
        print(f"check_guarantees: {len(errors)} problem(s) in {LEDGER.relative_to(ROOT)}:")
        for e in errors:
            print(f"  {e}")
        return 1
    rows = ledger.get("property", [])
    counts = {c: {s: 0 for s in STATUSES} for c in COLUMNS}
    for row in rows:
        for c in COLUMNS:
            counts[c][row[c]["status"]] += 1
    summary = "; ".join(f"{c} " + " ".join(f"{s}={n}" for s, n in counts[c].items() if n)
                        for c in COLUMNS)
    print(f"check_guarantees: OK, {len(rows)} properties ({summary})")
    if ledger.get("fact_field"):
        print(f"C1: {ff_counts['echo']} facts labelled by echo, {ff_counts['input']} carried only as "
              f"case inputs, {ff_counts['probed']} probed, {ff_counts['monitored']} monitored")
    return 0


if __name__ == "__main__":
    sys.exit(main())
