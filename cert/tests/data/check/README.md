# The `check` differential

`cert/src/check.rs` (the cert crate's `check` feature) ports the proved
response-time check (`RlmProofs.Check.answer` and `answerAll`, and
`answerTail` and `answerAllTail`, which charge a pass's tail to the jobs
before it), with the lock facts it judges under a ceiling protocol or
priority inheritance, to Rust. The port and the Lean checker live in this
repository and are kept equal. This directory holds generated evidence that
the port answers as the Lean checker does; the checker's own goldens
(`proofs/tests/rta-check-cases.jsonl`) are the other half, compared by the
test `check::tests::the_port_answers_every_golden_case_exactly_as_the_lean_checker_does`.

- `cases.jsonl`: 1400 cores in the `rta-check` case format, written by
  `scripts/gen-check-cases.py` (fixed seeds). Each claim
  holds the analysis's own fixed points for its task, left as found or
  perturbed (a bound one too small, an early start, a dropped job, less
  blocking, a shorter busy period, one unit less of the pass count than
  the check asks, a burst's bound at its period, or larger numbers than
  needed), and some cores state a premise as broken or leave it unstated.
  The first 600 are format 1. The next 200 are format 2 and state a tail
  with each level's cost (`facts.tail_cost`): most claims hold the fixed
  points over the charged costs, some over the plain ones (so the charge
  breaks the bound), and some cores have a task holding a level above its
  own on a charged level (refused), leave a level's cost unlisted (cost 0),
  or state no tail at all (the costs are not read). The next 200
  are format 3 and state one or two shared locks (`facts.lock_facts`,
  `facts.nested`): most are under a ceiling protocol or priority
  inheritance with every section stated and none nested, so the claims hold
  the fixed points with each section (or, under inheritance, the sum of
  every task behind) in the blocking; some break one premise of the judged
  locks (a plain lock, a section not stated, a ceiling below a taker, nested
  or unstated nesting), and some state `locks` false or not at all beside
  the facts. The next 200 are format 4 and state each task's own tail
  (`facts.tail_cost` by `task`), where `R` ends (`r_ends`, the end of the
  tail or of the callback) and the lock the tails run under
  (`facts.tail_lock`): most claims hold the fixed points over each task's
  cost plus its own tail, with the tail lock a ceiling at the most urgent
  level and each tailed task's longest hold as its section; some hold them
  over the plain costs (so the charge breaks the bound), and some leave a
  hold or handoff unstated or state a section shorter than the hold.
  The last 200 are format 5: format 4 cases from a seed of their own,
  each task stating its releases `proved`, `unproved` or nothing, so the
  claims reach `unanalysable releases` (an unproved task on the claim's
  level or a more urgent one) beside every format 4 answer.
- `lean-answers.jsonl`: what this repository's `rta-check` prints for those
  cases.

The test `check::tests::the_port_answers_every_generated_case_as_the_lean_checker_does`
compares the port's answer to every one of them, and fails if the cases stop
reaching each kind of answer. The test
`check::tests::the_least_claim_is_accepted_and_no_larger_than_any_accepted_claim`
uses the same cases.

The cases are made by a script with fixed seeds, so they change only when
the script does. The answers change when the Lean check does: remake them in
the same change, with the Lean toolchain installed, from the repository
root:

```sh
python3 scripts/gen-check-cases.py > cert/tests/data/check/cases.jsonl
(cd proofs && lake build rta-check)
proofs/.lake/build/bin/rta-check \
    < cert/tests/data/check/cases.jsonl \
    > cert/tests/data/check/lean-answers.jsonl
```

`rta-check` exits 1 here, because some cases are refused on purpose; the
refusals are answer lines too.
