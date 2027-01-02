# The `rta-check` case format

**Status: stable from v0.3.70, format 5; format 6 (a system) from v0.3.76; format 7 (routes across a system) from v0.3.81; format 8 (deadline-miss claims) format 9 (a cluster under global fixed priority) and format 10 (chains through nodes outside the system) from v0.3.82; format 11 (a pool of workers) and format 12 (a cluster with interrupt sources) from v0.3.83; format 13 (a system judged jointly) from v0.3.84; format 14 (a core below a pool) from v0.3.85; format 15 (a cluster with sections and spin locks) and format 16 (with suspension locks) from v0.3.88; format 17 (with priority-inheritance mutexes) from v0.3.92; format 18 (a route with an entry stream) from v0.3.95; format 19 (sampled hops) and format 20 (a route that starts at a silence) from v0.3.96; format 21 (stream trees) from v0.3.99; format 22 (curve hops) from v0.3.102; format 23 (enforced budgets) from v0.3.103.** A released format number never
changes meaning. New facts get a new number, and an older number stays
decodable unless the CHANGELOG says it is refused (since v0.3.70, formats 1
to 4 naming `releases` are refused). `lake exe rta-check` (`RtaCheck.lean`)
reads it. It covers response-time claims on one core, a system of cores
(format 6), routes across a system's streams (format 7), deadline-miss
claims on one core (format 8), a cluster under global fixed priority
(format 9), chains of routes through nodes outside a system (format 10), a pool of workers on a set of CPUs (format 11), a cluster with interrupt sources (format 12), a system whose streams are judged jointly (format 13), a core below a pool on one of its CPUs (format 14), a cluster with non-preemptive sections and spin locks (format 15), one with FIFO suspension locks (format 16), one with priority-inheritance mutexes (format 17), routes that start at a publication inside the system (format 18), routes through sampled hops (format 19), routes that start at a silence (format 20), chains of message-released callbacks on one core counted per root release (format 21), routes with hops into callbacks released by their own stated arrivals (format 22), and a core whose budgets are enforced (format 23). Certificates for hazard bounds are a
different format, which does not exist yet.

**Prebuilt binaries.** Each release tag's GitHub release carries
`rta-check-<tag>-x86_64-linux.tar.gz` and `rta-check-<tag>-aarch64-linux.tar.gz`,
each with a `.sha256` (`.github/workflows/rta-check-release.yml`). Each is built
from the tagged tree after the proofs build, the axiom audit and the golden
cases pass there, then stripped and checked against the golden cases again.
The binary links only the C library (glibc 2.25 or later). Building from
source, `lake build rta-check` in `proofs/`, gives the same checker.

`rta-check` checks response-time claims with `RlmProofs.Check.answer` and
`answerAll` (`Check/Response.lean`). It adds no logic of its own: it decodes a
case, calls the checker, and prints its answer. Three tools are meant to share
the format:
- nano-ros's Rust port of `Check.answer`, which runs a differential test
  against this executable on exported cases;
- nano-ros #6657's export of the cases its `rta` analysed;
- play_launch's response-time engine (`ros-launch-rt-engine`), whose verdicts
  are checked as certificates.

## Shape

The input is **JSON Lines**: one case per line, so a producer that streams
many cores (nano-ros #6657) can be checked as it writes. A case is one core:
what an analysis states of it (`CoreFacts`), plus the claims to check on it
(one `Found` and one `R` per claimed task). Shown here across lines for
reading; on the wire each case is one line.

```json
{
  "format": 1,
  "id": "bounded-0042",
  "producer": { "name": "ros-launch-rt-engine", "version": "0.3.66" },
  "facts": {
    "tasks": [
      { "level": 0, "rank": 0, "threshold": 0, "cost": 2, "period": 10, "jitter": 0,
        "budgeted": false, "suspends": false, "waits": false, "bursts": false },
      { "level": 1, "rank": 0, "threshold": 1, "cost": 3, "period": 20, "jitter": 1,
        "budgeted": false, "suspends": false, "waits": false, "bursts": false }
    ],
    "locks": false,
    "tail": false,
    "slot": [0, 1]
  },
  "origin": "actual",
  "check": "answer",
  "claims": [
    { "task": 1, "R": 6,
      "found": { "blocking": 0, "length": 5, "starts": [2], "ends": [5] } }
  ]
}
```

**Format 2** (rlm #123) is format 1 with `facts.tail_cost`: the cost of the
work a level's pass does after its callbacks. With `tail: true` and a tail
cost, the check charges each level's tail to the cost of each of that level's
tasks (`Check/Tail.lean`); with `tail: true` and no cost it answers
`unanalysable tail`, as format 1 does. A format 1 case that names `tail_cost`
is a decode error, so a format 1 reader can never misread a format 2 case as
one without a tail. Every format 1 case has the same answer under format 2.

**Format 3** (rlm #124) is format 2 with `facts.lock_facts` and
`facts.nested`: each lock the core's tasks share, with its protocol, its
ceiling and each taker's longest section, and whether a section ever nests
inside another. With `locks: true`, the check judges the core when every lock
is under a ceiling protocol (`"ceiling"`) with a ceiling at least as urgent as
every taker, every taker's section is stated and `nested` is `false`; the
blocking a claim states must then also cover the longest section, on a lock
whose ceiling is the claim's level or more urgent, of each task behind it.
Priority inheritance (`"inherit"`, the ceiling stated as the most urgent
taker's level) is judged the same way, and where any lock inherits, the
blocking must also cover the sum over every task behind the claim of its
cost, if it blocks by its threshold, or else its longest such section.
A plain lock (`"plain"`) is judged only when every taker is on one level
`l` (rlm #138): it is then analysed as a ceiling lock with ceiling `l`, its
stated ceiling not read, so its sections add nothing to the blocking of a
more urgent level, and a claim gets the answer it would with the lock stated
as `"ceiling"` at `l`. That rests on a premise the realizer monitors
(`Rta.SingleLevelPlain`): one CPU, no critical section that suspends, no yield
to a job of the same level while holding, and no mutex shared with another
process (`meta.middleware_env` is the evidence for the last). A plain lock with
takers on two levels or more, or with none, stays `unanalysable lock`.
Since v0.3.93, `"nested": true` is judged too when every lock of the core is
plain with all its takers on one level: no taker ever waits for such a lock,
whatever it already holds, so a nested section only lengthens the section
around it, and each stated section must include the sections nested inside
it. With any other lock, `nested: true` stays `unanalysable lock`. An older
binary answers those cases `unanalysable lock`, which is sound.
Otherwise `locks: true` stays `unanalysable lock`, as in formats 1 and 2. A
format 1 or 2 case that names `lock_facts` or `nested` is a decode error.
Every format 1 and 2 case has the same answer under format 3. A format 3 to
5 case with a single-level plain lock answered `unanalysable lock` before
v0.3.70 and is judged since; no field was added.

**Format 4** (rlm #129) is format 3 with each task's own tail and a choice
of where `R` ends. `facts.tail_cost` lists, per **task**, the tail its job
causes (its component's tick plus the executor's hold work), as
`{ "task", "cost" }`; an entry that names `level` is a decode error, and a
task the list does not name costs 0. The top-level field `r_ends` is
required and says which event `R` ends at:
- `"tail"`: at the end of the job's tail. Each task's tail is charged to that
  task's cost (`answerTaskTail`, `answerAllTaskTail`, `Check/OwnTail.lean`);
  this is format 2's `answerTail` with the cost per task.
- `"callback"`: at the end of the callback, the event nano-ros reports
  deadlines on (`answerOwnTail`, `answerAllOwnTail`). Every job that can delay
  the claimed one carries its own tail, earlier jobs of the claimed task
  included; the claimed job's finish counts its callback's cost only. A level
  whose callbacks may take several messages in one dispatch (`bursts`, or
  unstated) is `unanalysable burst` under `"check": "answer"`, as for any
  format, and is judged under `"answerAll"` (rlm #142,
  `Check/OwnTailBursts.lean`): each task of the level that may burst has its
  bound to the end of its job, tail included, derived from its own claim's
  numbers (each end raised until the finish holds with its cost plus its tail
  cost), checked from the nominal release, and asked strictly below its
  period, so that its job is done before its next message arrives. The
  claimed task's own finish is then checked as on a level in rank order (or
  by the pass count where a task of the level `waits`), from its claim's own
  `origin`. No field was added; a case that answered `burst` this way under
  `answerAll` now answers `bounded` or `not_shown`, or `invalid` where its
numbers make no core (checked first, as `answerAll` does). The bound holds of the
  whole-drain executor and of option C alike: option C's out-of-turn starts
  are bursts in the model's sense (`RunsAllCut.of_optionC`). It does not judge
  a backlog (a burster's job not done before its next message), which only
  option C's own window bound could.

Format 4 may also name the lock the tails run under (rlm #129, D5):
`facts.tail_lock` is `{ "lock", "hold", "handoff" }`. `lock` is the place in
`lock_facts` of the executor's lock, stated there as an ordinary lock: its
ceiling the most urgent level that shares the executor, its takers every
task with a nonzero tail cost, each with its longest hold as its `section`.
`hold` is `"per_piece"` (the lock is let go after each piece of the tail) or
`"whole_tail"`, and `handoff` whether letting it go hands it to the most
urgent job waiting. Per piece with a handoff, a section is the hold work plus
one piece, as stated. Otherwise the section must cover the task's `cost`
plus its tail cost, the callback in progress and the whole tail; a smaller
one is `unanalysable tail`. So is an absent or `null` `hold` or `handoff`, a
task with a tail cost that is no taker, and a taker whose threshold is more
urgent than the lock's ceiling. The blocking a claim states must cover the
section of each less urgent taker, as for any lock under format 3.

Without `tail_lock`, a task with a nonzero tail cost whose threshold is not
its level is `unanalysable tail`, and with or without it so is `tail: true`
with no `tail_cost`. A format 1
to 3 case that names `r_ends` is a decode error, and formats 1 to 3 keep
their answers.

**Format 5** is format 4 with an optional per-task field,
`facts.tasks[m].releases`: `"proved"` or `"unproved"`, whether the task's
releases are proved to keep its `period` and `jitter`. Absent or `null` is
`"proved"`, and any other value is a decode error. A message-released
callback, whose publisher's rate nothing proves, is `"unproved"`; its
`period` and `jitter` are still required, and read only as numbers. A claim
about task `k` is answered `unanalysable releases` when some task of `k`'s
level or a more urgent one (a smaller `level`) is unproved; the cut is by
level, so a task on `k`'s level ranked behind it counts too. A less urgent
unproved task refuses nothing: it holds `k` up only by blocking, through its
cost and its sections, and the answer is the one format 4 gives. Precedence:
`invalid` (a period of 0, a threshold less urgent than its level, or tasks of
one slot that differ in level or rank) first, then `releases`, then every
other refusal in format 4's order. The checks are `answerTaskTailRel`,
`answerOwnTailRel` and their `answerAll` forms (`Check/Releases.lean`); a
`bounded` is proved with the release premise only for the tasks of `k`'s
level or a more urgent one (`answerTaskTailRel_sound`). A format 1 to 4 case
that names `releases` is a decode error, and formats 1 to 4 keep their
answers.

**A mode change in format 5** (#35, P1b) needs no format of its own. For
any offset of the new mode, asynchronous included, state the **union**: every
task of either mode, each at its larger cost. A `bounded` then holds of every
job across the transient (`answer_sound`: a job a task releases outside its
mode is a job of cost 0). From an **idle instant** the new mode starts at
(every job released before it done by it), state the **new mode's facts**:
the union's tasks, an old one with cost 0. A `bounded` then holds of every job
released from that instant on (`Check/ModeChange.lean`,
`answerTaskTailRel_restart_sound`). That the instant is idle is the
realizer's premise.

The union is a valid reading only if it covers both modes, so a task in both
modes whose facts change is stated as follows:

- **Cost, period, jitter or burst changes.** State the larger cost, the
  smaller period, the larger jitter and the larger burst. The union's releases
  must cover both modes' releases.
- **Level, rank or threshold changes.** State the task as two tasks, the old
  version and the new version, each at its own place. One task cannot sit at
  two places in the order.
- **The executor's configuration.** Across the transient it must be the
  union's. That is a realizer premise: an executor rebuilt at the switch with
  only the new mode's levels does not keep the union's rules while old jobs
  are still running.

The carry-over as supply the new mode loses until it drains is not analysed
(#246), so between the switch and the idle instant the union's bound is the
one that holds.

**Format 6** (rlm #165) is a *system*: one line holding several cores'
cases and the **streams** between them, which proves the releases of a
callback that a message releases instead of taking them on trust.

```json
{"format": 6, "id": "...", "producer": {...},
 "cases": [ <format 5 case>, ... ],
 "streams": [ {"consumer": {"case": 1, "task": 0},
               "producer": {"case": 0, "task": 0},
               "best": 0, "dmin": 0, "dmax": 1} ]}
```

- Each case is format 5. A task may state `"releases": "stream"`. Outside a
  system that value is a decode error.
- A stream names its consumer (a task stated `"stream"`, one stream each),
  its producer, the producer's stated best case `best` (0 where none), and
  the delivery range `[dmin, dmax]`.
- A stream **holds** when:
  - its producer's claim is answered `bounded`, with `R`, under the releases
    of the streams that held a round before;
  - the two tasks have one `period`;
  - `best + dmin ≤ R + dmax`;
  - the consumer's `jitter` is at least the producer's plus
    `(R + dmax) - (best + dmin)`: the hop of `meets_downstream`
    (`Check/RouteArrivals.lean`).

  The streams that hold are built up from none (`Check/System.lean`,
  `established`), so a stream whose producer's bound reads its own consumer's
  releases never holds. That covers a subscriber more urgent than its
  publisher on one core, and two chains crossing two cores both ways: the
  cycles rlm #140 leaves open are refused, not assumed.
- Each case is answered as format 5, with a `"stream"` task's releases proved
  when its stream holds and unproved otherwise. A stream that fails therefore
  shows as `unanalysable releases` on the claims it holds up.
  `established_stratified` states what holds: each stream rests only on
  streams that held a round earlier, so ordered by round they feed forward,
  as `meets_of_check` asks.
- The answers are printed per case, under each case's `id`.
- Then, for each stream that holds, one line under the system's `id`:
  `{"id": ..., "stream": k, "assumed": {"best": b, "dmin": l, "dmax": h}}`
  (`best` only where above 0). These are stated, never checked: one
  overstated makes the consumer's jitter too small, so a reader that takes a
  `bounded` as proved also takes these as assumed.
- **What `bounded` means in a system** (`Check/SystemRuns.lean`):
  `system_sound`, every claim answered `bounded` holds in every run that
  keeps each core's scheduling rules, each `"proved"` task's period and
  jitter, and the link of each stream that holds (a refused stream is
  assumed nothing): the consumer's job `j` is released by the
  message the producer's job `σ j` emits no sooner than `best` after its
  release and no later than its end (its callback, for `r_ends:
  "callback"`), delivered within `[dmin, dmax]`. `system_meets` gives the
  consumer of each stream that holds its stated period and jitter. The
  checker answers with the definitions these theorems are about
  (`Case5.answers`, `views`, `systemRel`).

A decode error anywhere in the system is one `error` line under the system's
`id`. The `sys-` cases show:
- a feed-forward pair, a chain of three cores, and a best case and delivery
  floor that pass;
- each with a twin whose jitter is one short, which is refused;
- a crossed pair and an upward stream on one core, refused as cycles;
- a period that differs, a best case above the bound, and a `"stream"` task
  with no stream, all refused.

**Format 7** (rlm #30) is format 6 plus **routes**: chains of tasks joined
by the system's streams, each checked against a stated bound.

```json
{"format": 7, "id": "...", "producer": {...},
 "cases": [ ... ], "streams": [ ... ],
 "routes": [ {"start": {"case": 0, "task": 0}, "streams": [0], "bound": 6} ]}
```

- A route names its first task, the streams it crosses in order (each one's
  consumer is the next task), and a `bound` in the cases' time unit. An
  empty `streams` is a route of its first task alone.
- The cases and streams are answered exactly as in format 6. Then one line
  per route under the system's `id`, after the streams' lines:
  - `{"id": ..., "route": k, "answer": "certified", "total": n,
    "assumed": {"lossless": [s, ...]}}` when every task on the route is
    answered `bounded`, every stream exists, holds, and has the task before
    it as its producer, and `n`, the sum of the tasks' `R` and the streams'
    `dmax`, is at most `bound`;
  - `{"id": ..., "route": k, "answer": "exceeds", "total": n}` when the walk
    succeeds and `n` is over `bound`;
  - `{"id": ..., "route": k, "answer": {"unknown": why}}` otherwise, `why`
    being the first fault met: `{"not_bounded": {"case": c, "task": t}}`,
    `{"no_stream": s}`, `{"not_from": {"stream": s, "task": {...}}}` (the
    stream's producer is not that task) or `{"not_held": s}`.
- **What `certified` means** (`Link/RouteCheck.lean`, `route_check_sound`):
  on every run that keeps the system (as `system_sound` reads it) and
  delivers each stream of the route as stated, losing no message and with
  one emission per publish (`Delivers`), a change the first task takes from
  outside the system at `t` shows in an output of the last task by
  `t + bound`. The route's first task must read from outside the system and
  the output must be one of the last task's; those are names the realizer
  states, not facts the checker sees. No loss is stated, never checked,
  hence `assumed.lossless`.
- Not answered: routes that meet (`sync`), caches and timer legs across
  cores, earliest bounds. `routes` in a format 6 line is a decode error.

The `route-` cases show a certified route, one over its bound, a route
stated against its stream, a stream that does not exist, a stream that does
not hold, a three-core chain, and `routes` refused in format 6.

**Format 10** (rlm #30) is format 7 plus **chains**: routes joined by
external legs, for a chain that passes through a node with no case of its
own (not real-time, or on a CPU outside the system).

```json
{"format": 10, ..., "cases": [...], "streams": [...], "routes": [...],
 "chains": [{"legs": [
     {"route": {"start": {"case": 0, "task": 0}, "streams": [1]}},
     {"external": {"from_out": "/relay/out", "bound": 5}},
     {"route": {"start": {"case": 2, "task": 0}, "streams": []}}],
   "bound": 12}]}
```

- `legs` alternate routes (as format 7's: a first task and the streams it
  crosses) and external legs, starting and ending with a route.
- An external leg's `bound` is stated: from the route before it publishing
  on its output to the route after it taking that change from outside,
  covering transport in, the node with no case, and transport out.
  `from_out` names where it comes from, for the reader; the checker does
  not read it. The route after an external leg starts at a task released
  from outside the system.
- One line per chain, after the routes' lines:
  `{"id": ..., "chain": k, "answer": "certified", "total": n, "assumed":
  {"lossless": [...], "legs": [{"from_out": ..., "bound": D}, ...]}}` when
  every route walks as format 7's does and `n`, the routes' totals plus the
  legs' bounds, is at most `bound`; `"exceeds"` with `total` when it is
  over; `{"unknown": {"segment": i, "why": ...}}` naming the first route at
  fault, counted from 0, with format 7's reasons.
- **What `certified` means** (`Link/RouteChain.lean`,
  `chain_check_sound`): on every run that keeps the system and delivers its
  streams as stated, and in which every external leg holds (`ExtHop`: each
  output of the route before it that reflects the change is followed within
  the bound by an outside input of the route after it that reflects it), a
  change the first route's first task takes from outside at `t` shows in
  the last route's output by `t + bound`. The legs are never checked, hence
  `assumed.legs`: a chain through a stated leg is certified on that
  statement, not proved end to end.
- `chains` in format 6 or 7 is a decode error.

The `chain-` cases show a certified chain, one over its bound, a route
stated against its stream inside a chain, a chain of one route, an even
number of legs refused, and `chains` refused in format 7.

**Format 18** is format 10 plus an optional **entry** on a route or a
chain: a stream of the system into its first task, from a producer inside the
system. A format 7 or 10 route is bounded from its first task's take of an
outside input; a producer's chain usually starts earlier, at the publication
that task takes, and the entry puts that link inside the checked total.

```json
"routes": [{"start": {"case": 1, "task": 0}, "streams": [0], "bound": 8,
            "entry": 1}]
```

- `entry` is a stream index. The check adds its `dmax` to the route's (or
  chain's) total, and requires the stream to exist, to be into the first
  task and to hold (`routeEntryCheck`, `chainEntryCheck`).
- A certified line lists the entry stream first under `assumed.lossless`.
  A fault in the entry is `{"unknown": {"entry": {"no_stream": e}}}`,
  `{"entry": {"not_into": {"stream": e, "task": ...}}}` or
  `{"entry": {"not_held": e}}`; a fault in the route behind it has format
  7's reasons (a chain's, format 10's `segment` form).
- **What `certified` means** (`Link/RouteEntry.lean`, `route_entry_sound`,
  `chain_entry_sound`): on every run that keeps the system and delivers the
  entry stream and the route's streams as stated, a message the entry
  stream's producer emits on that stream at `t`, reflecting the change,
  shows in the route's last output by `t + bound`.
- A route or chain without `entry` answers as in format 10. `entry` in any
  earlier format is a decode error: an older binary that ignored it would
  certify the shorter total against the same bound.

The `entry-` cases show a certified route and chain with an entry, each over
its bound, each fault of the entry, and `entry` refused in format 7.

**Format 19** is format 18 plus **sampled hops**: a stream into a cache,
read by a timer task. A safety reaction often runs through such a hop, a
watchdog or a controller that samples the newest value on its own tick.

```json
"cache_streams": [{"consumer": {"case": 2, "task": 0}, "producer": {"case": 1, "task": 0},
                   "best": 0, "dmin": 0, "dmax": 1, "endpoint": "/b/out"}],
"routes": [{"start": {"case": 0, "task": 0},
            "hops": [{"stream": 0}, {"cache": 0}], "bound": 40}]
```

- `cache_streams` is a list of its own: a cache stream releases nothing, and
  the system check never reads it. Its consumer is the reader, a task of the
  system that states `"timer": {"max_gap": Tmax}`, proved releases and a
  positive period. `max_gap` bounds consecutive nominal releases, and the
  first from the start, in the case's time base, a drifting clock included.
  `endpoint` names the reader's cache. Two cache streams into one reader
  endpoint is a decode error: a cache has one writer.
- A route lists `hops`, each `{"stream": i}` (a releasing stream) or
  `{"cache": c}`, in place of `streams`. Stating both is a decode error. A
  cache hop is charged the producer's `R`, the stream's `dmax`, the reader's
  `max_gap` and its jitter, and the reader's own `R` comes in with the next
  hop, as for any task of a route. An `entry` (format 18) stays a releasing
  stream.
- The check also asks that the cache's arrivals are in emission order:
  `J + R + dmax ≤ P + best + dmin` of the producer, from the case facts.
  Otherwise the route is `{"unknown": {"out_of_order": c}}`. Other new
  faults are `no_cache`, `cache_not_from` and `not_timer`.
- A certified line echoes what it takes on trust: `assumed.lossless`
  (releasing streams, the entry first), `lossless_cache`, `timers` (each
  reader's `max_gap`), and `tie: "arrival_before_read"`, the premise that a
  value arriving at the instant the reader is released is read.
- **What `certified` means** (`Link/SampledCheck.lean`,
  `sampled_route_sound`, `sampled_entry_sound`): on every run that keeps
  the system and delivers its streams and cache streams as stated, the last
  task emits on its output, by `t + bound`, a message that reflects the
  change. `t` is the release of the input's job at the first task, or the
  entry producer's emit. Freshness is proved on job indices along the whole
  route, so no message identity is assumed unique. Unlike format 7's, this
  bound is not bounded below by `t`.
- Any of `cache_streams`, `timer` or `hops` in an earlier format is a decode
  error.

The `sampled-` cases show a certified route through a cache, one over its
bound, one with an entry, each fault and the decode errors.

**Format 20** is format 19 plus a route that **starts at a silence**: the
stimulus is an absence. A stream stops, a watchdog notices, and the route
walks on from the watchdog.

```json
"routes": [{"start": {"case": 2, "task": 0}, "hops": [], "bound": 100,
            "silence": {"stream": 0, "timeout": 20, "allowance": 0,
                        "clock": {"drift": 100, "per": 1000000, "granularity": 1}}}]
```

- `start` is the watchdog: a timer task stating `timer.max_gap`, proved
  releases and a positive period. `silence.stream` is the silent stream, an
  index into `streams`. Its consumer is the callback that records each
  arrival, and that callback's claimed `R` is the credit lag `κ`.
- `timeout` is the watchdog's timeout `B` on its own clock, and `allowance`
  (`A`, absent is 0) the extra time it allows before the first arrival.
  `clock` is the watchdog clock's drift `drift/per` and its granularity.
- The detection charge is `dmax + κ + (B + A + ε) + (max_gap + J)` of the
  watchdog, with `ε = ⌈(B + A + g)·drift/(per − drift)⌉ + g`, then the route's
  walk from the watchdog (format 19's hops, the watchdog's own `R` first).
- Faults in the start are `{"unknown": {"silence": {"no_stream": s}}}`,
  `{"silence": {"not_bounded": task}}` (the recording callback),
  `{"silence": {"not_timer": task}}` (the watchdog) and
  `{"silence": "bad_clock"}` (a drift not below one).
- A certified line echoes format 19's assumptions plus `silence` and
  `clock`. The silent stream's own facts are a premise of the run: every
  arrival after the last good publish `t₀` carries a message published by
  `t₀`, within `dmax`; the watchdog has started by then; and each credit is
  of a real arrival, within `κ`.
- **What `certified` means** (`Link/Silence.lean`, `silence_route_sound`):
  on every run that keeps the system and its streams as stated and in which
  the silent stream's facts hold, a watchdog job reports, and the route's
  last output carries, by `t₀ + bound`, a message reflecting the watchdog's
  emissions from that job on (the alarm is latched).
- A silence beside an `entry` is a decode error, and so is `silence` before
  format 20.

The `silence-` cases show a certified start, one over its bound, an
allowance, each fault and the decode errors.

**Format 22** (rlm #237) is format 20 plus **curve hops**: a route hop into
a callback whose releases are stated by its own period and jitter (an
arrival curve), not carried by a stream. A subscription with several
publishers is the usual case. Writing one publisher as its releasing stream
would charge it that publisher's rate, and a publisher that sends only on
some of its jobs (a fault reporter on a fast timer) would be charged every
job.

```json
"curve_streams": [{"consumer": {"case": 3, "task": 0}, "producer": {"case": 2, "task": 0},
                   "dmax": 1}],
"routes": [{"start": {"case": 0, "task": 0},
            "hops": [{"stream": 0}, {"cache": 0}, {"curve": 0}], "bound": 100}]
```

- `curve_streams` is a list of its own, which the system check never reads.
  A curve stream names its producer, its consumer and its delivery bound
  `dmax`; nothing else is charged, so nothing else is stated.
- A route's `hops` may hold `{"curve": k}`. A curve hop is charged the
  producer's `R` and `dmax`, and the consumer's own `R` comes in as the next
  task's. There is no wait term: the consumer's stated releases are a premise
  about its arrivals, not a shaper, so a message releases its job when it
  arrives.
- New faults: `no_curve` (no such curve stream), `curve_not_from` (its
  producer is not the task before it), `not_stated` (its consumer's releases
  are not stated, for example a `"stream"` task) and `cache_after_curve`. A
  curve consumer's later jobs may be released by its other publishers and
  not carry the change, so after a curve hop the walk follows one job, not
  every later job, and a cache hop there is refused.
- A certified route with a curve hop echoes three more assumptions beside
  format 19's and 20's:
  - `lossless_curve`: each curve hop loses no message and coalesces none.
    Every message the producer sends on it releases its own job of the
    consumer. A subscription's queue must hold the consumer's arrivals over
    its response window, from every publisher, for this to hold. The checker
    does not check depth.
  - `envelope`: the consumer's stated releases count the producer's
    messages (`counts`) together with every other publisher's.
  - `sends_on_change`: the producer's first job that reads the change sends
    on the hop. For a route that starts at a silence, with the watchdog as
    the producer, that is its first reporting job.
  A route with no curve hop prints as in formats 19 and 20.
- **What `certified` means** (`Link/SampledCheck.lean`,
  `sampled_route_sound`, `sampled_entry_sound`; `Link/Silence.lean`,
  `silence_route_sound`): format 19's and 20's statements, on every run that
  also delivers each curve stream as `Takes` states
  (`Check/SystemRuns.lean`: each job that sends releases a job of the
  consumer within `dmax`, one job per message) and in which the producer's
  first job reading the change sends. `Link/CurveExample.lean` is a run
  where the producer sends on one job of many and all of these premises
  hold, so the premises are satisfiable.
- `curve_streams` or a `curve` hop in an earlier format is a decode error.

The `curve-` cases show a certified route through a cache and a curve hop,
a route of one curve hop, one over its bound, each fault and the decode
errors.

**A service call with timeout and retry in format 5** (#35, P4e) needs no
format of its own. A client with `timeout` `τ` and `on_timeout.retry
{attempts, backoff}` `b` makes `r + 1` attempts, `r = attempts − 1`. State
the **server callback as `r + 1` tasks**, one per attempt `j`, on the
server's level with **equal ranks** (the executor may serve them in any
order, FIFO included), each with the callback's `cost`, the client's
`period` `T`, and `jitter` `J + j·s`:

- `J` is the spread of the first attempt's **arrival at the server** after
  the call's nominal release, transport latency and its variation included,
  not the client's release jitter alone. The same spread holds of every
  attempt.
- `s` bounds the gap between two sends: `τ + b + d`, with `d` the most the
  client's retry dispatch can lag its timer (the client callback's own
  response or timer latency). The client states its own `d`; it is 0 only
  where that is argued. A retry sent earlier is harmless; a later one breaks
  the jitter.
- **Duplicates are charged.** An attempt that timed out at the client but
  reached the server still runs, and so does its retry. Only an attempt the
  client never sent, because an earlier one was answered, is a job of cost 0
  at its nominal release. A retry is sound only on an `idempotent` server
  (`call-retry-not-idempotent`).

Then a `bounded` of attempt `j` from the nominal release, `R_j`, holds of
every attempt of every call, and the server's `max_response` under retry,
**measured from the call's nominal release**, is the largest `R_j`
(`Check/Retry.lean`, `retry_response`;
`RetryArrivals.attempt` is the release premise each attempt task meets). The
attempts charge another task at most the retrying client's arrival curve,
`Σ_j η(T, J + j·s, Δ)·C ≤ (r + 1)·η(T, J + r·s, Δ)·C` (`retry_demand`).
The success branch is within the failure branch's charge by the definition
of the timeout: a reply to attempt `j` is accepted only before `send_j + τ`,
so a call that succeeds at attempt `j ≤ r` ends by `j·s + τ` after the first
send, within `attempts·τ + (attempts − 1)·(b + d)`
(`retry_success_within_charge`); no server bound is needed. With `d = 0`
that charge is the contract's `timeout × attempts + backoff × (attempts − 1)`;
with `d > 0` the route charge must carry `d` per retry. For **retries only on
loss**, state `R_0 + L ≤ τ`, `L` a bound on the reply's way back: a first
attempt the server answered is then never timed out for slowness
(`first_attempt_in_time`).

**Format 23** (#35, P7) is format 5 plus one optional field,
`facts.budget_enforced`, a `bool`: **every budget of the core is enforced**.
Past its budget, a budgeted task's job is stopped, or runs only while no
other job of the core waits; and past it, it takes and lets go of no lock.
The budget is the task's `cost`, plus its tail cost when a tail is charged.

```json
{"format": 23, "id": "...", "producer": {...},
 "facts": {"tasks": [{"level": 0, ..., "cost": 2, "budgeted": true}, ...],
           "budget_enforced": true, ...},
 "r_ends": "tail", "check": "answer", ...}
```

- With `budget_enforced: true`, each claim is answered as format 5 answers
  the facts with every `budgeted` cleared, so a budgeted task no longer
  makes the core `unanalysable budget`, and a `bounded` line gains
  `"assumed": {"budget_enforced": true}`. Absent or `false`, the case is
  answered as format 5.
- **What `bounded` means** (`Check/Budget.lean`,
  `answerTaskTailRel_budget_sound`): format 5's statement, on every run that
  keeps the executor's rules except that a budgeted job may cost more than
  its budget, in which enforcement holds as stated above. A claim of a task
  that is not budgeted holds of every job, whatever the budgeted jobs really
  cost. A claim of a budgeted task holds of each of its jobs whose demand is
  within the budget, and of no other.
  `Check/BudgetExample.lean` is a run in which every job of the budgeted
  task costs three times its budget, and the other task keeps its bound, so
  the premises are satisfiable.
- Not covered: demotion to a level above some task that still waits, and a
  job stopped at its budget that later resumes at its own level (a
  replenished budget, as Linux `SCHED_DEADLINE` does). The second is a
  periodic server (`Rta/Supply/Server.lean`), for which there is no format
  yet.
- A constant-bandwidth server (Linux `SCHED_DEADLINE`, CBS) does not meet
  `budget_enforced`: it throttles a job and then resumes it at its own
  priority. Demotion to the background below every task of the core does
  meet it, and so does a stop.
- `budget_enforced: true` with `check: "answerAll"` or `r_ends: "callback"`
  is a decode error, as is `budget_enforced` in another format. A format 23
  case is never a case of a system.

**Format 8** (rlm #32) is format 5 plus an optional **`twca` block** on any
claim: a typical worst-case analysis of how many of the claim's jobs can
miss a deadline when rare overload is allowed in. One core only; a system
(format 6 or 7) still holds format 5 cases.

```json
{"task": 2, "R": 6, "found": {...},
 "twca": {"over": [1],
          "omega": [{"task": 1, "K": 10, "value": 2}],
          "periodic": true, "deadline": 5,
          "miss": {"max": 2, "in": 10, "max_consecutive": 1},
          "y": [1, 1, 1], "s": 1}}
```

- `over`: the overload tasks, by index. Ticks and interrupt handlers are
  tasks of the core like any other; an interrupt with rare bursts beyond its
  typical rate is two tasks, the typical handler and the burst excess, the
  second listed in `over`.
- `omega` (optional): a stated `Ω` per overload task, at most `value` of its
  jobs impacting the busy windows of `K` consecutive jobs of the claim's
  task. It serves for every `K` up to the stated one. An overload task with
  none is derived, which needs `periodic: true`.
- `periodic`: the claim's task is released by a timer, each nominal release
  one `period` after the last. Absent is false.
- `deadline`: the claim's relative deadline; a job misses when it has not
  ended by its release plus `deadline`.
- `miss`: the target, copied by the producer from the contract's `miss`
  key (the checker never reads a contract).
- `y` (one weight per task) and `s`: the dual certificate. Every overload
  combination that one busy window can hold and that the core's check
  cannot pass must weigh at least `s` under `y`.

The claim is answered as format 5 first; then one line per block:
- `{"id": ..., "task": m, "twca": "certified", "dmm_in": a, "dmm_consecutive": b}`
  when the miss bound over `in` jobs is at most `max` and over
  `max_consecutive + 1` jobs at most `max_consecutive`, with
  `"assumed": {"omega": [...]}` added when any `Ω` was stated;
- `"twca": "exceeds"` with the same two numbers otherwise;
- `"twca": {"unknown": why}` when no bound is shown, `why` being
  `sporadic_claim` (an `Ω` to derive and the task not periodic),
  `over_below_level` (an overload task less urgent than the claim's),
  `no_lmax` (no busy period found), `box_too_large` (more than 10⁶
  combinations to test), `combination_fails` (a combination lighter than
  `s` not shown to pass, or `s = 0`), `passes` (the level works in passes),
  or `{"unanalysable": ...}` as the core's own answer. A case with any task's
  releases stated unproved answers every block
  `{"unknown": {"unanalysable": "releases"}}`.

**What `certified` means** (`Twca/Check.lean`, `twca_check_sound` and
`twca_check_miss`): on every run that keeps the core's rules, with the
claim's task periodic where stated and each stated `Ω` true, at most
`dmm_in` of any `in` consecutive jobs of the claim's task miss, and at most
`dmm_consecutive` of any `max_consecutive + 1`; so the contract's `miss` key
holds. A block whose `Ω` is derived takes nothing on trust beyond the case's
facts. The checker searches for each busy period and response and then
judges what it found with the proved check, so the search's limits affect
only how often it answers, never what an answer means.

The `twca-` cases show a certified claim, one that exceeds, a sporadic claim
with nothing stated, a stated `Ω` (exceeds, then certified for a looser
target), an overload task below the claim's level, `s = 0`, unproved
releases, a `twca` block refused in format 5, and a `y` of the wrong length.

**Format 9** (rlm #151) is a **cluster**: threads on `cpus` identical CPUs
under work-conserving global fixed priority, where at every instant the
`cpus` most urgent ready jobs run.

```json
{"format": 9, "id": "...", "producer": {...},
 "facts": {"cluster": {"cpus": 2, "policy": "global_fixed_priority", "lag": 1},
           "tasks": [{"level": 0, "cost": 1, "period": 4, "jitter": 0}, ...]},
 "claims": [{"task": 0, "R": 1}, {"task": 1, "R": 1}, {"task": 2, "R": 3}]}
```

- `level`: the thread's priority, smaller more urgent. Equal levels
  interfere with each other both ways.
- Every task at or above a claimed one needs a claim of its own, because
  the test reads its `R`. No `found` part: the test is one inequality per
  claim, Bertogna and Cirinei's with jitter, with no search.
- `lag` (optional, absent is 0): the cluster's dispatch lag Δ, in the
  cases' time unit. A waiting job may go unserved while a CPU idles or runs
  less urgent work only within Δ after its own release or a release or
  completion of a job at least as urgent. 0 is work conservation exactly,
  and the test is then Bertogna and Cirinei's unchanged.
- `cpus` of 0 and a `policy` other than `"global_fixed_priority"` are
  decode errors.

One line per claim. The claims hold jointly, so each is
`{"answer": "bounded"}` only when every claim passes. Otherwise the claim at
fault is `"not_shown"` (its inequality fails) or `{"unclaimed": m}` (task `m`,
at or above it, has no claim) or `"lag_exceeds"` (with `lag` above 0, its
`R` covers its cost but not the lag it can be charged), and every other
claim is `{"joint": k}`, naming the claim at fault.

**What `bounded` means** (`Check/Global.lean`, `answer_global_sound`): in
every run on the cluster that keeps each task's period and jitter, runs a
job only while released and unfinished and on one CPU at a time, and keeps
global fixed priority up to the dispatch lag `lag` (`Rta.GlobalLag.ObeysLag`),
every job of each claimed task is done within its `R` of its release. Not
answered: non-preemptible sections,
locks, affinity narrower than the cluster, callbacks on a worker pool. A job may
take any time up to its `cost`.

**The producer's premises on a real cluster.** Where `lag` comes from is
the producer's:
- **Linux**: SCHED_FIFO with RT throttling off (`sched_rt_runtime_us = -1`;
  throttling idles a CPU while ready RT work waits, which no Δ covers) and no
  isolated CPU (`isolcpus`) in the cluster (the balancer never pushes to or
  pulls from one). Δ is the push and pull lag, measured, so a bound is
  Certified with Δ listed.
- **Zephyr SMP**: Δ argued from the scheduler IPI path. Without the IPI,
  another CPU reschedules only at its next tick, so Δ is at least a tick
  period.
- **Not counted anywhere yet**: per-CPU interrupt and softirq time, which
  takes CPU time from the threads. It is its own item after Δ.

The `gfp-` cases show bounded claims, a claim one short, an unclaimed task
above a claim, one CPU, a tie in level, jitter that pushes `R + J` past the
period, `cpus` 0 and another policy refused, and with `lag` 1 a bounded set,
a claim not shown and a claim whose `R` covers its cost but not its lag.

**Format 15** (rlm #151, scope note v1.5) is format 12 plus
**non-preemptive sections and spin locks** on the cluster:

```
"cluster": {..., "locks": [{"name": "map", "protocol": "fifo_spin"}],
            "hold_resumes_on_event": true},
"tasks": [{"level": 1, "cost": 3, "period": 100, "jitter": 0, "np": 1,
           "nests": false, "requests": [{"lock": "map", "count": 2, "hold": 1}]}, ...]
```

- `np` (optional, default 0) is a task's longest non-preemptive section.
- `cluster.locks` names the cluster's locks. Only `"fifo_spin"` is analysed:
  a FIFO spin lock, spun on and held non-preemptively, never nested. Any
  other protocol is a decode error that names what would admit it. A
  priority-inheritance mutex needs FMLP-long or OMLP and a suspension-aware
  analysis.
- `requests` lists a task's requests per job: `{lock, count, hold}`, where
  `hold` is the longest critical section. A task with requests must state
  `"nests": false`, or the case is a decode error, since a nested request is
  refused. Each request spins behind at most `cpus - 1` holders, so the
  task's cost is charged `count·(cpus - 1)·hold` more. Its longest
  non-preemptive stretch is the larger of `np` and `(cpus - 1)·hold + hold`.
- A claim is blocked by `B_k`, the longest non-preemptive stretch of a less
  urgent task, once per anchor. By default the anchors are the claimed job's
  events and each of its hold stretches. With `hold_resumes_on_event: true`
  (which needs `no_midrun_migration: true`), only its events are anchors. On
  Linux SCHED_FIFO, interrupt exit reschedules only when need_resched is set,
  which happens only at a wakeup or at push or pull. SCHED_RR is excluded. On
  Zephyr, an ISR exit reschedules only if the ISR readied a thread.
- The answers are format 12's, except that the claim whose held, blocking
  and lag charge overruns its `R` answers `"held_exceeds"`.
- A `bounded` line adds `locks`, `np_block` (its `B_k`) and, when stated,
  `hold_resumes_on_event` under `assumed`.
- `np`, `requests` or `nests` in a format 9 or 12 case is a decode error.

**What `bounded` means** (`Check/GlobalNp.lean`, `answer_np_sound`): as
format 12, in every run that also keeps the non-preemptive rule
(`Rta.Global.ObeysNp`): a CPU running a less urgent job inside a section is
not slack, and blocking by such a section starts only within `B_k` after an
anchor. Realizer premises: a Linux raw spinlock in kernel context is
non-preemptive. A userspace spinlock is not, because a SCHED_FIFO thread
cannot disable preemption. So a userspace lock qualifies only where its
holder is the most urgent work on its CPU for the section's length.

The `np-` and `spin-` cases show sections that overrun a claim, the hold
anchors against `hold_resumes_on_event`, spin locks charged to the holder
and to the less urgent, and the decode errors.

**Format 16** (rlm #151, scope note v1.6) is format 15 plus **FIFO
suspension locks** on the cluster, the shape of FMLP-long. A job that waits
for the lock suspends, waiters are served in FIFO order, and the holder is
boosted above every real-time priority of the cluster until it lets go:

```
"locks": [{"name": "map", "protocol": "fifo_suspend",
           "implementation": "play_launch ticket_futex_ppc 0.1"}]
```

- `implementation` is required. It names the lock that keeps the premises,
  as `pinned_by` names an executor, and the answer echoes it.
- Requests are stated as in format 15. A suspension request's hold is part
  of its task's cost, and its waiting is charged separately: at most
  `(q - 1)` holds per request, where `q` counts the tasks that use the lock.
  The holds of less urgent tasks that can fall in the window are charged
  too (`answerLock`, sound by `answer_lock_sound`). A lock's wall-clock hold
  bound is its longest stated hold plus the cluster's longest non-preemptive
  stretch, which a boosted holder can wait behind for a CPU. The stated hold
  is measured with interrupts on.
- A claim with a less urgent task that uses a suspension lock and has no
  claim is answered `{"unclaimed": i}`, because that task's requests in the
  window have no bound without its `R`.
- More `fifo_suspend` locks than CPUs is a decode error. So is
  `hold_resumes_on_event` with any suspension lock, since a job resuming
  from a lock wait or a boost block resumes at no event, and so is
  `fifo_suspend` in format 15.
- Refused, and named in the decode error: a mutex with no protocol, whose
  priority inversion is unbounded. A priority-inheritance mutex is format 17.

Realizer recipe: a ticket FIFO over a futex, and the holder raised with
`PTHREAD_PRIO_PROTECT` to a ceiling above every real-time priority of the
cluster. Each task is one thread and issues its requests one at a time,
never nested.

The `lock-` cases show a lock that overruns a claim and one that fits, two
hold lengths, a less urgent lock user with no claim, and the decode errors.

**Format 17** is format 16 plus **priority-inheritance mutexes**: a job
that waits suspends, and while the lock has a waiter its holder runs at
least as urgently as that waiter. This is a pthread `PTHREAD_PRIO_INHERIT`
mutex or Linux `rt_mutex`:

```
"locks": [{"name": "map", "protocol": "pi",
           "implementation": "linux pthread PTHREAD_PRIO_INHERIT glibc 2.39"}]
```

- `implementation` is required and echoed, as in format 16.
- Requests are stated as in format 15. A `pi` request's `hold` is the
  holder's **service** in one hold, not its wall-clock length: a holder can
  be preempted by work above the priority it inherits. The hold stays in
  its task's cost. A claim is charged its format 15 held charge plus four
  terms, each bounded by stated service (`answerPi`, sound by
  `answer_pi_sound`):
  - the dispatch-lag instants after each issue and grant of its requests;
  - one less urgent hold per request;
  - the holds of tasks at least as urgent on the locks it uses;
  - the holds of less urgent tasks on locks with a user above it,
    undivided.
- A claim with a less urgent task whose holds can inherit above it and that
  has no claim is answered `{"unclaimed": i}`. A less urgent user that only
  blocks a claim once per request needs no claim.
- Decode errors:
  - `hold_resumes_on_event` in a cluster with a `pi` lock, since a grant is
    not an event;
  - a `pi` lock and a `fifo_suspend` lock in one cluster, which are not
    analysed together;
  - an `implementation` naming Zephyr's `k_mutex`, until its wait-queue
    order is confirmed from source at the pinned version;
  - `pi` before format 17.
- A format 17 case with no `pi` lock answers as format 16.

Realizer premises: waiters ordered by priority, FIFO among equals; the
holder inherits the top waiter's priority and is requeued when it changes;
SCHED_FIFO; requests never nested; no sleeping under the lock. Nested
requests would make chains of inheritance, which are not proved.

The `pi-` cases show a claim that overruns and one that fits, two service
lengths, a less urgent user with no claim, a format 17 cluster with only a
suspension lock, and the decode errors.

**A timer armed late** (since v0.3.89, rlm #220). In formats 5 and up, a
task may state `"set_late": {"section": s, "base_jitter": J0}`. Its executor
reads the clock, computes the next timeout and sleeps, and more urgent work
can preempt it in between, so the timer is armed late. The task's stated
`jitter` must already include that lateness. The check computes `L`, the
least positive `L` with `s + Σ (η(T, J, L))·C ≤ L` over the strictly more
urgent tasks (a lower `level`), using their stated jitters. It refuses the
case with a decode error unless `L` is below the task's period and
`J0 + L ≤ jitter` (`Check.SetLate.setLateOk`, sound by `set_late_sound`).
A more urgent task with `"bursts": true` is a decode error, since its
arrivals in a window are not stated. An older binary ignores the key and
still uses the stated jitter, which already includes the lateness, so its
answers stay sound. Realizer premise: the executor arms the next release
after a section of at most `s` at the task's level, preempted only by more
urgent work. The `set-late-` cases show a certified timer, its twin with a
section one longer, a lateness that reaches the period, and the decode
errors.

**Format 14** (rlm #208) is a core on one CPU of a pool's set, **below the
pool**: a thread at a priority under the pool's, on a CPU the pool's workers
also run on. It joins a format-11 pool and a format-5 core:

```
{"format": 14, "id": ..., "producer": {...}, "cpu": 1,
 "pool": { <a format-11 case: facts and claim> },
 "core": { <a format-5 case, check "answer", r_ends "tail"> }}
```

- The pool is answered as format 11 first. The core's claims are answered
  only if the pool is `bounded`. Otherwise each claim is
  `{"pool": "not_shown"}` or `{"pool": <the pool's unknown>}`.
- The pool is charged on `cpu` as one more task, more urgent than all of the
  core. Its work in any window of length `L` is at most the `above` and
  `equal` loads pinned to `cpu`, plus, callback by callback, the work of the
  pool jobs that can run in the window. Each is done within `R`, the pool's
  format-11 bound. A callback with `burst` 1, whose cost plus `handoff` is at
  most its period and at most `R`, is charged Bertogna and Cirinei's
  `within(cost + handoff, period, R + jitter, L)`. Any other callback is
  charged its demand over `L + R - 1` (`carryWithin`). No pinning is assumed,
  so this holds for a free pool and a pinned one alike. Since v0.3.86 the
  `within` charge replaces v0.3.85's demand charge for burst-1 callbacks. It
  is never larger, so a case `bounded` under v0.3.85 stays `bounded`, and
  some `not_shown` cases become `bounded`; what `bounded` means is unchanged.
- Level 0 is the pool's. Every task level, threshold and lock ceiling of the
  core must be 1 or more, or the case is a decode error. A lock shared
  between a pool callback and the core therefore cannot be stated.
- The core is answered as format 5, with its stated releases: `answer` or
  `answerAll`, `r_ends` `"tail"` or `"callback"`, and `tail_cost` and
  `tail_lock` as format 5 reads them (since v0.3.86; v0.3.85 took `answer`
  with no tail only). The pool's task has no tail.
- `cpu` not in the pool's `set` is a decode error.

A `bounded` line adds `"assumed": {"cpu", "pool_R", "pool": <format 11's
assumed>}`.

**What `bounded` means** (`Check/PoolBelowWithin.lean`, `pool_below_bounded_within`):
in every run where the pool keeps format 11's premises and the core keeps
its executor's rules except where `cpu` runs the pool or a load above it,
and is idle there, every job of the claimed task is done within `R` of its
release (`pool_below_task_tail`, `pool_below_task_tail_all`,
`pool_below_callback`, `pool_below_callback_all` in `Check/PoolBelowAll.lean`
carry every format-5 path).

The `below-` cases show a bounded core, one not shown, one bounded only under the `within` charge (`below-within-tighter`), the same core on the
CPU that also carries an `above` load, a pool not shown, the stock dispatch,
unproved releases, `answerAll`, a callback with its own tail, and the decode errors.

**Format 13** (rlm #206) is format 6, a system of format-5 cases and its
streams, with the streams **judged jointly**. Format 6 builds the streams
that hold from none, round by round, so it refuses a stream whose producer's
bound reads its own consumer's releases: a timer and the subscription it
feeds on one level of one core, or two chains crossing two cores both ways.
Format 13 assumes every stream, answers each case with those releases, and
checks:
- every stream's hop, as format 6 does, with its producer's `R` positive;
- that the stream graph is acyclic: each stream's producer is stated
  `"proved"` or is the consumer of another stream that is, and so on. A
  message loop with no timer in it is refused;
- that each stream's producer and consumer exist and have one period.

The first line is `{"id": ..., "joint": "holds"}` or `"not_shown"`. Where it
holds, the cases are answered with every stream's releases, and every stream
gets its `assumed` line. Where it does not, the system is answered exactly as
format 6. No routes or chains: a format-13 case with `routes` or `chains` is
a decode error.

**What `holds` means** (`Check/SystemJoint.lean`, `joint_sound_rules`): in
every run of the system that keeps each core's executor rules, the stated
releases and every stream's link, every claim answered `bounded` holds. The
proof is a first-violation induction over time on the consumers' lateness,
the only part of a release premise that needs a bound. Each core's soundness
at a horizon (`Case5.done_of_bound_by`) carries it.

The `joint-` cases show a timer and its subscription on one level (format 6
refuses it, format 13 holds), a hop that fails, and a message loop refused.
`nros-bounded-chain-joint` is nano-ros's bounded-chain image as a one-core
system. Its subscription (task 2) is fed by its 50 Hz timer (task 1, period
20 ms) on the same level. Its other message-released tasks, the built-in
parameter and lifecycle service request streams, are stated `"proved"` here
(nano-ros enforces their rate). All 26 tasks answer `bounded`.

**Format 21** (rlm #230) is format 13 plus **stream trees**: chains of
message-released callbacks on one core, counted per release of the timer
that starts them instead of per callback. Format 13 charges each callback
of a chain with the jitter every hop adds, and where callbacks of one level
feed each other that jitter compounds and need not settle. A tree charges
the chain once per root release.

```json
{"format": 21, "id": "...", "producer": {...},
 "cases": [ <format 5 case>, ... ], "streams": [ ... ],
 "trees": [ {"root": {"case": 0, "task": 0}, "streams": [0, 1],
             "one_message_per_job": true} ]}
```

- A tree names its root and the streams that carry its chains. Its
  **members** are the root and each listed stream's consumer.
- Decode errors:
  - a root not stated `"proved"`;
  - `one_message_per_job` absent or not `true`;
  - a listed stream out of range, listed twice, or in two trees;
  - a listed stream that leaves the root's case: a tree is on one core;
  - a listed stream whose producer is not the root or a member reached from
    it: a tree is connected from its root, without cycles;
  - a task that is a member of two trees;
  - `trees` in any format but 21.

  Each consumer has one stream (format 6), so a member's only input is its
  parent's stream: no member joins two inputs.
- `one_message_per_job` is stated, never checked: each member job sends at
  most one message to each child, so one root job releases at most one job
  of each member (`OneJobPerMember`, `Rta/StreamTree.lean`). It is echoed
  in the tree's `assumed`.
- **The bound.** For member `m` of tree `T` (root `ρ` with period `P_ρ` and
  jitter `J_ρ`; `C_T` the sum of the members' `cost`; `R_T` the largest of
  its members' bounds), with `D` the sum of `dmax` on the streams from `ρ`
  to `m` and `Bpath` the sum of the path members' blocking terms (root and
  `m` included), each computed from the case's tasks and locks
  (`blockingOf`, the term `Blocking` asks for), never read from a claim:

  ```
  R_m = D + Bpath + η_ρ(R_m + R_T)·C_T
          + Σ_{T' ≠ T} η_ρ'(R_m + R_T')·C_T'
          + Σ_τ η_τ(R_m + R_τ)·cost_τ
  ```

  where `η(Δ) = ⌈(Δ + J)/P⌉` with each source's own period and jitter
  (`Arrivals.eta`). The first sum runs over the case's other trees. The
  second runs over the case's tasks in no tree at or above the tree's own
  least urgent member level, each with `R_τ` its claimed `R` where its claim
  is answered `bounded`. Each term counts the jobs released in a
  window that reaches back by the source's own bound, so a job released
  before the root and still pending is charged. Chains of one tree may
  overlap: no `R_T + J_ρ ≤ P_ρ` is asked.
- **The trees it covers.** A tree is not shown, and is not solved with the
  case's other trees, when any task of the case is budgeted or suspends, when the case's
  locks are not judged (`locksOk`) or one inherits priority, when it states
  a tail, `r_ends: "callback"` or a tail cost, when a listed stream's
  consumer and producer differ in period (`treeCovered`), or when a
  member's bound settles at 0. The per-member window's construction rests
  on the case's executor rules, which those break, and on whole jobs (a
  link emits by a job's completion). Such a tree's members are charged to
  the case's other trees as tasks in no tree. A level whose callbacks wait
  a pass or burst is covered (since v0.3.100), and so is a level where two
  tasks share a queue (since v0.3.101): the window charges every pending
  job at or above the members' levels, never their order, a burst runs
  jobs already released, and the executor's rules constrain dispatch only
  across levels, so the bound holds for any order within a level, a queue
  served first-in first-out included; a task sharing a queue keeps its own
  releases. An older binary answers such a tree `not shown`, which is
  sound.
- **The check** (`treeCheck`, `Check/StreamTreeCheck.lean`). Every tree of
  a case is solved together, iterating the vector of all their members'
  bounds from 0. The case's trees are not shown when a charged task's claim
  is not answered `bounded`, when a bound passes the case's largest claimed
  `R`, or past the iteration's rounds. An answer is a fixed point of the
  equations (`ShapesData.fix_fixed`), and a fixed point solves each
  member's equation (`ShapesData.eq_of_fixed`).
- **Lines.** Each case is answered as format 13, with one change: a member
  of a tree that holds, whose claim's `R` is at least its `R_m`, on a case
  with `origin: "actual"`, is answered `bounded`: every job of it ends
  within `R_m` of its own release. A claim measured from the nominal
  release, which may be earlier, keeps its format 13 answer. Then, under the system's `id`, one line per
  tree, and one per member of a tree that holds:

  ```
  {"id": ..., "tree": 0, "holds": true, "R": R_T, "assumed": {"one_message_per_job": true}}
  {"id": ..., "tree": 0, "member": {"case": 0, "task": 1}, "R": R_m}
  {"id": ..., "tree": 1, "holds": false}
  ```

  A member line's `R` bounds that member's job of root job `k` from root
  job `k`'s release, which is what a route through the tree reads.
- **What `holds` means** (`Check/StreamTreeCheck.lean`,
  `treeCheck_system_sound`): in every run that keeps format 13's run model
  (each case's executor rules, the stated releases and each stream's link,
  `JointKeeps` with `RulesBy`), where the system's streams are well formed
  (`streamsOk`; otherwise no tree is shown) and `one_message_per_job` holds,
  every job of a member of a tree that holds ends within its `R_m` of its
  own release, and within `R_m` of its chain's root release. Each task in no
  tree that a tree charges is bounded by the case's own answer (`treeRTau`,
  `treeRTau_sound`, through `joint_sound_rules` or `system_sound`). The
  proof is an earliest-violation induction over time on every chain of every
  tree of the case (`trees_done_within`); `tree_work_le_overlap` bounds one
  tree's work in a window by the chains released in it or within `R_T`
  before it, and `member_done_within` bounds one member's window.
- With `trees: []` format 21 answers as format 13, plus no tree lines.

The `tree-` cases show a two-hop chain that holds, the same chain overloaded,
two trees on one core charging each other, a task in no tree whose claim
fails (its core's tree is not shown), a member that bursts (shown), two
members of one tree sharing a queue (`tree-shared-queue`, shown), two
timers sharing a queue on a member's level, each the root of its own tree
(`tree-shared-slot-timers`, shown), the same with a member that suspends
(`tree-shared-slot-suspends`, not shown), a member that suspends, a task in no tree that suspends, a priority-inheriting lock, a
case whose responses end at the
callback and one with a tail cost (each not shown), a tree that holds on a
case measured from the nominal release (its members' claims keep their
format 13 answers), and each decode error.
`tree-seed-2741` is play_launch #659's seed 2741: one tree of six callbacks
on three threads at one priority, stated as one level with one rank (on one
CPU under SCHED_FIFO the threads take turns, so no order between their
callbacks is claimed, not even the ranked thread's own), with `waits: true`
on `t0`'s two callbacks (a stock rclcpp executor serves a wait-set
snapshot), rooted at a timer of period 7000 and
jitter 3922, under a load with two arrival curves and a 608 section,
stated as a less urgent callback that cannot be preempted. Format 13 does
not show it. Format 21 bounds its chain at 14552, its deepest member being
`t2/c0`.

**Format 12** (rlm #151) is format 9 plus the cluster's **interrupt
sources**, `facts.cluster.irq` (required, a list, possibly empty):

```
"cluster": {"cpus": 2, "policy": "global_fixed_priority", "lag": 0,
            "irq": [{"name": "eth0", "cost": 1, "period": 10, "jitter": 0, "R": 1},
                    {"name": "tick0", "cost": 1, "period": 5, "jitter": 0, "R": 1}]}
```

- A source is one IRQ line, or one per-CPU source such as a CPU's local
  tick. It is in at most one CPU's handler at a time. `cost` is the handler,
  its entry and exit, and the softirq work run at its exit; `period` the
  least time between occurrences, `jitter` their release jitter, and `R` its
  response bound (`cost` when interrupts do not nest).
- Decode errors: `irq` absent or not a list, a source without a `name`, a
  zero period, `cost` above `period`, `R` below `cost`.
- A source occupies at most `U_s(L) = within(cost, period, R + jitter, L)`
  instants of any window. A claim is charged the held charge `H = Σ_s U_s(R)`
  undivided (an interrupted job stays on its CPU), and each source as one
  more capped interferer beside the tasks.
- Answers are format 9's, plus `"irq_exceeds"` for the claim whose cost and
  lag events fit its `R` but whose held charge does not (the others
  `{"joint": k}`). A `bounded` line adds `"assumed": {"irq": [{name, R}]}`,
  the sources' stated response bounds.
- With `irq: []` every answer is format 9's (`answerIrq_nil`).

**A held job's home CPUs** (since v0.3.87, rlm #151 scope note v1.3; all
optional, and with none of them format 12 answers exactly as before):
- A source may state `"cpus": [..]`, the CPUs it can interrupt. Absent means
  every CPU of the cluster. A CPU not below `cpus` is a decode error. A
  per-CPU tick is a source with one CPU.
- A claim may state `"migrations": M`: in its window the claimed job is at
  home on at most `M + 1` CPUs. That takes the premise that a running job is
  not moved mid-run, so the cluster must state `"no_midrun_migration": true`.
  A claim with `migrations` and no such flag is a decode error. On Linux,
  push and pull move only a task that is not running, and an interrupted task
  is still current on its CPU, so the premise holds for SCHED_FIFO. Zephyr SMP
  needs its own argument.
- Such a claim's held charge is the least of today's and
  `Σ_{sources not pinned} U_s(R) + min(m, M + 1) · max_c Σ_{sources pinned to c} U_s(R)`
  (`answerIrqHeld`, sound by `answer_irq_held_sound`). It is never more than
  before. A `bounded` line adds `"no_midrun_migration": true` and the claim's
  `"migrations"` under `assumed`.

**A derived migration count** (since v0.3.87): with `"no_midrun_migration":
true`, the cluster may also state `"moves_on_events": true`. Each change of a
job's home CPU then maps to a release or completion of some job of the
cluster, of any priority, at or before the move. On Linux, push and pull run
only at scheduling events, and each event moves a task at most once.
`moves_on_events` without `no_midrun_migration` is a decode error. When every
task has a claim, a claim with no `migrations` is charged with the count of
the cluster's events in its window as `M`, and a stated `M` is used if it is
smaller (`answerIrqMoves`, sound by `answer_irq_moves_sound`). With a task
unclaimed, its completions have no bound, so only a stated `M` is used. A
`bounded` line adds `"moves_on_events": true` under `assumed`.

**What `bounded` means** (`Check/GlobalIrq.lean`, `answer_irq_sound`): as
format 9, in every run that also keeps each source's arrivals and response
bound and the interrupt rule (`Rta.Global.ObeysIrq`: besides the lag rule, a
released job may wait while some CPU is in a handler). The producer states
each source whose IRQ affinity meets the cluster, with affinity fixed while
the cluster runs (`irqbalance` stopped or banned from it); managed IRQs are
sources; the local tick is a source unless `nohz_full` removes it; a cluster
with TLB-shootdown IPIs not ruled out is not answered; on PREEMPT_RT, threaded
handlers and softirqs are tasks, and only the hard-IRQ stub is a source. The
held charge counts every CPU's tick against a job that runs on one CPU at a
time: sound and loose.

The `irq-none-` cases are every `gfp-` case with `irq: []`, answered alike;
the `irq-line-` and `irq-ticks-` cases show one line and two ticks plus a
line, bounded, not shown and `irq_exceeds`, and the `irq-err-` cases the
decode errors.

**Format 11** (rlm #172) is one **pool**: the workers of a multi-threaded
executor sharing one ready set on a set of CPUs, bounded by its serialised
core. It is a case of its own, not a core:

```
{"format": 11, "id": ..., "producer": {...},
 "facts": {
   "pool": {"thread": "<executor thread>", "set": [2, 3], "wake": 40, "handoff": 15,
            "dispatch": "work-conserving",
            "pinned_by": {"executor": "...", "version": "...", "distro": "...", "test": "..."},
            "fifo": true, "set_fixed": true, "throttling": false,
            "confined": true, "suspends": false},
   "jobs":  [{"task": "<callback>", "cost": 120, "period": 1000, "jitter": 0,
              "releases": "proved", "burst": 1}, ...],
   "above": [{"name": "<thread or load>", "cpu": 2, "cost": 50, "period": 500,
              "jitter": 0, "priority": "above", "releases": "proved"},
             {"name": "...", "cpu": 3, "cost": 10, "period": 1000, "jitter": 0,
              "priority": "equal", "R": 60, "releases": "proved"}, ...]},
 "claim": {"R": 900}}
```

- `wake`: the longest less urgent non-preemptible section on the set plus the
  kernel's wake-up latency. Each run wakes at most three workers, plus one.
- `handoff`: the take, look, release and enter time of a run, covering the
  longest hold of the ready-set lock by another worker. A job's `cost` leaves
  it out; the check adds it once per job.
- `dispatch` and `pinned_by` are required. Only `"work-conserving"` is
  analysed, and only an executor whose dispatch rule is pinned by a test may
  state it; the stock rclcpp `MultiThreadedExecutor` may not (Teper et al.,
  IEEE TCAD 2024). `pinned_by` names that executor and test, every field a
  non-empty string.
- The five platform premises: `fifo` (every thread of the set is
  `SCHED_FIFO`), `set_fixed` (the set does not change), `throttling` (must be
  `false`), `confined` (every other thread, and every device interrupt,
  that can run on a CPU of the set is pinned to one CPU of it) and
  `suspends` (must be `false`: no callback suspends mid-run). Absent or the
  wrong value: `{"unknown": "<premise>"}`.
- Interrupts on the set (ruling on rlm #172, 2027-01-02). The proof charges
  work above the pool only as `above` entries, each on one CPU
  (`Rta.Pool.above_cpu`), so every interrupt source that can run on a CPU of
  the set is one `above` entry on that CPU, `priority: "above"`, by the
  ticks and interrupts rule below. That means a device IRQ pinned to one CPU
  of the set, and each per-CPU source on each CPU of the set: the local tick
  (unless `nohz_full` with one runnable task removes it) and the IPIs. A
  device IRQ whose affinity misses the set is not stated. `confined` says
  only that no source can move between CPUs of the set: a device IRQ whose
  affinity meets two CPUs of the set fails it, and per-CPU sources never do,
  since each is on one CPU by nature. It does not excuse a source from being
  stated. An IPI whose rate is not a bound the platform keeps (TLB
  shootdowns, function-call IPIs) has `releases` `"unproved"`, so the case
  answers `unanalysable`, as format 12 refuses unbounded shootdowns.
- `releases` on every `jobs` and `above` entry: `"proved"`, `"stream"` with
  `"from": "<sender>"` (stated, not proved here, echoed), or `"unproved"`
  (absent alike), which answers `{"unknown": {"unanalysable": "releases"}}`.
- `burst` (optional, at least 1, default 1): an arrival curve, at most
  `eta + burst - 1` releases in any window.
- `above` entries: every thread or load of the set at the pool's priority or
  above. `priority` `"above"` is strictly more urgent and charged per CPU
  what it releases, `(eta(T, J, L) + burst - 1)·cost`. `"equal"` is at
  exactly the pool's priority, which the pool can delay, so it states its own
  response bound `R` from its actual release and is charged Bertogna and
  Cirinei's `within(C, T, R + J, L)`.

Decode errors: an empty `set`, `jobs` or `pinned_by` field; a zero period;
`burst` 0; an `above` entry whose `cpu` is not in `set`, or without
`priority`; an `"equal"` entry without `R`, with `R` below its cost, its cost
above its period, or a `burst` other than 1.

The check (`Rta.Pool.poolCheck`): with `D(L) = Σ_jobs (eta + burst - 1)·(cost
+ handoff)`, `N(L)` the same count without the costs and `I(L)` the `above`
charges summed, it answers `"bounded"` when `R > 0` and
`D(R) + I(R) + (3·N(R) + 1)·wake ≤ R`, and `"not_shown"` otherwise. Unknowns
come first, in this order: `dispatch`, a premise, releases.

One line per job, `{"id", "job": k, "task": name, "answer": ...}`, every
job with the same answer, because the theorem bounds every job of the pool.
A `bounded` line adds `R` (from the job's actual release), `from_nominal`
(`R` plus the job's jitter) and `assumed`: `dispatch`, `pinned_by`, `wake`,
`handoff`, the `premises`, `above_bounds` (each `"equal"` entry's `R`) and
`streams` (each `"stream"` entry and its sender).

**What `bounded` means** (`Rta/PoolSporadic.lean`, `poolCheck_sound`, through
`Rta/Pool.lean`'s `pool_serialised_sound`): in every run on the set that keeps
the premises (a job runs only once released and for at most its cost plus the
hand-off; work conservation in instant form), keeps each entry's arrival
curve, keeps each `"equal"` entry within its `R`, has every `"above"` entry
as the most urgent work on its CPU, and keeps the wake-up bound, every job of
the pool is done within `R` of its release, whatever the number of workers or
their placement. Not answered: callbacks of other threads below the pool on a
CPU of the set, and pinned-worker pools (one worker per CPU).

The `pool-` cases show a bounded pool, one not shown, the stock dispatch, a
premise broken and one absent, unproved releases, a stream with an
equal-priority load, a burst, and the decode errors above.

**Equal ranks** (rlm #139, every format, no new field): tasks of one level
with the same `rank` in different slots are served in any order, possibly a
different one in each pass, and an answer holds for every such order. A
claim about task `k` is charged each other task of its level and rank as one
ranked ahead of it, its releases up to each start of `k`, and never as a
blocking, so it is answered exactly as with `k` ranked last among them
(`answer_congr_behind`). This is how a plain node whose callbacks stock rclcpp
serves in no stated order is stated. The `eqrank-` cases show it; distinct
ranks are answered as before. (Tasks of one slot still share a rank, as
before.)

A section is the longest the task holds the lock in any run, stated, kernel
overheads included. The largest hold time seen in runs is evidence about
the lock, not a bound on it, and is not a section.

**Ticks and interrupts** (rlm #32, every format from 1, no new field): the
scheduler tick and each interrupt source are stated as tasks of the case,
one task each, above everything the executor runs. For the platform file's
terms (host-facts.md section 3):

| task field | the tick | one `interrupts[]` row |
|---|---|---|
| `level`, `threshold` | equal, and more urgent (smaller) than every other task's `threshold` and every lock's `ceiling` | the same |
| `rank` | any | any |
| `cost` | `overheads.tick_handler` plus `overheads.interrupt`, unless `tick_handler` is declared to include the entry and exit | `handler` plus `overheads.interrupt` |
| `period` | `requires.tick_us` | `min_interarrival` |
| `jitter` | 0 | 0 |

The task takes no lock (it is no taker in `lock_facts`), and states
`budgeted`, `suspends` and `bursts` `false` and no tail cost. A tickless
target (`tick_us: none`) has no tick task. `releases` is `"proved"` only
where the period is a bound the platform keeps (a timer's tick); otherwise
`"unproved"`, which refuses every claim, since the task is above every level.

This charge is sound for a handler that runs **at once and without a break**
for at most its `cost`, its arrivals at least `period` apart: the executor's
run, idle while the handler runs, is then a run of the core with that task
that keeps every rule (`Rta.Supply.extend_obeys`, `extend_in_rank_order`), so
the checks' answers hold of it. Nested handlers are one task each, the one
that preempts the other more urgent. The task's demand is the handler's lost
supply, `cost · ⌈Δ/period⌉` (`demand_eq_loss`).

**Interrupt masking breaks this premise.** A section that runs with
interrupts off delays a handler, so it does not start at once. A target with
such sections fits this charge only when each one is a non-preemptible
section of the job that runs it, charged as blocking (the
`interrupts_off_max` host term, host-facts.md section 3.1). Where that does
not hold, the premise is false for the target and this charge is not sound
for it.

A `bounded` answer on facts whose core is the executor's extended with such a
task holds on the executor's own run: `Check.handler_run_bounded` (for
`answer`) and `handler_run_bounded_all` (for `answerAllOwnTailRel`, the check
nano-ros's encoder uses), through the soundness theorems that name the core
(`Check/CoreSound.lean`).

**The producer states each source once.** A tick or `interrupts[]` row stated
as a task must not also be charged anywhere else in the case: in another
task's `cost`, in a `blocking`, or as a second task for the same source. The
checker cannot see where a measured number came from, so this is the
producer's obligation, as for every stated number.

**One time base per case** (play_launch #680). The checks read times as
plain numbers, so a case may be stated in reference time or in one host's
clock, provided every quantity of the case (periods, jitters, costs,
sections, latencies, gaps, claims) is in that one clock. On Linux, thread CPU
time and most trace timestamps come from a raw, unslewed clock while
`CLOCK_MONOTONIC`, which timers fire on, is slewed, so a cost measured on the
one and a period on the other are in two clocks: either measure in the
case's clock or widen by the rate bound between the two. The producer names
the time base (`producer`, or its own certificate text) and converts at the
edges itself, drift plus granularity each way. That arithmetic is outside
these checks. An input or link from another host's clock is not in the
case's time base, so stating it there is a premise the producer echoes.

`format` is required on every case. An executable refuses a case whose
format it does not know, with an `error` line, so a later extension (for
example a field for `answerAll`'s burst path) cannot be read wrongly by an
older one. `id` is a join key and is never parsed; where the case came from
goes in `producer`.

## Fields

Each field mirrors the Lean structure of the same name. A field the Lean
`Option` makes optional may be **absent or `null`**, which means *not
stated*; the checker then answers `unanalysable`, as `CoreFacts` documents.
`false` and absent are different answers. All numbers are natural numbers in
one time unit, which the producer chooses and states nowhere: the checker is
unit-free. A negative or fractional number is a decode error.

| JSON | Lean | Notes |
|---|---|---|
| `facts.tasks[m].level`, `rank`, `threshold`, `cost`, `period`, `jitter` | `CoreFacts.task m : Task` | all required |
| `facts.tasks[m].budgeted`, `suspends`, `waits`, `bursts` | `CoreFacts.budgeted m` etc. | `bool` or absent |
| `facts.budget_enforced` (format 23) | `CoreFacts.unbudgeted` when `true` | `bool` or absent |
| `facts.tasks[m].releases` | `rel m` of `answerTaskTailRel` / `answerOwnTailRel` and their `answerAll` forms (`Check/Releases.lean`) | format 5 only; `"proved"` or `"unproved"`, absent or `null` is `"proved"`; in a format 6 system also `"stream"`, `systemRel` (`Check/System.lean`) |
| `facts.locks`, `facts.tail` | `CoreFacts.locks`, `tail` | `bool` or absent |
| `facts.tail_cost` | `tc : Nat → Nat` of `answerTail` / `answerAllTail` (`Check/Tail.lean`) | formats 2 and 3; a list of `{ "level", "cost" }`, one entry per level at most; a level it does not list costs 0; absent means no cost is stated |
| `facts.tail_cost` | `tc : Fin n → Nat` of `answerTaskTail` / `answerOwnTail` and their `answerAll` forms (`Check/OwnTail.lean`) | formats 4 and 5; a list of `{ "task", "cost" }`, one entry per task at most, `task < n`; a task it does not list costs 0; absent means no cost is stated |
| `facts.slot` | `CoreFacts.slot` | list of `n` naturals, or absent |
| `facts.lock_facts[k].protocol`, `ceiling`, `takers` | `CoreFacts.lockFacts : List LockFacts` | formats 3 to 5; `protocol` is `"ceiling"`, `"inherit"` or `"plain"`; `takers` a list of `{ "task", "section" }`, `section` a natural or absent / `null` (not stated); absent means no lock facts; since v0.3.78 a non-empty list beside `"locks": false` is a decode error |
| `facts.nested` | `CoreFacts.nested` | formats 3 to 5; `bool` or absent |
| `format` | none | `1` to `21`; required |
| `facts.tail_lock.lock`, `hold`, `handoff` | `TailLock` of `answerTaskTail` / `answerOwnTail` (`Check/OwnTail.lean`) | formats 4 and 5; `lock` a place in `lock_facts`; `hold` `"per_piece"` or `"whole_tail"`, `handoff` a `bool`, each absent / `null` when not stated; absent means the tails hold their own level |
| `r_ends` | which checker | formats 4 and 5, and required there: `"tail"` or `"callback"` |
| `reduction` (or `facts.reduction`) | none | retired: a multi-threaded executor's pool is stated as a format 11 case, whose reduction to the serialised core is proved (`Rta.Pool.poolCheck_sound`, rlm #172); any case that names `reduction` is refused, so a serialised core is never read as an ordinary one |
| `id` | none | a join key, unique per producer run |
| `producer.name`, `producer.version` | none | provenance, never parsed out of `id` |
| `origin` | `Origin` | `"nominal"` or `"actual"` |
| `check` | which checker | `"answer"` or `"answerAll"` |
| `claims[k].task` | `i : Fin n` | `< n`, else a decode error |
| `claims[k].R` | `R` | |
| `claims[k].found.blocking`, `length`, `starts`, `ends` | `Found` | `starts`/`ends` as lists, missing entries read as 0 as in Lean |

A case holds **at most one claim per task**, in either mode; a second claim
for a task is a decode error, since the answers are joined on `(id, task)`.

`"check": "answerAll"` needs a claim for **every** task of the core, since
`answerAll` reads every task's `Found` and `R` (`Fin n → Found`); a case that
omits one is a decode error, never a default.

## Output

One JSON line per claim, in input order. The output does not echo the
inputs: a differential test joins two outputs on `(id, task)`, and an echo
would be a second copy of the input that could drift from it.

```json
{"id":"rt-engine/bounded/0042","task":1,"answer":"bounded"}
{"id":"...","task":0,"answer":"not_shown"}
{"id":"...","task":2,"answer":{"unanalysable":"queue"}}
{"id":"...","task":0,"answer":{"unanalysable":"releases"}}
{"id":"...","error":"claims[0].task: 3 is not < 2"}
```

`answer` is the `Answer` constructor, and an `unanalysable` reason is the
`Why` constructor's name. A case that does not decode prints one `error` line
and its claims are not checked. The exit status is 0 when every case decoded,
whatever the answers, and 1 otherwise, so a `not_shown` is a result, not a
failure of the tool.
