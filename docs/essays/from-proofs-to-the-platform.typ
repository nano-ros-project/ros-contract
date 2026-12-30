// From proofs to the platform: the real-time theory of ros-contract.
// Built-in Typst features only. Rebuild with:
//   typst compile docs/essays/from-proofs-to-the-platform.typ

#set document(
  title: "From Proofs to the Platform",
  author: "ros-contract",
)
#set page(
  paper: "a4",
  margin: (x: 2.6cm, top: 2.5cm, bottom: 2.6cm),
  numbering: "1",
  number-align: center,
)
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 1.05em)
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: "DejaVu Sans Mono", size: 0.86em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => {
  v(1.1em)
  block(text(size: 1.25em, weight: "bold", it))
  v(0.35em)
}
#show heading.where(level: 2): it => {
  v(0.5em)
  block(text(size: 1.05em, weight: "bold", style: "italic", it.body))
  v(0.15em)
}
#set footnote.entry(separator: line(length: 30%, stroke: 0.5pt))

// ---------------------------------------------------------------- helpers

#let accent = rgb("#3e5a86")
#let soft = rgb("#f3f5f9")

#let thm-counter = counter("theorem")
#let def-counter = counter("definition")

#let lean(name, file) = footnote[Lean: #raw(name), in #raw(file).]

#let theorem(title, body) = block(
  width: 100%,
  inset: (left: 0.9em, right: 0.6em, y: 0.6em),
  stroke: (left: 1.6pt + accent),
  fill: soft,
  breakable: true,
)[
  #thm-counter.step()
  #text(weight: "bold")[Theorem #context thm-counter.display()] #h(0.3em) #emph(title). #h(0.2em)
  #body
]

#let definition(title, body) = block(
  width: 100%,
  inset: (left: 0.9em, right: 0.6em, y: 0.55em),
  stroke: (left: 1.0pt + luma(150)),
  breakable: true,
)[
  #def-counter.step()
  #text(weight: "bold")[Definition #context def-counter.display()] #h(0.3em) #emph(title). #h(0.2em)
  #body
]

#let buys(body) = block(
  width: 100%,
  inset: (x: 0.9em, y: 0.6em),
  radius: 3pt,
  fill: rgb("#eef4ee"),
)[#text(weight: "bold")[What it buys an engineer.] #body]

#let premise(body) = block(
  width: 100%,
  inset: (x: 0.9em, y: 0.55em),
  radius: 3pt,
  fill: rgb("#fbf3e6"),
)[#text(weight: "bold")[Stated, not proved.] #body]

#let ev(name) = math.upright(name)

// ---------------------------------------------------------------- title

#align(center)[
  #v(1.5em)
  #text(size: 2.0em, weight: "bold")[From Proofs to the Platform]
  #v(0.2em)
  #text(size: 1.2em, style: "italic")[How ros-contract carries a timing theorem from Lean to a running robot]
  #v(1.0em)
  #text(size: 0.95em)[An essay on the real-time theory of ros-contract]
  #v(1.5em)
]

#block(inset: (x: 2.2em))[
  #set par(justify: true)
  #set text(size: 0.95em)
  A robot does not fail because a theorem is false. It fails because a timer
  fired 3 ms late, a callback waited behind another for one pass too many, or a
  lidar went quiet and nobody noticed for half a second. This essay follows one
  idea through the whole of ros-contract: that each of those everyday failures is
  a property of a *trace*, and that a property of traces can be proved, checked
  against a build's own numbers, and watched at run time, with the same
  definition doing all three jobs. We start from what a run is, build up
  response-time analysis and its fixed points, meet the ROS~2 executor and its
  quirks, compose cores into systems, add monitors and watchdogs, and end at the
  certificate pipeline, where a Lean-proved checker called rta-check reads the
  numbers a build produced and either vouches for them or says exactly why it
  cannot. Along the way we will be careful to say which steps are proved and
  which rest on a fact somebody stated or measured.
]

#v(0.6em)

= Time, traces and what a contract means

Picture a node with a 10 ms timer. Each tick, its callback reads a pose, computes
a command and publishes it on `/cmd`. You want to say: _every command goes out
within 4 ms of its tick_. What, exactly, is that sentence about?

It is not about the code, which has no notion of a "within". It is not about
one run either: the sentence is a promise about every run the system can have.
The object it constrains is the *trace* of a run: the record of what happened
and when. ros-contract makes this literal.

== Runs as sets of timed events

Time is a natural number, in one unit throughout.#footnote[The Lean model counts
whole nanoseconds; rta-check is unit-free and leaves the unit to the producer.]
An *event* is one of a small, fixed vocabulary: a publish
$ev("pub")(N, E, T, m, s)$ of message $m$ on topic $T$, a take
$ev("take")(N, E, i, m)$ of $m$ by instance $i$ of subscriber $E$, the
$ev("release")(N, P, a)$ of activation $a$ of a node path $P$, the
$ev("emit")(N, P, a, E, m)$ that says a publish belongs to that activation, an
endpoint's $ev("create")$, a hazard's $ev("fault")(H)$ and its $ev("react")(H)$,
and a few more. A *trace* is a set of timed events:
$ sigma subset.eq "Event" times NN, quad sigma models e @ t quad <==> quad (e, t) in sigma. $

Nothing more. A trace may be infinite; it need not be ordered; nothing
forbids two events at one instant. Everything else, from "the callback ran
late" to "the system entered its safe state", is a *predicate* on such sets.

== A contract key is a property of traces

Here is the sentence about `/cmd`, as ros-contract states it.#lean("Keys.PathLatency", "proofs/RlmProofs/Keys/Paths.lean")

#definition[Path latency][
  Node path $P$ of node $N$ with outputs $"outs"$ meets `max_latency` $L$,
  judged up to the horizon $h$, when
  $
    "PathLatency"(sigma; N, P, "outs", L, h) :<==>
    forall a, r. space sigma models ev("release")(N,P,a) @ r and r + L <= h
    ==> forall E in "outs". exists m, t. space
    sigma models ev("emit")(N,P,a,E,m) @ t and r <= t <= r + L.
  $
]

Two details repay attention. First, the horizon $h$. A run you are watching is
always a prefix: you have seen up to now, not forever. An activation released
at $r$ is *judged* only once its deadline $r + L$ is inside the prefix. That one
convention lets the same definition speak of a finished trace, a trace still
being recorded, and the infinite runs a proof quantifies over. Second, the
definition says nothing about callbacks, threads or priorities. It is a
property of what an outside observer could record.

Most timing requirements in robotics are of this shape. A weakly-hard
requirement, "at most one deadline miss in any five consecutive activations, and
never two in a row", is another property of the same traces. Call an activation
_judged_ if it was released at some $r$ with $r + L <= h$, and _missed_ if, in
addition, some output has no emit of it inside $[r, r+L]$.#lean("Keys.Miss", "proofs/RlmProofs/Keys/Miss.lean")

#definition[Miss window][
  $"Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$ holds when every window of $K$
  consecutive judged activations holds at most $m_x$ missed ones, and every run
  of $c + 1$ consecutive judged activations holds one that was not missed.
]

And the safety requirement that ties a hazard to its fault-tolerant time
interval (FTTI): after every fault, a reaction occurs early enough that the safe
state, which takes `settle` to reach, is reached within `ftti` of the
fault.#lean("Keys.Ftti", "proofs/RlmProofs/Keys/Safety.lean")

#definition[FTTI][
  $
    "Ftti"(sigma; H, "ftti", "settle", h) :<==>
    forall t_0. space sigma models ev("fault")(H) @ t_0 and t_0 + "ftti" <= h ==>
    exists t_2. space sigma models ev("react")(H) @ t_2 and
    t_0 <= t_2 and t_2 + "settle" <= t_0 + "ftti".
  $
]

== Three kinds of statement

A contract mixes three kinds of statement about these predicates, and the rest
of the essay depends on keeping them apart. A *Requirement* is what must hold
(the 4 ms latency). A *Design* is what the plan chooses (the timer's period, a
callback's priority level). A *Fact* is what somebody states or measures about
the world: a callback's worst-case execution time, a network's delivery delay, a
clock's drift. A proof can derive a Requirement from Designs and Facts. It can
never derive a Fact. When this essay says "stated, not proved", it means a Fact,
and every theorem below lists the Facts it rests on as hypotheses.

For each key there is also a Boolean checker over a finite trace and a theorem
that the checker and the predicate agree; for the miss window this is
`missB_iff`.#lean("Keys.missB_iff", "proofs/RlmProofs/Keys/Miss.lean") So a
recorded trace can be judged by running code whose meaning is proved.

#buys[
  A requirement written in a contract has one meaning, and that meaning is the
  same for the analysis that predicts it, the test that records it and the
  monitor that watches it. When the three disagree, one of them is wrong, and
  the definition says which.
]

= Response-time analysis: busy windows and least fixed points

Our 10 ms controller does not have the CPU to itself. A sensor driver at a more
urgent level wakes every 4 ms and runs for 1 ms. A logger shares the
controller's level, runs for 3 ms every 20 ms, and once started it runs to
completion. How late can a controller job finish?

== The busy window

Look at the CPU from the controller's point of view. Call an instant *quiet*
when every job of the controller's level or a more urgent one that was released
before it is done. Between two quiet instants the CPU is busy with work that can
delay the controller: that stretch is a *busy window*. Every job of the
controller finishes inside the busy window it was released in, so if we can
bound how long a busy window lasts, and where each job sits in it, we bound the
response.

How much work can arrive in a window of length $Delta$? A task with period $T$
and release jitter $J$ (each job released at most $J$ after its nominal instant,
nominal instants at least $T$ apart) releases at most
$ eta(T, J, Delta) = ceil((Delta + J) / T) $
jobs in any half-open window of length $Delta$.#lean("Rta.eta", "proofs/RlmProofs/Rta/Arrivals.lean")
A busy window of length $L$ therefore contains at most a blocking term $B$ (one
less urgent job that had already started and cannot be preempted), plus
$eta_m (L) dot C_m$ for every task $m$ that competes with the controller. That
gives a self-referential inequality: a busy window lasts at most $L$ whenever
$ B + sum_(m "competes") eta_m (L) dot C_m <= L. $

The left side grows with $L$, because more time admits more jobs. The smallest
$L$ that satisfies it is the *least fixed point* of
$F(L) = B + sum_m eta_m (L) C_m$, and it is found by iterating $F$ upward from a
small start.

== A worked iteration

Take the three tasks above, in milliseconds. The driver $tau_0$: level 0,
$C = 1$, $T = 4$, $J = 0$. The controller $tau_1$: level 1, $C = 2$, $T = 10$,
and its release may be up to $J = 3$ late. The logger $tau_2$: level 1 but
ranked behind the controller, $C = 3$, $T = 20$. The logger can block the
controller once, by being already started when the controller is released, so
$B = 3$. For the controller's busy window,
$ F(L) = 3 + ceil(L / 4) dot 1 + ceil((L + 3) / 10) dot 2. $

#align(center, table(
  columns: 5,
  stroke: none,
  inset: (x: 0.8em, y: 0.35em),
  align: center,
  table.hline(stroke: 0.6pt),
  [step], [$L$], [$ceil(L\/4)$], [$ceil((L+3)\/10)$], [$F(L)$],
  table.hline(stroke: 0.4pt),
  [0], [1], [1], [1], [6],
  [1], [6], [2], [1], [7],
  [2], [7], [2], [1], [*7*],
  table.hline(stroke: 0.6pt),
))

The iteration stops at $L^* = 7$. One controller job fits in that window
($eta_1 (7) = 1$). Where does it start? It waits for the blocking and for every
driver job released up to its start: the least $s$ with
$3 + ceil((s+1) / 4) <= s$ is $s_0 = 5$ (from $s = 3$: $3 + 1 = 4$, then
$3 + 2 = 5$, then $5$ again). It then runs its 2 ms, preempted by any driver job
released in $[s_0 + 1, f)$; with $f_0 = 7$ there is none
($ceil(7/4) - ceil(6/4) = 0$). So the controller finishes within 7 ms of its
actual release, and within $7 + 3 = 10$ ms of its nominal tick.

That is the whole of classical response-time analysis in miniature: a fixed
point for the window, then a fixed point for each job's start and finish.

== The checker tests, it does not search

ros-contract splits that computation in two. An *analysis* (for instance
nano-ros's own, or the engine in play_launch) runs the iterations above. The
*checker* is given the numbers the analysis found, the blocking $B$, the window
$L$, and each job's start $s_q$ and end $f_q$, and only tests inequalities,
once. In the simplest case they read as follows; this is a simplified form of
the check in `Check/Response.lean`.#lean("Check.solves, Check.answer", "proofs/RlmProofs/Check/Response.lean")

#definition[The check of a claimed bound $R$ for task $i$ (simplified)][
  With $"hp"(i)$ the tasks that may start before a job of $i$ (a more urgent
  level, or the same level and a rank at least as urgent) and $"pre"(i)$ the
  tasks of a level more urgent than the level a started job of $i$ holds:
  #set enum(numbering: "(i)")
  + $B >= C_m$ for each less urgent task $m$ that can block $i$ by a whole job;
  + $B + sum_(m in "hp"(i) union {i}) eta_m (L) C_m <= L$;
  + for each $q < eta_i (L)$:
    $B + q C_i + sum_(m in "hp"(i)) eta_m (s_q + 1) C_m <= s_q$;
  + and $s_q + C_i + sum_(m in "pre"(i)) (eta_m (f_q) - eta_m (s_q + 1)) C_m <= f_q$;
  + and $f_q <= R + (q T_i minus.dot J_i)$, counting from the actual release.
]

The simplification drops several terms that the real check carries, and
each is named here so that nothing is hidden. The blocking must also cover each
less urgent task's longest critical section on a lock whose ceiling is at least
as urgent, and, under priority inheritance, a sum over the tasks behind. A term
$X$ is added on the left of (ii) and (iii): it is zero on a level whose
callbacks run in rank order, and is a pass count on a level that works in passes
(@executors). A task with a stated work curve is charged by that curve instead
of $eta C$. Each job may carry the cost of its own tail. And for a bound from
the nominal release, (v) reads $f_q + J_i <= R + q T_i$. Here and below,
$minus.dot$ is subtraction on natural numbers, which stops at zero.

Why is testing enough? Because for a monotone $F$ on the natural numbers, any $x$
with $F(x) <= x$ lies above the least fixed point: every iterate from the
bottom stays below $x$, so the iteration that the analysis ran must have
stopped at or below it. This is Park's induction principle, and it is
proved.#lean("Check.least_fixed_point", "proofs/RlmProofs/Check/FixedPoint.lean")
The analysis may hand the checker the least fixed point, or any larger
post-fixed point, and the check passes either way. In the repository's own
example for these three tasks, the window is given as $L = 10$, not 7; it
passes, covers two controller jobs instead of one, and yields the same bound.
The checker never asks how the numbers were found.

== What the checker's answer means

The check has three answers. `bounded` when the inequalities hold. `not_shown`
when they fail, which is no proof that the task is late: only that these
numbers do not show it is on time. And `unanalysable` with a reason, when some
premise of the theorem does not hold or is not stated; then no numbers are read
at all.

#theorem[What `bounded` means][
  If $"answer"(f, i, w, o, R) = "bounded"$, then for the core $c$ the facts $f$
  describe, every run $r$ that keeps the executor's rules ($"Runs"(f, c, r)$)
  completes every job $k$ of task $i$ by $o(r, i, k) + R$, where $o(r,i,k)$ is
  the release the claim counts from (nominal or actual).#lean("Check.answer_sound", "proofs/RlmProofs/Check/Response.lean")
]

Lean states the conclusion as "there is a core $c$ with the facts' tasks such
that…", because the facts determine the core only once its critical sections
are read off them; the essay calls it "the core the facts describe". The
hypothesis $"Runs"$ is where the model of the scheduler lives. It asks of a run:
releases keep their period and jitter and come in order; no job runs longer than
its stated cost; only a released, unfinished job runs; the CPU never idles while
a job waits; a job starts only when no more urgent level waits; a started job is
preempted exactly by the levels above the one it holds; locks follow their
stated protocol; and, depending on the level, either rank order or the rules of
passes.

#premise[
  $"Runs"$ is a premise about the executor, not a theorem about nano-ros. Its
  evidence is nano-ros's settled dispatch rule and the tests that pin it, and,
  for the costs, measurement. One more premise hides in plain sight: the facts
  must list *everything* that runs on the core, the RMW's tasks, interrupt
  handlers and the kernel tick included. The check cannot see a missing task.
]

== From a core's run to a trace

`answer_sound` speaks of jobs and schedules; the contract speaks of traces. The
last step maps one to the other. Bind each task $i$ of the core to a node path
$("node"_i, "path"_i, "outs"_i)$, with no two tasks bound to one path. The trace
of a run $r$ releases activation $k$ of path $i$ at job $k$'s release, and emits
on each output at the first instant at or after the release by which the job is
done.

#theorem[A bounded answer is a path latency][
  If $"answer"(f, i, w, "actual", R) = "bounded"$ and the binding $b$ is
  injective, then for the core $c$ the facts describe, every run $r$ with
  $"Runs"(f, c, r)$ and every horizon $h$,#lean("Link.pathLatency_of_answer", "proofs/RlmProofs/Link/RunTrace.lean")
  $ "PathLatency"("traceOf"(r, b); "node"_i, "path"_i, "outs"_i, R, h). $
]

This reading treats a path's response as ending with its job; a path whose
response ends with the callback, before the job's tail, has its own version of
the theorem.

#buys[
  A response-time bound is no longer a number in a log: it is the contract's
  own `max_latency`, on every run that keeps the stated rules. And the expensive
  part, the search, can live in any tool, written in any language, because a
  wrong number is caught by a check that is proved.
]

= Executors and restricted supply <executors>

Classical response-time analysis assumes a scheduler that is easy to describe:
the most urgent ready job runs. A ROS~2 executor is not that scheduler, and
the gap is where most published ROS~2 timing analyses had to work hardest.

== Why the executor is hard to analyse

*Callbacks share a thread.* An executor runs its callbacks one at a time, each
to completion. Inside one executor, there is no preemption: a long callback
holds up a short urgent one. nano-ros organises callbacks into *levels*: each
level is served by its own worker with its own priority, levels preempt each
other, and inside a level callbacks run to completion in rank order. In
scheduling terms, that is fixed priority with *preemption thresholds*: a started
job holds a level at least as urgent as its own, and only more urgent levels
preempt it.

*Ready sets are sampled in passes.* An executor does not reconsider what is
ready after every callback. A *pass* looks at what is ready, runs it by rank,
and runs each callback at most once; a timer that comes due during the pass
waits for the next one, while less urgent callbacks of the same level run. That
breaks rank order. The model's answer is to count: within a busy interval, a
task of the level starts at most once more than the competing jobs released in
the interval, and the check adds that count as the term $X$ above.#lean("Rta.order_of_passes", "proofs/RlmProofs/Rta/Passes.lean")
The count is from the busy interval's start, looser than nano-ros's own, so a
bound nano-ros computes for such a level may be `not_shown` without being
wrong.

*Subscriptions drain in bursts.* A nano-ros subscription runs its callback for
every waiting message in one dispatch, so a burst holds up a more urgent callback
of its level for as long as it lasts. A level where that can happen is
`unanalysable burst`, unless every task of the level that may burst is shown to
respond within strictly less than its period, which restores the order.

*Queues may be shared.* Two arrival streams that feed one callback share its
queue; a dispatch that serves one may leave the other waiting a pass. If the
facts do not say which tasks share a queue, any two tasks of a level might, and
the level is refused.

*Timers are armed late.* rclcpp's executor reads the clock, computes the next
timeout, and sleeps. If more urgent work preempts it between the read and the
sleep, the timer is armed late by that much. The jitter of a timer is then not
a property of the clock alone: it depends on everything above it.

== A late-armed timer, and its least fixed point

Let the section that arms a timer run for $s$ at the timer's level, starting at
most $J_0$ after the nominal tick, preempted only by more urgent loads $x$,
each with cost $C_x$, period $T_x$, jitter $J_x$ and burst $b_x$. In a window of
length $L$ those loads run at most
$ "work"(L) = sum_x (eta(T_x, J_x, L) + b_x - 1) dot C_x. $
If $s + "work"(L) <= L$, the section is done, and the timer armed, within $L$ of
its start. So the lateness is again a least fixed point: the least positive $L$
with $s + "work"(L) <= L$. The checker computes it by iteration from
$max(s, 1)$, and refuses once the iterate reaches the timer's period, because a
lateness that long would skip a tick and change the release pattern.

#theorem[The lateness is the least solution][
  If the iteration returns $"lateness"(s, P, f) = L$, then $L$ is at most every
  positive $L'$ with $s + "work"_f (L') <= L'$.#lean("Check.SetLate.lateness_least", "proofs/RlmProofs/Check/SetLate.lean")
]

#theorem[What the late-timer check certifies][
  If $"setLateOk"(f, T, s, J_0, J) = "true"$, then there is an $L$
  with#lean("Check.SetLate.setLateOk_spec", "proofs/RlmProofs/Check/SetLate.lean")
  $ 0 < L < T, quad s + "work"_f (L) <= L, quad J_0 + L <= J. $
]

A third theorem closes the loop: in a run where the timer really is armed that
way, its releases keep period $T$ and jitter $J$, so the stated jitter is a
sound premise for every response-time claim that reads it.#lean("Check.SetLate.set_late_sound", "proofs/RlmProofs/Check/SetLate.lean")
That "really is armed that way" is the premise; nano-ros keeps it, and it is
not proved here.

A small example from the proofs: one more urgent load costs 2 every 10, and the
arming section is 3. The iteration goes $3 -> 3 + 2 = 5 -> 5$, so $L = 5$; with
$J_0 = 1$ a stated jitter of 6 passes. Lengthen the section to 4 and the
lateness becomes 6, so $J_0 + L = 7 > 6$ and the same jitter is refused.

== Restricted supply

There is a cleaner way to see a level. From the point of view of level $l$, the
CPU is a processor that sometimes disappears: whenever a more urgent level runs,
level $l$ is in a *blackout*. Its *supply* over any window of length $Delta$
inside a busy interval is at least
$ "SBF"_l (Delta) = Delta - sum_(m "more urgent") "demand"_m (Delta), $
and this bound is valid in every busy interval of a run that keeps the rules.#lean("Rta.Supply.level_sbf_valid", "proofs/RlmProofs/Rta/Supply/Levels.lean")
The restricted-supply form of abstract response-time analysis then bounds a
job by what delays it while the processor *is* supplying, plus whatever the
blackout takes. This part is a port: it follows Prosa's restricted-supply
abstract analysis, written anew in Lean.#lean("Rta.Supply.response_time_bound_restricted_supply", "proofs/RlmProofs/Rta/Supply/Abstract.lean")
The inequalities of the core check give this analysis's fixed point for each
job, so the restricted-supply view subsumes the bound of the previous
section.#lean("Rta.Supply.solves_gives_fixed_point", "proofs/RlmProofs/Rta/Supply/Levels.lean")
Its value is what it opens: overheads, ticks and servers become lost supply,
charged once, in one place.

== What ranked and pinned dispatch buy

Each refusal above names a design choice that would avoid it. A level whose
dispatch keeps rank order (no callback waits one more pass, none drains a
burst) has $X = 0$, and the bound is the classical one. A level with stated,
unshared queues is never refused for `queue`. And a thread *pinned* to one CPU
makes the multi-core case the single-core case, once per CPU: partitioned
scheduling is the guaranteed path. Even a pool of workers can be analysed when
dispatch is work-conserving per pinned worker. The stock ROS~2 multi-threaded
executor is not: a callback can starve while workers are free, as Teper et al.
showed, and such a pool is never read as a single core.

#buys[
  The analysis does not pretend the executor is something else. Each executor
  quirk is either charged (passes, late arming, bursts with a short enough
  response) or refused with its name (`burst`, `queue`). Every refusal is
  therefore also a design hint: rank the level, state the queues, pin the
  thread.
]

= Chains, streams and composing systems

A lidar driver on one core publishes a point cloud; a filter on another core
subscribes and republishes; a planner on a third consumes the result. Each core
has its own analysis. But the filter's releases are not a timer's: they are
whatever the driver's publishes, delayed by the network, make them. Taking them
"on trust" would make every downstream bound conditional on an unproved
assumption about another core.

== One hop

The trick is to *prove* a consumer's arrivals from its producer's bound. Suppose
the producer has period $T$ and jitter $J_p$, and the checker answered
`bounded` with $R$ for it. Each producer job emits its message no sooner than
$"best"$ after its release and no later than its end, and the network delivers
it after some delay $d in [d_min, d_max]$. Then the consumer's job is released
between $"best" + d_min$ and $R + d_max$ after the producer's release. Choosing
the consumer's nominal releases as the producer's shifted by $"best" + d_min$,
the consumer keeps period $T$ and a jitter of
$ J_c >= J_p + ((R + d_max) minus.dot ("best" + d_min)). $

The system check asks exactly this of a *stream* between two tasks: the two
have one period, $"best" + d_min <= R + d_max$, and the consumer's stated
jitter covers the producer's plus the spread.#lean("Check.hopHolds", "proofs/RlmProofs/Check/System.lean")
A hop that passes turns the producer's bound into the consumer's release
premise.

== The fixed point over streams

A system has many streams, and a producer's bound may itself depend on a stream
upstream of it. So which streams hold is again a fixed point, built from below:
round 0 holds no stream; round $k + 1$ holds a stream whose producer is answered
`bounded` using only the releases that round $k$ established. After as many
rounds as there are streams, plus one, nothing changes. Because the rounds start
from nothing, a stream whose producer's bound reads the stream's own consumer,
a subscriber more urgent than its publisher on one core, or two chains crossing
two cores both ways, never holds. Such a cycle is refused, not assumed.

What a run must keep for this to mean anything is collected in one premise,
$"Keeps"$. Each core's executor keeps its rules wherever the releases it reads
are kept; releases come in order; every task stated as proved (a timer) keeps
its period and jitter; and every stream that holds is a real *link* in the run:
consumer job $j$ is released by the message that producer job $sigma(j)$
emits, with $sigma$ strictly increasing (so a producer job that publishes
nothing costs nothing), the emission between $"best"$ after the producer job's
release and its end, the delivery in $[d_min, d_max]$, and the consumer's
nominal release the producer's moved by $"best" + d_min$.

#theorem[Systems compose through streams that hold][
  In every run of the system that keeps $"Keeps"$, the consumer of every stream
  that holds has releases that meet the arrival it states: its period, its
  jitter, releases in order, and consecutive releases at least
  $T - J$ apart.#lean("Check.system_meets", "proofs/RlmProofs/Check/SystemRuns.lean")
]

#theorem[What a system's `bounded` means][
  In every run that keeps $"Keeps"$, every claim of every core that the system
  check answers `bounded` with $R$ (using the releases the streams give it)
  holds: every job of its task has done what releases downstream, its job or its
  callback as the case states, by $R$ after the release the claim counts
  from.#lean("Check.system_sound", "proofs/RlmProofs/Check/SystemRuns.lean")
]

Both are proved by induction over the rounds: a stream established in round
$k + 1$ has a producer bounded with round $k$'s releases, which the induction
already gives in the run. (The Lean statements also carry index-range
hypotheses, that the stream's consumer names a real case and task; they are
omitted here.)

#premise[
  The numbers $"best"$, $d_min$ and $d_max$ are stated, never checked. rta-check
  prints them, stream by stream, as *assumed*: a reader who takes a `bounded` as
  proved takes these as assumed with it. One overstated $d_min$ makes a
  consumer's jitter too small.
]

== Routes

A *route* is a first task and the streams it crosses in order. Its check walks
the route: each task must be answered `bounded`, each stream must hold and run
from the task before it, and the total, the tasks' $R$ plus the streams'
$d_max$, is compared with the route's bound $B$. The answer is `certified`,
`exceeds` or `unknown` with the first fault named. Its soundness theorem says
that, on a run that keeps the system and delivers its streams as stated, a
change the first task takes from outside at $t$ shows up in the last task's
output by $t + B$.#lean("Link.route_check_sound", "proofs/RlmProofs/Link/RouteCheck.lean")
We will meet a sharper form of it in @sustain.

#buys[
  A distributed pipeline gets an end-to-end bound from per-core analyses that
  never see each other, glued by a handful of stated numbers per stream. When
  the glue fails, the failure is local and named: a hop whose jitter is one
  short is refused, and its consumer shows up as `unanalysable releases`.
]

= Monitors, watchdogs and enforcement

Every bound so far is conditional on Facts. Costs might be wrong; a network
might deliver late; a sensor might simply stop. A run-time monitor is how a
system finds out, and the question for a monitor is the same as for an analysis:
what exactly does its output prove?

== Soundness both ways

Take the weakly-hard miss window. A monitor sees each job's finish, and judges it
against the deadline $D$ from the start it can see. Sometimes that start is
*exact*: the timer's due instant, or an arrival stamp. Sometimes it is only a
lower bound on lateness: the instant a scan found the job ready, or the job's
own start. The monitor *flags* a job whose finish is more than $D$ after the
start it saw, and *reports* when the flags break the window.

A start no earlier than the release only shortens what the monitor measures. So
a flagged job truly missed, and a window the flags break, the real misses break
too. The converse needs more: a start read late can hide a miss. Both
directions are proved against the contract's own key. Write $"JobsOf"$ for
the agreement between the monitor's jobs and the path's activations: the judged
activations are exactly $0, dots, n-1$, and job $a$ misses exactly when
activation $a$ does.

#theorem[A report means a breach][
  If the jobs agree with the path's activations ($"JobsOf"$), every job's start
  is no earlier than its release, and the monitor's flags break the window
  $(m_x, K, c)$ over the $n$ judged jobs, then
  $not "Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$.#lean("Monitor.miss_report_sound", "proofs/RlmProofs/Monitor/MissKey.lean")
]

#theorem[Silence means the contract held][
  If the jobs agree with the path's activations, every judged job's start is
  exact, and the flags keep the window, then
  $"Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$.#lean("Monitor.miss_silence_proves", "proofs/RlmProofs/Monitor/MissKey.lean")
]

The asymmetry is the lesson. A monitor that judges from readiness is still
*sound* (it never cries wolf), but its silence proves nothing; the proofs
include a run where exactly that happens.#lean("Monitor.Example.late_start_hides_miss", "proofs/RlmProofs/Monitor/MissWindow.lean")
nano-ros's miss-window judge labels each job by which kind of start it was
judged from, so a reader knows which of the two theorems applies.

== A drifting, coarse clock

A watchdog does not read the reference time line that the trace is stamped on.
It reads its own clock, which drifts, and which it reads in whole units.
ros-contract models a clock as a monotone map $k : NN -> NN$ from reference time
to what the clock shows, and states its quality as two inequalities, multiplied
out so that no division is needed.

#definition[Drift and granularity][
  Clock $k$ keeps drift $rho\/"den"$ and granularity $g$ when, for every
  $a <= b$,#lean("Monitor.Clock.Drift", "proofs/RlmProofs/Monitor/Clock.lean")
  $
    ("den" - rho)(b - a) <= "den" dot (k(b) - k(a) + g) quad "and" quad
    "den" dot (k(b) - k(a)) <= ("den" + rho)(b - a) + "den" dot g.
  $
]

nano-ros's executor reads its microsecond clock in whole milliseconds. Is that
a clock the monitor proofs may use? Model it as the exact time base read in
whole units of $u$: $k_u (t) = floor(t / u) dot u$.

#theorem[A truncated clock is a valid clock][
  For every $u > 0$ and every $"den"$, the clock $k_u$ keeps drift
  $0\/"den"$ and granularity $u$.#lean("Monitor.Clock.truncated_drift", "proofs/RlmProofs/Monitor/Clock.lean")
]

So with $u$ = 1 ms, every theorem below that takes a clock with granularity $g$
applies with $g = 1$ ms and $rho = 0$. The theorem is about truncating an exact
time base. A real oscillator also drifts; its $rho$ is a Fact the integrator
states, and a clock that both drifts and truncates is described by the same
definition with both terms, a statement taken as a premise rather than derived
from this theorem.

== From a silent sensor to the safe state

Now the full chain for a sensor that goes quiet. The subscriber states
`max_outage` $B$: no more than $B$ between on-time takes. The executor's
watchdog *credits* each on-time take some time after it (within $kappa$: a pass's
length), *wakes* to check within $lambda$ of any instant, and *reports* when its
clock shows $B$ since the last credit (or $B + A$ since the subscription was
created, $A$ being the discovery allowance). The first report after a silence
starts the reaction within $R$, and the safe state takes $"settle"$ to reach.

The static check charges the silence's detection as
$ "fdti" = B' + kappa + lambda + epsilon, quad
epsilon = ceil(((B' + g) rho) / ("den" - rho)) + g, $
with $B' = B + A$. The clock error $epsilon$ is the reference time the clock
needs, beyond $B'$, to be sure of showing $B'$.

#theorem[Detection, reaction and settle fit the FTTI][
  Let the receiver's clock keep drift $rho\/"den"$ with $rho < "den"$ and
  granularity $g$, and $B + A + g > 0$. Let the watchdog wake within $lambda$,
  credit every on-time take within $kappa$ and nothing else, and open its window
  at the instance's single creation. Let the first report after a silence's
  start start the reaction within $R$, and let each fault of hazard $H$ be a
  silence that lasts at least the detection charge. If
  $ "fdti" + R + "settle" <= "ftti", $
  then $"Ftti"(sigma; H, "ftti", "settle", h)$ holds for every
  $h$.#lean("Monitor.silence_within_ftti_charged", "proofs/RlmProofs/Monitor/SilenceFtti.lean")
]

Concretely: a lidar with $B$ = 100 ms and no allowance, a pass of
$kappa$ = 5 ms, a wake latency $lambda$ = 10 ms, and the millisecond clock
taken with $rho = 0$. Then $epsilon = 0 + 1$ ms, the detection charge is 116 ms,
and with a reaction of 20 ms and a settle of 50 ms the hazard needs an FTTI of
at least 186 ms. Every number in that sum is either a stated Fact ($kappa$,
$lambda$, $R$, $"settle"$, $rho$) or a Requirement ($B$, `ftti`); the theorem is
what makes their sum mean something.

== Enforcement: safety that does not depend on the costs

Section 2 proved deadlines from stated costs. What if a cost is wrong? A
*supervised* bound changes the question. Instead of proving that the path is
never late, the system watches the path and starts a fallback when it is. A
supervised path's `max_latency` means: every activation that misses the bound is
followed, after its release and within $Delta$ of the bound's end, by the
fallback (a reaction, or entering a fallback mode).

#theorem[The overrun case fits the FTTI][
  If the path is supervised with bound $L$, fallback the reaction to $H$ and
  delay $Delta$; each fault of $H$ is the release of an activation that misses
  the bound; and $L + Delta + "settle" <= "ftti"$; then
  $"Ftti"(sigma; H, "ftti", "settle", h)$.#lean("Monitor.overrun_within_ftti", "proofs/RlmProofs/Monitor/Supervised.lean")
]

Nothing in that theorem mentions a cost. The other half shows the mechanism
meets supervision. For a path, one deadline monitor per activation reads the
start up to $delta$ after the release, sees emits up to $kappa$ after them,
checks within $P$ of any instant, and starts the fallback within $R$ of its
first report; then the path is supervised with the bound raised to
$delta + D_"ref"$ and $Delta = P + R$, where $D_"ref"$ absorbs the clock
error.#lean("Monitor.supervised_path_met", "proofs/RlmProofs/Monitor/Supervised.lean")
For a subscription, the late-take monitor compares its clock at the take with
the stamp the publisher wrote.

#theorem[The late-take monitor supervises a subscription][
  Let the monitor's clock keep drift $rho\/"den"$ ($rho < "den"$) and
  granularity $g$, and agree with the publisher's clock to within $theta$. Let
  every take be of a message published no later, whose stamp is no later than
  the publisher's clock at the publish, and let every flagged take start the
  fallback within $Delta$. If $"den"(L_m + g + theta) <= ("den" - rho) L'$, where
  $L_m$ is the monitor's bound, then every take later than $L'$ is followed by
  the fallback within $Delta$.#lean("Monitor.supervised_take_met", "proofs/RlmProofs/Monitor/Supervised.lean")
]

The stamp premise is not a formality: a node that copies its input's stamp to
its output, the usual ROS convention, sends an older stamp, and the monitor then
measures the age of the data, not the hop.

#premise[
  Enforcement moves the safety argument from "the costs are right" to "the
  monitor wakes within $P$, the clock keeps its stated drift and offset, and
  the fallback starts within $R$". Those are Facts too, but they are about a
  small, fixed mechanism, rather than about every callback's worst case.
]

#buys[
  Monitors stop being heuristics. A report is evidence of a real breach, and
  for an exact-start monitor silence is evidence of compliance. And a safety
  case can rest on supervision, so that a wrong cost causes a fallback rather
  than a hazard.
]

= Sustainability: faster never hurts <sustain>

A frightening fact from real-time folklore: making something faster can make
the system later. A shorter job can let a less urgent job start earlier and
grab a resource; a faster hop can deliver an old value after a new one. A bound
that is only valid when every job takes exactly its stated cost is useless,
because no job does. *Sustainability* is the property that a certified bound
survives improvement.

== Better facts never break a proof

Order the facts of a core by "at least as easy": same levels, ranks and
thresholds; each cost no longer, each period no shorter, each jitter no larger;
each critical section no longer; no flag that was stated false becomes unstated.

#theorem[The check is monotone in the facts][
  If $"answer"(f, i, w, o, R) = "bounded"$ and $f'$ is at least as easy as $f$,
  then $"answer"(f', i, w', o', R) = "bounded"$, where $w'$ re-solves each job's
  start for the easier core, and $o'$ is the same release or, where the claim
  was from the nominal one, also the actual one.#lean("Check.answer_easier", "proofs/RlmProofs/Check/Monotone.lean")
]

The fine print is instructive. The starts have to move: with the same starts, a
longer period can bring a preempting release into the window and fail numbers
that passed. The new starts are computed, not searched for. And levels and
ranks are kept equal, because moving one changes the schedule, not only how
hard it is. Read contrapositively, the theorem says that removing a fact, or
making one harder, never turns a refusal into a bound.

== Faster never hurts, at the level of runs

`answer_easier` is about the check. The run-level question is different: does a
run whose jobs are *shorter than stated* still meet the bound? Within one core
it does, by construction, because a run's costs enter $"Runs"$ only as upper
bounds. Across a stream there is one premise that needs long jobs: $"best"$, the
claim that the producer's emission comes no sooner than $"best"$ after its
release. A stated $"best" > 0$ is a best-case response, and a shorter job
breaks it; the proofs include a run that shows exactly this.#lean("Check.Example.shorter_job_breaks_best", "proofs/RlmProofs/Check/RunSustain.lean")
That is a caveat on a Fact, not a flaw of the check, which prints $"best"$ as
assumed.

The way out is to meet $"best"$ *by mechanism* instead: state it as 0, with each
emission no earlier than its job's release, or fix emissions by logical
execution time, each at its job's release plus a fixed offset of at least
$"best"$. Neither depends on how long a job runs. And with $"best" = 0$, the
trace itself supplies the mechanism.

#theorem[With no best case stated, the trace meets it][
  If the streams deliver as stated, every emit on the system's trace comes no
  earlier than a release of its activation, and every delivered stream states
  $"best" = 0$, then every delivered stream meets its best case by
  mechanism.#lean("Link.bestMet_of_trace", "proofs/RlmProofs/Check/RunSustain.lean")
]

#theorem[A certified route holds whatever the jobs' actual costs][
  Suppose a run keeps the system's rules with each stream's link stated without
  its best-case clause, the streams deliver as stated, and each stream's best
  case is met by mechanism. If the route check answers `certified` for a route
  with bound $B$, each of its streams was delivered, and the route's first task
  takes, at $t$, a message from outside that reflects a change, then some task
  emits on the route's final output, at some $t'$ with $t <= t' <= t + B$, a
  message that reflects the change.#lean("Link.route_check_sound_cost_free", "proofs/RlmProofs/Check/RunSustain.lean")
]

"Delivers as stated" bundles conditions the essay will not spell out one by
one: every producer job's message reaches the consumer (the stream is
lossless); a message is one publish; the node, path and endpoint names are
consistent, each consumer reached by one stream and the first task's outside
input distinct from every stream's. The headline in the theorem's name is
careful: no hypothesis here bounds a job's length from below, so the bound
holds for every run whose jobs take any time up to their costs.

One more trap, at a cache. A faster hop can let an old value arrive after a new
one and overwrite it.#lean("Check.Example.faster_hop_keeps_old", "proofs/RlmProofs/Check/ChainMonotone.lean")
A cache keyed on the publish stamp is immune; one that keeps the last arrival
is safe only when the faster run keeps order. These, too, are proved, with the
order premise named.

#buys[
  You can optimise a callback without re-proving anything, and refine a contract
  with better measurements without fear that a passing build starts failing.
  Where sustainability does *not* hold, the theory says which premise breaks
  and what mechanism restores it.
]

= The certificate pipeline

All of this would be an academic exercise if a build could not use it. The last
link is a protocol between untrusted tools and one trusted one.

== Producers and the checker

A *producer* is any tool that analyses a build. Two exist: nano-ros's build,
which runs its own response-time analysis on the image it is about to produce,
and play_launch's response-time engine for Linux systems. Each writes, for every
core it analysed, one *case*: the facts of the core (each task's level, rank,
threshold, cost, period and jitter; whether anything budgets, suspends, waits a
pass or bursts; locks, tails, queues), and its claims, each a task, a bound $R$,
and the numbers its search found. One case per line:

```json
{"format": 5, "id": "...", "producer": {"name": "...", "version": "..."},
 "facts": {"tasks": [{"level": 0, "rank": 0, "threshold": 0, "cost": 2,
                      "period": 10, "jitter": 0, "budgeted": false, ...}, ...],
           "locks": false, "tail": false, "slot": [0, 1]},
 "origin": "actual", "check": "answer", "r_ends": "tail",
 "claims": [{"task": 1, "R": 6,
             "found": {"blocking": 0, "length": 5, "starts": [2], "ends": [5]}}]}
```

The *checker*, rta-check, is a Lean executable. It decodes a case, calls the
very function `answer` that `answer_sound` is about, and prints one line per
claim. It adds no logic of its own. Its proofs are checked by Lean's kernel, and
an audit refuses any proof that uses an axiom beyond the standard three
(propositional extensionality, quotient soundness and choice), which also rules
out `sorry` and any step that trusts the compiler instead of the kernel.

The producer *finds* numbers; the checker *tests* them. A producer with a bug in
its search does not produce a wrong guarantee: it produces numbers that fail the
test, and the answer is `not_shown`. Nothing about the guarantee depends on the
producer being correct. The two are also run against each other on generated
cases, which finds bugs, but proves nothing about one build; the certificate is
what does that.

== Three verdicts, and why one of them is "I won't"

```json
{"id":"rt-engine/bounded/0042","task":1,"answer":"bounded"}
{"id":"...","task":0,"answer":"not_shown"}
{"id":"...","task":2,"answer":{"unanalysable":"queue"}}
{"id":"...","task":0,"answer":{"unanalysable":"releases"}}
```

`bounded` means `answer_sound` applies. `not_shown` means the numbers failed;
the tool's exit status is still 0, because a `not_shown` is a result, not a
failure of the tool. `unanalysable` names the premise that the theorem needs and
the case does not give: a budget, a suspension, a lock outside the judged
protocols, a tail, a burst, an unstated queue, releases nobody proved.

Why have the third verdict at all, instead of folding it into the second?
Because of the most important rule in the format: *a premise nobody states
counts as broken.* A field that is absent means "not stated", and `false` and
absent are different answers. If a producer forgets to say whether a timer
shares its level with a callback that waits a pass, the checker does not assume
the convenient answer; it refuses, and says `queue` or `burst`. The failure mode
this rules out is the silent default, a zero that reads as "measured to be
zero" when it means "nobody looked". A `not_shown` says the numbers are not good
enough; an `unanalysable` says no numbers could be, until somebody states a fact.
The two call for different fixes, so they get different words.

Each `bounded` comes with what it assumed. A system's answer lists, per stream
that holds, its $"best"$, $d_min$ and $d_max$; a certified route lists its
streams as assumed lossless. In the plan's terms a bound is *Certified* only when
the checker accepted the certificate; a bound from the analysis alone is
*Analysed*, and only a Certified bound may be called guaranteed.

#buys[
  A build can carry a machine-checked timing argument without trusting the
  analysis that produced it, and the argument fails loudly, with a reason, the
  moment a fact it needs is missing. The verdict words are part of the
  engineering interface: `not_shown` asks for a better design or a tighter
  analysis, `unanalysable` asks for a fact.
]

= What is still assumed, and what comes next

A theorem is only as good as its hypotheses, so it is fair to end with them.

*The transport.* The largest assumption is the network's delivery bound. Each
stream's $[d_min, d_max]$, its $"best"$ and its losslessness are stated, never
checked, and rta-check prints them as assumed. A wrong $d_max$ makes every
downstream bound wrong. The plan keeps transport a Fact, measured or configured,
and intends proofs only for configured classes of link (CAN, TSN, a serial
line's frame time), each as a link with a service curve.

*The executor and the platform.* The rules of $"Runs"$, the arming premise of
late timers, the per-worker work conservation of a pinned pool: each is a model
of what the executor does, supported by nano-ros's dispatch rule and its tests,
not proved of its code. That the built image is the plan, that each thread got
its planned priority and CPU, is checked by reading the configuration back, not
by a theorem.

*The numbers.* Every cost includes the kernel's overheads and is measured;
worst-case execution time is a Fact because of timing anomalies. Clock drift,
wake latency, credit lag and reaction time are stated. The facts of a core must
list everything that runs on it. Monitors make wrong numbers visible, and
supervision makes some of them harmless; neither makes them right.

*What is refused rather than assumed.* Cycles among streams (a subscriber more
urgent than its publisher; two chains crossing two cores both ways) are
refused, because the induction over time that would handle them is not done.
The stock multi-threaded executor is refused. A multi-threaded pool's reduction
to a serialised core is proved under a work-conserving dispatch rule, but
rta-check still refuses a case that names it until the check is wired to that
theorem. And silence does not compose along a chain from per-hop outage bounds
alone: the proofs contain two hops that each meet their bound when judged
alone behind a healthy publisher, and a chain of the two whose end never takes
anything.#lean("Compose.Silence.each_hop_alone_meets_max_outage, Compose.Silence.end_takes_nothing", "proofs/RlmProofs/Compose/Silence.lean")

*Next.* The plan's open items are of two kinds. Theory: cycles by induction over
time, mode-change transients, outage and availability along a chain once the
premise about a hop is fixed, overload and budgets. Engineering: transport
classes as links, more of the platform's overheads as lost supply, and more of
the producers' output carried end to end into certificates.

== Related work

The proofs are ros-contract's own, written in Lean 4; no real-time scheduling
theory existed in Lean when they started, while the mechanised work in the field
is in Rocq (Coq) or Isabelle. The closest is Prosa (Cerqueira, Stutz and
Brandenburg, ECRTS 2016), the Coq library for response-time analysis.
ros-contract's abstract response-time theorem and its restricted-supply form
are ports of Prosa's (abstract RTA, Bozhko and Brandenburg, ECRTS 2020; the
restricted-supply analysis of Prosa v0.6), rewritten in Lean, and its notions of
sustainability follow Cerqueira, Nelissen and Brandenburg (ECRTS 2018). The
fixed-point view of response times is the classic response-time analysis
literature. The ROS~2 executor has been analysed before, among others by Casini
et al. (ECRTS 2019) and Tang et al. (RTSS 2020); the weakly-hard miss window is
Bernat, Burns and Llamosí's (IEEE TC, 2001); and the starvation of the stock
multi-threaded executor is shown by Teper et al. (IEEE TCAD, 2024).

#v(0.8em)
#align(center, text(style: "italic")[
  A contract states what must hold. The analysis says why it does. The checker
  makes sure the why is right. The monitor watches whether the world kept its
  side of the bargain.
])
