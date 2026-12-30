// From proofs to the platform: the real-time theory of ros-contract.
// Figures use the Typst packages cetz 0.3.4 and fletcher 0.5.8 (see README.md).
// Rebuild from the repository root with:
//   typst compile docs/essays/from-proofs-to-the-platform.typ

#import "@preview/cetz:0.3.4"
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

#set document(
  title: "From Proofs to the Platform",
  author: "ros-contract",
)
#set page(
  paper: "a4",
  margin: (x: 2.5cm, top: 2.4cm, bottom: 2.5cm),
  numbering: "1",
  number-align: center,
)
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.6em, spacing: 0.95em)
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: "DejaVu Sans Mono", size: 0.84em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  v(0.9em)
  block(text(size: 1.15em, weight: "bold", it))
  v(0.25em)
}
#show heading.where(level: 2): it => {
  v(0.4em)
  block(text(size: 1.0em, weight: "bold", it))
  v(0.1em)
}
#set footnote.entry(separator: line(length: 30%, stroke: 0.5pt))
#set figure(gap: 0.7em, kind: image, supplement: [Figure], placement: auto)
#show figure.caption: it => {
  set text(size: 9pt)
  set par(justify: true)
  block(width: 100%, inset: (x: 0.6em))[#strong[#it.supplement #context it.counter.display(it.numbering).] #it.body]
}
#show figure: set block(spacing: 1.3em)
#show figure: set par(justify: false)
#set math.equation(numbering: none)

// ---------------------------------------------------------------- palette

#let acc = rgb("#2f4f7f")      // the one accent colour
#let acc-l = rgb("#c9d4e6")    // its light tint
#let g1 = luma(200)            // work boxes
#let g2 = luma(235)            // shading
#let fsize = 8pt               // text inside figures

// ---------------------------------------------------------------- environments

#let thm-c = counter("theorem")
#let def-c = counter("definition")
#let asm-c = counter("assumption")
#let lem-c = counter("lemma")

#let lean(name, file) = footnote[Lean: #raw(name), in #raw(file).]

#let env(kind, c, title, body, rule: 1.2pt + luma(90)) = block(
  width: 100%,
  inset: (left: 0.8em, right: 0.3em, y: 0.45em),
  stroke: (left: rule),
  breakable: true,
)[
  #c.step()
  #text(weight: "bold")[#kind #context c.display()]#if title != none [ (#emph(title))]. #h(0.15em)
  #body
]

#let theorem(title, body) = env("Theorem", thm-c, title, body, rule: 1.4pt + acc)
#let lemma(title, body) = env("Lemma", lem-c, title, body, rule: 1.4pt + acc)
#let definition(title, body) = env("Definition", def-c, title, body)
#let assumption(title, body) = block(
  width: 100%,
  inset: (x: 0.8em, y: 0.5em),
  stroke: 0.5pt + luma(110),
  breakable: true,
)[
  #asm-c.step()
  #text(weight: "bold")[Assumption #context asm-c.display()] (#emph(title)): stated, not proved. #h(0.15em)
  #body
]
#let consequence(body) = par[#emph[Consequence.] #body]

#let ev(name) = math.upright(name)

// ---------------------------------------------------------------- figure helpers (cetz)

#let fig-canvas(body) = {
  set text(size: fsize)
  cetz.canvas(length: 1cm, body)
}

// A two-headed dimension line from x0 to x1 at height y, labelled.
#let dim(x0, x1, y, lab, side: "south", col: black, dash: none) = {
  import cetz.draw: *
  line((x0, y), (x1, y), stroke: (paint: col, thickness: 0.5pt, dash: dash),
    mark: (start: "stealth", end: "stealth", fill: col, scale: 0.45))
  content(((x0 + x1) / 2, y), lab,
    anchor: if side == "south" { "north" } else { "south" }, padding: 0.07)
}

// A work box on a Gantt row centred at y.
#let wbox(x0, x1, y, h: 0.46, fl: g1, lab: none, txt: black, dash: none) = {
  import cetz.draw: *
  rect((x0, y - h / 2), (x1, y + h / 2), fill: fl,
    stroke: (paint: black, thickness: 0.5pt, dash: dash))
  if lab != none { content(((x0 + x1) / 2, y), text(fill: txt, lab)) }
}

// An upward release arrow at x, from y0 to y1, label above.
#let up(x, y0, y1, lab: none, col: black, dash: none, anc: "south") = {
  import cetz.draw: *
  line((x, y0), (x, y1), stroke: (paint: col, thickness: 0.6pt, dash: dash),
    mark: (end: "stealth", fill: col, scale: 0.5))
  if lab != none { content((x, y1), lab, anchor: anc, padding: 0.05) }
}

// A time axis from x0 to x1 at height y, with integer ticks in [t0, t1].
#let taxis(t0, t1, sx, y, lab: $t$, every: 1, extra: 0.4) = {
  import cetz.draw: *
  line((t0 * sx, y), (t1 * sx + extra, y), stroke: 0.6pt,
    mark: (end: "stealth", fill: black, scale: 0.5))
  content((t1 * sx + extra, y), lab, anchor: "west", padding: 0.08)
  for t in range(t0, t1 + 1) {
    if calc.rem(t - t0, every) == 0 {
      line((t * sx, y - 0.06), (t * sx, y + 0.06), stroke: 0.5pt)
      content((t * sx, y - 0.08), text(size: 7pt)[#t], anchor: "north")
    }
  }
}

// ================================================================ title block

#align(center)[
  #v(0.4em)
  #text(size: 1.75em, weight: "bold")[From Proofs to the Platform]
  #v(0.15em)
  #text(size: 1.12em)[Mechanised response-time guarantees, run-time monitoring \ and certificate checking for ROS~2 systems]
  #v(0.6em)
  #text(size: 1.0em)[The ros-contract project]
  #v(0.9em)
]

#block(inset: (x: 2.0em))[
  #set text(size: 0.93em)
  #set par(justify: true)
  #align(center, text(weight: "bold")[Abstract])
  #v(-0.3em)
  ros-contract states the timing requirements of a ROS~2 system as predicates on
  timed traces, and connects three artefacts to those predicates by proofs in
  Lean~4: a response-time analysis, run-time monitors, and a certificate checker.
  Analysis is split into an untrusted producer, which searches for busy-window
  fixed points, and a verified checker, rta-check, which only tests the
  inequalities that the producer's numbers must satisfy; by Park's induction
  principle a passing test bounds every run that keeps the stated executor
  rules. The model covers the idiosyncrasies of the ROS~2 executor (dispatch in
  passes, late-armed timers, bursts, shared queues), composes cores through
  streams whose delivery bounds are stated premises, and is monotone in its
  facts. Monitors are shown sound in both directions against the same
  predicates, and a fault-tolerant time interval is shown to be met by either
  detection and reaction or cost-independent supervision. Each theorem below is
  stated with its hypotheses and the Lean declaration that proves it; each fact
  the proofs do not establish is stated as an assumption.
]

#v(0.3em)

= Introduction

A timing requirement of a robot, such as "every command is published within
4 ms of its timer tick", constrains every run of the system, not its code. Three
tools speak about such a requirement: an analysis that predicts it, a test that
records it, and a monitor that watches it in operation. When the three use
different definitions their disagreements are uninterpretable. ros-contract
fixes one definition, a predicate on timed traces, and proves in Lean~4 how each
tool's output relates to it.

The contributions are as follows.
+ A trace semantics for contract keys, including path latency, weakly-hard miss
  windows and the fault-tolerant time interval (FTTI) (§2).
+ A response-time check over facts and claimed numbers, proved sound for a
  scheduler model of the ROS~2 executor, including dispatch in passes and
  late-armed timers (§3, §4).
+ Composition of per-core results across streams with stated delivery bounds,
  and end-to-end route bounds (§5).
+ Monitors whose reports and silences are proved sound against the same keys,
  and an FTTI argument by detection or by supervision (§6).
+ Sustainability of the check under improved facts, and a cost-independent
  route bound (§7), deployed as a certificate pipeline in which an untrusted
  producer's numbers are tested by the verified checker rta-check (§8).

@fig-map at the end of the paper summarises how the principal theorems connect
these parts and which premises remain stated.

= Traces and contract keys

Time is a natural number, in one unit throughout.#footnote[The Lean model counts
whole nanoseconds; rta-check is unit-free and leaves the unit to the producer.]
An *event* is drawn from a fixed vocabulary: a publish
$ev("pub")(N, E, T, m, s)$ of message $m$ on topic $T$, a take
$ev("take")(N, E, i, m)$ of $m$ by instance $i$ of subscriber $E$, the
$ev("release")(N, P, a)$ of activation $a$ of node path $P$, the
$ev("emit")(N, P, a, E, m)$ attributing a publish to that activation, an
endpoint's $ev("create")$, a hazard's $ev("fault")(H)$ and its $ev("react")(H)$,
and a few more.

#definition[Trace][
  A trace is a set of timed events, $sigma subset.eq "Event" times NN$, written
  $sigma models e @ t <==> (e, t) in sigma$. It may be infinite, need not be
  ordered, and may hold several events at one instant.
]

#definition[Path latency][
  Node path $P$ of node $N$ with outputs $"outs"$ meets `max_latency` $L$,
  judged up to the horizon $h$, when#lean("Keys.PathLatency", "proofs/RlmProofs/Keys/Paths.lean")
  $
    "PathLatency"(sigma; N, P, "outs", L, h) :<==> & forall a, r. space sigma models ev("release")(N,P,a) @ r and r + L <= h \
    & ==> forall E in "outs". exists m, t. space
    sigma models ev("emit")(N,P,a,E,m) @ t and r <= t <= r + L.
  $
]

The horizon makes one definition serve a finished trace, a trace still being
recorded and the infinite runs a proof quantifies over: an activation is
*judged* only once its deadline lies inside the observed prefix
(@fig-trace). The definition mentions no callback, thread or priority; it is a
property of what an external observer can record.

#figure(
  fig-canvas({
    import cetz.draw: *
    let sx = 1.0
    let X(t) = t * sx
    let L = 4
    let h = 11.5
    rect((X(h), -1.25), (X(13.6), 1.35), fill: g2, stroke: none)
    content((X(12.55), 1.1), text(size: 7pt, style: "italic")[not yet observed])
    taxis(0, 13, sx, 0)
    line((X(h), -1.25), (X(h), 1.35), stroke: (thickness: 0.7pt, dash: "dashed"))
    content((X(h), 1.35), $h$, anchor: "south", padding: 0.05)
    for (i, r, e) in ((0, 1, 3.5), (1, 5, 8)) {
      up(X(r), 0, 0.85, lab: [release #i])
      line((X(e), 0.85), (X(e), 0.02), stroke: (paint: acc, thickness: 0.8pt),
        mark: (end: "stealth", fill: acc, scale: 0.5))
      content((X(e), 0.85), text(fill: acc)[emit #i], anchor: "south", padding: 0.05)
      dim(X(r), X(r + L), -0.62, $L$)
    }
    up(X(9.5), 0, 0.85, lab: [release 2])
    dim(X(9.5), X(13.5), -0.62, [], dash: "dashed")
    content((X(11.4), -0.95), text(size: 7pt)[$r + L > h$: not judged], anchor: "north-east")
  }),
  caption: [A trace as a set of timed events. Activations 0 and 1 are judged
  ($r + L <= h$) and each emits on its output within $[r, r + L]$, so
  $"PathLatency"$ holds up to $h$. Activation 2 is not yet judged.],
) <fig-trace>

Weakly-hard requirements are properties of the same traces. Call an activation
_missed_ if it is judged and some output has no emit of it inside
$[r, r+L]$.#lean("Keys.Miss", "proofs/RlmProofs/Keys/Miss.lean")

#definition[Miss window][
  $"Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$ holds when every window of $K$
  consecutive judged activations holds at most $m_x$ missed ones, and every run
  of $c + 1$ consecutive judged activations holds one that was not missed.
]

#definition[FTTI][
  After every fault, a reaction occurs early enough that the safe state, which
  takes `settle` to reach, is reached within `ftti` of the
  fault:#lean("Keys.Ftti", "proofs/RlmProofs/Keys/Safety.lean")
  $
    "Ftti"(sigma; H, "ftti", "settle", h) :<==> & forall t_0. space sigma models ev("fault")(H) @ t_0 and t_0 + "ftti" <= h \
    & ==> exists t_2. space sigma models ev("react")(H) @ t_2 and
    t_0 <= t_2 and t_2 + "settle" <= t_0 + "ftti".
  $
]

*Kinds of statement.* A contract mixes *Requirements* (what must hold), *Designs*
(what the plan chooses, such as a period or a priority level) and *Facts* (what is
stated or measured about the world, such as a worst-case execution time, a
network delay or a clock drift). A proof derives Requirements from Designs and
Facts, and never derives a Fact; the Facts each theorem rests on appear among its
hypotheses, and those not established by any proof are collected as
Assumptions. For each key there is also a Boolean checker over finite traces
proved equivalent to the predicate, for the miss window
`missB_iff`,#lean("Keys.missB_iff", "proofs/RlmProofs/Keys/Miss.lean") so a
recorded trace is judged by code whose meaning is proved.

= Response-time analysis and its check

== Busy windows and fixed points

A task with period $T$ and release jitter $J$ releases at most
$ eta(T, J, Delta) = ceil((Delta + J) / T) $
jobs in any half-open window of length $Delta$.#lean("Rta.eta", "proofs/RlmProofs/Rta/Arrivals.lean")
A *busy window* of the task under analysis is an interval between two quiet
instants, at which every job of its level or a more urgent one released earlier
is complete. Such a window of length $L$ contains at most a blocking term $B$
(one less urgent job already started) and $eta_m (L) C_m$ for each competing
task $m$, so it lasts at most the least $L$ with
$ F(L) = B + sum_(m "competes") eta_m (L) C_m <= L, $
that is, the least fixed point of the monotone map $F$, reached by iteration
from below.

*Example.* Three tasks, in milliseconds: a driver $tau_0$ at level 0 with
$C = 1, T = 4, J = 0$; a controller $tau_1$ at level 1 with $C = 2, T = 10,
J = 3$; and a logger $tau_2$ at level 1, ranked behind the controller, with
$C = 3, T = 20$, which runs to completion once started and therefore blocks the
controller by $B = 3$. Then
$F(L) = 3 + ceil(L\/4) + 2 ceil((L + 3)\/10)$. The iteration from $L = 1$ is
$1 -> 6 -> 7 -> 7$, so $L^* = 7$ (@fig-fp). One controller job fits in this
window; its start is the least $s$ with $3 + ceil((s+1)\/4) <= s$, namely
$s_0 = 5$, and with no driver release in $[6, 7)$ it finishes at $f_0 = 7$, that
is, within $7$ of its actual release and $7 + J = 10$ of its nominal tick
(@fig-gantt).

#figure(
  fig-canvas({
    import cetz.draw: *
    let sx = 0.86
    let X(t) = t * sx
    let rows = (("driver " + sym.tau + sub[0] + ", level 0", 2.0),
                ("controller " + sym.tau + sub[1] + ", level 1", 1.0),
                ("logger " + sym.tau + sub[2] + ", level 1", 0.0))
    rect((X(0), -0.45), (X(7), 2.55), fill: acc-l.lighten(55%), stroke: none)
    for (name, y) in rows {
      content((X(-3) - 0.25, y), name, anchor: "east")
      line((X(-3), y - 0.23), (X(10.3), y - 0.23), stroke: 0.3pt + luma(170))
    }
    taxis(-3, 10, sx, -0.75)
    // driver
    for r in (0, 4, 8) { up(X(r), 2.0 - 0.23, 2.0 + 0.42) }
    wbox(X(0), X(1), 2.0)
    wbox(X(4), X(5), 2.0)
    wbox(X(8), X(9), 2.0, fl: white, dash: "dashed")
    // logger
    wbox(X(1), X(4), 0.0, lab: [blocking $B = 3$])
    // controller
    up(X(-3), 1.0 - 0.23, 1.0 + 0.42, dash: "dashed")
    up(X(0), 1.0 - 0.23, 1.0 + 0.42)
    dim(X(-3), X(0), 1.0 + 0.05, $J = 3$, side: "north")
    content((X(-3), 1.0 + 0.45), text(size: 7pt)[nominal tick], anchor: "south-west", padding: 0.03)
    wbox(X(5), X(7), 1.0, fl: acc, lab: $C = 2$, txt: white)
    dim(X(0), X(7), 2.85, [busy window, $L^* = 7$], side: "north")
    dim(X(-3), X(7), -1.45, [response from the nominal tick $<= 7 + J = 10$])
  }),
  caption: [A schedule attaining the bound of the example. The logger starts at
  0 and is preempted at once by the driver; it then holds level 1 for $B = 3$,
  the driver preempts again at 4, and the controller runs in $[5, 7)$. The busy
  window (shaded) closes at $L^* = 7$; the driver job at 8 lies outside it.],
) <fig-gantt>

#figure(
  grid(columns: (auto, auto), column-gutter: 1.6em, align: horizon,
    fig-canvas({
      import cetz.draw: *
      let u = 0.42
      let P(x, y) = (x * u, y * u)
      let F(l) = 3 + calc.ceil(l / 4) + 2 * calc.ceil((l + 3) / 10)
      // post-fixed region shading (below the diagonal)
      line(P(0, 0), P(13, 13), stroke: (thickness: 0.6pt, dash: "dashed"))
      content(P(13, 13), $y = L$, anchor: "south-west", padding: 0.04)
      line(P(0, 0), P(13.8, 0), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
      line(P(0, 0), P(0, 13.8), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
      content(P(13.8, 0), $L$, anchor: "west", padding: 0.06)
      content(P(0, 13.8), $F(L)$, anchor: "south", padding: 0.06)
      for t in (0, 2, 4, 6, 8, 10, 12) {
        line(P(t, 0), (t * u, -0.06), stroke: 0.5pt)
        content((t * u, -0.08), text(size: 7pt)[#t], anchor: "north")
        line(P(0, t), (-0.06, t * u), stroke: 0.5pt)
        content((-0.08, t * u), text(size: 7pt)[#t], anchor: "east")
      }
      for l in range(0, 14) {
        let y = F(l)
        let pass = y <= l
        circle(P(l, y), radius: 0.06, fill: if pass { black } else { white }, stroke: 0.6pt)
      }
      // cobweb 1 -> 6 -> 7
      let st = (paint: acc, thickness: 0.9pt)
      let mk = (end: "stealth", fill: acc, scale: 0.45)
      line(P(1, 0), P(1, 6), stroke: st, mark: mk)
      line(P(1, 6), P(6, 6), stroke: st, mark: mk)
      line(P(6, 6), P(6, 7), stroke: st, mark: mk)
      line(P(6, 7), P(7, 7), stroke: st, mark: mk)
      circle(P(7, 7), radius: 0.15, stroke: 0.8pt + acc)
      content(P(7.2, 6.6), text(fill: acc)[$L^* = 7$], anchor: "north-west")
      circle(P(10, 10), radius: 0.15, stroke: 0.6pt)
      content(P(10.3, 9.7), [$L = 10$ also passes], anchor: "north-west")
    }),
    {
      set text(size: 8.5pt)
      table(
        columns: 5,
        stroke: none,
        inset: (x: 0.55em, y: 0.32em),
        align: center,
        table.hline(stroke: 0.6pt),
        [step], [$L$], [$ceil(L\/4)$], [$ceil((L+3)\/10)$], [$F(L)$],
        table.hline(stroke: 0.4pt),
        [0], [1], [1], [1], [6],
        [1], [6], [2], [1], [7],
        [2], [7], [2], [1], [*7*],
        table.hline(stroke: 0.6pt),
      )
    },
  ),
  kind: image,
  caption: [The fixed-point iteration for the controller's busy window. Dots
  show $F(L)$ on the natural numbers; filled dots satisfy $F(L) <= L$. The
  iteration (arrows) climbs from $L = 1$ to the least fixed point $L^* = 7$.
  Every post-fixed point, such as $L = 10$, also passes the check.],
) <fig-fp>

== The check: testing instead of searching

ros-contract separates the computation. An untrusted *analysis* (a producer)
runs the iterations; the *checker* receives the blocking $B$, the window $L$
and each job's start $s_q$ and end $f_q$, and tests inequalities once. In
simplified form:#lean("Check.solves, Check.answer", "proofs/RlmProofs/Check/Response.lean")

#definition[Check of a claimed bound $R$ for task $i$, simplified][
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

The full check carries terms omitted here. The blocking must also cover each
less urgent task's longest critical section on a lock whose ceiling is at least
as urgent and, under priority inheritance, a sum over the tasks behind
@pcp. A term $X$ is added on the left of (ii) and (iii): zero on a level whose
callbacks run in rank order, and a pass count on a level dispatched in passes
(§4). A task with a stated work curve is charged by that curve instead of
$eta C$; each job may carry the cost of its own tail; and for a bound from the
nominal release, (v) reads $f_q + J_i <= R + q T_i$. Throughout, $minus.dot$ is
truncated subtraction on $NN$.

#lemma[Park induction][
  Let $f$ be monotone on a preorder with a least element $bot$, and let a measure
  $"size"$ rise on every strict step up. If $f(x) <= x$, then within
  $"size"(x)$ iterations from $bot$ the iteration reaches a fixed point of $f$
  that lies below every $y$ with $f(y) <= y$.#lean("Check.least_fixed_point", "proofs/RlmProofs/Check/FixedPoint.lean")
]

Hence a producer may submit the least fixed point or any larger post-fixed
point; in the repository's own instance of the example the window is submitted
as $L = 10$, which passes, covers two controller jobs, and yields the same
bound. The checker does not depend on how the numbers were found.

The check returns one of three answers: `bounded` when the inequalities hold;
`not_shown` when they fail, which shows only that these numbers do not
establish the bound; and `unanalysable` with a reason, when a premise of the
theorem is absent or broken, in which case no number is read.

#theorem[Soundness of `bounded`][
  If $"answer"(f, i, w, o, R) = "bounded"$, then for the core $c$ the facts $f$
  describe, every run $r$ that keeps the executor's rules ($"Runs"(f, c, r)$)
  completes every job $k$ of task $i$ by $o(r, i, k) + R$, where $o(r,i,k)$ is
  the release the claim counts from (nominal or actual).#lean("Check.answer_sound", "proofs/RlmProofs/Check/Response.lean")
]

Lean states the conclusion existentially ("there is a core $c$ with the facts'
tasks such that …"), because the core is determined only once its critical
sections are read off the facts. The hypothesis $"Runs"$ is the scheduler
model: releases keep their period and jitter and arrive in order; no job runs
longer than its stated cost; only a released, unfinished job runs; the
processor never idles while a job waits; a job starts only when no more urgent
level waits; a started job is preempted exactly by the levels above the one it
holds; locks follow their stated protocol; and each level follows either rank
order or the rules of passes.

#assumption[Executor and completeness][
  The executor keeps $"Runs"$. The evidence is nano-ros's dispatch rule and the
  tests that pin it, and measurement for the costs. The facts list *every*
  activity on the core, including middleware tasks, interrupt handlers and the
  kernel tick; the check cannot detect an omitted task.
]

To reach the contract, bind each task $i$ to a node path
$("node"_i, "path"_i, "outs"_i)$, injectively. The trace of a run releases
activation $k$ of path $i$ at job $k$'s release and emits on each output at the
first instant, at or after the release, by which the job is done.

#theorem[A bounded answer is a path latency][
  If $"answer"(f, i, w, "actual", R) = "bounded"$ and the binding $b$ is
  injective, then for the core $c$ the facts describe, every run $r$ with
  $"Runs"(f, c, r)$ and every horizon $h$,#lean("Link.pathLatency_of_answer", "proofs/RlmProofs/Link/RunTrace.lean")
  $ "PathLatency"("traceOf"(r, b); "node"_i, "path"_i, "outs"_i, R, h). $
]

#consequence[A response-time bound becomes the contract's own `max_latency` on
every run satisfying $"Runs"$. (This reading ends a path's response with its
job; a path whose response ends with the callback, before the job's tail, has
its own version of the theorem.)]

= Executor semantics and restricted supply <executors>

== Idiosyncrasies of the ROS 2 executor

nano-ros organises callbacks into *levels*, each served by its own worker at
its own priority; levels preempt one another, and within a level callbacks run
to completion in rank order. This is fixed-priority scheduling with preemption
thresholds. Five departures from the textbook scheduler are modelled
(@fig-exec).

- *Passes.* A pass samples the ready set, runs it by rank, and runs each
  callback at most once; a callback that becomes ready during the pass waits for
  the next one while less urgent callbacks run. Within a busy interval a task of
  the level starts at most once more than the competing jobs released in it, and
  the check adds this count as $X$.#lean("Rta.order_of_passes", "proofs/RlmProofs/Rta/Passes.lean")
  The count is taken from the start of the busy interval and is looser than
  nano-ros's own, so a bound nano-ros computes for such a level may be
  `not_shown` without being wrong.
- *Bursts.* A subscription drains every waiting message in one dispatch. A level
  where a burst can delay a more urgent callback is `unanalysable burst`, unless
  every task that may burst is shown to respond within strictly less than its
  period.
- *Shared queues.* Arrival streams feeding one callback share its queue. If the
  facts do not state which tasks share a queue, the level is refused (`queue`).
- *Late arming.* The executor reads the clock, computes the next timeout and
  sleeps; preemption between the read and the sleep arms the timer late, so a
  timer's jitter depends on all work above it.
- *Multi-threaded pools.* Partitioned scheduling of pinned threads reduces to
  the single-core case per CPU. The stock multi-threaded executor can starve a
  callback while workers are free @teper2024; such a pool is never read as a
  single core.

#figure(
  grid(columns: (1fr, 1fr), column-gutter: 0.8em,
    fig-canvas({
      import cetz.draw: *
      let sx = 1.0
      let X(t) = t * sx
      taxis(0, 6, sx, -0.55)
      for (x, lab) in ((0, [pass 1: {B, C}]), (4, [pass 2: {A}])) {
        line((X(x), -0.55), (X(x), 1.25), stroke: (thickness: 0.6pt, dash: "dashed"))
        content((X(x), 1.25), lab, anchor: "south-west", padding: 0.04)
      }
      wbox(X(0), X(2), 0, lab: [B])
      wbox(X(2), X(4), 0, lab: [C])
      wbox(X(4), X(5), 0, fl: acc, lab: [A], txt: white)
      up(X(1), 0.23, 0.75, col: acc)
      content((X(1), 0.75), text(fill: acc)[A due], anchor: "south", padding: 0.03)
      line((X(1), 0.55), (X(4), 0.55), stroke: (paint: acc, thickness: 0.6pt, dash: "dotted"))
      content((X(2.5), 0.55), text(fill: acc, size: 7pt)[waits a pass], anchor: "south", padding: 0.03)
      content((X(3), -1.25), [(a) one worker, ranks A < B < C])
    }),
    fig-canvas({
      import cetz.draw: *
      let sx = 0.86
      let X(t) = t * sx
      taxis(-1, 7, sx, -0.55)
      content((X(-1) - 0.25, 0.9), text(size: 7pt)[urgent], anchor: "east")
      content((X(-1) - 0.25, 0), text(size: 7pt)[timer level], anchor: "east")
      up(X(-1), 0.23, 0.6, dash: "dashed")
      content((X(-1) + 0.04, 0.6), text(size: 7pt)[tick], anchor: "south-west", padding: 0.02)
      wbox(X(0), X(1), 0, fl: acc, txt: white)
      wbox(X(3), X(5), 0, fl: acc, lab: [$s = 3$], txt: white)
      wbox(X(1), X(3), 0.9, lab: $C_x = 2$)
      up(X(5), 0.23, 0.95, col: acc, lab: text(fill: acc, size: 7pt)[armed])
      dim(X(-1), X(0), -1.2, $J_0$)
      dim(X(0), X(5), -1.2, $L = 5$)
      content((X(3), -1.85), [(b) late arming: $J_0 + L = 6 <= J$])
    }),
  ),
  caption: [Two executor effects. (a) Dispatch in passes: timer A becomes due
  during pass 1 and waits for pass 2 although it outranks C. (b) A late-armed
  timer: the arming section ($s = 3$) is preempted by more urgent work
  ($C_x = 2$ every 10), so the timer is armed $L = 5$ after the section starts;
  $L$ is the least positive solution of $s + "work"(L) <= L$.],
) <fig-exec>

== Late-armed timers

Let the section that arms a timer run for $s$ at the timer's level, starting at
most $J_0$ after the nominal tick and preempted only by more urgent loads $x$
with cost $C_x$, period $T_x$, jitter $J_x$ and burst $b_x$. In a window of
length $L$ these run at most
$"work"(L) = sum_x (eta(T_x, J_x, L) + b_x - 1) C_x$, so the lateness is the
least positive $L$ with $s + "work"(L) <= L$. The checker iterates from
$max(s, 1)$ and refuses once the iterate reaches the timer's period, since a
longer lateness would skip a tick.

#theorem[The lateness is the least solution][
  If the iteration returns $"lateness"(s, P, f) = L$, then $L$ is at most every
  positive $L'$ with $s + "work"_f (L') <= L'$.#lean("Check.SetLate.lateness_least", "proofs/RlmProofs/Check/SetLate.lean")
]

#theorem[Late-timer check][
  If $"setLateOk"(f, T, s, J_0, J) = "true"$, then there is an $L$
  with#lean("Check.SetLate.setLateOk_spec", "proofs/RlmProofs/Check/SetLate.lean")
  $ 0 < L < T, quad s + "work"_f (L) <= L, quad J_0 + L <= J. $
]

A third result closes the loop: in a run where the timer is armed this way, its
releases keep period $T$ and jitter $J$, so the stated jitter is a sound premise
for every response-time claim that reads it.#lean("Check.SetLate.set_late_sound", "proofs/RlmProofs/Check/SetLate.lean")
That the timer is armed this way is a premise kept by nano-ros, not proved here.
In @fig-exec(b) the iteration is $3 -> 5 -> 5$; with $J_0 = 1$ a stated jitter
of 6 passes, whereas a section of 4 gives $L = 6$ and the same jitter is
refused.

== Restricted supply

From level $l$'s point of view, the processor disappears whenever a more urgent
level runs. Its supply over any window of length $Delta$ inside a busy interval
is at least
$ "SBF"_l (Delta) = Delta - sum_(m "more urgent") "demand"_m (Delta), $
valid in every busy interval of a run that keeps the
rules#lean("Rta.Supply.level_sbf_valid", "proofs/RlmProofs/Rta/Supply/Levels.lean")
(@fig-sbf). The restricted-supply form of abstract response-time analysis
@abstract-rta @prosa-v06, ported to Lean, then bounds a job by the interference
it suffers while supplied plus the
blackout.#lean("Rta.Supply.response_time_bound_restricted_supply", "proofs/RlmProofs/Rta/Supply/Abstract.lean")
The inequalities of the check yield this analysis's fixed point for each
job,#lean("Rta.Supply.solves_gives_fixed_point", "proofs/RlmProofs/Rta/Supply/Levels.lean")
so the supply view subsumes §3; its benefit is that overheads, ticks and
servers become lost supply, charged in one place.

#figure(
  fig-canvas({
    import cetz.draw: *
    let u = 0.36
    let P(x, y) = (x * u, y * u)
    let sbf(d) = d - calc.ceil(d / 4)
    let pts = range(0, 13).map(d => P(d, sbf(d)))
    let poly = (P(0, 0), P(12, 12)) + pts.rev()
    line(..poly, close: true, fill: g2, stroke: none)
    line(P(0, 0), P(13.3, 0), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
    line(P(0, 0), P(0, 13.3), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
    content(P(13.3, 0), $Delta$, anchor: "west", padding: 0.06)
    content(P(0, 13.3), [supply], anchor: "south", padding: 0.06)
    for t in (0, 4, 8, 12) {
      line(P(t, 0), (t * u, -0.06), stroke: 0.5pt)
      content((t * u, -0.08), text(size: 7pt)[#t], anchor: "north")
      line(P(0, t), (-0.06, t * u), stroke: 0.5pt)
      content((-0.08, t * u), text(size: 7pt)[#t], anchor: "east")
    }
    line(P(0, 0), P(12.5, 12.5), stroke: (thickness: 0.6pt, dash: "dashed"))
    content(P(12.5, 12.5), [ideal: $Delta$], anchor: "south-west", padding: 0.04)
    line(..pts, stroke: (paint: acc, thickness: 1.0pt))
    for p in pts { circle(p, radius: 0.045, fill: acc, stroke: none) }
    content(P(12.1, 9), text(fill: acc)[$"SBF"_1 (Delta)$], anchor: "west", padding: 0.06)
    content(P(9.7, 8.3), align(center, text(size: 7pt)[lost\ supply]), anchor: "center")
  }),
  caption: [The supply-bound function of level 1 in the example: the driver
  ($C = 1$, $T = 4$) removes $ceil(Delta\/4)$ of every window of length
  $Delta$. The shaded gap below the ideal line is the blackout charged once.],
) <fig-sbf>

*Design remark.* Each refusal names a design that avoids it: a level dispatched
in rank order has $X = 0$ and the classical bound; stated, unshared queues are
never refused for `queue`; and pinning each thread to one CPU reduces the
multi-core case to the single-core case per CPU, which is the guaranteed path.
A pool of workers is analysable only when dispatch is work-conserving per
pinned worker.

= Composition across cores

== Streams and hops

A consumer's releases on another core are produced by its producer's publishes,
delayed by the transport. Suppose the producer has period $T$ and jitter $J_p$
and is answered `bounded` with $R$; each producer job emits no sooner than
$"best"$ after its release and no later than its end; and delivery takes
$d in [d_min, d_max]$. Taking the consumer's nominal releases as the producer's
shifted by $"best" + d_min$, the consumer keeps period $T$ and a jitter
$ J_c >= J_p + ((R + d_max) minus.dot ("best" + d_min)) $
(@fig-hop). The system check asks exactly this of a *stream*: one period,
$"best" + d_min <= R + d_max$, and a consumer jitter covering the producer's
plus the spread.#lean("Check.hopHolds", "proofs/RlmProofs/Check/System.lean")

#figure(
  fig-canvas({
    import cetz.draw: *
    let sx = 1.15
    let X(t) = t * sx
    let yp = 1.7
    let yc = 0.0
    content((X(0) - 0.35, yp), [producer], anchor: "east")
    content((X(0) - 0.35, yc), [consumer], anchor: "east")
    line((X(0), yp - 0.23), (X(8.6), yp - 0.23), stroke: 0.3pt + luma(170))
    line((X(0), yc - 0.23), (X(8.6), yc - 0.23), stroke: 0.3pt + luma(170))
    up(X(0), yp - 0.23, yp + 0.45, lab: [release $r$])
    wbox(X(0), X(4), yp)
    rect((X(1), yp - 0.23), (X(4), yp + 0.23), fill: acc-l, stroke: 0.5pt)
    content((X(2.5), yp), [emit window])
    dim(X(1), X(4), yp + 0.42, [$[r + "best", r + R]$], side: "north")
    let st = (paint: acc, thickness: 0.8pt)
    line((X(1), yp - 0.23), (X(2), yc + 0.23), stroke: st, mark: (end: "stealth", fill: acc, scale: 0.5))
    content((X(1.5), (yp + yc) / 2), text(fill: acc)[$d_min$], anchor: "east", padding: 0.08)
    line((X(4), yp - 0.23), (X(7), yc + 0.23), stroke: (paint: acc, thickness: 0.8pt, dash: "dashed"), mark: (end: "stealth", fill: acc, scale: 0.5))
    content((X(5.5), (yp + yc) / 2 + 0.1), text(fill: acc)[$d_max$], anchor: "south-west", padding: 0.12)
    rect((X(2), yc - 0.23), (X(7), yc + 0.23), fill: g2, stroke: (thickness: 0.5pt, dash: "dashed"))
    content((X(4.5), yc), [consumer release lies here])
    up(X(2), yc - 0.6, yc - 0.23)
    content((X(2), yc - 0.62), text(size: 7pt)[nominal release], anchor: "north")
    dim(X(2), X(7), yc - 1.15, [spread $(R + d_max) minus.dot ("best" + d_min)$, added to $J_p$])
  }),
  caption: [One hop. The producer's bound $R$ and its best case confine the
  emission; the stated delivery interval $[d_min, d_max]$ widens it. The
  consumer's jitter must cover the producer's plus the resulting spread.],
) <fig-hop>

== The fixed point over streams

A producer's bound may depend on a stream further upstream, so the set of
streams that hold is again a least fixed point (@fig-streams): round 0 holds no
stream, and round $k + 1$ holds a stream whose producer is answered `bounded`
using only the releases round $k$ established. After as many rounds as there are
streams, plus one, nothing changes. Because the rounds start from nothing, a
cycle (a subscriber more urgent than its publisher on one core, or two chains
crossing two cores in both directions) never holds; it is refused rather than
assumed.

The run-level premise is a predicate $"Keeps"$: each core's executor keeps its
rules wherever the releases it reads are kept; releases arrive in order; every
task stated as proved (a timer) keeps its period and jitter; and every stream
that holds is a real *link* in the run. That is, consumer job $j$ is released by
the message that producer job $sigma(j)$ emits, with $sigma$ strictly increasing,
the emission between $"best"$ after the producer job's release and its end, the
delivery in $[d_min, d_max]$, and the consumer's nominal release the producer's
moved by $"best" + d_min$.

#theorem[Composition through streams][
  In every run of the system that keeps $"Keeps"$, the consumer of every stream
  that holds has releases that meet the arrival it states: its period, its
  jitter, releases in order, and consecutive releases at least
  $T - J$ apart.#lean("Check.system_meets", "proofs/RlmProofs/Check/SystemRuns.lean")
]

#theorem[Soundness of a system's `bounded`][
  In every run that keeps $"Keeps"$, every claim of every core that the system
  check answers `bounded` with $R$ (using the releases the streams give it)
  holds: every job of its task has done what releases downstream, its job or its
  callback as the case states, by $R$ after the release the claim counts
  from.#lean("Check.system_sound", "proofs/RlmProofs/Check/SystemRuns.lean")
]

Both are proved by induction over the rounds. The Lean statements also carry
index-range hypotheses (the stream's consumer names a real case and task),
omitted here.

#assumption[Transport][
  The numbers $"best"$, $d_min$ and $d_max$ of each stream, and its losslessness
  where a route needs it, are stated and never checked. rta-check prints them,
  stream by stream, as *assumed*. An overstated $d_min$ makes a consumer's
  jitter too small.
]

#figure(
  {
    set text(size: fsize)
    diagram(
      spacing: (5.5em, 1.5em),
      node-stroke: 0.5pt,
      node-inset: 0.5em,
      node-shape: rect,
      edge-stroke: 0.6pt,
      node((0, 0), [$tau_1$ (timer)], name: <t1>),
      node((2, 0), [$tau_2$], name: <t2>),
      node((4, 0), [$tau_3$], name: <t3>),
      node((0, 1.7), [$tau_4$], name: <t4>),
      node((2, 1.7), [$tau_5$], name: <t5>),
      edge(<t1>, <t2>, "-|>", [$s_1$: round 1], label-side: left),
      edge(<t2>, <t3>, "-|>", [$s_2$: round 2], label-side: left),
      edge(<t4>, <t5>, "-|>", [never], bend: 20deg, label-side: left, stroke: (dash: "dashed")),
      edge(<t5>, <t4>, "-|>", [never], bend: 20deg, label-side: left, stroke: (dash: "dashed")),
      node(enclose: (<t1>, <t4>), stroke: (paint: luma(120), dash: "dotted"), inset: 0.6em,
        fill: none, name: <cA>),
      node(enclose: (<t2>, <t5>), stroke: (paint: luma(120), dash: "dotted"), inset: 0.6em,
        fill: none, name: <cB>),
      node(enclose: (<t3>,), stroke: (paint: luma(120), dash: "dotted"), inset: 0.6em,
        fill: none, name: <cC>),
      node((0, -0.85), text(fill: luma(80))[core A], stroke: none),
      node((2, -0.85), text(fill: luma(80))[core B], stroke: none),
      node((4, -0.85), text(fill: luma(80))[core C], stroke: none),
    )
    v(0.5em)
    text(fill: acc)[route $tau_1 -> tau_3$ is `certified` if $R_1 + d_max (s_1) + R_2 + d_max (s_2) + R_3 <= B$]
  },
  caption: [Streams across three cores. Stream $s_1$ holds in round 1 because
  its producer is a timer; $s_2$ holds in round 2 on the releases $s_1$
  established. The two streams between $tau_4$ and $tau_5$ form a cycle and hold
  in no round. A route sums the tasks' bounds and the streams' $d_max$.],
) <fig-streams>

== Routes

A *route* is a first task and the streams it crosses in order. The route check
requires each task to be answered `bounded` and each stream to hold and to run
from the task before it, then compares the tasks' $R$ plus the streams' $d_max$
with the route's bound $B$, answering `certified`, `exceeds` or `unknown` with
the first fault named. On a run that keeps the system and delivers its streams
as stated, a change the first task takes from outside at $t$ appears in the last
task's output by $t + B$.#lean("Link.route_check_sound", "proofs/RlmProofs/Link/RouteCheck.lean")
A cost-independent form follows in §7.

= Monitoring and enforcement

Every bound above is conditional on Facts. A run-time monitor detects their
failure, and the question for a monitor is the same as for an analysis: what
does its output prove?

== Soundness in both directions

A miss-window monitor judges each job's finish against the deadline $D$ from
the start it observes. That start is *exact* (the timer's due instant, an
arrival stamp) or only no earlier than the release (the instant a scan found the
job ready, or the job's own start). The monitor *flags* a job finishing more
than $D$ after its observed start and *reports* when the flags break the window.
Write $"JobsOf"$ for the agreement between the monitor's jobs and the path's
activations: the judged activations are exactly $0, dots, n-1$, and job $a$
misses exactly when activation $a$ does.

#theorem[A report is a breach][
  If the jobs agree with the path's activations ($"JobsOf"$), every job's start
  is no earlier than its release, and the monitor's flags break the window
  $(m_x, K, c)$ over the $n$ judged jobs, then
  $not "Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$.#lean("Monitor.miss_report_sound", "proofs/RlmProofs/Monitor/MissKey.lean")
]

#theorem[Silence proves the contract][
  If the jobs agree with the path's activations, every judged job's start is
  exact, and the flags keep the window, then
  $"Miss"(sigma; N, P, "outs", L, m_x, K, c, h)$.#lean("Monitor.miss_silence_proves", "proofs/RlmProofs/Monitor/MissKey.lean")
]

The asymmetry is essential (@fig-monitor). A monitor judging from readiness is
sound in that it never reports falsely, but its silence proves nothing; the
proofs include a run in which a late-observed start hides a
miss.#lean("Monitor.Example.late_start_hides_miss", "proofs/RlmProofs/Monitor/MissWindow.lean")
nano-ros's miss-window judge labels each job with the kind of start it was
judged from, so the applicable theorem is known.

#figure(
  {
    set text(size: fsize)
    set par(justify: false)
    diagram(
      spacing: (11em, 2.6em),
      node-stroke: 0.5pt,
      node-inset: 0.6em,
      edge-stroke: 0.7pt,
      node((0, 0), align(center)[*report*\ flags break the window], name: <rep>),
      node((0, 1), align(center)[*silence*\ flags keep the window], name: <sil>),
      node((1, 0), align(center)[$not "Miss"$\ a real breach], name: <br>, fill: acc-l),
      node((1, 1), align(center)[$"Miss"$\ the contract held], name: <ok>, fill: acc-l),
      edge(<rep>, <br>, "=>", [observed start $>=$ release], label-side: left),
      edge(<sil>, <ok>, "=>", [observed start exact], label-side: left),
      edge(<sil>, <ok>, "--", bend: -30deg, stroke: (paint: luma(110), dash: "dashed"),
        label: text(fill: luma(80))[start only $>=$ release: no conclusion], label-side: right),
    )
  },
  caption: [Monitor soundness against the contract key. A report implies a
  breach under the weak observation premise; silence implies compliance only
  when every judged start is exact.],
) <fig-monitor>

== Clocks

A watchdog reads its own clock, which drifts and is read in whole units. A
clock is a monotone map $k : NN -> NN$ from reference time to displayed time.

#definition[Drift and granularity][
  Clock $k$ keeps drift $rho\/"den"$ and granularity $g$ when, for every
  $a <= b$,#lean("Monitor.Clock.Drift", "proofs/RlmProofs/Monitor/Clock.lean")
  $
    ("den" - rho)(b - a) <= "den" dot (k(b) - k(a) + g) quad "and" quad
    "den" dot (k(b) - k(a)) <= ("den" + rho)(b - a) + "den" dot g.
  $
]

#theorem[A truncated clock is a valid clock][
  For every $u > 0$ and every $"den"$, the clock
  $k_u (t) = floor(t \/ u) dot u$ keeps drift $0\/"den"$ and granularity
  $u$.#lean("Monitor.Clock.truncated_drift", "proofs/RlmProofs/Monitor/Clock.lean")
]

#consequence[nano-ros's executor, which reads a microsecond clock in whole
milliseconds, satisfies every monitor theorem below with $g = 1$ ms and
$rho = 0$. An oscillator's drift is a separate stated Fact; a clock that both
drifts and truncates is described by the same definition with both terms, as a
premise rather than as a consequence of this theorem.]

== From silence to the safe state

A subscriber states `max_outage` $B$: no more than $B$ between on-time takes.
The executor's watchdog *credits* each on-time take within $kappa$ (one pass),
*wakes* within $lambda$ of any instant, and *reports* when its clock shows $B$
since the last credit, or $B + A$ since creation, where $A$ is a discovery
allowance. The first report starts the reaction within $R$, and the safe state
takes $"settle"$. The static check charges detection as
$ "fdti" = B' + kappa + lambda + epsilon, quad
epsilon = ceil(((B' + g) rho) / ("den" - rho)) + g, quad B' = B + A, $
where $epsilon$ is the reference time the clock needs, beyond $B'$, to be sure of
showing $B'$ (@fig-ftti).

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

#figure(
  grid(columns: (auto, auto), column-gutter: 1.0em, align: bottom,
    fig-canvas({
      import cetz.draw: *
      let segs = (
        ($B'$, [100], 3.0, g1, black),
        ($kappa$, [5], 0.75, g1, black),
        ($lambda$, [10], 0.85, g1, black),
        ($epsilon$, [1], 0.6, g1, black),
        ($R$, [20], 1.4, acc, white),
        ([settle], [50], 2.2, acc-l, black),
      )
      let x = 0
      for (lab, val, w, f, tc) in segs {
        rect((x, 0), (x + w, 0.55), fill: f, stroke: 0.5pt)
        content((x + w / 2, 0.275), text(fill: tc, lab))
        content((x + w / 2, -0.05), text(size: 7pt)[#val], anchor: "north")
        x += w
      }
      up(0, 0.55, 1.0, lab: [fault $t_0$])
      dim(0, 5.2, 1.0 + 0.45, [$"fdti" = 116$ (detection)], side: "north")
      up(5.2 + 1.4, 0.55, 1.0, lab: text(fill: acc)[react], col: acc)
      dim(0, x, -0.55, [$"fdti" + R + "settle" = 186 <= "ftti"$])
      content((x, -1.05), text(size: 7pt, style: "italic")[ms; not to scale], anchor: "north-east")
    }),
    fig-canvas({
      import cetz.draw: *
      let u = 0.42
      let P(x, y) = (x * u, y * u)
      let r = 0.15
      let g = 1
      line(P(0, 0), P(7.6, 0), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
      line(P(0, 0), P(0, 9.4), stroke: 0.6pt, mark: (end: "stealth", fill: black, scale: 0.5))
      content(P(7.6, 0), $t$, anchor: "west", padding: 0.05)
      content(P(0, 9.4), $k(t)$, anchor: "south", padding: 0.05)
      line(P(0, g), P(7, (1 + r) * 7 + g), stroke: (thickness: 0.5pt, dash: "dashed"))
      line(P(g / (1 - r), 0), P(7, (1 - r) * 7 - g), stroke: (thickness: 0.5pt, dash: "dashed"))
      content(P(7, (1 + r) * 7 + g), text(size: 7pt)[$1 + rho\/"den"$], anchor: "south-east", padding: 0.04)
      content(P(7, (1 - r) * 7 - g), text(size: 7pt)[$1 - rho\/"den"$], anchor: "north-west", padding: 0.04)
      for i in range(0, 8) {
        let t0 = i / 1.1
        let t1 = calc.min((i + 1) / 1.1, 7)
        line(P(t0, i), P(t1, i), stroke: (paint: acc, thickness: 1.0pt))
        if i < 7 { line(P(t1, i), P(t1, i + 1), stroke: (paint: acc, thickness: 0.4pt, dash: "dotted")) }
      }
      line((-0.12, 0), (-0.12, g * u), stroke: 0.5pt,
        mark: (start: "stealth", end: "stealth", fill: black, scale: 0.35))
      content((-0.16, g * u / 2), text(size: 7pt)[$g$], anchor: "east")
    }),
  ),
  caption: [Left: the FTTI budget of a silent sensor for the example
  $B = 100$, $A = 0$, $kappa = 5$, $lambda = 10$, a 1 ms clock with $rho = 0$
  (so $epsilon = 1$), $R = 20$ and $"settle" = 50$; the hazard needs
  $"ftti" >= 186$ ms. Right: a clock reading in whole units (steps) stays inside
  the band that drift $rho\/"den"$ and granularity $g$ allow.],
) <fig-ftti>

Every summand of the budget is a stated Fact ($kappa$, $lambda$, $R$,
$"settle"$, $rho$) or a Requirement ($B$, `ftti`); the theorem gives their sum
its meaning.

== Enforcement independent of costs

A *supervised* `max_latency` replaces "the path is never late" by "every
activation that misses the bound is followed, after its release and within
$Delta$ of the bound's end, by the fallback" (a reaction, or entry into a
fallback mode); see @fig-supervise.

#theorem[The overrun case fits the FTTI][
  If the path is supervised with bound $L$, fallback the reaction to $H$ and
  delay $Delta$; each fault of $H$ is the release of an activation that misses
  the bound; and $L + Delta + "settle" <= "ftti"$; then
  $"Ftti"(sigma; H, "ftti", "settle", h)$.#lean("Monitor.overrun_within_ftti", "proofs/RlmProofs/Monitor/Supervised.lean")
]

No cost appears in the theorem. The mechanism meets supervision: when one
deadline monitor per activation reads the start up to $delta$ after the
release, sees emits up to $kappa$ after them, checks within $P$ of any instant
and starts the fallback within $R$ of its first report, the path is supervised
with the bound raised to $delta + D_"ref"$ and $Delta = P + R$, where
$D_"ref"$ absorbs the clock error.#lean("Monitor.supervised_path_met", "proofs/RlmProofs/Monitor/Supervised.lean")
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

The stamp premise matters: a node that copies its input's stamp to its output,
the usual ROS convention, sends an older stamp, and the monitor then measures
the age of the data rather than the hop.

#figure(
  fig-canvas({
    import cetz.draw: *
    let sx = 1.12
    let X(t) = t * sx
    let yp = 1.0
    let ym = 0.0
    content((X(0) - 0.3, yp), [path], anchor: "east")
    content((X(0) - 0.3, ym), [monitor], anchor: "east")
    taxis(0, 11, sx, -0.6)
    up(X(0), yp - 0.23, yp + 0.5, lab: [release $=$ fault of $H$])
    wbox(X(0), X(5.6), yp, lab: [job still running], fl: g2)
    line((X(4), yp - 0.5), (X(4), yp + 0.85), stroke: (thickness: 0.7pt, dash: "dashed"))
    content((X(4), yp + 0.85), [$r + L$: overrun], anchor: "south", padding: 0.04)
    up(X(5), ym - 0.23, ym + 0.32, col: acc)
    content((X(5) - 0.05, ym + 0.05), text(fill: acc)[flag], anchor: "east")
    wbox(X(6), X(9), ym, fl: acc, lab: [fallback, settle], txt: white)
    up(X(6), ym + 0.23, ym + 0.55, col: acc)
    dim(X(4), X(6.5), yp + 1.6, [$Delta$], side: "north")
    dim(X(0), X(4), yp + 1.6, [$L$], side: "north")
    dim(X(0), X(10.5), -1.3, [$L + Delta + "settle" <= "ftti"$])
  }),
  caption: [Supervision with a fallback. The activation overruns its bound
  $L$; the monitor flags it and the fallback starts within $Delta$ of $r + L$.
  The FTTI is met whatever the job's actual cost.],
) <fig-supervise>

#assumption[Enforcement mechanism][
  The monitor wakes within $P$, the clock keeps its stated drift and offset, and
  the fallback starts within $R$. These Facts concern a small, fixed mechanism
  rather than every callback's worst case.
]

= Sustainability <sustain>

A bound valid only when every job takes exactly its stated cost is useless,
because no job does; *sustainability* @sustainability is the property that a
certified bound survives improvement. Order the facts of a core by "at least as
easy": same levels, ranks and thresholds; each cost no longer, each period no
shorter, each jitter no larger; each critical section no longer; and no flag
stated false becomes unstated.

#theorem[Monotonicity of the check][
  If $"answer"(f, i, w, o, R) = "bounded"$ and $f'$ is at least as easy as $f$,
  then $"answer"(f', i, w', o', R) = "bounded"$, where $w'$ re-solves each job's
  start for the easier core, and $o'$ is the same release or, where the claim
  was from the nominal one, also the actual one.#lean("Check.answer_easier", "proofs/RlmProofs/Check/Monotone.lean")
]

The starts must be recomputed (with the old starts, a longer period can bring a
preempting release into the window), and levels and ranks are held fixed,
because moving them changes the schedule rather than its difficulty.
Contrapositively, removing a fact or making one harder never turns a refusal
into a bound.

At the level of runs, a core's costs enter $"Runs"$ only as upper bounds, so
shorter jobs keep the bound (@fig-sustain(a)). Across a stream, however,
$"best"$ is a lower bound on the producer's emission, and a shorter job breaks
it (@fig-sustain(b)); the proofs contain such a
run.#lean("Check.Example.shorter_job_breaks_best", "proofs/RlmProofs/Check/RunSustain.lean")
The remedy is to meet $"best"$ by mechanism: state it as 0, with each emission no
earlier than its job's release, or fix emissions by logical execution time
@giotto, at the release plus a fixed offset of at least $"best"$. With
$"best" = 0$ the trace itself supplies the mechanism.

#figure(
  grid(columns: (1fr, 1fr), column-gutter: 0.6em,
    fig-canvas({
      import cetz.draw: *
      let sx = 0.72
      let X(t) = t * sx
      let ya = 1.6
      let yb = 0.55
      content((X(0) - 0.15, ya), text(size: 7pt)[stated costs], anchor: "east")
      content((X(0) - 0.15, yb), text(size: 7pt)[faster run], anchor: "east")
      taxis(0, 8, sx, -0.1)
      wbox(X(0), X(1), ya, h: 0.4)
      wbox(X(1), X(4), ya, h: 0.4, fl: g2)
      wbox(X(4), X(5), ya, h: 0.4)
      wbox(X(5), X(7), ya, h: 0.4, fl: acc)
      wbox(X(0), X(1), yb, h: 0.4)
      wbox(X(1), X(3), yb, h: 0.4, fl: g2)
      wbox(X(3), X(4), yb, h: 0.4, fl: acc)
      wbox(X(4), X(5), yb, h: 0.4)
      line((X(7), ya - 0.3), (X(7), yb - 0.3), stroke: (thickness: 0.6pt, dash: "dashed"))
      content((X(7), ya + 0.2), text(size: 7pt)[$f = 7$], anchor: "south", padding: 0.03)
      content((X(4), yb + 0.2), text(fill: acc, size: 7pt)[$f = 4 <= 7$], anchor: "south", padding: 0.03)
      content((X(4), -0.95), [(a) one core: bound kept])
    }),
    fig-canvas({
      import cetz.draw: *
      let sx = 0.72
      let X(t) = t * sx
      let ya = 1.6
      let yb = 0.55
      content((X(0) - 0.15, ya), text(size: 7pt)[stated costs], anchor: "east")
      content((X(0) - 0.15, yb), text(size: 7pt)[faster run], anchor: "east")
      taxis(0, 7, sx, -0.1)
      rect((X(0), yb - 0.3), (X(2), ya + 0.3), fill: g2, stroke: none)
      content((X(1), ya + 0.3), text(size: 7pt)[before $r + "best"$], anchor: "south", padding: 0.03)
      wbox(X(0), X(3), ya, h: 0.4)
      wbox(X(0), X(1), yb, h: 0.4)
      line((X(3), ya + 0.2), (X(3), ya - 0.2), stroke: 1.2pt + acc)
      content((X(3), ya), text(fill: acc, size: 7pt)[emit], anchor: "west", padding: 0.08)
      line((X(1), yb + 0.2), (X(1), yb - 0.2), stroke: 1.2pt + acc)
      content((X(1), yb), text(fill: acc, size: 7pt)[emit $< r + "best"$], anchor: "west", padding: 0.08)
      content((X(3.5), -0.95), [(b) a stream: $"best"$ broken])
    }),
  ),
  caption: [Shorter jobs. (a) On one core, the example's controller (dark)
  finishes earlier when the logger and controller run shorter than stated. (b)
  Across a stream with stated $"best" = 2$, a shorter producer job emits before
  $r + "best"$, breaking the premise on which the consumer's jitter rests.],
) <fig-sustain>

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

"Delivers as stated" bundles: every producer job's message reaches the consumer
(the stream is lossless); a message is one publish; node, path and endpoint
names are consistent, each consumer is reached by one stream, and the first
task's outside input is distinct from every stream's. No hypothesis bounds a job's
length from below, so the bound holds for every run whose jobs take any time up
to their costs. A related anomaly arises at a cache: a faster hop can let an old
value arrive after a new one and overwrite
it.#lean("Check.Example.faster_hop_keeps_old", "proofs/RlmProofs/Check/ChainMonotone.lean")
A cache keyed on the publish stamp is immune; one keeping the last arrival is
safe only when the faster run preserves order, and this premise is named in the
proofs.

= The certificate pipeline

A *producer* analyses a build: nano-ros's build, which runs its own
response-time analysis on the image it is about to produce, or play_launch's
response-time engine for Linux systems. For each core it writes one *case*: the
facts (each task's level, rank, threshold, cost, period and jitter; whether
anything budgets, suspends, waits a pass or bursts; locks, tails and queues) and
its claims, each a task, a bound $R$ and the numbers its search found
(@fig-pipeline).

The checker, rta-check, is a Lean executable. It decodes a case, evaluates the
same function `answer` about which Theorem 1 is stated, and prints one line per
claim; it adds no logic of its own. Its proofs are checked by Lean's kernel, and
an audit rejects any proof using an axiom beyond propositional extensionality,
quotient soundness and choice, which excludes `sorry` and any step that trusts
the compiler instead of the kernel. A producer with a faulty search therefore
cannot yield a wrong guarantee, only numbers that fail the test. Producer and
checker are also run against each other on generated cases, which finds bugs but
proves nothing about a particular build.

#figure(
  {
    set text(size: fsize)
    diagram(
      spacing: (1.4em, 1.9em),
      node-stroke: 0.5pt,
      node-inset: 0.55em,
      edge-stroke: 0.6pt,
      node((0, 0), align(center)[nano-ros build\ (own analysis)], name: <p1>),
      node((2, 0), align(center)[play_launch engine\ (Linux systems)], name: <p2>),
      node((1, 1), align(center)[case lines: facts, claims $R$,\ found numbers $B, L, s_q, f_q$], name: <case>, fill: g2),
      node((1, 2), align(center)[*rta-check* evaluates `answer`;\ proofs checked by Lean's kernel], name: <rc>, stroke: 1.2pt + acc),
      node((0, 3), raw("bounded"), name: <vb>, fill: acc-l),
      node((1, 3), raw("not_shown"), name: <vn>),
      node((2, 3), [`unanalysable` (reason)], name: <vu>),
      node((0, 4), align(center)[Certified: `max_latency`\ holds (Theorems 1, 2)], name: <mb>, stroke: none),
      node((1, 4), align(center)[these numbers fail;\ nothing proved either way], name: <mn>, stroke: none),
      node((2, 4), align(center)[a premise is unstated:\ state the Fact], name: <mu>, stroke: none),
      node((3, 2), align(center)[assumed per stream:\ $"best", d_min, d_max$], name: <as>, stroke: (dash: "dashed")),
      edge(<p1>, <case>, "-|>", [untrusted], label-side: right),
      edge(<p2>, <case>, "-|>"),
      edge(<case>, <rc>, "-|>"),
      edge(<rc>, <vb>, "-|>"),
      edge(<rc>, <vn>, "-|>"),
      edge(<rc>, <vu>, "-|>"),
      edge(<rc>, <as>, "--|>"),
      edge(<vb>, <mb>, "->"),
      edge(<vn>, <mn>, "->"),
      edge(<vu>, <mu>, "->"),
    )
  },
  caption: [The certificate pipeline. Untrusted producers find numbers; the
  verified checker only tests them. Each verdict maps back to the contract:
  `bounded` is a proved `max_latency`, `not_shown` is no claim, and
  `unanalysable` names the Fact to state. Stated transport numbers are printed
  as assumed.],
) <fig-pipeline>

`bounded` means that Theorem 1 applies. `not_shown` is a result, not a tool
failure, and the exit status is 0. `unanalysable` names the premise the theorem
needs and the case does not give: a budget, a suspension, a lock outside the
judged protocols, a tail, a burst, an unstated queue, or releases nobody proved.
The third verdict exists because of the format's central rule: *a premise
nobody states counts as broken*. An absent field means "not stated", and `false`
and absent are different answers; the checker never substitutes a convenient
default, which excludes a zero that reads as "measured to be zero" when it means
"not measured". `not_shown` calls for a better design or a tighter analysis;
`unanalysable` calls for a Fact. Each `bounded` is reported with what it
assumed, and a bound is called *Certified* only when the checker accepted the
certificate; a bound from the analysis alone is *Analysed*, and only a
Certified bound is called guaranteed.

= Limitations

*Transport.* Each stream's $[d_min, d_max]$, $"best"$ and losslessness are stated
(Assumption 2); a wrong $d_max$ invalidates every downstream bound. Proofs are
intended only for configured classes of link (CAN, TSN, a serial line's frame
time), each as a link with a service curve.

*Executor and platform.* $"Runs"$, the arming premise of late timers and the
per-worker work conservation of a pinned pool are models of the executor,
supported by nano-ros's dispatch rule and tests but not proved of its code.
That the built image matches the plan (each thread's priority and CPU) is
checked by reading the configuration back, not by a theorem.

*Numbers.* Costs include kernel overheads and are measured; worst-case
execution time is a Fact because of timing anomalies @reineke2006. Clock drift,
wake latency, credit lag and reaction time are stated. Monitors make wrong
numbers visible and supervision makes some harmless; neither makes them right.

*Refused rather than assumed.* Cycles among streams are refused, pending an
induction over time. The stock multi-threaded executor is refused. A
multi-threaded pool's reduction to a serialised core is proved under a
work-conserving dispatch rule, but rta-check refuses such a case until the check
is connected to that theorem. Silence does not compose along a chain from
per-hop outage bounds alone: the proofs contain two hops that each meet their
bound behind a healthy publisher, joined into a chain whose end never takes
anything.#lean("Compose.Silence.each_hop_alone_meets_max_outage, Compose.Silence.end_takes_nothing", "proofs/RlmProofs/Compose/Silence.lean")
Open theory includes cycles by induction over time, mode-change transients,
outage and availability along chains, and overload with budgets.

= Related work

No real-time scheduling theory existed in Lean when this work began; mechanised
real-time theory is otherwise in Rocq (Coq) or Isabelle. The closest is Prosa
@prosa. ros-contract's abstract response-time theorem and its restricted-supply
form are ports of Prosa's @abstract-rta @prosa-v06, rewritten in Lean, and its
notions of sustainability follow @sustainability. The separation of an
untrusted analyser from a verified checker follows POET @poet, which emits a
Rocq certificate per bound, and CertiCAN @certican, which certifies the results
of an industrial CAN analyser. The ROS~2 executor was analysed by Casini et al.
@casini2019, whose polling points correspond to the passes of §4, and by Tang
et al. @tang2020; end-to-end analyses of cause-effect chains include
@becker2017 and, for ROS~2, @teper2022. The starvation of the stock
multi-threaded executor is shown by Teper et al. @teper2024. The miss window is
the weakly-hard constraint of Bernat, Burns and Llamosí @bernat2001; contract
theory in general is surveyed by Benveniste et al. @benveniste2018, and the
monitors relate to runtime verification @bauer2011.

= Conclusion

A contract key is a predicate on traces; the analysis, the checker and the
monitors are each proved to speak about that predicate, under hypotheses that
are either proved elsewhere in the development or stated as Facts and printed as
assumed. @fig-map summarises the result.

#figure(
  {
    set text(size: 7.6pt)
    let lbl(..names) = align(center, names.pos().map(n => raw(n)).join(linebreak()))
    diagram(
      spacing: (4.2em, 3.4em),
      node-stroke: 0.6pt,
      node-inset: 0.6em,
      edge-stroke: 0.6pt,
      node((0, 1), align(center)[*Executor model*\ levels, passes,\ late timers], name: <ex>, width: 7.5em),
      node((2, 1), align(center)[*Response-time theory*\ busy windows,\ fixed points, supply], name: <th>, width: 8.5em),
      node((4, 1), align(center)[*Contract keys*\ PathLatency, Miss,\ Ftti], name: <co>, width: 7.5em, fill: acc-l),
      node((0, 2.4), align(center)[*Measurement*\ costs, clock readings], name: <me>, width: 7.5em),
      node((2, 2.4), align(center)[*Monitors*\ miss judge, watchdog], name: <mo>, width: 8.5em),
      node((4, 2.4), align(center)[*Enforcement*\ supervision, fallback], name: <en>, width: 7.5em),
      node((0, 0), [executor keeps $"Runs"$], name: <pr>, stroke: (dash: "dashed")),
      node((2, 0), align(center)[transport $[d_min, d_max]$, $"best"$;\ complete task list], name: <pt>, stroke: (dash: "dashed")),
      node((1, 3.4), [costs $C$ (measured)], name: <pc>, stroke: (dash: "dashed")),
      node((3, 3.4), align(center)[clock rate $rho$, offset $theta$,\ wake $lambda$, reaction $R$], name: <pk>, stroke: (dash: "dashed")),
      edge(<ex>, <th>, "-|>", lbl("order_of_passes", "set_late_sound"), label-side: left),
      edge(<th>, <co>, "-|>", lbl("answer_sound", "pathLatency_of_answer", "system_sound"), label-side: left),
      edge(<me>, <th>, "-|>", lbl("answer_easier"), label-pos: 0.5, label-side: left, label-angle: auto, label-sep: 0.3em),
      edge(<me>, <mo>, "-|>", lbl("truncated_drift"), label-side: right),
      edge(<mo>, <co>, "-|>", lbl("miss_report_sound", "miss_silence_proves", "silence_within_ftti_charged"), label-pos: 0.5, label-side: left, label-angle: auto, label-sep: 0.4em),
      edge(<mo>, <en>, "-|>", lbl("supervised_path_met", "supervised_take_met"), label-side: right),
      edge(<en>, <co>, "-|>", lbl("overrun_within_ftti"), label-side: right),
      edge(<pr>, <ex>, "--|>", stroke: luma(100)),
      edge(<pt>, <th>, "--|>", stroke: luma(100)),
      edge(<pc>, <me>, "--|>", stroke: luma(100)),
      edge(<pc>, <th>, "--|>", stroke: luma(100)),
      edge(<pk>, <mo>, "--|>", stroke: luma(100)),
      edge(<pk>, <en>, "--|>", stroke: luma(100)),
    )
  },
  placement: none,
  caption: [A map of the proofs. Solid edges are theorems (Lean names) that
  carry a guarantee from one part to another; every path ends at the contract
  keys. Dashed boxes are premises stated rather than proved, and dashed edges
  show where each enters.],
) <fig-map>

#v(0.5em)
#set text(size: 9pt)
#bibliography("from-proofs-to-the-platform.yml", title: "References", style: "ieee")
#text(size: 8pt, style: "italic")[Titles in square brackets are descriptive,
as recorded in the repository's design documents.]
