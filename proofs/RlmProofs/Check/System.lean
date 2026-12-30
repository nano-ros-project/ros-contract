import RlmProofs.Check.RouteArrivals

/-!
# A system of cores, and the releases that messages give its tasks (rlm #165)

Format 5 states per task whether its releases are proved, and `rta-check`
takes `"proved"` on trust. For a task a message releases that is a claim about
another core's bound: its publisher's response, and the message's delivery
(#140). This file checks it.

A *system* is several cores' cases and a list of **streams**. A stream names a
consumer task (a case and a task), its producer task, the producer's best case
`best` and the delivery range `[dmin, dmax]`. A consumer stated
`releases: "stream"` is proved only through a stream that **holds**:

* its producer's claim is answered `bounded`, with `R`, under the releases
  already established;
* the two have one period, `best + dmin ≤ R + dmax` (else `-` in `Nat` would
  hide the difference, as `Streams.Consistent` says), and the consumer's
  stated jitter is at least the producer's plus `(R + dmax) - (best + dmin)`:
  the hop of `meets_downstream`, with the stated jitter as the arrival's
  jitter and its closeness alike.

**Which streams hold** is built up from none (`established`): round `k + 1`
keeps a stream whose producer's claim is bounded with the releases round `k`
established. A stream whose producer's bound reads its own consumer's releases
(a subscriber more urgent than its publisher on one core, or two chains
crossing two cores both ways) never holds: the cycle #140 leaves open is
refused, not assumed.

**What a passing check gives** (`established_stratified`): every stream that
holds rests only on streams that held a round earlier. Ordered by round, the
streams feed forward (`Streams.FeedForward`), each hop is `meets_downstream`'s
with the producer's checked bound. What that gives a whole system's runs is
`system_meets` and `system_sound` in `Check/SystemRuns.lean`, by induction
over the rounds.
-/

namespace RlmProofs.Check

/-- A stream: the consumer and the producer, each `(case, task)`. -/
structure StreamFacts where
  consumer : Nat × Nat
  producer : Nat × Nat
  best : Nat
  dmin : Nat
  dmax : Nat
deriving Repr, DecidableEq

/-- What the system check reads of one case. Out of range is task 0 of a
case of none: `bound` answers `none`, which holds no stream. -/
structure CaseView where
  period : Nat → Nat
  jitter : Nat → Nat
  /-- The task's releases are stated proved (a timer), not by a stream. -/
  stated : Nat → Bool
  /-- The `R` of task `m`'s claim when it is answered `bounded` with the
  releases `rel` (task by task), else `none`. -/
  bound : (Nat → Bool) → Nat → Option Nat

/-- Monotone in the releases: more releases proved never takes a bound away.
The view `rta-check` builds is (`Case5.view_monotone`). -/
def CaseView.Monotone (c : CaseView) : Prop :=
  ∀ r r' : Nat → Bool, (∀ m, r m = true → r' m = true) →
    ∀ m R, c.bound r m = some R → c.bound r' m = some R

/-- The releases of case `ci` when the streams `est` hold: stated, or the
consumer of one of them. -/
def relOf (cs : Array CaseView) (ss : Array StreamFacts) (est : Nat → Bool) (ci : Nat) :
    Nat → Bool := fun m =>
  ((cs[ci]?).map (·.stated m)).getD false ||
    (List.range ss.size).any fun s => est s && (ss[s]?).any (·.consumer == (ci, m))

/-- The hop of stream `s` with its producer's bound `R`. -/
def hopHolds (cs : Array CaseView) (st : StreamFacts) (R : Nat) : Bool :=
  match cs[st.producer.1]?, cs[st.consumer.1]? with
  | some p, some c =>
    c.period st.consumer.2 == p.period st.producer.2 &&
    st.best + st.dmin ≤ R + st.dmax &&
    p.jitter st.producer.2 + ((R + st.dmax) - (st.best + st.dmin)) ≤ c.jitter st.consumer.2
  | _, _ => false

/-- Stream `s` holds given that the streams `est` do. -/
def streamHolds (cs : Array CaseView) (ss : Array StreamFacts) (est : Nat → Bool) (s : Nat) :
    Bool :=
  match ss[s]? with
  | none => false
  | some st =>
    match cs[st.producer.1]? with
    | none => false
    | some p =>
      match p.bound (relOf cs ss est st.producer.1) st.producer.2 with
      | none => false
      | some R => hopHolds cs st R

/-- The streams that hold after `k` rounds, from none. -/
def established (cs : Array CaseView) (ss : Array StreamFacts) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => streamHolds cs ss (established cs ss k)

/-- The streams that hold: as many rounds as there are streams, and one. -/
def holds (cs : Array CaseView) (ss : Array StreamFacts) : Nat → Bool :=
  established cs ss (ss.size + 1)

/-- The releases each case is answered with: stated, or by a stream that holds. -/
def systemRel (cs : Array CaseView) (ss : Array StreamFacts) (ci : Nat) : Nat → Bool :=
  relOf cs ss (holds cs ss) ci

/-! ## The same rounds, each computed once

`established` reads round `k` afresh at every look-up in round `k + 1`, so
evaluated as written its cost grows exponentially with the number of
rounds. `tabulate` keeps each round as an array of answers instead, and
`tabulate_getD` shows it answers the same. `rta-check` runs `holdsTab`;
`holdsTab_getD` and `relOf_holdsTab` carry every theorem about `holds` and
`systemRel` over to it. -/

/-- Rounds of `step`, from "none", as a function. -/
def rounds (step : (Nat → Bool) → Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => step (rounds step k)

/-- The same rounds, each kept as an array of the answers for `0` to `n - 1`. -/
def tabulate (n : Nat) (step : (Nat → Bool) → Nat → Bool) : Nat → Array Bool
  | 0 => Array.replicate n false
  | k + 1 =>
    let prev := tabulate n step k
    Array.ofFn (n := n) fun s => step (fun i => prev.getD i false) s.1

/-- Where `step` answers `false` from `n` on, the arrays answer as the rounds do. -/
theorem tabulate_getD {n : Nat} {step : (Nat → Bool) → Nat → Bool}
    (hout : ∀ f s, n ≤ s → step f s = false) :
    ∀ k s, (tabulate n step k).getD s false = rounds step k s := by
  intro k
  induction k with
  | zero =>
    intro s
    by_cases h : s < n
    · simp [tabulate, rounds, Array.getD, h]
    · simp [tabulate, rounds, Array.getD, h]
  | succ k ih =>
    intro s
    have hp : (fun i => (tabulate n step k).getD i false) = rounds step k := funext ih
    rw [rounds, ← hp]
    by_cases h : s < n
    · simp only [tabulate, Array.getD, Array.size_ofFn, h, dite_true, Array.getInternal_eq_getElem,
        Array.getElem_ofFn]
    · rw [hout _ s (by omega)]
      simp [tabulate, Array.getD, h]

theorem established_eq_rounds (cs : Array CaseView) (ss : Array StreamFacts) :
    ∀ k, established cs ss k = rounds (streamHolds cs ss) k
  | 0 => rfl
  | k + 1 => by rw [established, rounds, established_eq_rounds cs ss k]

/-- The streams that hold, as `rta-check` computes them. -/
def holdsTab (cs : Array CaseView) (ss : Array StreamFacts) : Array Bool :=
  tabulate ss.size (streamHolds cs ss) (ss.size + 1)

theorem holdsTab_getD (cs : Array CaseView) (ss : Array StreamFacts) (s : Nat) :
    (holdsTab cs ss).getD s false = holds cs ss s := by
  have hout : ∀ f s, ss.size ≤ s → streamHolds cs ss f s = false := by
    intro f s h
    simp [streamHolds, Array.getElem?_eq_none h]
  rw [holdsTab, tabulate_getD hout, holds, established_eq_rounds]

/-- `rta-check`'s releases for a system are `systemRel`'s. -/
theorem relOf_holdsTab (cs : Array CaseView) (ss : Array StreamFacts) :
    relOf cs ss (fun s => (holdsTab cs ss).getD s false) = systemRel cs ss := by
  funext ci m
  have : (fun s => (holdsTab cs ss).getD s false) = holds cs ss := funext (holdsTab_getD cs ss)
  rw [this, systemRel]

/-! ## What holds -/

theorem relOf_mono {cs : Array CaseView} {ss : Array StreamFacts} {e e' : Nat → Bool}
    (h : ∀ s, e s = true → e' s = true) (ci m : Nat) :
    relOf cs ss e ci m = true → relOf cs ss e' ci m = true := by
  unfold relOf
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  rintro (hs | ⟨s, hmem, he, hc⟩)
  · exact Or.inl hs
  · exact Or.inr ⟨s, hmem, h s he, hc⟩

/-- **Every stream that holds rests on the round before**: in round `k + 1`
its producer's claim is bounded with the releases of round `k`, and its hop
holds with that bound. -/
theorem established_stratified {cs : Array CaseView} {ss : Array StreamFacts} {k s : Nat}
    (h : established cs ss (k + 1) s = true) :
    ∃ st p R, ss[s]? = some st ∧ cs[st.producer.1]? = some p ∧
      p.bound (relOf cs ss (established cs ss k) st.producer.1) st.producer.2 = some R ∧
      hopHolds cs st R = true := by
  simp only [established, streamHolds] at h
  split at h
  · exact absurd h (by simp)
  · next st hst =>
    split at h
    · exact absurd h (by simp)
    · next p hp =>
      split at h
      · exact absurd h (by simp)
      · next R hR => exact ⟨st, p, R, hst, hp, hR, h⟩

/-- **Rounds only add streams**, where every case's bound is monotone. -/
theorem established_mono {cs : Array CaseView} {ss : Array StreamFacts}
    (hm : ∀ c ∈ cs.toList, c.Monotone) :
    ∀ k s, established cs ss k s = true → established cs ss (k + 1) s = true := by
  intro k
  induction k with
  | zero => intro s h; simp [established] at h
  | succ k ih =>
    intro s h
    obtain ⟨st, p, R, hst, hp, hR, hhop⟩ := established_stratified h
    have hmem : p ∈ cs.toList := by
      have := Array.mem_of_getElem? hp
      exact Array.mem_toList_iff.mpr this
    have hR' := hm p hmem _ _ (relOf_mono ih st.producer.1) _ _ hR
    show streamHolds cs ss (established cs ss (k + 1)) s = true
    simp only [streamHolds, hst, hp, hR', hhop]

/-- A stream that holds in the end held, by the same argument, in some round:
the round it is first established gives the order in which the streams that
hold feed forward. -/
theorem holds_first_round {cs : Array CaseView} {ss : Array StreamFacts} {s : Nat}
    (h : holds cs ss s = true) :
    ∃ k, established cs ss (k + 1) s = true ∧ established cs ss k s = false := by
  unfold holds at h
  suffices ∀ m, established cs ss m s = true →
      ∃ k, established cs ss (k + 1) s = true ∧ established cs ss k s = false from this _ h
  intro m
  induction m with
  | zero => intro h; simp [established] at h
  | succ m ih =>
    intro hm
    cases he : established cs ss m s with
    | false => exact ⟨m, hm, he⟩
    | true => exact ih he

end RlmProofs.Check
