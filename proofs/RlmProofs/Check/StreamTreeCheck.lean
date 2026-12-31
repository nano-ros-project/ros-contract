import RlmProofs.Check.SystemRuns
import RlmProofs.Check.SystemJoint
import RlmProofs.Rta.StreamTree
import RlmProofs.Twca.Check

/-!
# The format-21 tree check (rlm #230)

The computable half of format 21: for the stream trees of a system, each
member's bound `R_m`, measured from its chain's root release, as the least
fixed point of

```
R_m = D + Bpath + eta_ρ(R_m + R_T) * C_T
      + Σ_{T' ≠ T on the core} eta_ρ'(R_m + R_T') * C_T'
      + Σ_{non-tree τ at or above T's lowest member level} eta_τ(R_m + R_τ) * cost_τ
```

over the vector of every member of every tree on a core, with
`R_T = max_m R_m`. `D` is the summed `dmax` along the member's path from the
root, `Bpath` the summed blocking terms of the path's members, root and member
included, each computed from the case's core (`blockingAt`), `C_T` the tree's summed member costs, and `R_τ` a non-tree task's
own bound (format 13's answer). The theorems this check rests on are in
`Rta/StreamTree.lean`: `MemberWindow.done_within` per member, and
`trees_done_within` for all trees of a core jointly.

* `treeFix` is the arithmetic, over plain numbers.
* `treeCheck` reads them off the decoded cases and streams.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

/-! ## The arithmetic -/

/-- One member, as its equation reads it. -/
structure MemberSpec where
  /-- The summed `dmax` along its path from the root. -/
  D : Nat
  /-- The summed blocking terms of its path's members. -/
  Bpath : Nat
  deriving Repr, DecidableEq

/-- One tree. -/
structure TreeSpec where
  /-- The root's period and jitter. -/
  P : Nat
  J : Nat
  /-- The members' costs, summed. -/
  C : Nat
  /-- Its least urgent member's level: a non-tree task at this level or a
  more urgent one is charged. -/
  lowLevel : Nat
  members : List MemberSpec
  deriving Repr

/-- One non-tree task of the core that some tree may charge. -/
structure OtherSpec where
  P : Nat
  J : Nat
  cost : Nat
  /-- Its own bound. -/
  R : Nat
  level : Nat
  deriving Repr

/-- The largest of a list, 0 for none. -/
def listMax (l : List Nat) : Nat := l.foldl max 0

/-- One round of the equations, for every member of every tree. -/
def treeStep (ts : List TreeSpec) (os : List OtherSpec) (v : List (List Nat)) :
    List (List Nat) :=
  let rT : Nat → Nat := fun j => listMax (v.getD j [])
  (List.range ts.length).map fun i =>
    let t := ts.getD i ⟨1, 0, 0, 0, []⟩
    let vi := v.getD i []
    (List.range t.members.length).map fun mi =>
      let ms := t.members.getD mi ⟨0, 0⟩
      let rm := vi.getD mi 0
      let own := eta t.P t.J (rm + rT i) * t.C
      let trees := ((List.range ts.length).filter (· ≠ i)).foldl (fun acc j =>
        let tj := ts.getD j ⟨1, 0, 0, 0, []⟩
        acc + eta tj.P tj.J (rm + rT j) * tj.C) 0
      let others := (os.filter (fun o => decide (o.level ≤ t.lowLevel))).foldl
        (fun acc o => acc + eta o.P o.J (rm + o.R) * o.cost) 0
      ms.D + ms.Bpath + own + trees + others

/-- Whether any bound exceeds `horizon`. -/
def overHorizon (horizon : Nat) (v : List (List Nat)) : Bool :=
  v.any fun l => l.any fun x => decide (horizon < x)

/-- Iterate from `v` until it settles; `none` past the horizon or out of
fuel. -/
def treeIter (ts : List TreeSpec) (os : List OtherSpec) (horizon : Nat) :
    Nat → List (List Nat) → Option (List (List Nat))
  | 0, _ => none
  | fuel + 1, v =>
    let v' := treeStep ts os v
    if overHorizon horizon v' then none
    else if v' == v then some v
    else treeIter ts os horizon fuel v'

/-- **The least fixed point**, iterated from zero: the members' bounds tree by
tree, or `none` when it does not settle within `horizon` in `fuel` rounds. -/
def treeFix (ts : List TreeSpec) (os : List OtherSpec) (horizon fuel : Nat) :
    Option (List (List Nat)) :=
  treeIter ts os horizon fuel (ts.map fun t => t.members.map fun _ => 0)

/-- What `treeIter` answers solves the equations and is within the horizon. -/
theorem treeIter_fixed (ts : List TreeSpec) (os : List OtherSpec) (horizon : Nat) :
    ∀ fuel v v', treeIter ts os horizon fuel v = some v' →
      treeStep ts os v' = v' ∧ overHorizon horizon (treeStep ts os v') = false
  | 0, _, _, h => by simp [treeIter] at h
  | fuel + 1, v, v', h => by
    simp only [treeIter] at h
    split at h
    · simp at h
    · rename_i hov
      split at h
      · rename_i heq
        have hv : v = v' := Option.some.inj h
        subst hv
        have heq : treeStep ts os v = v := beq_iff_eq.mp heq
        exact ⟨heq, by rw [heq]; simpa [heq] using hov⟩
      · exact treeIter_fixed ts os horizon fuel _ v' h

/-- **What `treeFix` answers is a fixed point** of the equations, every bound
within the horizon: each member's `R_m` covers its own right-hand side, which
is what `MemberWindow.done_within` asks. -/
theorem treeFix_fixed {ts : List TreeSpec} {os : List OtherSpec} {horizon fuel : Nat}
    {v : List (List Nat)} (h : treeFix ts os horizon fuel = some v) :
    treeStep ts os v = v ∧ overHorizon horizon v = false := by
  have ⟨h₁, h₂⟩ := treeIter_fixed ts os horizon fuel _ v h
  exact ⟨h₁, by rw [h₁] at h₂; exact h₂⟩

/-- One tree of two members on one hop: root cost 2, member cost 3, transit
4, period 20, no jitter, no blocking. `R_root = 0 + 0 + 1·5 = 5`; the member
`4 + 5 = 9`; `R_T = 9`, and `eta 20 0 (9 + 9) = 1`, so it settles. -/
example : treeFix [⟨20, 0, 5, 1, [⟨0, 0⟩, ⟨4, 0⟩]⟩] [] 100 10 = some [[5, 9]] := by decide

/-- The same tree with a period short enough that its chains overlap: with
period 6 the bounds grow past the horizon and the tree is not shown. -/
example : treeFix [⟨6, 0, 5, 1, [⟨0, 0⟩, ⟨4, 0⟩]⟩] [] 100 50 = none := by decide

/-! ## Reading the decoded system -/

/-- Task `t` of case `k`, if there is one. -/
def taskAt (k : Case5) (t : Nat) : Option Task :=
  if h : t < k.n then some (k.f.task ⟨t, h⟩) else none

/-- Task `t`'s blocking term in case `k`, computed from the case's core
(`blockingOf`, which `blocking_of` proves covers every task that may block
it), not read from its claim: a claim's stated blocking is checked only inside
`solves`, together with inequalities that fail for a member whose own claim
is not shown, so for such a member it is a number nothing has checked. -/
def blockingAt (k : Case5) (t : Nat) : Nat :=
  match k.f.core? with
  | some c => if h : t < k.n then RlmProofs.Twca.blockingOf c ⟨t, h⟩ else 0
  | none => 0

/-- A tree as the decoder builds it: its root, and the indices of its
streams. Its members are the root and each stream's consumer. -/
abbrev TreeIn := (Nat × Nat) × Array Nat

/-- The members of a tree: the root first, then each stream's consumer. -/
def treeMembers (ss : Array StreamFacts) (tr : TreeIn) : List (Nat × Nat) :=
  tr.1 :: tr.2.toList.filterMap fun s => (ss[s]?).map (·.consumer)

/-- The listed stream a member is released by: the first whose consumer it
is, as `pathOf` and the chains follow it. -/
def parentStream (ss : Array StreamFacts) (tr : TreeIn) (m : Nat × Nat) : Option Nat :=
  tr.2.toList.find? (fun s => (ss[s]?).any (·.consumer == m))

/-- A member's path from the root, `fuel` hops at most: its summed `dmax`
and the summed blocking terms of the path's members. -/
def pathOf (cs : Array Case5) (ss : Array StreamFacts) (tr : TreeIn) :
    Nat → Nat × Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, m =>
    let b := ((cs[m.1]?).map fun k => blockingAt k m.2).getD 0
    if m == tr.1 then (0, b)
    else
      match parentStream ss tr m with
      | none => (0, b)
      | some s =>
        match ss[s]? with
        | none => (0, b)
        | some st =>
          let (d, bp) := pathOf cs ss tr fuel st.producer
          (d + st.dmax, bp + b)

/-- Member `m`'s path reaches the root in at most `fuel` hops. -/
def reachesRoot (ss : Array StreamFacts) (tr : TreeIn) : Nat → Nat × Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    m == tr.1 ||
      match parentStream ss tr m with
      | none => false
      | some s =>
        match ss[s]? with
        | none => false
        | some st => reachesRoot ss tr fuel st.producer

/-- **Whether format 21 covers a tree** (rlm #230): the shapes its
soundness argument handles. A tree that is not covered is not shown, and its
members are charged as tasks in no tree.
* every member's level is orderly (`orderly`: no bursts, no waits, no shared
  queue), so no behind count from passes and no extra jobs from a burst;
* every task of the case is stated not to suspend and not to be budgeted,
  its locks are as format 5 asks (`locksOk`) and it states no tail, the
  conditions under which the executor's rules give `ObeysCut` (`RunsCut`);
  in particular a pending member keeps the CPU working;
* no lock of the case is priority-inheriting (`inheritOf`), so blocking is
  one section per path member;
* a job is done when it completes (not `r_ends: "callback"`) and there is no
  tail lock, so a chain's work is its members' whole jobs and a message is
  sent by a job's completion at the latest.
* the root's releases are stated (a timer), each listed stream's consumer is
  not the root and has its producer's period, and every member's path, each
  hop its first listed stream in, reaches the root (`reachesRoot`): chain `k`
  is then the jobs the root's job `k` releases along the paths.
A root or member outside its case's tasks is not covered either, nor is a
tree on a case whose facts make no core (`CoreFacts.core?`), since its
blocking terms are computed from that core. -/
def treeCovered (cs : Array Case5) (ss : Array StreamFacts) (tr : TreeIn) : Bool :=
  match cs[tr.1.1]? with
  | none => false
  | some k =>
    k.f.core?.isSome && !inheritOf k.f && !k.toCallback && k.tc.isNone &&
      k.stated tr.1.2 &&
      tr.2.toList.all (fun s => match ss[s]? with
        | none => false
        | some st =>
          st.consumer != tr.1 && st.producer.1 == tr.1.1 && st.consumer.1 == tr.1.1 &&
            if hp : st.producer.2 < k.n then
              if hc : st.consumer.2 < k.n then
                (k.f.task ⟨st.consumer.2, hc⟩).period == (k.f.task ⟨st.producer.2, hp⟩).period
              else false
            else false) &&
      (treeMembers ss tr).all (reachesRoot ss tr (ss.size + 1)) &&
      (List.finRange k.n).all (fun m => k.f.budgeted m == some false && k.f.suspends m == some false) &&
      locksOk k.f && k.f.tail == some false &&
      (treeMembers ss tr).all fun m =>
        m.1 == tr.1.1 &&
          if h : m.2 < k.n then orderly k.f (k.f.task ⟨m.2, h⟩).level else false

/-- The spec of a tree, read off its case. -/
def treeSpec (cs : Array Case5) (ss : Array StreamFacts) (tr : TreeIn) : Option TreeSpec := do
  let k ← cs[tr.1.1]?
  let root ← taskAt k tr.1.2
  let ms := treeMembers ss tr
  let tasks ← ms.mapM fun m => taskAt k m.2
  some {
    P := root.period
    J := root.jitter
    C := (tasks.map (·.cost)).foldl (· + ·) 0
    lowLevel := listMax (tasks.map (·.level))
    members := ms.map fun m =>
      let (d, b) := pathOf cs ss tr (ss.size + 1) m
      ⟨d, b⟩ }

/-- **The tree check** (rlm #230). For each tree the decoder built, the
bound `R_m` of each member (root first), or `none`.

The trees of one case are solved together. A case's trees all get `none` when
a non-tree task they charge has no bound in `rTau`, when a tree cannot be read
off its case, when the vector does not settle within `horizon ci` in `fuel`
rounds, or when a bound it settles at is 0 (the soundness theorem asks
`0 < R_m`): one tree's bound enters every other's equation on the core, so
none of them is shown without all of them. -/
def treeCheck (cs : Array Case5) (ss : Array StreamFacts) (trees : Array TreeIn)
    (rTau : Nat × Nat → Option Nat) (horizon : Nat → Nat) (fuel : Nat) :
    Array (Option (Array ((Nat × Nat) × Nat))) :=
  let onCase : Nat → List Nat := fun ci =>
    (List.range trees.size).filter fun i => (trees[i]?).any (·.1.1 == ci)
  trees.mapIdx fun i tr => do
    let ci := tr.1.1
    let k ← cs[ci]?
    let mine := onCase ci
    let specs ← mine.mapM fun j => (trees[j]?).bind (treeSpec cs ss)
    let inTree : Nat → Bool := fun t =>
      mine.any fun j => (trees[j]?).any fun tj => (treeMembers ss tj).contains (ci, t)
    let low := listMax (specs.map (·.lowLevel))
    let others ← ((List.range k.n).filter fun t => !inTree t).filterMapM fun t => do
      let task ← taskAt k t
      if task.level ≤ low then
        let R ← rTau (ci, t)
        some (some ⟨task.period, task.jitter, task.cost, R, task.level⟩)
      else some none
    let v ← treeFix specs others (horizon ci) fuel
    if v.any (fun l => l.any (· == 0)) then none else
    let pos ← mine.idxOf? i
    let bounds := v.getD pos []
    some ((treeMembers ss tr).zip bounds).toArray

/-! ## One run model for both of format 13's paths -/

/-- **The executor's rules at every horizon give them whole** (rlm #230):
`RulesBy`, format 13's run model, gives `Rules`, format 6's, so a
format-21 answer can rest on one run model whichever releases the case
answers read. A release premise kept whole is kept at every horizon, and the
executor's rules kept with releases at every horizon are kept with them
whole (`ObeysCutBy.cut`). -/
theorem Case5.rules_of_rulesBy {k : Case5} {r : CoreRun k.n} (h : k.RulesBy r) : k.Rules r := by
  intro U hkept c hc
  have hby : ∀ H, k.RunsAtBy c r U H := fun H =>
    h U H (fun i hi => (hkept i hi).toBy H) c hc
  unfold Case5.RunsAt
  unfold Case5.RunsAtBy at hby
  split
  · rename_i hall
    have hb : ∀ H, RunsAllCutBy (effectiveTask k.f k.tc) c r U H := fun H => by
      simpa [hall] using hby H
    exact { rules := fun h₁ h₂ h₃ h₄ => ObeysCutBy.cut fun H => (hb H).rules h₁ h₂ h₃ h₄,
            in_order := (hb 0).in_order, in_passes := (hb 0).in_passes,
            in_bursts := (hb 0).in_bursts, in_burst_passes := (hb 0).in_burst_passes }
  · rename_i hall
    have hb : ∀ H, RunsCutBy (effectiveTask k.f k.tc) c r U H := fun H => by
      simpa [hall] using hby H
    exact ⟨fun h₁ h₂ h₃ h₄ => ObeysCutBy.cut fun H => (hb H).rules h₁ h₂ h₃ h₄,
      (hb 0).in_order, (hb 0).in_passes⟩

end RlmProofs.Check
