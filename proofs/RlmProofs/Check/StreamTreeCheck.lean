import RlmProofs.Check.SystemRuns
import RlmProofs.Check.SystemJoint
import RlmProofs.Rta.StreamTree
import RlmProofs.Rta.StreamTreeRun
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
included, each computed from the case's core (`Twca.blockingOf`), `C_T` the
tree's summed member costs, and `R_τ` a non-tree task's own bound (format
13's answer).

* `treeCovered`: the trees format 21's argument handles.
* `ShapeData`, `ShapesData`: a core's trees and charged tasks as data, and
  their equations (`ShapesData.rhs`, `fix`).
* `treeCheck`: the answers, read off the decoded cases and streams.
* `treeCheck_sound`: what an answer means in a run.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

/-! ## Arithmetic helpers -/

/-- The largest of a list, 0 for none. -/
def listMax (l : List Nat) : Nat := l.foldl max 0

/-- Whether any bound exceeds `horizon`. -/
def overHorizon (horizon : Nat) (v : List (List Nat)) : Bool :=
  v.any fun l => l.any fun x => decide (horizon < x)

/-! ## Reading the decoded system -/

/-- A tree as the decoder builds it: its root, and the indices of its
streams. Its members are the root and each stream's consumer. -/
abbrev TreeIn := (Nat × Nat) × Array Nat

/-- The members of a tree: the root first, then each stream's consumer. -/
def treeMembers (ss : Array StreamFacts) (tr : TreeIn) : List (Nat × Nat) :=
  tr.1 :: tr.2.toList.filterMap fun s => (ss[s]?).map (·.consumer)

/-- The listed stream a member is released by: the first whose consumer it
is, as the paths and the chains follow it. -/
def parentStream (ss : Array StreamFacts) (tr : TreeIn) (m : Nat × Nat) : Option Nat :=
  tr.2.toList.find? (fun s => (ss[s]?).any (·.consumer == m))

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
* any level is covered, including one whose callbacks burst, wait one more
  pass or share a queue (`sharedSlotOn`): the argument reads only the
  executor's rules (`ObeysCutBy`), which constrain dispatch across levels
  and say nothing of the order within one, so they hold under any
  within-level order, a shared queue served first-in first-out included.
  The member window charges every job of the level that is pending, never
  their order, and a task sharing a queue still keeps its own releases;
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
        m.1 == tr.1.1 && decide (m.2 < k.n)

/-! ## A tree's shape as data -/

/-- **A stream tree's shape, as the check computes it** (rlm #230): members
`0 … M - 1`, member 0 the root, each other member's parent, its depth, and
the `dmax` of the stream from its parent. A run's links make it a
`TreeShape` (`ofData`). -/
structure ShapeData (n : Nat) where
  M : Nat
  task : Nat → Fin n
  parent : Nat → Nat
  depth : Nat → Nat
  dmax : Nat → Nat

namespace ShapeData

variable {n : Nat} (sd : ShapeData n)

def anc (m : Nat) : Nat → Nat
  | 0 => m
  | d + 1 => sd.parent (anc m d)

def pathMem (m i : Nat) : Nat := sd.anc m (sd.depth m - i)

/-- Member `m`'s path's summed `dmax`. -/
def pathD (m : Nat) : Nat := sumTo (fun i => sd.dmax (sd.pathMem m (i + 1))) (sd.depth m)

/-- Member `m`'s path's summed blocking terms, root and member included. -/
def pathB (c : Core n) (m : Nat) : Nat :=
  sumTo (fun i => RlmProofs.Twca.blockingOf c (sd.task (sd.pathMem m i))) (sd.depth m + 1)

/-- The tree's cost, its members' costs summed. -/
def cost (c : Core n) : Nat := sumTo (fun mem => (c.task (sd.task mem)).cost) sd.M

/-- With a run's links. -/
def toShape (σ e d : Nat → Nat → Nat) : TreeShape n :=
  ⟨sd.M, sd.task, sd.parent, sd.depth, σ, e, d, sd.dmax⟩

theorem anc_toShape (σ e d : Nat → Nat → Nat) (m : Nat) :
    ∀ k, (sd.toShape σ e d).anc m k = sd.anc m k
  | 0 => rfl
  | k + 1 => by
    show sd.parent ((sd.toShape σ e d).anc m k) = sd.parent (sd.anc m k)
    rw [anc_toShape σ e d m k]

theorem pathMem_toShape (σ e d : Nat → Nat → Nat) (m i : Nat) :
    (sd.toShape σ e d).pathMem m i = sd.pathMem m i :=
  anc_toShape sd σ e d m _

theorem pathD_toShape (σ e d : Nat → Nat → Nat) (m : Nat) :
    (sd.toShape σ e d).pathD m = sd.pathD m := by
  unfold TreeShape.pathD pathD
  congr 1
  funext i
  rw [pathMem_toShape]
  rfl

theorem cost_toShape (σ e d : Nat → Nat → Nat) (c : Core n) :
    (sd.toShape σ e d).onRun.cost c = sd.cost c := rfl

end ShapeData

/-! ## A core's trees as data, and their equations -/

/-- **A core's trees and the tasks outside them it charges, as the check
computes them** (rlm #230). The bounds are a vector `v`: `v[s][mem]` is
member `mem` of tree `s`'s `R_m`, and tree `s`'s `R` is the largest. -/
structure ShapesData (n : Nat) where
  T : Nat
  sd : Nat → ShapeData n
  low : Nat → Nat
  S' : Nat
  τ : Nat → Fin n
  Rτ : Nat → Nat

/-- Tree `s`'s `R` under `v`. -/
def vecRT (v : List (List Nat)) (s : Nat) : Nat := listMax (v.getD s [])

/-- Member `mem` of tree `s`'s `R_m` under `v`. -/
def vecRm (v : List (List Nat)) (s mem : Nat) : Nat := (v.getD s []).getD mem 0

namespace ShapesData

variable {n : Nat} (dat : ShapesData n) (c : Core n)

/-- What tree `s` charges besides itself (as `Shapes.otherList`). -/
def otherList (s : Nat) : List Nat :=
  ((List.range dat.T).filter (· ≠ s)) ++
    ((List.range dat.S').filter (fun i => decide ((c.task (dat.τ i)).level ≤ dat.low s))).map
      (dat.T + ·)


/-- What source `o` costs a member whose window is `rm`. -/
def charge (v : List (List Nat)) (rm o : Nat) : Nat :=
  if o < dat.T then
    eta (c.task ((dat.sd o).task 0)).period (c.task ((dat.sd o).task 0)).jitter
      (rm + vecRT v o) * (dat.sd o).cost c
  else
    eta (c.task (dat.τ (o - dat.T))).period (c.task (dat.τ (o - dat.T))).jitter
      (rm + dat.Rτ (o - dat.T)) * sumTo (fun _ => (c.task (dat.τ (o - dat.T))).cost) 1

/-- The right-hand side of member `mem` of tree `s`'s equation under `v`. -/
def rhs (v : List (List Nat)) (s mem : Nat) : Nat :=
  let rm := vecRm v s mem
  (dat.sd s).pathD mem + (dat.sd s).pathB c mem +
    eta (c.task ((dat.sd s).task 0)).period (c.task ((dat.sd s).task 0)).jitter
      (rm + vecRT v s) * (dat.sd s).cost c +
    sumTo (fun i => dat.charge c v rm ((dat.otherList c s).getD i 0)) (dat.otherList c s).length

/-- One round of every member's equation. -/
def step (v : List (List Nat)) : List (List Nat) :=
  (List.range dat.T).map fun s => (List.range (dat.sd s).M).map fun mem => dat.rhs c v s mem

/-- Iterate from `v` until it settles; `none` past the horizon or out of
fuel. -/
def iter (horizon : Nat) : Nat → List (List Nat) → Option (List (List Nat))
  | 0, _ => none
  | fuel + 1, v =>
    let v' := dat.step c v
    if overHorizon horizon v' then none
    else if v' == v then some v
    else iter horizon fuel v'

/-- **The least fixed point**, iterated from zero. -/
def fix (horizon fuel : Nat) : Option (List (List Nat)) :=
  dat.iter c horizon fuel ((List.range dat.T).map fun s => (List.range (dat.sd s).M).map fun _ => 0)

theorem iter_fixed (horizon : Nat) :
    ∀ fuel v v', dat.iter c horizon fuel v = some v' → dat.step c v' = v'
  | 0, _, _, h => by simp [iter] at h
  | fuel + 1, v, v', h => by
    simp only [iter] at h
    split at h
    · simp at h
    · split at h
      · rename_i heq
        have hv : v = v' := Option.some.inj h
        subst hv
        exact beq_iff_eq.mp heq
      · exact iter_fixed horizon fuel _ v' h

theorem fix_fixed {horizon fuel : Nat} {v : List (List Nat)} (h : dat.fix c horizon fuel = some v) :
    dat.step c v = v :=
  dat.iter_fixed c horizon fuel _ v h

/-- At a fixed point, each member's bound is its right-hand side. -/
theorem Rm_eq_rhs {v : List (List Nat)} (hv : dat.step c v = v) {s mem : Nat} (hs : s < dat.T)
    (hmem : mem < (dat.sd s).M) : vecRm v s mem = dat.rhs c v s mem := by
  have h1 : vecRm v s mem = vecRm (dat.step c v) s mem := by rw [hv]
  rw [h1]
  simp [vecRm, step, hs, hmem, List.getD_eq_getElem?_getD]

/-- With a run's links and nominal releases. -/
def toShapes (v : List (List Nat)) (σ e d : Nat → Nat → Nat → Nat) (nomT nomS : Nat → Nat → Nat) :
    RlmProofs.Rta.Shapes n where
  T := dat.T
  ts s := (dat.sd s).toShape (σ s) (e s) (d s)
  nomT := nomT
  RT := vecRT v
  Rm := vecRm v
  low := dat.low
  S' := dat.S'
  τ := dat.τ
  nomS := nomS
  Rτ := dat.Rτ

theorem otherList_toShapes (v : List (List Nat)) (σ e d : Nat → Nat → Nat → Nat)
    (nomT nomS : Nat → Nat → Nat) (s : Nat) :
    (dat.toShapes v σ e d nomT nomS).otherList c s = dat.otherList c s := rfl

/-- **At a fixed point, the data solve the equation** `Shapes.member_response`
asks for, with any run's links. -/
theorem eq_of_fixed {v : List (List Nat)} (hv : dat.step c v = v) (σ e d : Nat → Nat → Nat → Nat)
    (nomT nomS : Nat → Nat → Nat) :
    let sh := dat.toShapes v σ e d nomT nomS
    ∀ s < sh.T, ∀ mem < (sh.ts s).M,
      (sh.core c).D s mem +
        sumTo (fun i => RlmProofs.Twca.blockingOf c ((sh.ts s).task ((sh.ts s).pathMem mem i)))
          ((sh.ts s).depth mem + 1) +
        eta (c.task ((sh.ts s).task 0)).period (c.task ((sh.ts s).task 0)).jitter
          (sh.Rm s mem + sh.RT s) * (sh.ts s).onRun.cost c +
        sumTo (fun i => eta (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).period
          (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).jitter
          (sh.Rm s mem + (sh.core c).R ((sh.core c).other s i)) *
            ((sh.core c).src ((sh.core c).other s i)).cost c) ((sh.core c).nO s) ≤ sh.Rm s mem := by
  intro sh s hs mem hmem
  have hRm : sh.Rm s mem = dat.rhs c v s mem := dat.Rm_eq_rhs c hv hs hmem
  refine Nat.le_of_eq (Eq.trans ?_ hRm.symm)
  unfold rhs
  have hD : (sh.core c).D s mem = (dat.sd s).pathD mem := (dat.sd s).pathD_toShape _ _ _ mem
  have hB : sumTo (fun i => RlmProofs.Twca.blockingOf c ((sh.ts s).task ((sh.ts s).pathMem mem i)))
      ((sh.ts s).depth mem + 1) = (dat.sd s).pathB c mem := by
    unfold ShapeData.pathB
    congr 1
    funext i
    show RlmProofs.Twca.blockingOf c ((dat.sd s).task ((((dat.sd s).toShape _ _ _)).pathMem mem i)) = _
    rw [ShapeData.pathMem_toShape]
  have hO : ∀ i < (sh.core c).nO s,
      eta (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).period
        (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).jitter
        (sh.Rm s mem + (sh.core c).R ((sh.core c).other s i)) *
          ((sh.core c).src ((sh.core c).other s i)).cost c =
        dat.charge c v (vecRm v s mem) ((dat.otherList c s).getD i 0) := by
    intro i _
    show eta (c.task (((sh.core c).src ((dat.otherList c s).getD i 0)).task 0)).period
        (c.task (((sh.core c).src ((dat.otherList c s).getD i 0)).task 0)).jitter
        (sh.Rm s mem + (sh.core c).R ((dat.otherList c s).getD i 0)) *
          ((sh.core c).src ((dat.otherList c s).getD i 0)).cost c = _
    generalize (dat.otherList c s).getD i 0 = o
    unfold charge
    by_cases ho : o < dat.T
    · rw [ite_eq_left_iff.mpr (fun h => absurd ho h), RlmProofs.Rta.Shapes.src_tree (sh := sh) ho,
        RlmProofs.Rta.Shapes.R_tree (sh := sh) ho]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ho), RlmProofs.Rta.Shapes.src_single (sh := sh) ho,
        RlmProofs.Rta.Shapes.R_single (sh := sh) ho]
      rfl
  rw [hD, hB, sumTo_congr_lt _ hO]
  rfl

end ShapesData

/-! ## A decoded tree's shape -/

/-- Member `m`'s hops to the root, following each one's first listed stream
in, `fuel` hops at most. -/
def depthOf (ss : Array StreamFacts) (tr : TreeIn) : Nat → Nat × Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    if m == tr.1 then 0
    else
      match parentStream ss tr m with
      | none => 0
      | some s =>
        match ss[s]? with
        | none => 0
        | some st => depthOf ss tr fuel st.producer + 1

/-- The producer of member `m`'s first listed stream in, if any. -/
def parentOf (ss : Array StreamFacts) (tr : TreeIn) (m : Nat × Nat) : Option (Nat × Nat) :=
  (parentStream ss tr m).bind fun s => (ss[s]?).map (·.producer)

/-- Task `t` of a core of `n` tasks, or `d` when out of range. -/
def toFin {n : Nat} (t : Nat) (d : Fin n) : Fin n := if h : t < n then ⟨t, h⟩ else d

/-- **A decoded tree's shape** (rlm #230), on a case of `n` tasks whose task
`d` stands in for one out of range: its members (`treeMembers`), each one's
parent (the producer of its first listed stream in), depth, and that
stream's `dmax`. -/
def shapeDataOf {n : Nat} (ss : Array StreamFacts) (tr : TreeIn) (d : Fin n) : ShapeData n :=
  let ms := treeMembers ss tr
  { M := ms.length
    task := fun mem => toFin (ms.getD mem (0, 0)).2 d
    parent := fun mem => match parentOf ss tr (ms.getD mem (0, 0)) with
      | some p => ms.idxOf p
      | none => 0
    depth := fun mem => depthOf ss tr (ss.size + 1) (ms.getD mem (0, 0))
    dmax := fun mem =>
      ((parentStream ss tr (ms.getD mem (0, 0))).bind fun s => (ss[s]?).map (·.dmax)).getD 0 }

theorem reachesRoot_zero (ss : Array StreamFacts) (tr : TreeIn) (m : Nat × Nat) :
    reachesRoot ss tr 0 m = false := rfl

/-- What `reachesRoot` says of a member that is not the root. -/
theorem reachesRoot_step {ss : Array StreamFacts} {tr : TreeIn} {f : Nat} {m : Nat × Nat}
    (h : reachesRoot ss tr (f + 1) m = true) (hm : m ≠ tr.1) :
    ∃ s st, parentStream ss tr m = some s ∧ ss[s]? = some st ∧ reachesRoot ss tr f st.producer = true := by
  simp only [reachesRoot, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h hm
  · split at h
    · exact absurd h (by simp)
    · rename_i s hs
      split at h
      · exact absurd h (by simp)
      · rename_i st hst
        exact ⟨s, st, hs, hst, h⟩

/-- **Enough fuel gives the same depth**. -/
theorem depthOf_fuel {ss : Array StreamFacts} {tr : TreeIn} :
    ∀ f f' m, reachesRoot ss tr f m = true → f ≤ f' → depthOf ss tr f m = depthOf ss tr f' m
  | 0, _, m, h, _ => by rw [reachesRoot_zero] at h; exact absurd h (by simp)
  | f + 1, 0, _, _, h => absurd h (by omega)
  | f + 1, f' + 1, m, h, hle => by
    by_cases hm : m = tr.1
    · simp [depthOf, hm]
    · obtain ⟨s, st, hs, hst, hr⟩ := reachesRoot_step h hm
      have ih := depthOf_fuel f f' st.producer hr (by omega)
      simp only [depthOf, beq_iff_eq, hm, ite_false, hs, hst]
      rw [ih]

/-- The producer of a member's first listed stream reaches the root with one
hop less, and its depth is one less. -/
theorem depthOf_parent {ss : Array StreamFacts} {tr : TreeIn} {f : Nat} {m : Nat × Nat}
    (h : reachesRoot ss tr (f + 1) m = true) (hm : m ≠ tr.1) :
    ∃ s st, parentStream ss tr m = some s ∧ ss[s]? = some st ∧
      reachesRoot ss tr f st.producer = true ∧
      depthOf ss tr (f + 1) m = depthOf ss tr (f + 1) st.producer + 1 := by
  obtain ⟨s, st, hs, hst, hr⟩ := reachesRoot_step h hm
  refine ⟨s, st, hs, hst, hr, ?_⟩
  have e1 : depthOf ss tr (f + 1) m = depthOf ss tr f st.producer + 1 := by
    simp only [depthOf, beq_iff_eq, hm, ite_false, hs, hst]
  rw [e1, depthOf_fuel f (f + 1) st.producer hr (by omega)]

/-! ## Where a decoded tree's members come from -/

theorem getD_pair_mem {l : List (Nat × Nat)} {i : Nat} (hi : i < l.length) :
    l.getD i (0, 0) ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem idxOf_getD {l : List (Nat × Nat)} {x : Nat × Nat} (hx : x ∈ l) :
    l.idxOf x < l.length ∧ l.getD (l.idxOf x) (0, 0) = x := by
  have hlt := List.idxOf_lt_length_of_mem hx
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  rfl

theorem treeMembers_zero (ss : Array StreamFacts) (tr : TreeIn) :
    (treeMembers ss tr).getD 0 (0, 0) = tr.1 := rfl

theorem consumer_mem {ss : Array StreamFacts} {tr : TreeIn} {s : Nat} {st : StreamFacts}
    (hs : s ∈ tr.2.toList) (hst : ss[s]? = some st) : st.consumer ∈ treeMembers ss tr :=
  List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨s, hs, by rw [hst]; rfl⟩)

/-- A member other than the first is the consumer of a listed stream. -/
theorem member_consumer {ss : Array StreamFacts} {tr : TreeIn} {mem : Nat} (h₀ : 0 < mem)
    (hM : mem < (treeMembers ss tr).length) :
    ∃ s ∈ tr.2.toList, ∃ st, ss[s]? = some st ∧ st.consumer = (treeMembers ss tr).getD mem (0, 0) := by
  obtain ⟨m', rfl⟩ : ∃ m', mem = m' + 1 := ⟨mem - 1, by omega⟩
  have hM' : m' < (tr.2.toList.filterMap fun s => (ss[s]?).map (·.consumer)).length := by
    simp only [treeMembers, List.length_cons] at hM; omega
  have hmem := getD_pair_mem hM'
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hmem
  cases hst : ss[s]? with
  | none => rw [hst] at he; exact absurd he (by simp)
  | some st =>
    rw [hst] at he
    exact ⟨s, hs, st, hst, Option.some.inj he⟩

theorem parentStream_spec {ss : Array StreamFacts} {tr : TreeIn} {m : Nat × Nat} {s : Nat}
    (h : parentStream ss tr m = some s) :
    s ∈ tr.2.toList ∧ ∃ st, ss[s]? = some st ∧ st.consumer = m := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  cases hst : ss[s]? with
  | none => rw [hst] at hp; exact absurd hp (by simp)
  | some st =>
    rw [hst] at hp
    simp only [Option.any_some, beq_iff_eq] at hp
    exact ⟨st, rfl, hp⟩

/-- What reaches the root is a member. -/
theorem mem_of_reaches {ss : Array StreamFacts} {tr : TreeIn} :
    ∀ f m, reachesRoot ss tr f m = true → m ∈ treeMembers ss tr
  | 0, m, h => by rw [reachesRoot_zero] at h; exact absurd h (by simp)
  | f + 1, m, h => by
    by_cases hm : m = tr.1
    · rw [hm]; exact List.mem_cons_self
    · obtain ⟨s, st, hs, hst, _⟩ := reachesRoot_step h hm
      obtain ⟨hsl, st', hst', hc⟩ := parentStream_spec hs
      rw [← hc]
      exact consumer_mem hsl hst'

/-- What `treeCovered` checks of a tree's shape, as the proof reads it. -/
structure ShapeOk (ss : Array StreamFacts) (tr : TreeIn) : Prop where
  consumer_ne : ∀ s ∈ tr.2.toList, ∀ st, ss[s]? = some st → st.consumer ≠ tr.1
  reaches : ∀ m ∈ treeMembers ss tr, reachesRoot ss tr (ss.size + 1) m = true

namespace ShapeOk

variable {ss : Array StreamFacts} {tr : TreeIn} (ho : ShapeOk ss tr)
include ho

theorem member_ne_root {mem : Nat} (h₀ : 0 < mem) (hM : mem < (treeMembers ss tr).length) :
    (treeMembers ss tr).getD mem (0, 0) ≠ tr.1 := by
  obtain ⟨s, hs, st, hst, hc⟩ := member_consumer h₀ hM
  rw [← hc]
  exact ho.consumer_ne s hs st hst

/-- A non-root member's parent: the producer of its first listed stream in, a
member, one hop nearer the root. -/
theorem parent_spec {mem : Nat} (h₀ : 0 < mem) (hM : mem < (treeMembers ss tr).length) :
    ∃ s st, parentStream ss tr ((treeMembers ss tr).getD mem (0, 0)) = some s ∧ ss[s]? = some st ∧
      st.consumer = (treeMembers ss tr).getD mem (0, 0) ∧
      st.producer ∈ treeMembers ss tr ∧
      depthOf ss tr (ss.size + 1) ((treeMembers ss tr).getD mem (0, 0)) =
        depthOf ss tr (ss.size + 1) st.producer + 1 := by
  have hr := ho.reaches _ (getD_pair_mem hM)
  obtain ⟨s, st, hs, hst, hrp, hd⟩ := depthOf_parent hr (ho.member_ne_root h₀ hM)
  obtain ⟨_, st', hst', hc⟩ := parentStream_spec hs
  rw [hst] at hst'
  cases Option.some.inj hst'
  exact ⟨s, st, hs, hst, hc, mem_of_reaches _ _ hrp, hd⟩

theorem shape_parent {mem : Nat} (h₀ : 0 < mem) (hM : mem < (treeMembers ss tr).length) (d : Fin n) :
    ∃ s st, parentStream ss tr ((treeMembers ss tr).getD mem (0, 0)) = some s ∧ ss[s]? = some st ∧
      st.consumer = (treeMembers ss tr).getD mem (0, 0) ∧
      (shapeDataOf ss tr d).parent mem < (treeMembers ss tr).length ∧
      (treeMembers ss tr).getD ((shapeDataOf ss tr d).parent mem) (0, 0) = st.producer ∧
      (shapeDataOf ss tr d).depth mem = (shapeDataOf ss tr d).depth ((shapeDataOf ss tr d).parent mem) + 1 ∧
      (shapeDataOf ss tr d).dmax mem = st.dmax := by
  obtain ⟨s, st, hs, hst, hc, hpm, hd⟩ := ho.parent_spec h₀ hM
  obtain ⟨hlt, hget⟩ := idxOf_getD hpm
  have hpar : (shapeDataOf ss tr d).parent mem = (treeMembers ss tr).idxOf st.producer := by
    show (match parentOf ss tr ((treeMembers ss tr).getD mem (0, 0)) with
      | some p => (treeMembers ss tr).idxOf p | none => 0) = _
    have hpo : parentOf ss tr ((treeMembers ss tr).getD mem (0, 0)) = some st.producer := by
      unfold parentOf; rw [hs]; simp [hst]
    rw [hpo]
  refine ⟨s, st, hs, hst, hc, by rw [hpar]; exact hlt, by rw [hpar]; exact hget, ?_, ?_⟩
  · show depthOf ss tr (ss.size + 1) ((treeMembers ss tr).getD mem (0, 0)) =
      depthOf ss tr (ss.size + 1) ((treeMembers ss tr).getD ((shapeDataOf ss tr d).parent mem) (0, 0)) + 1
    rw [hpar, hget, hd]
  · show ((parentStream ss tr ((treeMembers ss tr).getD mem (0, 0))).bind
      fun s => (ss[s]?).map (·.dmax)).getD 0 = _
    rw [hs]; simp [hst]

omit ho in
theorem shape_depth_zero (d : Fin n) : (shapeDataOf ss tr d).depth 0 = 0 := by
  show depthOf ss tr (ss.size + 1) ((treeMembers ss tr).getD 0 (0, 0)) = 0
  rw [treeMembers_zero]
  simp [depthOf]

end ShapeOk

/-! ## A decoded tree's links in a run -/

/-- **A stream on one case is a link of that case's run.** -/
theorem link_on_case {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    {s : Nat} {st : StreamFacts} (hst : ss[s]? = some st) {ci : Nat} (h : ci < cs.size)
    (hp1 : st.producer.1 = ci) (hc1 : st.consumer.1 = ci)
    (hpm : st.producer.2 < (cs[ci]'h).n) (hcm : st.consumer.2 < (cs[ci]'h).n) :
    ∃ σ e d, Link st (cs[ci]'h) (run ci h) ⟨st.producer.2, hpm⟩ (cs[ci]'h) (run ci h)
      ⟨st.consumer.2, hcm⟩ σ e d := by
  obtain ⟨⟨cc, ct⟩, ⟨pc, pt⟩, b, dn, dx⟩ := st
  simp only at hp1 hc1 hpm hcm ⊢
  subst hp1
  subst hc1
  exact hk.streams s _ hst h h hpm hcm

theorem toFin_val {n t : Nat} (h : t < n) (d : Fin n) : toFin t d = ⟨t, h⟩ := by
  simp [toFin, h]

theorem done_of_completed {k : Case5} (hcb : k.toCallback = false) {r : CoreRun k.n} {p : Fin k.n}
    {j t : Nat} : k.Done r p j t ↔ r.schedule.completed_by ⟨p, j⟩ t := by
  unfold Case5.Done
  simp [hcb]

/-- **A covered tree's shape, with its links in the run, keeps
`TreeShape.Keeps`.** -/
theorem shape_keeps {cs : Array Case5}
    {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    {tr : TreeIn} (ho : ShapeOk ss tr) {ci : Nat} (h : ci < cs.size)
    (hcb : (cs[ci]'h).toCallback = false) (d : Fin (cs[ci]'h).n)
    (hstreams : ∀ s ∈ tr.2.toList, ∀ st, ss[s]? = some st →
      st.producer.1 = ci ∧ st.consumer.1 = ci ∧ st.producer.2 < (cs[ci]'h).n ∧
        st.consumer.2 < (cs[ci]'h).n) :
    ∃ σ e dl : Nat → Nat → Nat, ((shapeDataOf ss tr d).toShape σ e dl).Keeps (run ci h) := by
  let sd := shapeDataOf ss tr d
  let M := (treeMembers ss tr).length
  -- each non-root member's link, chosen
  have hlink : ∀ mem, ∃ x : (Nat → Nat) × (Nat → Nat) × (Nat → Nat), 0 < mem → mem < M →
      (∀ j, x.1 j < x.1 (j + 1)) ∧
      (∀ j, (run ci h).release (sd.task (sd.parent mem)) (x.1 j) ≤ x.2.1 j) ∧
      (∀ j t, (run ci h).schedule.completed_by ⟨sd.task (sd.parent mem), x.1 j⟩ t → x.2.1 j ≤ t) ∧
      (∀ j, (run ci h).release (sd.task mem) j = x.2.1 j + x.2.2 j) ∧
      (∀ j, x.2.2 j ≤ sd.dmax mem) := by
    intro mem
    by_cases hm : 0 < mem ∧ mem < M
    · obtain ⟨s, st, hs, hst, hc, hplt, hpget, _, hdmax⟩ := ho.shape_parent hm.1 hm.2 d
      obtain ⟨hsl, _⟩ := parentStream_spec hs
      obtain ⟨hp1, hc1, hpm, hcm⟩ := hstreams s hsl st hst
      obtain ⟨σ, e, dl, hl⟩ := link_on_case hk hst h hp1 hc1 hpm hcm
      have htp : sd.task (sd.parent mem) = ⟨st.producer.2, hpm⟩ := by
        show toFin ((treeMembers ss tr).getD (sd.parent mem) (0, 0)).2 d = _
        rw [hpget]; exact toFin_val hpm d
      have htm : sd.task mem = ⟨st.consumer.2, hcm⟩ := by
        show toFin ((treeMembers ss tr).getD mem (0, 0)).2 d = _
        rw [← hc]; exact toFin_val hcm d
      refine ⟨(σ, e, dl), fun _ _ => ⟨hl.mono, fun j => ?_, fun j t ht => ?_, fun j => ?_,
        fun j => ?_⟩⟩
      · rw [htp]; exact Nat.le_trans (Nat.le_add_right _ _) (hl.best j)
      · rw [htp] at ht
        exact hl.emits j t ((done_of_completed hcb).mpr ht)
      · rw [htm]; exact hl.released j
      · rw [hdmax]; exact hl.dmax j
    · exact ⟨(fun _ => 0, fun _ => 0, fun _ => 0), fun h₀ hM => absurd ⟨h₀, hM⟩ hm⟩
  let x := fun mem => Classical.choose (hlink mem)
  have hx := fun mem => Classical.choose_spec (hlink mem)
  refine ⟨fun mem => (x mem).1, fun mem => (x mem).2.1, fun mem => (x mem).2.2, ?_⟩
  exact {
    parent_lt := fun m h₀ hM => (ho.shape_parent h₀ hM d).choose_spec.choose_spec.2.2.2.1
    depth_zero := ShapeOk.shape_depth_zero d
    depth_parent := fun m h₀ hM => (ho.shape_parent h₀ hM d).choose_spec.choose_spec.2.2.2.2.2.1
    mono := fun m h₀ hM => (hx m h₀ hM).1
    best := fun m h₀ hM => (hx m h₀ hM).2.1
    emits := fun m h₀ hM => (hx m h₀ hM).2.2.1
    released := fun m h₀ hM => (hx m h₀ hM).2.2.2.1
    dmax := fun m h₀ hM => (hx m h₀ hM).2.2.2.2
    M_pos := by show 0 < (treeMembers ss tr).length; simp [treeMembers] }

/-! ## The check -/

/-- The trees the decoder built on case `ci`, by index. -/
def treesOnCase (trees : Array TreeIn) (ci : Nat) : List Nat :=
  (List.range trees.size).filter fun j => (trees[j]?).any (·.1.1 == ci)

/-- **The trees on a case, and the tasks outside them they charge, as data**
(rlm #230), on the case's core `c` with task `d` standing in for one out of
range. A task in no tree, of the trees' least urgent member level or a more
urgent one, is charged with its own bound from `rTau`; `none` when one has
none. -/
def shapesDataOf {n : Nat} (ss : Array StreamFacts) (trees : Array TreeIn) (mine : List Nat)
    (c : Core n) (d : Fin n) (rTau : Nat × Nat → Option Nat) (ci : Nat) : Option (ShapesData n) :=
  let T := mine.length
  let sd : Nat → ShapeData n := fun s => shapeDataOf ss ((trees[mine.getD s 0]?).getD ((0, 0), #[])) d
  let low : Nat → Nat := fun s =>
    listMax ((List.range (sd s).M).map fun mem => (c.task ((sd s).task mem)).level)
  let caseLow := listMax ((List.range T).map low)
  let inTree : Fin n → Bool := fun t =>
    (List.range T).any fun s => (List.range (sd s).M).any fun mem => (sd s).task mem == t
  let cand : List (Fin n) :=
    (List.finRange n).filter fun t => !inTree t && decide ((c.task t).level ≤ caseLow)
  match cand.mapM fun t => rTau (ci, t.val) with
  | none => none
  | some Rs => some ⟨T, sd, low, cand.length, fun i => cand.getD i d, fun i => Rs.getD i 0⟩

/-- **The tree check** (rlm #230). For each tree the decoder built, the
bound `R_m` of each member (root first, then each listed stream's consumer),
or `none`.

The trees of one case are solved together, as `ShapesData.fix` over the
case's core. A case's trees all get `none` when the case has no core, when a
task outside the trees that they charge has no bound in `rTau`, when the
vector does not settle within `horizon ci` in `fuel` rounds, or when a bound
it settles at is 0 (the soundness theorem asks `0 < R_m`): one tree's bound
enters every other's equation on the core, so none of them is shown without
all of them. -/
def treeCheck (cs : Array Case5) (ss : Array StreamFacts) (trees : Array TreeIn)
    (rTau : Nat × Nat → Option Nat) (horizon : Nat → Nat) (fuel : Nat) :
    Array (Option (Array ((Nat × Nat) × Nat))) :=
  trees.mapIdx fun i tr => do
    let ci := tr.1.1
    let k ← cs[ci]?
    let c ← k.f.core?
    if h : tr.1.2 < k.n then
      let mine := treesOnCase trees ci
      let dat ← shapesDataOf ss trees mine c ⟨tr.1.2, h⟩ rTau ci
      let v ← dat.fix c (horizon ci) fuel
      if v.any (fun l => l.any (· == 0)) then none else
      let pos ← mine.idxOf? i
      some ((treeMembers ss tr).zip (v.getD pos [])).toArray
    else none

/-! ## The check's data, checked -/

theorem le_listMax_aux : ∀ (l : List Nat) (a x : Nat), (x ∈ l ∨ x ≤ a) → x ≤ l.foldl max a
  | [], a, x, h => by simpa using h
  | y :: l, a, x, h => by
    simp only [List.foldl_cons]
    refine le_listMax_aux l (max a y) x ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem le_listMax {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ listMax l :=
  le_listMax_aux l 0 x (Or.inl h)

theorem getD_mem_nat : ∀ {l : List Nat} {i : Nat}, i < l.length → l.getD i 0 ∈ l
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: l, i + 1, hi => List.mem_cons_of_mem _ (getD_mem_nat (l := l) (by simp at hi; omega))

theorem exists_getD_fin {n : Nat} {d t : Fin n} : ∀ {l : List (Fin n)}, t ∈ l →
    ∃ i < l.length, l.getD i d = t
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, he⟩ := exists_getD_fin h
      exact ⟨i + 1, by simp; omega, by simpa using he⟩

namespace ShapesData

variable {n : Nat} {dat : ShapesData n} {c : Core n}

/-- At a fixed point, tree `s`'s row has one entry per member. -/
theorem row_of_fixed {v : List (List Nat)} (hv : dat.step c v = v) {s : Nat} (hs : s < dat.T) :
    v.getD s [] = (List.range (dat.sd s).M).map fun mem => dat.rhs c v s mem := by
  have : v.getD s [] = (dat.step c v).getD s [] := by rw [hv]
  rw [this]
  simp [step, hs, List.getD_eq_getElem?_getD]

theorem Rm_mem {v : List (List Nat)} (hv : dat.step c v = v) {s mem : Nat} (hs : s < dat.T)
    (hmem : mem < (dat.sd s).M) : vecRm v s mem ∈ v.getD s [] := by
  have hrow := row_of_fixed hv hs
  have hlen : mem < (v.getD s []).length := by rw [hrow]; simp [hmem]
  unfold vecRm
  exact getD_mem_nat hlen

end ShapesData

/-- **What `treeCheck` checks of its data**, as `Shapes.Checks`. -/
theorem shapesDataOf_checks {n : Nat} {ss : Array StreamFacts} {trees : Array TreeIn} {mine : List Nat}
    {c : Core n} {d : Fin n} {rTau : Nat × Nat → Option Nat} {ci : Nat} {dat : ShapesData n}
    (hdat : shapesDataOf ss trees mine c d rTau ci = some dat) {v : List (List Nat)}
    (hv : dat.step c v = v) (hnz : v.any (fun l => l.any (· == 0)) = false)
    (σ e dl : Nat → Nat → Nat → Nat) (nomT nomS : Nat → Nat → Nat) :
    (dat.toShapes v σ e dl nomT nomS).Checks c := by
  unfold shapesDataOf at hdat
  dsimp only at hdat
  split at hdat
  · exact absurd hdat (by simp)
  · rename_i Rs hRs
    cases Option.some.inj hdat
    refine ⟨fun s _ => c.period_pos _, fun i _ => c.period_pos _, fun s _ mem hmem => ?_,
      fun s hs mem hmem => ?_, fun s hs mem hmem => ?_, fun s hs t hno hl => ?_⟩
    · exact le_listMax (List.mem_map.mpr ⟨mem, List.mem_range.mpr hmem, rfl⟩)
    · have hm := ShapesData.Rm_mem hv hs hmem
      apply Nat.pos_of_ne_zero
      intro h0
      have : v.any (fun l => l.any (· == 0)) = true := by
        rw [List.any_eq_true]
        refine ⟨v.getD s [], ?_, ?_⟩
        · have hlen : s < v.length := by
            have hrow := ShapesData.row_of_fixed hv hs
            apply Classical.byContradiction
            intro hns
            have : v.getD s [] = [] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [this] at hm; exact absurd hm (by simp)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
          exact List.getElem_mem hlen
        · rw [List.any_eq_true]
          exact ⟨_, hm, beq_iff_eq.mpr h0⟩
      rw [hnz] at this; exact absurd this (by simp)
    · exact le_listMax (ShapesData.Rm_mem hv hs hmem)
    · -- `t` is in no tree, so it is a charged task
      refine exists_getD_fin (List.mem_filter.mpr ⟨List.mem_finRange t, ?_⟩)
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨?_, Nat.le_trans hl (le_listMax (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))⟩
      simp only [List.any_eq_false, List.mem_range]
      intro j hj hany
      obtain ⟨mem, hmemR, heq⟩ := List.any_eq_true.mp hany
      exact hno j hj mem (List.mem_range.mp hmemR) (beq_iff_eq.mp heq)

/-! ## What `treeCovered` gives -/

/-- `treeCovered`, read as facts about the tree's case `k`. -/
structure Covered (k : Case5) (ss : Array StreamFacts) (tr : TreeIn) : Prop where
  core : k.f.core?.isSome = true
  inherit : inheritOf k.f = false
  callback : k.toCallback = false
  tc : k.tc = none
  stated : k.stated tr.1.2 = true
  streams : ∀ s ∈ tr.2.toList, ∀ st, ss[s]? = some st →
    st.consumer ≠ tr.1 ∧ st.producer.1 = tr.1.1 ∧ st.consumer.1 = tr.1.1 ∧
      ∃ (hp : st.producer.2 < k.n) (hc : st.consumer.2 < k.n),
        (k.f.task ⟨st.consumer.2, hc⟩).period = (k.f.task ⟨st.producer.2, hp⟩).period
  reaches : ∀ m ∈ treeMembers ss tr, reachesRoot ss tr (ss.size + 1) m = true
  budgeted : ∀ m, k.f.budgeted m = some false
  suspends : ∀ m, k.f.suspends m = some false
  locks : locksOk k.f = true
  tail : k.f.tail = some false
  members : ∀ m ∈ treeMembers ss tr, m.1 = tr.1.1 ∧ m.2 < k.n

theorem covered_of {cs : Array Case5} {ss : Array StreamFacts} {tr : TreeIn} {k : Case5}
    (hk : cs[tr.1.1]? = some k) (h : treeCovered cs ss tr = true) : Covered k ss tr := by
  unfold treeCovered at h
  rw [hk] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcore, hinh⟩, hcb⟩, htc⟩, hst⟩, hstr⟩, hre⟩, hbs⟩, hlk⟩, htl⟩, hmem⟩ := h
  refine ⟨hcore, hinh, hcb, htc, hst, fun s hs st hss => ?_, hre, fun m => (hbs m).1,
    fun m => (hbs m).2, hlk, htl, fun m hm => ?_⟩
  · have := hstr s hs
    rw [hss] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    refine ⟨h1, h2, h3, ?_⟩
    split at h4
    · rename_i hp
      split at h4
      · rename_i hc
        exact ⟨hp, hc, beq_iff_eq.mp h4⟩
      · exact absurd h4 (by simp)
    · exact absurd h4 (by simp)
  · have := hmem m hm
    refine ⟨this.1, ?_⟩
    simpa using this.2

/-! ## Releases a covered tree's members keep -/

theorem mapM_some {α : Type} {f : α → Option Nat} {d : α} :
    ∀ {l : List α} {Rs : List Nat}, l.mapM f = some Rs →
      ∀ i < l.length, f (l.getD i d) = some (Rs.getD i 0)
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: l, Rs, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases i with
    | zero => simpa using hy
    | succ i => simpa using mapM_some hys i (by simp at hi; omega)

theorem mapM_mem {α : Type} {f : α → Option Nat} :
    ∀ {l : List α} {Rs : List Nat}, l.mapM f = some Rs → ∀ x ∈ l, ∃ R, f x = some R
  | [], _, _, x, hx => absurd hx (by simp)
  | y :: l, Rs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨z, hz⟩
    · exact mapM_mem hzs x hx

theorem keptBy_zero_of_part {T J : Nat} {nom rel : Nat → Nat} (h : Part T nom rel) :
    ReleasesBy T J nom rel 0 := ⟨h.apart, h.not_early, fun _ hk => by omega⟩

/-- **Every member of a covered tree keeps the bound-free half of its
releases** at its own period: the root, a timer, keeps all of them, and each
link carries them to its consumer at the producer's period, which is the
consumer's (`part_of_link`). -/
theorem member_part {cs : Array Case5}
    {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    {tr : TreeIn} {ci : Nat} (h : ci < cs.size) (hci : tr.1.1 = ci)
    (hcov : Covered (cs[ci]'h) ss tr) (d : Fin (cs[ci]'h).n) :
    ∀ D mem, (shapeDataOf ss tr d).depth mem ≤ D → mem < (treeMembers ss tr).length →
      Part ((cs[ci]'h).f.task ((shapeDataOf ss tr d).task mem)).period
        ((run ci h).nominal ((shapeDataOf ss tr d).task mem))
        ((run ci h).release ((shapeDataOf ss tr d).task mem)) := by
  have ho : ShapeOk ss tr := ⟨fun s hs st hst => (hcov.streams s hs st hst).1, hcov.reaches⟩
  have hroot : (shapeDataOf ss tr d).task 0 = ⟨tr.1.2, (hcov.members tr.1 List.mem_cons_self).2⟩ := by
    show toFin ((treeMembers ss tr).getD 0 (0, 0)).2 d = _
    rw [treeMembers_zero]; exact toFin_val _ d
  intro D
  induction D with
  | zero =>
    intro mem hD hM
    have hm0 : mem = 0 := by
      apply Classical.byContradiction
      intro hne
      have := (ho.shape_parent (Nat.pos_of_ne_zero hne) hM d).choose_spec.choose_spec.2.2.2.2.2.1
      omega
    subst hm0
    rw [hroot]
    exact Case5.part_of_kept (hk.stated ci h _ (by
      show (cs[ci]'h).stated tr.1.2 = true; exact hcov.stated))
  | succ D ih =>
    intro mem hD hM
    by_cases hm0 : mem = 0
    · subst hm0
      exact ih 0 (by rw [ShapeOk.shape_depth_zero]; omega) hM
    · obtain ⟨s, st, hs, hst, hc, hplt, hpget, hdep, _⟩ :=
        ho.shape_parent (Nat.pos_of_ne_zero hm0) hM d
      have hpart := ih _ (by omega) hplt
      obtain ⟨hsl, _⟩ := parentStream_spec hs
      obtain ⟨_, hp1, hc1, hpm, hcm, hper⟩ := hcov.streams s hsl st hst
      rw [hci] at hp1 hc1
      obtain ⟨σ, e, dl, hl⟩ := link_on_case hk hst h hp1 hc1 hpm hcm
      have htp : (shapeDataOf ss tr d).task ((shapeDataOf ss tr d).parent mem) = ⟨st.producer.2, hpm⟩ := by
        show toFin ((treeMembers ss tr).getD ((shapeDataOf ss tr d).parent mem) (0, 0)).2 d = _
        rw [hpget]; exact toFin_val hpm d
      have htm : (shapeDataOf ss tr d).task mem = ⟨st.consumer.2, hcm⟩ := by
        show toFin ((treeMembers ss tr).getD mem (0, 0)).2 d = _
        rw [← hc]; exact toFin_val hcm d
      rw [htp] at hpart
      rw [htm, hper]
      exact part_of_link hpart hl

/-! ## The executor's rules on a covered tree's case -/

theorem idxOf?_spec {l : List Nat} {a i : Nat} (h : l.idxOf? a = some i) :
    i < l.length ∧ l.getD i 0 = a := by
  obtain ⟨hi, he, _⟩ := List.idxOf?_eq_some_iff.mp h
  refine ⟨hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]
  rfl

theorem mem_zip_getD {l : List (Nat × Nat)} {l' : List Nat} {m : Nat × Nat} {R : Nat}
    (h : (m, R) ∈ l.zip l') : ∃ i < l.length, l.getD i (0, 0) = m ∧ l'.getD i 0 = R := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at he
  have hl : i < l.length := by rw [List.length_zip] at hi; omega
  have hl' : i < l'.length := by rw [List.length_zip] at hi; omega
  refine ⟨i, hl, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact congrArg Prod.fst he
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
    exact congrArg Prod.snd he

theorem core?_spec {n : Nat} {f : CoreFacts n} {c : Core n} (h : f.core? = some c) :
    c.task = f.task ∧ c.inherit = inheritOf f := by
  unfold CoreFacts.core? at h
  split at h
  · cases Option.some.inj h; exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

theorem effectiveTask_none {n : Nat} (f : CoreFacts n) : effectiveTask f none = f := by
  unfold effectiveTask; split <;> simp_all

/-- **The executor's rules on a covered tree's case**: format 13's run model
at cut 0 and horizon 0, where only the tasks of level 0 must keep the
bound-free half of their releases. -/
theorem obeys_of_case {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run) {ci : Nat} (h : ci < cs.size)
    {c : Core (cs[ci]'h).n} (hcore : (cs[ci]'h).f.core? = some c) (htc : (cs[ci]'h).tc = none)
    (hb : ∀ m, (cs[ci]'h).f.budgeted m = some false) (hs : ∀ m, (cs[ci]'h).f.suspends m = some false)
    (hl : locksOk (cs[ci]'h).f = true) (ht : (cs[ci]'h).f.tail = some false)
    (hkept : ∀ i, ((cs[ci]'h).f.task i).level ≤ 0 → (cs[ci]'h).KeptBy (run ci h) i 0) :
    ObeysCutBy c (run ci h) 0 0 := by
  have hct := (core?_spec hcore).1
  have hra := hk.rules ci h 0 0 hkept c (by rw [htc, effectiveTask_none]; exact hct)
  unfold Case5.RunsAtBy at hra
  rw [htc, effectiveTask_none] at hra
  split at hra
  · exact hra.rules hb hs hl ht
  · exact hra.rules hb hs hl ht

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

/-! ## What an answer of `treeCheck` is made of -/

theorem treeCheck_some {cs : Array Case5} {ss : Array StreamFacts} {trees : Array TreeIn}
    {rTau : Nat × Nat → Option Nat} {horizon : Nat → Nat} {fuel i : Nat} {tr : TreeIn}
    (htr : trees[i]? = some tr) {bounds : Array ((Nat × Nat) × Nat)}
    (hans : (treeCheck cs ss trees rTau horizon fuel)[i]? = some (some bounds)) :
    ∃ (h : tr.1.1 < cs.size) (c : Core (cs[tr.1.1]'h).n) (hr : tr.1.2 < (cs[tr.1.1]'h).n)
      (dat : ShapesData (cs[tr.1.1]'h).n) (v : List (List Nat)) (pos : Nat),
      (cs[tr.1.1]'h).f.core? = some c ∧
      shapesDataOf ss trees (treesOnCase trees tr.1.1) c ⟨tr.1.2, hr⟩ rTau tr.1.1 = some dat ∧
      dat.fix c (horizon tr.1.1) fuel = some v ∧
      v.any (fun l => l.any (· == 0)) = false ∧
      (treesOnCase trees tr.1.1).idxOf? i = some pos ∧
      bounds = ((treeMembers ss tr).zip (v.getD pos [])).toArray := by
  rw [treeCheck, Array.getElem?_mapIdx, htr] at hans
  simp only [Option.map_some, Option.some.injEq] at hans
  cases hk : cs[tr.1.1]? with
  | none => simp [hk] at hans
  | some k =>
    have h : tr.1.1 < cs.size := by
      rcases Nat.lt_or_ge tr.1.1 cs.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; exact absurd hk (by simp)
    have hkeq : cs[tr.1.1]'h = k := by
      rw [Array.getElem?_eq_getElem h] at hk; exact Option.some.inj hk
    subst hkeq
    simp only [hk, Option.bind_eq_bind, Option.bind_some] at hans
    cases hc : (cs[tr.1.1]'h).f.core? with
    | none => simp [hc] at hans
    | some c =>
      simp only [hc, Option.bind_some] at hans
      split at hans
      · rename_i hr
        cases hd : shapesDataOf ss trees (treesOnCase trees tr.1.1) c ⟨tr.1.2, hr⟩ rTau tr.1.1 with
        | none => simp [hd] at hans
        | some dat =>
          simp only [hd, Option.bind_some] at hans
          cases hf : dat.fix c (horizon tr.1.1) fuel with
          | none => simp [hf] at hans
          | some v =>
            simp only [hf, Option.bind_some] at hans
            split at hans
            · exact absurd hans (by simp)
            · rename_i hnz
              cases hp : (treesOnCase trees tr.1.1).idxOf? i with
              | none => simp [hp] at hans
              | some pos =>
                simp only [hp, Option.bind_some, Option.some.injEq] at hans
                exact ⟨h, c, hr, dat, v, pos, hc, hd, hf, by simpa using hnz, rfl, hans.symm⟩
      · exact absurd hans (by simp)

theorem shapesDataOf_spec {n : Nat} {ss : Array StreamFacts} {trees : Array TreeIn}
    {mine : List Nat} {c : Core n} {d : Fin n} {rTau : Nat × Nat → Option Nat} {ci : Nat}
    {dat : ShapesData n} (hdat : shapesDataOf ss trees mine c d rTau ci = some dat) :
    dat.T = mine.length ∧
    (∀ s, dat.sd s = shapeDataOf ss ((trees[mine.getD s 0]?).getD ((0, 0), #[])) d) ∧
    (∀ i < dat.S', rTau (ci, (dat.τ i).val) = some (dat.Rτ i)) ∧
    (∀ t : Fin n, (∀ s < dat.T, ∀ mem < (dat.sd s).M, (dat.sd s).task mem ≠ t) →
      (c.task t).level ≤ listMax ((List.range dat.T).map dat.low) → ∃ R, rTau (ci, t.val) = some R) := by
  unfold shapesDataOf at hdat
  dsimp only at hdat
  split at hdat
  · exact absurd hdat (by simp)
  · rename_i Rs hRs
    cases Option.some.inj hdat
    refine ⟨rfl, fun _ => rfl, fun i hi => mapM_some (d := d) hRs i hi, fun t hno hl => ?_⟩
    refine mapM_mem hRs t (List.mem_filter.mpr ⟨List.mem_finRange t, ?_⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨?_, hl⟩
    simp only [List.any_eq_false, List.mem_range]
    intro j hj hany
    obtain ⟨mem, hmemR, heq⟩ := List.any_eq_true.mp hany
    exact hno j hj mem (List.mem_range.mp hmemR) (beq_iff_eq.mp heq)

/-! ## Soundness -/

/-- **Format 21 is sound** (rlm #230). In every run that keeps format 13's
run model (each case's executor rules, the stated releases and each stream's
link: `JointKeeps` with `RulesBy`), when every tree the decoder built is
covered (`treeCovered`) and every task that `rTau` bounds, on a case whose
jobs end when they complete, keeps its releases and is done within its bound (format 13's answer, which the decoder reads
`rTau` from): if `treeCheck` answers a tree with member `m` at `R`, then every
job of `m` is done within `R` of its own release. -/
theorem treeCheck_sound {cs : Array Case5} {ss : Array StreamFacts} {trees : Array TreeIn}
    {rTau : Nat × Nat → Option Nat} {horizon : Nat → Nat} {fuel : Nat} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run)
    (hcov : ∀ (j : Nat) (tr : TreeIn), trees[j]? = some tr → treeCovered cs ss tr = true)
    (hτ : ∀ ci (h : ci < cs.size) (t : Fin (cs[ci]'h).n) (R : Nat),
      (cs[ci]'h).toCallback = false → rTau (ci, t.val) = some R →
      (cs[ci]'h).Kept (run ci h) t ∧
        ∀ j, (run ci h).schedule.completed_by ⟨t, j⟩ ((run ci h).release t j + R))
    {i : Nat} {tr : TreeIn} (htr : trees[i]? = some tr) {bounds : Array ((Nat × Nat) × Nat)}
    (hans : (treeCheck cs ss trees rTau horizon fuel)[i]? = some (some bounds))
    {m : Nat × Nat} {R : Nat} (hmR : (m, R) ∈ bounds.toList) :
    ∃ (h : m.1 < cs.size) (hm : m.2 < (cs[m.1]'h).n), ∀ j,
      (run m.1 h).schedule.completed_by ⟨⟨m.2, hm⟩, j⟩ ((run m.1 h).release ⟨m.2, hm⟩ j + R) := by
  obtain ⟨h, c, hr, dat, v, pos, hcore, hdat, hfix, hnz, hpos, rfl⟩ := treeCheck_some htr hans
  let ci := tr.1.1
  let k := cs[ci]'h
  let d : Fin k.n := ⟨tr.1.2, hr⟩
  let mine := treesOnCase trees ci
  obtain ⟨hT, hsd, hRτ, hcharged⟩ := shapesDataOf_spec hdat
  have hv := dat.fix_fixed c hfix
  have hct := (core?_spec hcore).1
  have hinh := (core?_spec hcore).2
  have hcovk := covered_of (Array.getElem?_eq_getElem h) (hcov i tr htr)
  obtain ⟨hposlt, hposi⟩ := idxOf?_spec hpos
  -- every tree on the case is covered
  have htree : ∀ s < dat.T, ∃ trs, trees[mine.getD s 0]? = some trs ∧ trs.1.1 = ci ∧
      Covered k ss trs ∧ dat.sd s = shapeDataOf ss trs d := by
    intro s hs
    rw [hT] at hs
    have hmem := getD_mem_nat hs
    have hsds := hsd s
    generalize hj : mine.getD s 0 = j at hmem hsds ⊢
    simp only [treesOnCase, List.mem_filter, List.mem_range] at hmem
    obtain ⟨hlt, hany⟩ := hmem
    cases htrs : trees[j]? with
    | none => rw [htrs] at hany; exact absurd hany (by simp)
    | some trs =>
      rw [htrs] at hany
      have hci : trs.1.1 = ci := by simpa using hany
      refine ⟨trs, rfl, hci, ?_, by rw [hsds, htrs]; rfl⟩
      have := hcov _ trs htrs
      have hk' : cs[trs.1.1]? = some k := by rw [hci]; exact Array.getElem?_eq_getElem h
      exact covered_of hk' this
  -- the trees' links, chosen
  have hlinks : ∀ s, ∃ x : (Nat → Nat → Nat) × (Nat → Nat → Nat) × (Nat → Nat → Nat),
      s < dat.T → ((dat.sd s).toShape x.1 x.2.1 x.2.2).Keeps (run ci h) := by
    intro s
    by_cases hs : s < dat.T
    · obtain ⟨trs, _, hci, hcv, hsds⟩ := htree s hs
      have ho : ShapeOk ss trs := ⟨fun s hs st hst => (hcv.streams s hs st hst).1, hcv.reaches⟩
      obtain ⟨σ, e, dl, hks⟩ := shape_keeps hk ho h hcv.callback d fun s' hs' st hst => by
        obtain ⟨_, hp1, hc1, hpm, hcm, _⟩ := hcv.streams s' hs' st hst
        exact ⟨by rw [hp1, hci], by rw [hc1, hci], hpm, hcm⟩
      exact ⟨(σ, e, dl), fun _ => by rw [hsds]; exact hks⟩
    · exact ⟨(fun _ _ => 0, fun _ _ => 0, fun _ _ => 0), fun hs' => absurd hs' hs⟩
  let x := fun s => Classical.choose (hlinks s)
  have hx := fun s => Classical.choose_spec (hlinks s)
  let σs := fun s => (x s).1
  let es := fun s => (x s).2.1
  let ds := fun s => (x s).2.2
  let nomT := fun s => (run ci h).nominal ((dat.sd s).task 0)
  let nomS := fun i => (run ci h).nominal (dat.τ i)
  let sh := dat.toShapes v σs es ds nomT nomS
  -- the run keeps what the shapes need
  have hkeeps : sh.Keeps c (run ci h) := by
    refine ⟨fun s hs => hx s hs, fun s hs => ?_, fun i hi => ?_, fun i hi j => ?_⟩
    · obtain ⟨trs, _, hci, hcv, hsds⟩ := htree s hs
      have hroot : (dat.sd s).task 0 = ⟨trs.1.2, (hcv.members trs.1 List.mem_cons_self).2⟩ := by
        rw [hsds]
        show toFin ((treeMembers ss trs).getD 0 (0, 0)).2 d = _
        rw [treeMembers_zero]; exact toFin_val _ d
      have := hk.stated ci h ⟨trs.1.2, (hcv.members trs.1 List.mem_cons_self).2⟩ hcv.stated
      show Releases (c.task ((dat.sd s).task 0)).period (c.task ((dat.sd s).task 0)).jitter
        ((run ci h).nominal ((dat.sd s).task 0)) ((run ci h).release ((dat.sd s).task 0))
      rw [hroot, hct]
      exact this
    · have := (hτ ci h (dat.τ i) (dat.Rτ i) hcovk.callback (hRτ i hi)).1
      show Releases (c.task (dat.τ i)).period (c.task (dat.τ i)).jitter
        ((run ci h).nominal (dat.τ i)) ((run ci h).release (dat.τ i))
      rw [hct]; exact this
    · exact (hτ ci h (dat.τ i) (dat.Rτ i) hcovk.callback (hRτ i hi)).2 j
  have hchecks := shapesDataOf_checks hdat hv hnz σs es ds nomT nomS
  have heq := dat.eq_of_fixed c hv σs es ds nomT nomS
  -- the executor's rules
  have hobey : ObeysCutBy c (run ci h) 0 0 := by
    refine obeys_of_case hk h hcore hcovk.tc hcovk.budgeted hcovk.suspends hcovk.locks hcovk.tail
      fun t ht => ?_
    by_cases hin : ∃ s < dat.T, ∃ mem < (dat.sd s).M, (dat.sd s).task mem = t
    · obtain ⟨s, hs, mem, hmem, htask⟩ := hin
      obtain ⟨trs, _, hci, hcv, hsds⟩ := htree s hs
      rw [hsds] at hmem htask
      have := member_part hk h hci hcv d _ mem (Nat.le_refl _) hmem
      rw [htask] at this
      exact keptBy_zero_of_part this
    · have hno : ∀ s < dat.T, ∀ mem < (dat.sd s).M, (dat.sd s).task mem ≠ t :=
        fun s hs mem hmem he => hin ⟨s, hs, mem, hmem, he⟩
      obtain ⟨R', hR'⟩ := hcharged t hno (by rw [hct]; omega)
      exact (hτ ci h t R' hcovk.callback hR').1.toBy 0
  -- the member's answer
  obtain ⟨mem, hmemlt, hmget, hRget⟩ := mem_zip_getD hmR
  have hmmem : m ∈ treeMembers ss tr := by rw [← hmget]; exact getD_pair_mem hmemlt
  obtain ⟨hm1, hm2⟩ := hcovk.members m hmmem
  have hposT : pos < sh.T := by show pos < dat.T; rw [hT]; exact hposlt
  have hsdpos : dat.sd pos = shapeDataOf ss tr d := by
    rw [hsd pos]; show shapeDataOf ss ((trees[mine.getD pos 0]?).getD _) d = _; rw [hposi, htr]; rfl
  have hmemM : mem < (sh.ts pos).M := by
    show mem < (dat.sd pos).M; rw [hsdpos]; exact hmemlt
  have hdone := RlmProofs.Rta.Shapes.member_response hobey (by rw [hinh]; exact hcovk.inherit)
    hkeeps hchecks heq hposT hmemM
  have htask : (sh.ts pos).task mem = ⟨m.2, hm2⟩ := by
    show (dat.sd pos).task mem = _
    rw [hsdpos]
    show toFin ((treeMembers ss tr).getD mem (0, 0)).2 d = _
    rw [hmget]; exact toFin_val hm2 d
  have hRm : sh.Rm pos mem = R := hRget
  obtain ⟨m1, m2⟩ := m
  simp only at hm1 hm2 htask ⊢
  subst hm1
  refine ⟨h, hm2, fun j => ?_⟩
  have := hdone j
  rw [htask, hRm] at this
  exact this

/-! ## The bounds of the tasks outside the trees, discharged -/

/-- The releases the decoder answers a case's claims with: the joint ones
when the joint check passes (format 13), else format 6's. -/
def answerRel (cs : Array Case5) (ss : Array StreamFacts) (ci : Nat) : Nat → Bool :=
  if jointOk (views cs) ss then jointRel (views cs) ss ci else systemRel (views cs) ss ci

/-- **A task's bound as the decoder answers it** (rlm #230): its claim's `R`
where its case answers it `bounded` under `answerRel`, the `rTau` format 21
charges a task outside the trees with. -/
def treeRTau (cs : Array Case5) (ss : Array StreamFacts) : Nat × Nat → Option Nat :=
  fun p => (cs[p.1]?).bind fun k => k.bound (answerRel cs ss p.1) p.2

/-- Format 13's run model keeps format 6's. -/
theorem keeps_of_joint {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run) : Keeps cs ss run where
  rules ci h := Case5.rules_of_rulesBy (hk.rules ci h)
  in_order := hk.in_order
  stated := hk.stated
  streams s st _ hst hp hc hpm hcm := hk.streams s st hst hp hc hpm hcm

theorem origin_le {k : Case5} {r : CoreRun k.n} {i : Fin k.n} (h : k.Kept r i) (j : Nat) :
    k.origin.of r i j ≤ r.release i j := by
  unfold Origin.of
  split
  · exact h.not_early j
  · exact Nat.le_refl _

/-- **A task the decoder bounds keeps its releases and is done within its
bound** of its own release, in every run of format 13's model, on a case whose
jobs end when they complete. -/
theorem treeRTau_sound {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run) (hw : StreamsWellFormed cs ss)
    {ci : Nat} (h : ci < cs.size) (t : Fin (cs[ci]'h).n) (R : Nat)
    (hcb : (cs[ci]'h).toCallback = false) (hR : treeRTau cs ss (ci, t.val) = some R) :
    (cs[ci]'h).Kept (run ci h) t ∧
      ∀ j, (run ci h).schedule.completed_by ⟨t, j⟩ ((run ci h).release t j + R) := by
  have hb : (cs[ci]'h).bound (answerRel cs ss ci) t.val = some R := by
    simpa [treeRTau, Array.getElem?_eq_getElem h] using hR
  obtain ⟨hm, hrel, _⟩ := Case5.done_of_bound hb
  have ht : (⟨t.val, hm⟩ : Fin (cs[ci]'h).n) = t := rfl
  -- its releases are among those the answer reads, so they are kept
  have hkept : (cs[ci]'h).Kept (run ci h) t := by
    have hr := hrel t (Nat.le_refl _)
    unfold answerRel at hr
    split at hr
    · rename_i hok
      exact ReleasesBy.releases fun v => keptBy_of hk hw hok
        (late_all hk hw hok (fun ci h => (cs[ci]'h).done_of_bound_by) v) h t hr
    · have hk' := keeps_of_joint hk
      exact kept_of_rel hk' (established_meets hk' _ (Nat.le_refl _)) h t hr
  refine ⟨hkept, fun j => ?_⟩
  -- done within its bound of the release it counts from, which is no later
  have hdone : (cs[ci]'h).Done (run ci h) t j ((cs[ci]'h).origin.of (run ci h) t j + R) := by
    unfold answerRel at hb
    split at hb
    · rename_i hok
      obtain ⟨hm', hd⟩ := joint_sound_rules hk hw hok h hb
      exact hd j
    · obtain ⟨hm', hd⟩ := system_sound (keeps_of_joint hk) h hb
      exact hd j
  rw [done_of_completed hcb] at hdone
  exact completed_mono (by have := origin_le hkept j; omega) hdone

/-- **What format 21's answer means** (rlm #230): in every run that keeps
format 13's model (`JointKeeps` with each case's `RulesBy`) over well-formed
streams, when every tree the decoder built is covered, and the tasks outside
the trees are charged with the bounds the decoder answers them with
(`treeRTau`): every job of a member `treeCheck` answers at `R` is done within
`R` of its own release. -/
theorem treeCheck_system_sound {cs : Array Case5} {ss : Array StreamFacts} {trees : Array TreeIn}
    {horizon : Nat → Nat} {fuel : Nat} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run) (hw : StreamsWellFormed cs ss)
    (hcov : ∀ (j : Nat) (tr : TreeIn), trees[j]? = some tr → treeCovered cs ss tr = true)
    {i : Nat} {tr : TreeIn} (htr : trees[i]? = some tr) {bounds : Array ((Nat × Nat) × Nat)}
    (hans : (treeCheck cs ss trees (treeRTau cs ss) horizon fuel)[i]? = some (some bounds))
    {m : Nat × Nat} {R : Nat} (hmR : (m, R) ∈ bounds.toList) :
    ∃ (h : m.1 < cs.size) (hm : m.2 < (cs[m.1]'h).n), ∀ j,
      (run m.1 h).schedule.completed_by ⟨⟨m.2, hm⟩, j⟩ ((run m.1 h).release ⟨m.2, hm⟩ j + R) :=
  treeCheck_sound hk hcov (fun _ h t R hcb hR => treeRTau_sound hk hw h t R hcb hR) htr hans hmR

/-- **`treeRTau`, each round computed once** (rlm #230): the joint check and
the rounds of streams that hold, tabulated (`jointOkTab`, `holdsTab`), as
`rta-check` runs it. Evaluating `treeRTau` as written takes time exponential
in the streams. -/
def treeRTauTab (cs : Array Case5) (ss : Array StreamFacts) : Nat × Nat → Option Nat :=
  let ok := jointOkTab (views cs) ss
  let tab := holdsTab (views cs) ss
  fun p => (cs[p.1]?).bind fun k =>
    k.bound (if ok then jointRel (views cs) ss p.1
      else relOf (views cs) ss (fun s => tab.getD s false) p.1) p.2

theorem treeRTauTab_eq (cs : Array Case5) (ss : Array StreamFacts) :
    treeRTauTab cs ss = treeRTau cs ss := by
  funext p
  simp only [treeRTauTab, treeRTau, answerRel, jointOkTab_eq, relOf_holdsTab]


end RlmProofs.Check
