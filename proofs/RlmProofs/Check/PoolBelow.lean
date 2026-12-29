import RlmProofs.Check.HandlerRun
import RlmProofs.Rta.PoolBelow

/-!
# A bounded answer holds on a core below a pool (ros-contract #208)

Facts whose core is an executor's core with a pool, on one of its CPUs, as
its most urgent task, charged by the pool's carry curve
(`f.core? = some (belowCore c₀ rp fp hok R p ℓ)`), are answered by today's
checks. A `bounded` answer holds of every run of the executor on CPU `p` that
keeps its rules where the CPU is its own and is idle where the pool or a load
above holds it, once the pool is answered `bounded` at `R` by `poolCheck`
(`Rta.Pool.pool_below_check`).

As in `HandlerRun.lean`, rank order on each orderly level is asked of the
executor's own run and carried over, and a level that works in passes keeps
its premise on the extended run.
-/

namespace RlmProofs.Check

open RlmProofs.Rta RlmProofs.Rta.Supply RlmProofs.Rta.Pool

variable {n m : Nat}

/-! ## The facts (format 14) -/

/-- A lock of the core, its takers as tasks of the core with one more task last. -/
def LockFacts.lift (L : LockFacts n) : LockFacts (n + 1) :=
  { protocol := L.protocol, ceiling := L.ceiling,
    takers := L.takers.map fun p => (p.1.castSucc, p.2) }

/-- The top task: level and threshold `ℓ`, cost and period 1, charged by `I`. -/
def topTask (ℓ : Nat) (I : Curve) : Task := ⟨ℓ, 0, ℓ, 1, 1, 0, some I⟩

/-- A slot no task of `s` has. -/
def freshSlot (s : Fin n → Nat) : Nat := (List.finRange n).foldl (fun a m => max a (s m + 1)) 0

/-- **The facts of a core with a top task charged by a curve** (format 14): the
facts `f`, with one more task last, on level `ℓ`, that takes no lock, is not
budgeted, does not suspend, wait or burst, and has a queue of its own. -/
def CoreFacts.withTop (f : CoreFacts n) (ℓ : Nat) (I : Curve) : CoreFacts (n + 1) where
  task := Fin.lastCases (topTask ℓ I) f.task
  budgeted := Fin.lastCases (some false) f.budgeted
  suspends := Fin.lastCases (some false) f.suspends
  waits := Fin.lastCases (some false) f.waits
  bursts := Fin.lastCases (some false) f.bursts
  locks := f.locks
  tail := f.tail
  slot := f.slot.map fun s => Fin.lastCases (freshSlot s) s
  lockFacts := f.lockFacts.map LockFacts.lift
  nested := f.nested

theorem lift_oneLevel (f : CoreFacts n) (ℓ : Nat) (I : Curve) (L : LockFacts n) :
    L.lift.oneLevel (f.withTop ℓ I).task = L.oneLevel f.task := by
  unfold LockFacts.oneLevel LockFacts.lift
  cases L.takers with
  | nil => rfl
  | cons p ps =>
    simp only [CoreFacts.withTop, List.map_cons, List.all_cons, List.all_map, Function.comp_def,
      Fin.lastCases_castSucc]

theorem lift_ceilingIn (f : CoreFacts n) (ℓ : Nat) (I : Curve) (L : LockFacts n) :
    L.lift.ceilingIn (f.withTop ℓ I).task = L.ceilingIn f.task := by
  unfold LockFacts.ceilingIn
  rw [lift_oneLevel]
  rfl

theorem criticalOf_withTop_cast (f : CoreFacts n) (ℓ : Nat) (I : Curve) (m : Fin n) (l : Nat) :
    criticalOf (f.withTop ℓ I) m.castSucc l = criticalOf f m l := by
  have hc : ∀ L : LockFacts n, L.lift.ceilingIn (fun i => Fin.lastCases (topTask ℓ I) f.task i) =
      L.ceilingIn f.task := fun L => lift_ceilingIn f ℓ I L
  unfold criticalOf
  simp only [CoreFacts.withTop, List.filter_map, Function.comp_def, hc, List.flatMap_map]
  congr 2
  funext L
  simp [LockFacts.lift, List.filter_map, Function.comp_def, Fin.castSucc_inj]

theorem foldl_max_zero (l : List Nat) (h : ∀ x ∈ l, x = 0) : l.foldl max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h a (List.mem_cons_self ..), Nat.max_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem criticalOf_withTop_last (f : CoreFacts n) (ℓ : Nat) (I : Curve) (l : Nat) :
    criticalOf (f.withTop ℓ I) (Fin.last n) l = 0 := by
  have h0 : ∀ L : LockFacts n, (L.lift.takers.filter fun p => decide (p.1 = Fin.last n)) = [] :=
    fun L => by
      simp [LockFacts.lift, List.filter_map, Function.comp_def,
        fun a : Fin n => Fin.ne_of_lt (Fin.castSucc_lt_last a)]
  unfold criticalOf
  apply foldl_max_zero
  intro x hx
  simp only [CoreFacts.withTop, List.mem_flatMap, List.filter_map, List.mem_map,
    Function.comp_def] at hx
  obtain ⟨L, ⟨a, _, rfl⟩, q, hq, _⟩ := hx
  rw [h0 a] at hq
  cases hq

theorem inheritOf_withTop (f : CoreFacts n) (ℓ : Nat) (I : Curve) :
    inheritOf (f.withTop ℓ I) = inheritOf f := by
  simp [inheritOf, CoreFacts.withTop, List.any_map, Function.comp_def, LockFacts.lift]
  rfl

/-- **The core of the facts with a top task** is the facts' core extended with
a source of cost and period 1, charged by the curve: `belowCore` for the pool's
instants on a CPU. -/
theorem withTop_core (f : CoreFacts n) {c₀ : Core n} (hc : f.core? = some c₀) (B : Nat → Bool)
    (ℓ : Nat) (I : Curve) :
    (f.withTop ℓ I).core? = some ((extend c₀ (Handler.ofSet B) ℓ).withCurve (Fin.last n) I) := by
  unfold CoreFacts.core? at hc ⊢
  split at hc
  · next hv =>
    cases Option.some.inj hc
    have hv' : (∀ m, 0 < ((f.withTop ℓ I).task m).period) ∧
        ∀ m, ((f.withTop ℓ I).task m).threshold ≤ ((f.withTop ℓ I).task m).level := by
      refine ⟨fun m => ?_, fun m => ?_⟩ <;> induction m using Fin.lastCases <;>
        simp [CoreFacts.withTop, topTask, hv.1 _, hv.2 _]
    split
    · simp only [Option.some.injEq, Core.withCurve, extend]
      congr 1
      · funext i
        induction i using Fin.lastCases with
        | last => simp [CoreFacts.withTop, topTask, Handler.ofSet]
        | cast m =>
          simp [CoreFacts.withTop, Fin.ne_of_lt (Fin.castSucc_lt_last m)]
      · funext i l
        induction i using Fin.lastCases with
        | last => simp [criticalOf_withTop_last]
        | cast m => simp [criticalOf_withTop_cast]
      · exact inheritOf_withTop f ℓ I
    · next h => exact absurd hv' h
  · cases hc

/-- `belowCore`, as the core of facts. -/
theorem withTop_belowCore (f : CoreFacts n) {c₀ : Core n} (hc : f.core? = some c₀) {m : Nat}
    (rp : PoolRun m) (fp : PoolFacts) (hok : fp.ok = true) (R p ℓ : Nat) :
    (f.withTop ℓ (carryCurve fp hok R p)).core? = some (belowCore c₀ rp fp hok R p ℓ) :=
  withTop_core f hc _ ℓ _

/-! ## The answer -/

/-- **`answer`'s `bounded` below a pool**: every job of the executor's task
`i` is done within `R` of the release the claim counts from, on CPU `p`. -/
theorem pool_below_bounded {f : CoreFacts (n + 1)} {rp : PoolRun m} {fp : PoolFacts}
    (hP : Premises rp) (s : Sporadic rp fp)
    (hwake : ∀ a L, cnt rp.blocked a L ≤ (3 * (releasedIn rp a L).length + 1) * fp.wake)
    {Rp : Nat} (hcheck : poolCheck fp Rp = true) (hok : fp.ok = true) {p : Nat} (hp : p ∈ rp.cpus)
    {c₀ : Core n} {ℓ : Nat} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f i.castSucc w o R = .bounded)
    (hcore : f.core? = some (belowCore c₀ rp fp hok Rp p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (belowCore c₀ rp fp hok Rp p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) f.slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨c, hc, _, hall⟩ := answer_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hidle' : ∀ t, (onCpu rp p).At t → r.runs t = none :=
    fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)
  have hlev : ((belowCore c₀ rp fp hok Rp p ℓ).task i.castSucc).level = (c₀.task i).level := by
    simp [belowCore]
  have hrun : RunsCut f (belowCore c₀ rp fp hok Rp p ℓ) (extendRun r (onCpu rp p))
      ((belowCore c₀ rp fp hok Rp p ℓ).task i.castSucc).level :=
    ⟨fun _ _ _ _ => by rw [hlev]; exact pool_below_check hP s hwake hcheck hok hp hrules hidle hbelow,
      fun l hl => extend_in_rank_order hidle' hbelow (hord l hl), hpass⟩
  intro k
  have := hall (extendRun r (onCpu rp p)) hrun k
  rw [of_extend_cast] at this
  have hs := service_emb hidle' ⟨i, k⟩ (o.of r i k + R)
  show r.cost ⟨i, k⟩ ≤ r.schedule.service ⟨i, k⟩ _
  have e : (⟨i.castSucc, k⟩ : Job (n + 1)) = emb ⟨i, k⟩ := rfl
  unfold Schedule.completed_by at this
  rw [e] at this
  simp only [CoreRun.schedule, extendRun_cost_emb] at this
  rw [← hs]
  exact this

end RlmProofs.Check
