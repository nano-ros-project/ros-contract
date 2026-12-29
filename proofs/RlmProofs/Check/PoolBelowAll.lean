import RlmProofs.Check.PoolBelowWithin

/-!
# Every format 5 path below a pool (ros-contract #208)

`pool_below_bounded` carries `answer`'s `bounded` to an executor's own run
below a pool. This file does the same for the other paths a format 5 case is
answered on: the whole core (`answerAll`), the callback's end
(`answerOwnTailRel`, `answerAllOwnTailRel`, `r_ends: "callback"`) and each
task's own tail (`answerTaskTailRel`, `answerAllTaskTailRel`), as
`HandlerRun.lean` does for a tick. Each is stated for any curve `I` that
bounds what the pool and its loads above hold the CPU for (`belowCoreBy`), so
it covers the demand form (`pool_carry_check`) and the callback-by-callback
one (`pool_carry_within_check`) alike.

The facts the checks read are the core's facts with the pool as their top
task; with a tail, the facts the checks judge are the effective ones
(`effectiveTask`), and the top task, which has no tail, commutes with them
(`withTop_effective`). A level that works in passes, or whose callbacks may
burst, keeps its premise on the extended run, as in `HandlerRun.lean`.
-/

namespace RlmProofs.Check

open RlmProofs.Rta RlmProofs.Rta.Supply RlmProofs.Rta.Pool

variable {n m : Nat}

/-! ## The top task has no tail -/

/-- A tail cost of the core, with none for the top task. -/
def liftTail (t : Fin n → Nat) : Fin (n + 1) → Nat := Fin.lastCases 0 t

/-- **The top task commutes with the tail charge**: the facts with the top
task, charged each task's own tail, are the charged facts with the top task. -/
theorem withTop_effective (f : CoreFacts n) (ℓ : Nat) (I : Curve) (tc : Option (Fin n → Nat)) :
    effectiveTask (f.withTop ℓ I) (tc.map liftTail) = (effectiveTask f tc).withTop ℓ I := by
  unfold effectiveTask
  have htail : (f.withTop ℓ I).tail = f.tail := rfl
  rw [htail]
  rcases hx : f.tail with _ | _ | _ <;> rcases tc with _ | t <;> try rfl
  simp only [Option.map_some, CoreFacts.withTaskTail, CoreFacts.withTop]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp [liftTail, topTask]
  | cast j => simp [liftTail]

/-- `TailSplit`'s tail sum, for the lifted tail. -/
theorem liftTail_getD (tc : Option (Fin n → Nat)) :
    (tc.map liftTail).getD (fun _ => 0) = liftTail (tc.getD fun _ => 0) := by
  cases tc with
  | none => funext i; induction i using Fin.lastCases <;> simp [liftTail]
  | some t => rfl

/-! ## `answerOwnTail`, naming the core -/

/-- **`answerOwnTail_progress_cut`, naming the core.** -/
theorem answerOwnTail_progress_core {f : CoreFacts n} {tc : Option (Fin n → Nat)}
    {tl : Option (TailLock n)} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answerOwnTail f tc tl i w o R = .bounded) :
    ∃ c : Core n, (effectiveTask f tc).core? = some c ∧ c.task = (effectiveTask f tc).task ∧
      ∀ r, RunsCut (effectiveTask f tc) c r (c.task i).level → ∀ k,
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) ∨
          (f.task i).cost ≤ r.schedule.service ⟨i, k⟩ (o.of r i k + R) := by
  unfold answerOwnTail at ha
  unfold effectiveTask
  revert ha
  generalize f.tail = x
  intro ha
  have plain : answer f i w o R = .bounded → ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧
      ∀ r, RunsCut f c r (c.task i).level → ∀ k,
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) ∨
          (f.task i).cost ≤ r.schedule.service ⟨i, k⟩ (o.of r i k + R) := fun h => by
    obtain ⟨c, hcore, hc, hall⟩ := answer_sound_core h
    exact ⟨c, hcore, hc, fun r hr k => Or.inl (hall r hr k)⟩
  rcases x with _ | _ | _ <;> rcases tc with _ | t <;> simp only at ha ⊢ <;> try exact plain ha
  split at ha
  · exact answerUpTo_sound_core ha
  · exact absurd ha (by simp)

/-- **`answerOwnTailRel_sound`, naming the core.** -/
theorem answerOwnTailRel_sound_core {f : CoreFacts n} {rel : Fin n → Bool}
    {tc : Option (Fin n → Nat)} {tl : Option (TailLock n)} {i : Fin n} {w : Found} {o : Origin}
    {R : Nat} (ha : answerOwnTailRel f rel tc tl i w o R = .bounded) :
    (∀ m, (f.task m).level ≤ (f.task i).level → rel m = true) ∧
    ∃ c : Core n, (effectiveTask f tc).core? = some c ∧ c.task = (effectiveTask f tc).task ∧
      ∀ r, RunsCut (effectiveTask f tc) c r (c.task i).level →
        ∀ S : TailSplit f (tc.getD fun _ => 0) r, ∀ k, S.callbackDone ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨h, hrel⟩ := withReleases_bounded ha
  obtain ⟨c, hcore, hc, hall⟩ := answerOwnTail_progress_core h
  exact ⟨hrel, c, hcore, hc, fun r hr S k => S.done_of (hall r hr k)⟩

/-! ## Below a pool -/

section Below

variable {rp : PoolRun m} {I : Curve} {p ℓ : Nat}

/-- The executor's job, done in the extended run, is done in its own. -/
theorem completed_of_extend {r : CoreRun n}
    (hidle' : ∀ t, (onCpu rp p).At t → r.runs t = none) {i : Fin n} {k t : Nat}
    (h : (extendRun r (onCpu rp p)).schedule.completed_by ⟨i.castSucc, k⟩ t) :
    r.schedule.completed_by ⟨i, k⟩ t := by
  have hs := service_emb hidle' ⟨i, k⟩ t
  show r.cost ⟨i, k⟩ ≤ r.schedule.service ⟨i, k⟩ _
  have e : (⟨i.castSucc, k⟩ : Job (n + 1)) = emb ⟨i, k⟩ := rfl
  unfold Schedule.completed_by at h
  rw [e] at h
  simp only [CoreRun.schedule, extendRun_cost_emb] at h
  rw [← hs]
  exact h

/-- The extended run keeps the executor's rules below the pool. -/
theorem below_runsCut {f : CoreFacts (n + 1)} (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L) {c₀ : Core n} {i : Fin n}
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) f.slotFn)) :
    RunsCut f (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p))
      ((belowCoreBy c₀ rp I p ℓ).task i.castSucc).level := by
  have hidle' : ∀ t, (onCpu rp p).At t → r.runs t = none :=
    fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)
  have hlev : ((belowCoreBy c₀ rp I p ℓ).task i.castSucc).level = (c₀.task i).level := by
    simp [belowCoreBy]
  exact ⟨fun _ _ _ _ => by rw [hlev]; exact pool_below_curve hI hrules hidle hbelow,
    fun l hl => extend_in_rank_order hidle' hbelow (hord l hl), hpass⟩

/-- **`answerAll`'s `bounded` below a pool**: every job of the executor's task
`i` is done within `R i` of the release the claim counts from. The burst and
pass premises are asked of the extended run. -/
theorem pool_below_bounded_all {f : CoreFacts (n + 1)} (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {i : Fin n} {w : Fin (n + 1) → Found} {o : Origin} {R : Fin (n + 1) → Nat}
    (ha : answerAll f w o R i.castSucc = .bounded)
    (hcore : f.core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hbursts : ∀ l, noneOn f.task f.bursts l = false → calm f l = true →
      RankOrderUnlessBurst (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) (maybeBursts f) l)
    (hburstPasses : ∀ l, noneOn f.task f.bursts l = false → calm f l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (BurstAt (extendRun r (onCpu rp p)) (maybeBursts f)) f.slotFn))
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) f.slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R i.castSucc) := by
  obtain ⟨c, hc, _, hall⟩ := answerAll_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hidle' : ∀ t, (onCpu rp p).At t → r.runs t = none :=
    fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)
  have hrun := below_runsCut hI r hrules hidle hbelow hord hpass
  intro k
  have := hall (extendRun r (onCpu rp p))
    { toRunsCut := hrun, in_bursts := hbursts, in_burst_passes := hburstPasses } k
  rw [of_extend_cast] at this
  exact completed_of_extend hidle' this

/-- **`answerTaskTailRel`'s `bounded` below a pool**: every job of task `i`,
its tail included, is done within `R`, in a run of the charged core. -/
theorem pool_below_task_tail {f : CoreFacts (n + 1)} {rel : Fin (n + 1) → Bool}
    {tc : Option (Fin (n + 1) → Nat)} {tl : Option (TailLock (n + 1))}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answerTaskTailRel f rel tc tl i.castSucc w o R = .bounded)
    (hcore : (effectiveTask f tc).core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly (effectiveTask f tc) l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = true →
      orderly (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) (effectiveTask f tc).slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) :=
  pool_below_bounded_curve hI
    (answerTaskTail_effective (withReleases_bounded ha).1) hcore r hrules hidle hbelow hord hpass

/-- **`answerAllTaskTailRel`'s `bounded` below a pool.** -/
theorem pool_below_task_tail_all {f : CoreFacts (n + 1)} {rel : Fin (n + 1) → Bool}
    {tc : Option (Fin (n + 1) → Nat)} {tl : Option (TailLock (n + 1))}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {i : Fin n} {w : Fin (n + 1) → Found} {o : Origin} {R : Fin (n + 1) → Nat}
    (ha : answerAllTaskTailRel f rel tc tl w o R i.castSucc = .bounded)
    (hcore : (effectiveTask f tc).core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly (effectiveTask f tc) l = true → InRankOrder c₀ r l)
    (hbursts : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = true →
      RankOrderUnlessBurst (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p))
        (maybeBursts (effectiveTask f tc)) l)
    (hburstPasses : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (BurstAt (extendRun r (onCpu rp p)) (maybeBursts (effectiveTask f tc)))
        (effectiveTask f tc).slotFn))
    (hpass : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = true →
      orderly (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) (effectiveTask f tc).slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R i.castSucc) :=
  pool_below_bounded_all hI
    (answerAllTaskTail_effective (withReleases_bounded ha).1) hcore r hrules hidle hbelow hord
    hbursts hburstPasses hpass

/-- **`answerOwnTailRel`'s `bounded` below a pool** (`r_ends: "callback"`):
every callback of task `i` ends within `R` of its release, in the extended
run, for every split of its jobs into callback and tail. -/
theorem pool_below_callback {f : CoreFacts (n + 1)} {rel : Fin (n + 1) → Bool}
    {tc : Option (Fin (n + 1) → Nat)} {tl : Option (TailLock (n + 1))}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answerOwnTailRel f rel tc tl i.castSucc w o R = .bounded)
    (hcore : (effectiveTask f tc).core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly (effectiveTask f tc) l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = true →
      orderly (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) (effectiveTask f tc).slotFn))
    (S : TailSplit f (tc.getD fun _ => 0) (extendRun r (onCpu rp p))) :
    ∀ k, S.callbackDone ⟨i.castSucc, k⟩ (o.of r i k + R) := by
  obtain ⟨_, c, hc, _, hall⟩ := answerOwnTailRel_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hrun := below_runsCut hI r hrules hidle hbelow hord hpass
  intro k
  have := hall (extendRun r (onCpu rp p)) hrun S k
  rwa [of_extend_cast] at this

/-- **`answerAllOwnTailRel`'s `bounded` below a pool**, the check nano-ros's
encoder uses: every callback of task `i` ends within `R i` of its release. -/
theorem pool_below_callback_all {f : CoreFacts (n + 1)} {rel : Fin (n + 1) → Bool}
    {tc : Option (Fin (n + 1) → Nat)} {tl : Option (TailLock (n + 1))}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {i : Fin n} {w : Fin (n + 1) → Found} {o : Origin} {R : Fin (n + 1) → Nat}
    (ha : answerAllOwnTailRel f rel tc tl w o R i.castSucc = .bounded)
    (hcore : (effectiveTask f tc).core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly (effectiveTask f tc) l = true → InRankOrder c₀ r l)
    (hbursts : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = true →
      RankOrderUnlessBurst (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p))
        (maybeBursts (effectiveTask f tc)) l)
    (hburstPasses : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (BurstAt (extendRun r (onCpu rp p)) (maybeBursts (effectiveTask f tc)))
        (effectiveTask f tc).slotFn))
    (hpass : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = true →
      orderly (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) (effectiveTask f tc).slotFn))
    (S : TailSplit f (tc.getD fun _ => 0) (extendRun r (onCpu rp p))) :
    ∀ k, S.callbackDone ⟨i.castSucc, k⟩ (o.of r i k + R i.castSucc) := by
  obtain ⟨_, c, hc, _, hall⟩ := answerAllOwnTailRel_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hrun := below_runsCut hI r hrules hidle hbelow hord hpass
  intro k
  have := hall (extendRun r (onCpu rp p))
    { toRunsCut := hrun, in_bursts := hbursts, in_burst_passes := hburstPasses } S k
  rwa [of_extend_cast] at this

end Below

end RlmProofs.Check
