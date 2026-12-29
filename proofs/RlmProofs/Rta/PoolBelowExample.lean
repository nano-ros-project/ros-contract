import RlmProofs.Rta.PoolBelow
import RlmProofs.Rta.PoolSporadicExample

/-!
# A core below a pool, not vacuous

The pool of `PoolSporadicExample` holds CPU 0 in `[0, 2)` and is answered
`bounded` at 5. An executor's one task on CPU 0, of cost 1 and period 4,
releases job `k` at `4k`. Job 0 waits out the pool and runs at 2; every later
job runs at its release. The run keeps the executor's rules where the CPU is
its own and is idle where the pool holds it, so `pool_below_check` applies:
extended with the pool as a top task charged by `carryCharge facts 5 0`, it
keeps every rule.
-/

namespace RlmProofs.Rta.Pool.BelowExample

open RlmProofs.Rta RlmProofs.Rta.Supply RlmProofs.Rta.Pool
open RlmProofs.Rta.Pool.SporadicExample (run facts premises sporadic wakes check_five)

/-- One task on level 1, cost 1, period 4. -/
def core : Core 1 where
  task _ := ⟨1, 0, 1, 1, 4, 0, none⟩
  period_pos _ := by decide
  threshold_le _ := by decide

/-- Job `k` runs at `t`: job 0 at 2, job `k > 0` at `4k`. -/
def RunsAt (k t : Nat) : Prop := (k = 0 ∧ t = 2) ∨ (0 < k ∧ t = 4 * k)

def exec : CoreRun 1 where
  nominal _ k := 4 * k
  release _ k := 4 * k
  cost _ := 1
  runs t := if t = 2 ∨ (4 ≤ t ∧ t % 4 = 0) then some ⟨0, t / 4⟩ else none

theorem busy0 (t : Nat) : busyOn run 0 t = true ↔ t < 2 := by
  simp only [busyOn, run, decide_eq_true_eq]
  split <;> simp_all

theorem exec_runs (k t : Nat) : exec.runs t = some ⟨0, k⟩ ↔ RunsAt k t := by
  simp only [exec, RunsAt]
  split
  · simp only [Option.some.injEq, Job.mk.injEq, true_and]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem exec_service (k t : Nat) :
    exec.schedule.service ⟨0, k⟩ t = if (k = 0 ∧ 2 < t) ∨ (0 < k ∧ 4 * k < t) then 1 else 0 := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    simp only [exec_runs, RunsAt]
    (repeat' split) <;> omega

theorem exec_pending : ∀ (j : Job 1) t, exec.pending j t →
    4 * j.index ≤ t ∧ ((j.index = 0 ∧ t ≤ 2) ∨ (0 < j.index ∧ t = 4 * j.index)) := by
  rintro ⟨i, k⟩ t ⟨h₁, h₂⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  unfold Schedule.completed_by at h₂
  rw [exec_service] at h₂
  simp only [exec, CoreRun.schedule] at h₁ h₂ ⊢
  split at h₂ <;> omega

theorem exec_index : ∀ (j : Job 1) t, exec.runs t = some j → RunsAt j.index t := by
  rintro ⟨i, k⟩ t h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (exec_runs k t).mp h

/-- The executor's rules, idle allowed where the pool holds CPU 0. -/
theorem exec_obeys : ObeysCutExcept core exec 1 fun t => busyOn run 0 t = true := by
  have huniq : ∀ (j j' : Job 1), j.index = j'.index → j = j' := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    obtain rfl : i = i' := Subsingleton.elim _ _
    simp_all
  refine ⟨fun _ _ => ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩, fun _ k => ?_, fun _ => Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, frozen_unelevated (fun _ _ => rfl), ?_,
    curve_work_none_cut fun _ => rfl⟩
  · simp only [exec, core]; omega
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · simp only [exec]; omega
  · rintro ⟨i, k⟩ t h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := exec_index _ _ h
    dsimp only at this
    refine ⟨by simp only [exec, RunsAt] at this ⊢; omega, fun hc => ?_⟩
    unfold Schedule.completed_by at hc
    rw [exec_service] at hc
    simp only [exec, CoreRun.schedule, RunsAt] at hc this
    split at hc <;> omega
  · rintro ⟨i, k⟩ t hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hr := exec_pending _ t hp
    dsimp only at hr
    by_cases ht : RunsAt k t
    · exact Or.inl (by rw [(exec_runs k t).mpr ht]; simp)
    · refine Or.inr ((busy0 t).mpr ?_)
      simp only [RunsAt] at ht
      omega
  · intro _ _ _ _ _ _
    simp [core]
  · intro _ _ _ _ _ _
    simp [core, held, exec]
  · intro j j' t h hne _ hp
    have h₁ := exec_index j' t h
    have h₂ := exec_pending j t hp
    refine absurd (huniq j j' ?_) hne
    simp only [RunsAt] at h₁
    omega
  · intro x l u v hl hr _
    simp only [core] at hl
    refine Nat.le_trans (service_le_of_not_runs fun w h₁ h₂ hw => ?_) (Nat.le_add_right _ _)
    have := hr w h₁ h₂ hw
    simp [held, exec, core] at this
    omega

theorem facts_ok : facts.ok = true := by decide

/-- **The bridge applies**: the executor's run, extended with the pool on CPU 0
as a top task on level 0 charged by the pool's carry curve, keeps every rule. -/
theorem below_obeys :
    ObeysCut (belowCore core run facts facts_ok 5 0 0) (extendRun exec (onCpu run 0)) 1 :=
  pool_below_check premises sporadic wakes check_five facts_ok (by decide) exec_obeys
    (fun t ht => by
      have := (busy0 t).mp ht
      simp only [exec]
      split
      · omega
      · rfl)
    fun j t => by simp [held, exec, core]

end RlmProofs.Rta.Pool.BelowExample
