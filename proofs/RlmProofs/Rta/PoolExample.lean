import RlmProofs.Rta.Pool

/-!
# Runs of a pool: one that keeps the premises, one that starves

`good`: two workers on CPUs 0 and 1 run two jobs released at 0, each of cost
2 (callback plus hand-off), side by side. Every premise and window bound holds,
the serialised core's bound is 4, and `pool_serialised_sound` applies: the
premises are not vacuous.

`starved`: the shape of Teper et al.'s run of the stock rclcpp
`MultiThreadedExecutor` (IEEE TCAD 43(11), 2024). A job is ready and no worker
takes it, though nothing at `p` or above runs and no section blocks a wake.
The window bounds hold and the serialised bound is 1, yet the job is never
done: work conservation is the premise that excludes it, and without it the
bound fails.
-/

namespace RlmProofs.Rta.Pool.Example

open RlmProofs.Rta RlmProofs.Rta.Pool

def good : PoolRun 2 where
  cpus := [0, 1]
  slot c t :=
    if t < 2 then (if c = 0 then .pool 0 else if c = 1 then .pool 1 else .other) else .other
  release _ := 0
  cost _ := 2
  blocked _ := false

theorem good_execAt (j : Fin 2) (t : Nat) : execAt good j t = if t < 2 then 1 else 0 := by
  rcases j with ⟨_ | _ | k, hk⟩
  · by_cases ht : t < 2 <;> simp [execAt, good, ht]
  · by_cases ht : t < 2 <;> simp [execAt, good, ht]
  · omega

theorem good_exec (j : Fin 2) (t : Nat) : exec good j t = min t 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show exec good j t + execAt good j t = min (t + 1) 2
    rw [ih, good_execAt]
    by_cases ht : t < 2 <;> simp [ht] <;> omega

theorem good_premises : Premises good where
  only_released _ _ _ _ := Nat.zero_le _
  cost_le j t := by rw [good_exec]; exact Nat.min_le_right _ _
  work_conserving t := by
    rintro ⟨j, hj⟩
    have hj : exec good j t < 2 := by
      simp only [pending, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.2
    rw [good_exec] at hj
    have ht : t < 2 := by omega
    left
    simp [runsPool, good, ht]

def gD (L : Nat) : Nat := if L = 0 then 0 else 4
def gN (L : Nat) : Nat := if L = 0 then 0 else 2

theorem good_released (a L : Nat) :
    releasedIn good a L = if a = 0 ∧ 0 < L then [0, 1] else [] := by
  by_cases hc : a = 0 ∧ 0 < L
  · obtain ⟨rfl, hL⟩ := hc
    simp [releasedIn, good, hL, List.finRange]
  · simp only [hc, ↓reduceIte]
    unfold releasedIn
    apply List.filter_eq_nil_iff.mpr
    intro j _ hj
    have hj : a ≤ 0 ∧ 0 < a + L := of_decide_eq_true hj
    omega

theorem good_bounds : Bounds good gD (fun _ => 0) gN 0 where
  demand a L := by
    rw [good_released]
    by_cases hc : a = 0 ∧ 0 < L
    · simp [hc, gD, good, Nat.pos_iff_ne_zero.mp hc.2]
    · simp [hc]
  interference a L := by
    have hne : ∀ c t, good.slot c t ≠ .above := by
      intro c t h
      simp only [good] at h
      split at h <;> (try split at h) <;> (try split at h) <;> cases h
    have : ∀ c, cnt (aboveOn good c) a L = 0 := fun c =>
      cnt_none L fun e _ => by simp [aboveOn, hne]
    rw [sum_zero _ _ fun c _ => this c]
    exact Nat.zero_le _
  runs a L := by
    rw [good_released]
    by_cases hc : a = 0 ∧ 0 < L
    · simp [hc, gN, Nat.pos_iff_ne_zero.mp hc.2]
    · simp [hc]
  wakes a L := by rw [cnt_none L fun _ _ => rfl]; exact Nat.zero_le _

/-- The premises hold of a real run, so `pool_serialised_sound` is not vacuous:
each job is done within the serialised bound 4 of its release. -/
theorem good_sound (j : Fin 2) : Done good j (good.release j + 4) :=
  pool_serialised_sound good good_premises good_bounds (by decide) (by decide) j

def starved : PoolRun 1 where
  cpus := [0]
  slot _ _ := .other
  release _ := 0
  cost _ := 1
  blocked _ := false

theorem starved_exec (t : Nat) : exec starved 0 t = 0 :=
  sumTo_zero fun _ _ => by simp [execAt, starved]

def sD (L : Nat) : Nat := if L = 0 then 0 else 1

theorem starved_bounds : Bounds starved sD (fun _ => 0) sD 0 where
  demand a L := by
    by_cases hc : a = 0 ∧ 0 < L
    · obtain ⟨rfl, hL⟩ := hc
      simp [releasedIn, starved, hL, sD, List.finRange, Nat.pos_iff_ne_zero.mp hL]
    · have : releasedIn starved a L = [] := by
        unfold releasedIn
        apply List.filter_eq_nil_iff.mpr
        intro j _ hj
        have hj : a ≤ 0 ∧ 0 < a + L := of_decide_eq_true hj
        omega
      simp [this]
  interference a L := by
    have : cnt (aboveOn starved 0) a L = 0 := cnt_none L fun _ _ => by simp [aboveOn, starved]
    show (([0] : List Nat).map fun c => cnt (aboveOn starved c) a L).sum ≤ 0
    simp [this]
  runs a L := by
    by_cases hc : a = 0 ∧ 0 < L
    · obtain ⟨rfl, hL⟩ := hc
      simp [releasedIn, starved, hL, sD, List.finRange, Nat.pos_iff_ne_zero.mp hL]
    · have : releasedIn starved a L = [] := by
        unfold releasedIn
        apply List.filter_eq_nil_iff.mpr
        intro j _ hj
        have hj : a ≤ 0 ∧ 0 < a + L := of_decide_eq_true hj
        omega
      simp [this]
  wakes a L := by rw [cnt_none L fun _ _ => rfl]; exact Nat.zero_le _

/-- The serialised bound at 1 is 1. -/
theorem starved_fixed : serialised sD (fun _ => 0) sD 0 1 ≤ 1 := by decide

/-- **Work conservation is needed.** In the starved run the window bounds hold
and the serialised bound is 1, yet the job is never done, and the run breaks
work conservation at 0: the job is pending and no worker, no work at `p` or
above, and no blocked wake accounts for the instant. -/
theorem starved_breaks_premise_and_bound :
    ¬ Premises starved ∧ ∀ t, ¬ Done starved 0 t := by
  refine ⟨fun h => ?_, fun t hd => ?_⟩
  · have hp : ∃ j, pending starved j 0 = true := ⟨0, by
      have := starved_exec 0
      simp only [pending, this]
      decide⟩
    rcases h.work_conserving 0 hp with hrun | ⟨c, hc, ha⟩ | hbl
    · simp [runsPool, starved] at hrun
    · simp [starved] at ha
    · simp [starved] at hbl
  · unfold Done at hd
    rw [starved_exec] at hd
    simp [starved] at hd

end RlmProofs.Rta.Pool.Example
