import RlmProofs.Check.SetLate

/-!
# Timers armed late: the controls, and a run that keeps the premise

The three controls of ros-contract #220. One more urgent load, cost 2 every
10 with no jitter, above a timer whose section reads the clock and arms it.

* `certified`: a section of 3 below period 20 is late by `L = 5`
  (`3 + 1 · 2 = 5`), and a stated jitter of 6 covers `J0 + L` with `J0 = 1`.
* `one_more_refused`: its twin with a section of 4 and the same jitter is late
  by 6 (`4 + 1 · 2 = 6`), and `1 + 6 > 6`.
* `period_refused`: below period 5 the lateness of 5 reaches the period.

`premises_hold`: a timer of period 10 whose section of 1 runs at each
nominal release, with nothing more urgent, keeps `Armed`, so the soundness
theorem is not vacuous.
-/

namespace RlmProofs.Check.SetLateExample

open RlmProofs.Rta RlmProofs.Rta.SetLate RlmProofs.Check.SetLate

/-- The more urgent load: cost 2 every 10. -/
def above : List Load := [⟨2, 10, 0, 1⟩]

theorem lateness_five : lateness 3 20 above = some 5 := by decide

/-- Certified: section 3, `J0 = 1`, stated jitter 6. -/
theorem certified : setLateOk above 20 3 1 6 = true := by decide

/-- Refused: section 4, the same jitter. -/
theorem one_more_refused : setLateOk above 20 4 1 6 = false := by decide

theorem lateness_six : lateness 4 20 above = some 6 := by decide

/-- Refused: the lateness reaches the period. -/
theorem period_refused : setLateOk above 5 3 1 10 = false := by decide

theorem lateness_none : lateness 3 5 above = none := by decide

/-! ## The premise can hold -/

/-- Nothing more urgent. -/
def none : Urgent [] where
  slot t := if t % 10 = 0 then .sec (t / 10) else .rest
  release q _ := q.elim0
  arrive q := q.elim0
  cost q _ := q.elim0
  cost_le q := q.elim0
  released _ q := q.elim0
  runs_le q := q.elim0
  first q := q.elim0

theorem secOf_at (k e : Nat) : secOf none k (10 * k + e) = decide (e = 0) := by
  unfold secOf none
  by_cases hm : (10 * k + e) % 10 = 0
  · simp only [hm, ↓reduceIte, Slot.sec.injEq]
    by_cases he : e = 0
    · rw [decide_eq_true (by omega), decide_eq_true he]
    · rw [decide_eq_false (by omega), decide_eq_false he]
  · have he : ¬ e = 0 := by omega
    simp only [hm, ↓reduceIte, decide_eq_false he]
    exact decide_eq_false (by simp)

/-- **Release `k` at `10 k + 1`**, armed by its section at `10 k`. -/
def armed : Armed none 10 0 1 (fun k => 10 * k) (fun k => 10 * k + 1) where
  start k := 10 * k
  apart k := by omega
  not_early k := by omega
  start_by k := by omega
  only_urgent k t h₁ h₂ := by
    left
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h₁
    rw [Nat.add_sub_cancel_left] at h₂
    cases e with
    | zero => rw [secOf_at]; rfl
    | succ e =>
      exfalso
      have : 1 ≤ cnt (secOf none k) (10 * k) (e + 1) := by
        have hp := cnt_prefix (secOf none k) (10 * k) (show 1 ≤ e + 1 by omega)
        have h1 : cnt (secOf none k) (10 * k) 1 = 1 := by
          show sumTo _ 0 + (secOf none k (10 * k + 0)).toNat = 1
          rw [secOf_at]; rfl
        omega
      omega
  armed k t h₁ h₂ := by
    have := cnt_le_length (secOf none k) (10 * k) (t - 10 * k)
    omega

/-- **Not vacuous**: the run keeps the premise, and the check's bound holds. -/
theorem premises_hold : Releases 10 1 (fun k => 10 * k) (fun k => 10 * k + 1) :=
  set_late_sound (f := []) (s := 1) (J0 := 0) (by decide) armed

end RlmProofs.Check.SetLateExample
