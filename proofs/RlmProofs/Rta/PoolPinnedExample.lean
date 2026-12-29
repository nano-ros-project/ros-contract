import RlmProofs.Rta.PoolPinned
import RlmProofs.Rta.PoolSporadicExample

/-!
# A pinned pool: the run of `PoolSporadicExample`

Callback 0's job runs on CPU 0 in `[0, 2)`; callback 1's job waits for the
load on CPU 1 at 0, then runs there in `[1, 3)`. Each job stays on one CPU,
keeps it busy until done, and no CPU is ever free while a job waits to
start, so the run is a pinned pool with take bound 0. `pinned_cpu` then
bounds what CPU 1 runs at the pool's priority or above in any window.
-/

namespace RlmProofs.Rta.Pool.PinnedExample

open RlmProofs.Rta RlmProofs.Rta.Pool RlmProofs.Rta.Pool.SporadicExample

theorem slot_pool {c t : Nat} {j : Fin 2} (h : run.slot c t = .pool j) :
    (j = 0 ∧ c = 0 ∧ t < 2) ∨ (j = 1 ∧ c = 1 ∧ 1 ≤ t ∧ t < 3) := by
  simp only [run] at h
  by_cases h1 : c = 0 ∧ t < 2
  · simp only [h1] at h
    cases h
    exact Or.inl ⟨rfl, h1⟩
  · simp only [h1] at h
    by_cases h2 : c = 1 ∧ t = 0
    · simp only [h2] at h; cases h
    · simp only [h2] at h
      by_cases h3 : c = 1 ∧ 1 ≤ t ∧ t < 3
      · simp only [h3] at h
        cases h
        exact Or.inr ⟨rfl, h3⟩
      · simp only [h3] at h; cases h

theorem not_other {c t : Nat} (hc : c = 0 ∨ c = 1) (ht : t < 2 ∨ (c = 1 ∧ t < 3)) : run.slot c t ≠ .other := by
  intro h
  simp only [run] at h
  rcases hc with rfl | rfl
  · have : 0 = 0 ∧ t < 2 := ⟨rfl, by omega⟩
    simp [this] at h
  · by_cases h0 : t = 0
    · simp [h0] at h
    · have : 1 ≤ t ∧ t < 3 := by omega
      simp [h0, this] at h

/-- **The run is a pinned pool** with take bound 0. -/
theorem pinned : Pinned run 0 where
  one_cpu j c c' t t' h h' := by
    rcases slot_pool h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      rcases slot_pool h' with ⟨hj, rfl, _⟩ | ⟨hj, rfl, _⟩ <;> first | rfl | cases hj
  keeps j c t' t ht h hlt := by
    rcases slot_pool h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · have := exec0 t
      have : run.cost 0 = 2 := rfl
      exact not_other (Or.inl rfl) (Or.inl (by omega))
    · have := exec1 t
      have : run.cost 1 = 2 := rfl
      exact not_other (Or.inr rfl) (Or.inr ⟨rfl, by omega⟩)
  takes c hc t j hfree _ h0 _ := by
    exfalso
    have hc : c = 0 ∨ c = 1 := by simpa [run] using hc
    match j, h0 with
    | 0, h0 =>
      rw [exec0] at h0
      exact not_other hc (Or.inl (by omega)) hfree
    | 1, h0 =>
      rw [exec1] at h0
      rcases hc with rfl | rfl
      · exact not_other (Or.inl rfl) (Or.inl (by omega)) hfree
      · exact not_other (Or.inr rfl) (Or.inr ⟨rfl, by omega⟩) hfree

/-- **What CPU 1 runs at the pool's priority or above** in any window of
length `L`: at most the load's charge plus the pool's demand. -/
theorem cpu1_bound (a L : Nat) : cnt (busyOn run 1) a L ≤ pinnedCharge facts 0 1 L :=
  pinned_cpu premises sporadic pinned (fun q => q.elim0) (by decide) a L

/-- In a window of 3 that is 5: the load's 1 and the two jobs' 2 each. -/
example : pinnedCharge facts 0 1 3 = 5 := by decide

end RlmProofs.Rta.Pool.PinnedExample
