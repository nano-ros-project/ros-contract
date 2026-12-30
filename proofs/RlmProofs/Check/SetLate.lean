import RlmProofs.Rta.SetLate

/-!
# The check of a timer armed late (ros-contract #220)

A task key `set_late: {"section": s, "base_jitter": J0}`, read wherever a core
task is read. The task's stated `jitter` must already include the lateness.
The checker computes `L`, the least positive `L` with
`s + Σ (eta(T, J, L) + burst − 1) · C ≤ L` over the more urgent loads with
their stated jitters, and refuses unless `L` exists, `L < period`, and
`jitter ≥ J0 + L`.

* `lateness`: the iteration from `max s 1`, refused (`none`) once it reaches
  the period. A lateness that reaches the period is refused, not capped:
  skipping a tick changes the release pattern.
* `lateness_spec`, `lateness_least`: what it returns is below the period,
  meets the inequality, and is the least positive `L` that does.
* `set_late_sound`: where `setLateOk` holds, in a run keeping the premise
  (`Rta.SetLate.Armed`), the task's releases keep its period and its stated
  jitter.

No new format number: an old binary that ignores the key still uses the
stated jitter, which already includes the lateness, so it stays sound
relative to its premises, and the key only adds a check.
-/

namespace RlmProofs.Check.SetLate

open RlmProofs.Rta RlmProofs.Rta.SetLate

/-- The iteration `L ↦ s + work f L`, stopped once it reaches `P`. -/
def iterate (s P : Nat) (f : List Load) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, L =>
    if P ≤ L then none
    else if s + work f L ≤ L then some L
    else iterate s P f fuel (s + work f L)

/-- **The lateness `L`** of a section of `s` below period `P`, if it is less
than `P`. Each step that does not stop raises `L` by at least 1, so `P`
steps reach the period or a fixed point. -/
def lateness (s P : Nat) (f : List Load) : Option Nat := iterate s P f P (max s 1)

/-- **The check**: every more urgent load has a positive period, the lateness
exists below the period, and the stated jitter covers `J0 + L`. -/
def setLateOk (f : List Load) (period s J0 jitter : Nat) : Bool :=
  f.all (fun x => decide (0 < x.period)) &&
    match lateness s period f with
    | some L => decide (J0 + L ≤ jitter)
    | none => false

theorem iterate_spec {s P : Nat} {f : List Load} :
    ∀ {fuel L₀ L : Nat}, iterate s P f fuel L₀ = some L → L₀ ≤ L ∧ L < P ∧ s + work f L ≤ L
  | 0, _, _, h => by simp [iterate] at h
  | fuel + 1, L₀, L, h => by
    simp only [iterate] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · obtain ⟨h₁, h₂, h₃⟩ := iterate_spec h
        exact ⟨by omega, h₂, h₃⟩

theorem iterate_least {s P : Nat} {f : List Load} {L' : Nat} (hfix : s + work f L' ≤ L') :
    ∀ {fuel L₀ L : Nat}, L₀ ≤ L' → iterate s P f fuel L₀ = some L → L ≤ L'
  | 0, _, _, _, h => by simp [iterate] at h
  | fuel + 1, L₀, L, hle, h => by
    simp only [iterate] at h
    split at h
    · cases h
    · split at h
      · cases h; exact hle
      · exact iterate_least hfix
          (Nat.le_trans (Nat.add_le_add_left (work_mono f hle) s) hfix) h

/-- What `lateness` returns is positive, below the period, and a solution. -/
theorem lateness_spec {s P : Nat} {f : List Load} {L : Nat} (h : lateness s P f = some L) :
    0 < L ∧ L < P ∧ s + work f L ≤ L := by
  obtain ⟨h₁, h₂, h₃⟩ := iterate_spec h
  exact ⟨by omega, h₂, h₃⟩

/-- **It is the least positive solution.** -/
theorem lateness_least {s P : Nat} {f : List Load} {L L' : Nat} (h : lateness s P f = some L)
    (hpos : 0 < L') (hfix : s + work f L' ≤ L') : L ≤ L' :=
  iterate_least hfix (by omega) h

/-- What `setLateOk` certifies: some `L` below the period solves the
inequality, and the stated jitter covers `J0 + L`. -/
theorem setLateOk_spec {f : List Load} {period s J0 jitter : Nat}
    (h : setLateOk f period s J0 jitter = true) :
    ∃ L, 0 < L ∧ L < period ∧ s + work f L ≤ L ∧ J0 + L ≤ jitter := by
  simp only [setLateOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i L hL
    obtain ⟨h₁, h₂, h₃⟩ := lateness_spec hL
    exact ⟨L, h₁, h₂, h₃, of_decide_eq_true h⟩
  · cases h

/-- **Soundness**: where `setLateOk` holds, in a run that keeps the premise,
every release of the task is within its stated jitter of its nominal point. -/
theorem set_late_sound {f : List Load} {period s J0 jitter : Nat}
    (h : setLateOk f period s J0 jitter = true) {u : Urgent f} {nominal release : Nat → Nat}
    (ha : Armed u period J0 s nominal release) : Releases period jitter nominal release := by
  obtain ⟨L, -, -, hL, hJ⟩ := setLateOk_spec h
  exact releases_of_le ha hL hJ

end RlmProofs.Check.SetLate
