import RlmProofs.Keys.Gaps
import RlmProofs.Monitor.Clock

/-!
# A gap monitor over any stream of events

A monitor that watches the gaps between the events of one stream (a
publisher's publishes, one instance's takes) the way nano-ros's rate rule
does: it **stamps** each event some time after it happens (nano-ros stamps a
publish at the end of the dispatch that made it), and **reports** at an
instant `w`, either a check or a stamp, when its clock shows more than its
bound since the last stamp before `w`. A report at a stamp is the gap that
stamp closes; a report at a check is the gap still open.

Two theorems over the events `P` and `Keys.Silent`, the gap notion of
`Keys/Gaps.lean`:

* **complete up to a detection delay** (`gap_reported`): from an event `s`,
  when no event follows up to `s + κ + Dref + P`, the monitor reports at a
  check in `[s + κ + Dref, s + κ + Dref + P]`;
* **sound up to the stamp lag and clock error** (`report_gap`): a report at
  `w` names an event `s` with no event strictly between `s` and `w - κ`, and
  `den·B < (den + ρ)·(w - s) + den·g`.

The stamp lag enters both: a gap stamped late at its start and early at its
end reads short, and one stamped early at its start and late at its end
reads long (`Example.lagged_stamp_reports_compliant_gap`).
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- A gap monitor: when it checks, when it stamps an event, and its bound. -/
structure GapMonitor where
  wake : Nat → Bool
  stamp : Nat → Bool
  bound : Nat

/-- **The monitor reports at `w`**, a check or a stamp: its clock shows more
than its bound since the last stamp before `w`. -/
def GapMonitor.Reports (m : GapMonitor) (k : Clock) (w : Nat) : Prop :=
  (m.wake w = true ∨ m.stamp w = true) ∧
  ∃ z, z < w ∧ m.stamp z = true ∧ (∀ z', z' < w → z < z' → m.stamp z' = false) ∧
    m.bound < k.read w - k.read z

instance GapMonitor.decReports (m : GapMonitor) (k : Clock) (w : Nat) : Decidable (m.Reports k w) := by
  unfold GapMonitor.Reports; exact inferInstance

/-- **The monitor checks within `P`** of any instant. -/
def GapMonitor.Wakes (m : GapMonitor) (P : Nat) : Prop :=
  ∀ t, ∃ w, m.wake w = true ∧ t ≤ w ∧ w ≤ t + P

/-- **Stamps are the events, each within `κ`.** -/
structure GapMonitor.Stamps (m : GapMonitor) (E : Nat → Prop) (κ : Nat) : Prop where
  stamped : ∀ x, E x → ∃ z, m.stamp z = true ∧ x ≤ z ∧ z ≤ x + κ
  genuine : ∀ z, m.stamp z = true → ∃ x, E x ∧ x ≤ z ∧ z ≤ x + κ

/-- The largest instant up to `n` at which `p` holds, when one does. -/
theorem exists_greatest_le (p : Nat → Prop) :
    ∀ n, (∃ x, x ≤ n ∧ p x) → ∃ x, x ≤ n ∧ p x ∧ ∀ y, y ≤ n → p y → y ≤ x := by
  intro n
  induction n with
  | zero =>
    rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, hp, fun y hy _ => by omega⟩
  | succ n ih =>
    intro h
    by_cases hn : p (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, hn, fun y hy _ => hy⟩
    · obtain ⟨x, hx, hp⟩ := h
      have hx' : x ≤ n := by
        rcases Nat.lt_or_ge n x with h' | h'
        · have : x = n + 1 := by omega
          subst this; exact absurd hp hn
        · exact h'
      obtain ⟨z, hz, hpz, hmax⟩ := ih ⟨x, hx', hp⟩
      refine ⟨z, by omega, hpz, fun y hy hpy => ?_⟩
      rcases Nat.lt_or_ge n y with h' | h'
      · have : y = n + 1 := by omega
        subst this; exact absurd hpy hn
      · exact hmax y h' hpy

/-! ## Complete up to the detection delay -/

/-- **A quiet stretch after an event is reported.** `Dref` is a reference
span over which the clock is sure to show more than the bound:
`den·(B + 1 + g) ≤ (den - ρ)·Dref` (`slack_sound` gives one). -/
theorem gap_reported {E : Nat → Prop} {m : GapMonitor} {k : Clock} {ρ den g P κ Dref : Nat}
    (hden : 0 < den) (hk : k.Drift ρ den g) (hw : m.Wakes P) (hs : m.Stamps E κ)
    (hD : den * (m.bound + 1 + g) ≤ (den - ρ) * Dref) {s : Nat} (hes : E s)
    (quiet : ∀ x, s < x → x ≤ s + κ + Dref + P → ¬ E x) :
    ∃ w, m.Reports k w ∧ s + κ + Dref ≤ w ∧ w ≤ s + κ + Dref + P := by
  have hDpos : 0 < Dref := by
    rcases Nat.eq_zero_or_pos Dref with h | h
    · subst h
      have : 0 < den * (m.bound + 1 + g) := Nat.mul_pos hden (by omega)
      simp at hD
      omega
    · exact h
  obtain ⟨w, hwk, hw₁, hw₂⟩ := hw (s + κ + Dref)
  obtain ⟨z₀, hz₀, hz₀s, _⟩ := hs.stamped s hes
  obtain ⟨z, hz, hzst, hmax⟩ :=
    exists_greatest_le (fun z => z < w ∧ m.stamp z = true) w ⟨z₀, by omega, by omega, hz₀⟩
  obtain ⟨x, hx, hxz, hzx⟩ := hs.genuine z hzst.2
  have hxs : x ≤ s := by
    rcases Nat.lt_or_ge s x with h | h
    · exact absurd hx (quiet x h (by omega))
    · exact h
  refine ⟨w, ⟨.inl hwk, z, hzst.1, hzst.2, fun z' hz'w hzz' => ?_, ?_⟩, hw₁, hw₂⟩
  · cases hc : m.stamp z'
    · rfl
    · have := hmax z' (by omega) ⟨hz'w, hc⟩
      omega
  · have hslow := hk.slow (show z ≤ w by omega)
    have h₂ : (den - ρ) * Dref ≤ (den - ρ) * (w - z) := Nat.mul_le_mul_left _ (by omega)
    have h₃ : den * (m.bound + 1 + g) ≤ den * (k.read w - k.read z + g) :=
      Nat.le_trans hD (Nat.le_trans h₂ hslow)
    have := Nat.le_of_mul_le_mul_left h₃ hden
    omega

/-! ## Sound up to the stamp lag and clock error -/

/-- **A report names a gap.** A report at `w` names an event `s` with no
event strictly between `s` and `w - κ`, whose reference length to `w`
exceeds the bound less the clock error. -/
theorem report_gap {E : Nat → Prop} {m : GapMonitor} {k : Clock} {ρ den g κ : Nat}
    (hden : 0 < den) (hk : k.Drift ρ den g) (hs : m.Stamps E κ) {w : Nat} (hr : m.Reports k w) :
    ∃ s, E s ∧ s < w ∧ Silent E s (w - κ) ∧ den * m.bound < (den + ρ) * (w - s) + den * g := by
  obtain ⟨_, z, hzw, hzst, hnone, hB⟩ := hr
  obtain ⟨x₀, hx₀, hx₀z, _⟩ := hs.genuine z hzst
  obtain ⟨s, hsz, hes, hsmax⟩ := exists_greatest_le E z ⟨x₀, hx₀z, hx₀⟩
  refine ⟨s, hes, by omega, ?_, ?_⟩
  · intro (x : Nat) (hsx : s < x) (hxw : x < w - κ) hx
    obtain ⟨z', hz', hxz', hz'x⟩ := hs.stamped x hx
    by_cases hxz : x ≤ z
    · have := hsmax x hxz hx; omega
    · have := hnone z' (by omega) (by omega)
      rw [hz'] at this
      exact absurd this (by decide)
  · have hfast := hk.fast (show z ≤ w by omega)
    have h₁ : den * m.bound < den * (k.read w - k.read z) :=
      Nat.mul_lt_mul_of_pos_left hB hden
    have h₂ : (den + ρ) * (w - z) ≤ (den + ρ) * (w - s) := Nat.mul_le_mul_left _ (by omega)
    omega

end RlmProofs.Monitor
