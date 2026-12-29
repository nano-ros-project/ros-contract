import RlmProofs.Keys.Rates
import RlmProofs.Monitor.Gap
import RlmProofs.Monitor.Outage

/-!
# The `min_rate` monitor

`min_rate` (4.3, `Keys.MinRatePub`, `Keys.MinRateSub`) bounds every gap
between one endpoint's events once they flow: no gap accrues more than its
window `1/f + tol`. nano-ros's rule (`check_rate`, `stamp_publishes`) stamps
each publish at the end of the dispatch that made it, judges the gap a
publish closes when it stamps it, and the open gap at each check: the
`GapMonitor` of `Monitor/Gap.lean` over the publisher's publishes.

* **complete up to the detection delay** (`minRatePub_reported`): with every
  mode accruing, a run that violates `min_rate` with its window raised to
  `κ + Dref + P` is reported before the end of the judged prefix;
* **sound up to the stamp lag and clock error** (`minRatePub_report_gap`): a
  report names a publish with no publish after it up to the last `κ`, and a
  reference span past the bound less the clock error.

A monitor that opens after the first publish has no instant to judge a gap
from until its first stamp; the stamping premise (`GapMonitor.Stamps`) asks
that every publish is stamped, so that start-up case is outside it. The same
two theorems hold of a subscriber's takes, per instance
(`minRateSub_reported`).
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- **C1 for `min_rate` on a publisher, complete up to the detection
delay.** -/
theorem minRatePub_reported {σ : Trace} {tl : ModeTimeline} {expected : ModeName → Bool}
    (hall : ∀ M, expected M = true) {N : NodeName} {E : EndpointName} {m : GapMonitor} {k : Clock}
    {ρ den g P κ Dref h : Nat} (hden : 0 < den) (hk : k.Drift ρ den g) (hw : m.Wakes P)
    (hs : m.Stamps (PubAt σ N E) κ) (hD : den * (m.bound + 1 + g) ≤ (den - ρ) * Dref)
    (hv : ¬ MinRatePub σ tl expected N E (κ + Dref + P) h) :
    ∃ w, m.Reports k w ∧ w < h + 1 := by
  have acc := fun x y => accruedFrom_all hall tl.changes tl.initial x y
  unfold MinRatePub GapsBounded at hv
  simp only [ModeTimeline.accrued, acc, Classical.not_forall] at hv
  obtain ⟨(x : Nat), (y : Nat), (hxh : x ≤ h), hx, (hxy : x ≤ y), hend, hsil,
    (hlong : ¬ y - x ≤ κ + Dref + P)⟩ := hv
  obtain ⟨w, hr, _, hw₂⟩ := gap_reported hden hk hw hs hD hx
    (fun x' hx' hx'' => hsil x' hx'
      (gap_inside hlong (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hx'')))
  exact ⟨w, hr, gap_before hlong hend.1 (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hw₂)⟩

/-- **C1 for `min_rate` on a publisher, sound up to the stamp lag and clock
error.** -/
theorem minRatePub_report_gap {σ : Trace} {N : NodeName} {E : EndpointName} {m : GapMonitor}
    {k : Clock} {ρ den g κ : Nat} (hden : 0 < den) (hk : k.Drift ρ den g)
    (hs : m.Stamps (PubAt σ N E) κ) {w : Nat} (hr : m.Reports k w) :
    ∃ s, PubAt σ N E s ∧ s < w ∧ Silent (PubAt σ N E) s (w - κ) ∧
      den * m.bound < (den + ρ) * (w - s) + den * g :=
  report_gap hden hk hs hr

/-- **C1 for `min_rate` on a subscriber, complete up to the detection
delay**, one monitor per instance. -/
theorem minRateSub_reported {σ : Trace} {tl : ModeTimeline} {expected : ModeName → Bool}
    (hall : ∀ M, expected M = true) {N : NodeName} {E : EndpointName} {mon : Nat → GapMonitor}
    {k : Clock} {ρ den g P κ Dref h : Nat} (hden : 0 < den) (hk : k.Drift ρ den g)
    (hw : ∀ i, (mon i).Wakes P) (hs : ∀ i, (mon i).Stamps (TakeAt σ N E i) κ)
    (hD : ∀ i, den * ((mon i).bound + 1 + g) ≤ (den - ρ) * Dref)
    (hv : ¬ MinRateSub σ tl expected N E (κ + Dref + P) h) :
    ∃ i w, (mon i).Reports k w ∧ w < h + 1 := by
  have acc := fun x y => accruedFrom_all hall tl.changes tl.initial x y
  unfold MinRateSub GapsBounded at hv
  simp only [ModeTimeline.accrued, acc, Classical.not_forall] at hv
  obtain ⟨i, (x : Nat), (y : Nat), (hxh : x ≤ h), hx, (hxy : x ≤ y), hend, hsil,
    (hlong : ¬ y - x ≤ κ + Dref + P)⟩ := hv
  obtain ⟨w, hr, _, hw₂⟩ := gap_reported hden hk (hw i) (hs i) (hD i) hx
    (fun x' hx' hx'' => hsil x' hx'
      (gap_inside hlong (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hx'')))
  exact ⟨i, w, hr, gap_before hlong hend.1 (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hw₂)⟩

end RlmProofs.Monitor
