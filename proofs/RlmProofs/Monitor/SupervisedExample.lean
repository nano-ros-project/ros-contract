import RlmProofs.Monitor.Supervised

/-!
# A run of a supervised path `max_latency`

Path `"p"` of node `"n"`, output `"o"`. Activation 0 is released at 0 and
never publishes; hazard `"h"`'s fault is at 0 and its reaction at 11. The
deadline monitor reads the start at the release, checks at every instant,
has bound 10, and its first report, at 11, starts the reaction at once.

Every premise of `supervised_path_met` holds, so the path is supervised with
bound 11 and `Δ = 0` (`hung_supervised`), and `overrun_within_ftti` then gives
the hazard's FTTI of 13 with a settle of 2 (`hung_ftti`). Both theorems are
therefore not vacuous.
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

def hungRun : FTrace where
  events := [⟨.release "n" "p" 0, 0⟩, ⟨.fault "h", 0⟩, ⟨.react "h", 11⟩]
  horizon := 30

def hungMonitor : DeadlineMonitor := ⟨fun _ => true, 0, fun _ => false, 10⟩

theorem hung_reports (q : Nat) : hungMonitor.Reports Clock.ideal q ↔ 11 ≤ q := by
  simp [DeadlineMonitor.Reports, hungMonitor, Clock.ideal]
  omega

theorem hung_watched : ∀ a r, hungRun.toTrace.Has (.release "n" "p" a) r → ∀ E ∈ ["o"],
    hungMonitor.Watches hungRun.toTrace "n" "p" a E r 0 0 ∧
    (∀ t, ∃ w, hungMonitor.wake w = true ∧ t ≤ w ∧ w ≤ t + 0) ∧
    hungMonitor.Reacts Clock.ideal (fun f => hungRun.toTrace.Has (.react "h") f) 0 := by
  intro a r hr E _
  have hr' : a = 0 ∧ r = 0 := by simpa [Trace.Has, FTrace.toTrace, hungRun] using hr
  obtain ⟨rfl, rfl⟩ := hr'
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, fun msg e he => ?_, fun z hz => ?_, fun msg e he => ?_⟩,
    fun t => ⟨t, rfl, Nat.le_refl _, Nat.le_refl _⟩, fun q hq hfirst => ?_⟩
  · simp [Trace.Has, FTrace.toTrace, hungRun] at he
  · simp [hungMonitor] at hz
  · simp [Trace.Has, FTrace.toTrace, hungRun] at he
  · have h11 := (hung_reports q).mp hq
    have hq11 : q = 11 := by
      rcases Nat.lt_or_ge 11 q with h | h
      · exact absurd ((hung_reports 11).mpr (Nat.le_refl _)) (hfirst 11 h)
      · omega
    subst hq11
    exact ⟨11, by simp [Trace.Has, FTrace.toTrace, hungRun], Nat.le_refl _, Nat.le_refl _⟩

/-- **Not vacuous**: the hung path is supervised with bound 11, `Δ = 0`. -/
theorem hung_supervised :
    SupervisedPath hungRun.toTrace "n" "p" ["o"] 11 (fun f => hungRun.toTrace.Has (.react "h") f)
      0 30 :=
  supervised_path_met (mon := fun _ _ => hungMonitor) (δ := 0) (κ := 0) (Pw := 0) (R := 0)
    (Dref := 11) (by decide : 0 < 1) (Clock.ideal_drift 1) hung_watched (fun _ _ => by decide)

/-- **Not vacuous**: the overrun case gives the hazard's FTTI. -/
theorem hung_ftti : Ftti hungRun.toTrace "h" 13 2 30 := by
  refine overrun_within_ftti (N := "n") (P := "p") (outs := ["o"]) (L := 11) (Δ := 0)
    hung_supervised (fun t₀ ht₀ => ⟨0, ?_⟩) (by decide)
  have : t₀ = 0 := by simpa [Trace.Has, FTrace.toTrace, hungRun] using ht₀
  subst this
  refine ⟨by simp [Trace.Has, FTrace.toTrace, hungRun], "o", by simp, fun m t ht => ?_⟩
  simp [Trace.Has, FTrace.toTrace, hungRun] at ht

end RlmProofs.Monitor.Example
