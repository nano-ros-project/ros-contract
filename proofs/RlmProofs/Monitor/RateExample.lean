import RlmProofs.Monitor.Rate

/-!
# Two runs of the `min_rate` monitor

Publisher `("p", "o")`, window 10, the ideal clock, a check at every
instant.

* `stoppedPub`: one publish at 0, stamped at once, then nothing. Every
  premise of `minRatePub_reported` holds (`stoppedPub_stamps`), the run
  violates `min_rate` with the window raised to the detection delay, and the
  monitor reports.
* `laggedPub`: publishes at 0 and 10, the second stamped 2 late, as a publish
  is stamped at the end of a dispatch that runs on after it. The gap of 10
  meets the window of 10, and the monitor reports it at 12
  (`lagged_stamp_reports_compliant_gap`): the monitor is sound only up to the
  stamp lag.
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

def stoppedPub : FTrace where
  events := [⟨.pub "p" "o" "t" 1 0, 0⟩]
  horizon := 30

def laggedPub : FTrace where
  events := [⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.pub "p" "o" "t" 2 10, 10⟩]
  horizon := 30

/-- A rate monitor that checks at every instant, stamps at the given
instants, with window 10. -/
def rateMonitor (stamps : List Nat) : GapMonitor where
  wake := fun _ => true
  stamp := fun z => stamps.contains z
  bound := 10

theorem pubTimes_stopped : pubTimes stoppedPub "p" "o" = [0] := by decide

theorem pubTimes_lagged : pubTimes laggedPub "p" "o" = [0, 10] := by decide

/-- **Not vacuous**: the stamping premise holds of `stoppedPub`. -/
theorem stoppedPub_stamps : (rateMonitor [0]).Stamps (PubAt stoppedPub.toTrace "p" "o") 0 := by
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · have := (mem_pubTimes ..).mpr hx
    rw [pubTimes_stopped] at this
    simp at this
    subst this
    exact ⟨0, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · have : z = 0 := by simpa [rateMonitor] using hz
    subst this
    exact ⟨0, (mem_pubTimes ..).mp (by rw [pubTimes_stopped]; simp), Nat.le_refl _, Nat.le_refl _⟩

theorem stoppedPub_violates :
    ¬ MinRatePub stoppedPub.toTrace (modeTimeline stoppedPub "m") (fun _ => true) "p" "o" 12 20 := by
  rw [← minRatePubB_iff]; decide

example : ∃ w, (rateMonitor [0]).Reports Clock.ideal w ∧ w < 20 + 1 :=
  minRatePub_reported (κ := 0) (P := 0) (Dref := 12) (fun _ => rfl) (by decide : 0 < 1)
    (Clock.ideal_drift 1) (fun t => ⟨t, rfl, Nat.le_refl _, Nat.le_refl _⟩) stoppedPub_stamps
    (by decide) stoppedPub_violates

/-- The stamping premise holds of `laggedPub`, with a lag of 2. -/
theorem laggedPub_stamps : (rateMonitor [0, 12]).Stamps (PubAt laggedPub.toTrace "p" "o") 2 := by
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · have := (mem_pubTimes ..).mpr hx
    rw [pubTimes_lagged] at this
    simp at this
    rcases this with rfl | rfl
    · exact ⟨0, rfl, by decide, by decide⟩
    · exact ⟨12, rfl, by decide, by decide⟩
  · have : z = 0 ∨ z = 12 := by simpa [rateMonitor] using hz
    rcases this with rfl | rfl
    · exact ⟨0, (mem_pubTimes ..).mp (by rw [pubTimes_lagged]; simp), by decide, by decide⟩
    · exact ⟨10, (mem_pubTimes ..).mp (by rw [pubTimes_lagged]; simp), by decide, by decide⟩

/-- **A lagged stamp reports a gap that meets the window.** -/
theorem lagged_stamp_reports_compliant_gap :
    MinRatePub laggedPub.toTrace (modeTimeline laggedPub "m") (fun _ => true) "p" "o" 10 10 ∧
    (rateMonitor [0, 12]).Reports Clock.ideal 12 := by
  refine ⟨(minRatePubB_iff ..).mp (by decide), by decide⟩

end RlmProofs.Monitor.Example
