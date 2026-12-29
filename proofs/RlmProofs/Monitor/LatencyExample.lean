import RlmProofs.Monitor.Latency

/-!
# Two runs of the late-take monitor

Both runs read the ideal clock on both nodes, so the monitor's only error is
the stamp. The monitor's bound is 10.

* `lateRun`: message 1 published at 0, stamped 0, taken at 15. Every
  premise of `late_take_flagged` holds and the take is late against 10, so
  it is flagged (`lateRun_flagged`).
* `copiedRun`: message 1 published at 10, taken at 15, on time against 10;
  its stamp is 0, copied from an input, as a ROS node that propagates
  `header.stamp` does. The monitor flags it (`copied_stamp_false_alarm`):
  without the premise that the stamp is no earlier than the publish, the
  monitor measures the age of the data and reports a late take that was not.
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

def lateRun : FTrace where
  events := [⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 15⟩]
  horizon := 20

def copiedRun : FTrace where
  events := [⟨.pub "p" "o" "t" 1 0, 10⟩, ⟨.take "n" "s" 0 1, 15⟩]
  horizon := 20

/-- The monitor on the ideal clock, every stamp 0, bound 10. -/
def stampZero : LateMonitor := ⟨Clock.ideal, fun _ => 0, 10⟩

theorem ideal_offset : Offset Clock.ideal Clock.ideal 0 := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- `lateRun`'s take is late against 10. -/
theorem lateRun_late : ¬ OnTime lateRun.toTrace 10 1 15 := by
  rw [← onTimeB_iff]; decide

/-- **Not vacuous**: every premise of `late_take_flagged` holds of `lateRun`. -/
theorem lateRun_flagged : stampZero.Flags 1 15 :=
  late_take_flagged (S := Clock.ideal) (ρ := 0) (den := 1) (g := 0) (θ := 0) (L' := 10)
    (by decide) (Clock.ideal_drift 1) ideal_offset (by decide)
    (T := "t") (s := 0) (tp := 0) ⟨"p", "o", by simp [Trace.Has, FTrace.toTrace, lateRun]⟩
    (by decide) (by decide) lateRun_late

/-- **A copied stamp makes a false alarm.** The take is on time, and the
monitor flags it: the stamp, 0, is earlier than the publish, 10, so the
premise `flagged_take_late` needs fails. -/
theorem copied_stamp_false_alarm :
    OnTime copiedRun.toTrace 10 1 15 ∧ stampZero.Flags 1 15 := by
  refine ⟨(onTimeB_iff ..).mp (by decide), by decide⟩

end RlmProofs.Monitor.Example
