import RlmProofs.Monitor.Outage

/-!
# Two runs of the outage watchdog

Both runs have one subscription, instance 0 of `("n", "s")`, created at 0,
with a window of 10 and no allowance, read on the ideal clock. The watchdog
checks at every instant (`P = 0`) and credits each on-time take 2 after it
(`κ = 2`), as nano-ros does at the end of the pass that took it.

* `stopped`: one take at 0, then nothing. Every premise of `outage_reported`
  holds (`stopped_watched`), the run violates `max_outage` raised by the
  detection delay (`stopped_violates`), and the watchdog reports at 12
  (`detection_exceeds_charge`): 2 later than the window of 10 the static
  FTTI budget charges for detection, from the last take.
* `shortBreach`: takes at 0 and 11. The gap of 11 breaches the window of 10
  (`shortBreach_violates`), but the take at 0 was credited at 2, so up to the
  close of the next window the watchdog never reports
  (`short_breach_missed`): a breach shorter than the detection delay is
  not reported, and no sampling monitor reports every violation.
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

/-- One take at 0, then silence. -/
def stopped : FTrace where
  events := [⟨.create "n" "s" 0, 0⟩, ⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 0⟩]
  horizon := 30

/-- Takes at 0 and at 11. -/
def shortBreach : FTrace where
  events := [⟨.create "n" "s" 0, 0⟩, ⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 0⟩,
    ⟨.pub "p" "o" "t" 2 11, 11⟩, ⟨.take "n" "s" 0 2, 11⟩]
  horizon := 30

/-- A watchdog that checks at every instant and credits at the given instants. -/
def watchdog (credits : List Nat) : OutageMonitor where
  wake := fun _ => true
  credit := fun z => credits.contains z
  start := 0
  B := 10
  A := 0

theorem onTimeTakes_stopped : onTimeTakes stopped "n" "s" 0 = [(0, 0)] := by decide

theorem onTimeTakes_shortBreach : onTimeTakes shortBreach "n" "s" 0 = [(0, 0), (0, 11)] := by
  decide

theorem wakes_every (credits : List Nat) : Wakes (watchdog credits) 0 :=
  fun t => ⟨t, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- **Every premise holds of `stopped`**, so `outage_reported` is not vacuous. -/
theorem stopped_watched : Watched stopped.toTrace "n" "s" 0 0 (watchdog [2]) 2 0 where
  wakes := wakes_every _
  credits := by
    refine ⟨fun x hx => ?_, fun z hz _ => ?_⟩
    · have := (mem_onTimeTakes ..).mpr hx
      rw [onTimeTakes_stopped] at this
      simp at this
      subst this
      exact ⟨2, rfl, by decide, by decide⟩
    · have hz2 : z = 2 := by simpa [watchdog] using hz
      subst hz2
      refine ⟨0, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_stopped]; simp), by decide, by decide⟩
  opens := by
    refine ⟨by simp [Trace.Has, FTrace.toTrace, stopped, watchdog], fun c hc => ?_,
      fun x _ => Nat.zero_le _⟩
    simpa [Trace.Has, FTrace.toTrace, stopped, watchdog] using hc

/-- `stopped` violates `max_outage` raised by the detection delay to 12,
judged up to 20. -/
theorem stopped_violates :
    ¬ MaxOutage stopped.toTrace (modeTimeline stopped "m") (fun _ => true) "n" "s" 0 12 (some 0) 20 := by
  rw [← maxOutageB_iff]
  decide

/-- So the watchdog reports, as `outage_reported` says. -/
example : ∃ (i : Nat) (w : Nat), Reports ((fun _ => watchdog [2]) i) Clock.ideal w ∧ w < 20 + 1 := by
  refine outage_reported (σ := stopped.toTrace) (N := "n") (E := "s") (L := 0) (κ := 2) (P := 0)
    (Dref := 10) (fun _ => rfl) (by decide : 0 < 1) (Clock.ideal_drift 1)
    (fun i hc => ?_) (fun i x hx => ?_) (fun _ => by decide) stopped_violates
  · obtain ⟨c, hc⟩ := hc
    have : i = 0 := by
      simp [Trace.Has, FTrace.toTrace, stopped] at hc
      exact hc.1
    subst this
    exact stopped_watched
  · have := (mem_onTimeTakes ..).mpr hx
    rw [onTimeTakes_stopped] at this
    simp at this
    exact ⟨0, by rw [this.1]; simp [Trace.Has, FTrace.toTrace, stopped]⟩

/-- **Detection exceeds the static charge.** The watchdog first reports at
12, two after the window of 10 the FTTI budget charges, measured from the
last take: the credit lag. -/
theorem detection_exceeds_charge :
    (∀ w < 12, ¬ Reports (watchdog [2]) Clock.ideal w) ∧ Reports (watchdog [2]) Clock.ideal 12 := by
  decide

/-- `shortBreach` violates `max_outage` of 10, judged up to 11. -/
theorem shortBreach_violates :
    ¬ MaxOutage shortBreach.toTrace (modeTimeline shortBreach "m") (fun _ => true) "n" "s" 0 10
      (some 0) 11 := by
  rw [← maxOutageB_iff]
  decide

/-- The watchdog's premises hold of `shortBreach` too. -/
theorem shortBreach_watched : Watched shortBreach.toTrace "n" "s" 0 0 (watchdog [2, 11]) 2 0 where
  wakes := wakes_every _
  credits := by
    refine ⟨fun x hx => ?_, fun z hz _ => ?_⟩
    · have := (mem_onTimeTakes ..).mpr hx
      rw [onTimeTakes_shortBreach] at this
      simp at this
      rcases this with rfl | rfl
      · exact ⟨2, rfl, by decide, by decide⟩
      · exact ⟨11, rfl, by decide, by decide⟩
    · have hz' : z = 2 ∨ z = 11 := by simpa [watchdog] using hz
      rcases hz' with rfl | rfl
      · exact ⟨0, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_shortBreach]; simp), by decide,
          by decide⟩
      · exact ⟨11, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_shortBreach]; simp), by decide,
          by decide⟩
  opens := by
    refine ⟨by simp [Trace.Has, FTrace.toTrace, shortBreach, watchdog], fun c hc => ?_,
      fun x _ => Nat.zero_le _⟩
    simpa [Trace.Has, FTrace.toTrace, shortBreach, watchdog] using hc

/-- **A breach shorter than the detection delay is missed.** The gap of 11
breaches the window of 10, and the watchdog does not report up to 21, when
the window that opened with the take at 11 closes. -/
theorem short_breach_missed : ∀ w < 21, ¬ Reports (watchdog [2, 11]) Clock.ideal w := by
  decide

end RlmProofs.Monitor.Example
