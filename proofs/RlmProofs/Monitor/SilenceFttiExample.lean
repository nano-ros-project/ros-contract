import RlmProofs.Monitor.SilenceFtti
import RlmProofs.Monitor.OutageExample

/-!
# A run of a silence carried to the FTTI

`stoppedH` is `stopped` (one take at 0, then silence) with hazard `"h"`'s
fault at 0, the silence's start, and its reaction at 12, when the watchdog
first reports (`detection_exceeds_charge`). Window 10, no allowance, ideal
clock, credit lag 2, check latency 0: `detection_charge` is 12. Every premise
of `silence_within_ftti_charged` holds, and it gives the hazard's FTTI of 13
with a settle of 1 (`stoppedH_ftti`), so the theorem is not vacuous.
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

def stoppedH : FTrace where
  events := [⟨.create "n" "s" 0, 0⟩, ⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 0⟩,
    ⟨.fault "h", 0⟩, ⟨.react "h", 12⟩]
  horizon := 30

theorem onTimeTakes_stoppedH : onTimeTakes stoppedH "n" "s" 0 = [(0, 0)] := by decide

theorem stoppedH_take {s : Nat} (hs : OnTimeTakeAt stoppedH.toTrace "n" "s" 0 0 s) : s = 0 := by
  have := (mem_onTimeTakes ..).mpr hs
  rw [onTimeTakes_stoppedH] at this
  simpa using this

theorem stoppedH_watched : Watched stoppedH.toTrace "n" "s" 0 0 (watchdog [2]) 2 0 where
  wakes := wakes_every _
  credits := by
    refine ⟨fun x hx => ?_, fun z hz _ => ?_⟩
    · have := (mem_onTimeTakes ..).mpr hx
      rw [onTimeTakes_stoppedH] at this
      simp at this
      subst this
      exact ⟨2, rfl, by decide, by decide⟩
    · have hz2 : z = 2 := by simpa [watchdog] using hz
      subst hz2
      refine ⟨0, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_stoppedH]; simp), by decide, by decide⟩
  opens := by
    refine ⟨by simp [Trace.Has, FTrace.toTrace, stoppedH, watchdog], fun c hc => ?_,
      fun x _ => Nat.zero_le _⟩
    simpa [Trace.Has, FTrace.toTrace, stoppedH, watchdog] using hc

theorem stoppedH_reacts :
    ReactsAfter stoppedH.toTrace "n" "s" 0 0 (watchdog [2]) Clock.ideal
      (fun f => stoppedH.toTrace.Has (.react "h") f) 0 := by
  intro s q hs hq hsq hfirst
  have hs0 : s = 0 := by
    rcases hs with h | h
    · simpa [watchdog] using h
    · exact stoppedH_take h
  subst hs0
  have hq12 : q = 12 := by
    rcases Nat.lt_or_ge q 12 with h | h
    · exact absurd hq (detection_exceeds_charge.1 q h)
    · rcases Nat.lt_or_ge 12 q with h' | h'
      · exact absurd detection_exceeds_charge.2 (hfirst 12 (by decide) h')
      · omega
  subst hq12
  exact ⟨12, by simp [Trace.Has, FTrace.toTrace, stoppedH], Nat.le_refl _, Nat.le_refl _⟩

/-- **Not vacuous**: the silence's FTTI, from the static charge. -/
theorem stoppedH_ftti : Ftti stoppedH.toTrace "h" 13 1 30 := by
  refine silence_within_ftti_charged (σ := stoppedH.toTrace) (N := "n") (E := "s") (i := 0) (L := 0)
    (m := watchdog [2]) (k := Clock.ideal) (ρ := 0) (den := 1) (g := 0) (lam := 0) (κ := 2) (R := 0)
    (by decide) (Clock.ideal_drift 1) stoppedH_watched (by decide) stoppedH_reacts
    (fun t₀ ht₀ => ?_) (by decide)
  have : t₀ = 0 := by simpa [Trace.Has, FTrace.toTrace, stoppedH] using ht₀
  subst this
  refine ⟨.inl rfl, fun x hx _ hx' => ?_⟩
  have := stoppedH_take hx'
  omega

end RlmProofs.Monitor.Example
