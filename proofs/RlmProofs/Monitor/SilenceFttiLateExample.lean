import RlmProofs.Monitor.SilenceFttiLate
import RlmProofs.Monitor.SilenceFttiExample

/-!
# A run of a silence whose fault is declared late

`lateH` is `stoppedH` with hazard `"h"`'s fault declared at 15 instead of 0.
It is the same silence (one take at 0, then nothing), and the watchdog
reports at 12, so the reaction at 12 comes **before** the fault. The window,
clock, credit lag and check latency are as in `stoppedH`.

* `lateH_not_ftti`: `Keys.Ftti` with an FTTI of 13 and a settle of 1 fails,
  because no reaction comes at or after 15.
* `lateH_held`: B1 still holds. With the fallback held until an on-time take
  (`held`, which `Persists` then states by definition), the safe state is
  settled and held in `[15, 28]`.

So B1 is not vacuous, and its second case is one where the key is not
discharged. `earlyH` declares the fault at 5, before the first report, and
B2 gives `Keys.Ftti` itself (`earlyH_ftti`).
-/

namespace RlmProofs.Monitor.Example

open RlmProofs RlmProofs.Keys

def lateH : FTrace where
  events := [⟨.create "n" "s" 0, 0⟩, ⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 0⟩,
    ⟨.react "h", 12⟩, ⟨.fault "h", 15⟩]
  horizon := 30

theorem onTimeTakes_lateH : onTimeTakes lateH "n" "s" 0 = [(0, 0)] := by decide

theorem lateH_take {s : Nat} (hs : OnTimeTakeAt lateH.toTrace "n" "s" 0 0 s) : s = 0 := by
  have := (mem_onTimeTakes ..).mpr hs
  rw [onTimeTakes_lateH] at this
  simpa using this

theorem lateH_watched : Watched lateH.toTrace "n" "s" 0 0 (watchdog [2]) 2 0 where
  wakes := wakes_every _
  credits := by
    refine ⟨fun x hx => ?_, fun z hz _ => ?_⟩
    · have := (mem_onTimeTakes ..).mpr hx
      rw [onTimeTakes_lateH] at this
      simp at this
      subst this
      exact ⟨2, rfl, by decide, by decide⟩
    · have hz2 : z = 2 := by simpa [watchdog] using hz
      subst hz2
      refine ⟨0, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_lateH]; simp), by decide, by decide⟩
  opens := by
    refine ⟨by simp [Trace.Has, FTrace.toTrace, lateH, watchdog], fun c hc => ?_,
      fun x _ => Nat.zero_le _⟩
    simpa [Trace.Has, FTrace.toTrace, lateH, watchdog] using hc

theorem lateH_reacts :
    ReactsAfter lateH.toTrace "n" "s" 0 0 (watchdog [2]) Clock.ideal
      (fun f => lateH.toTrace.Has (.react "h") f) 0 := by
  intro s q hs hq hsq hfirst
  have hs0 : s = 0 := by
    rcases hs with h | h
    · simpa [watchdog] using h
    · exact lateH_take h
  subst hs0
  have hq12 : q = 12 := by
    rcases Nat.lt_or_ge q 12 with h | h
    · exact absurd hq (detection_exceeds_charge.1 q h)
    · rcases Nat.lt_or_ge 12 q with h' | h'
      · exact absurd detection_exceeds_charge.2 (hfirst 12 (by decide) h')
      · omega
  subst hq12
  exact ⟨12, by simp [Trace.Has, FTrace.toTrace, lateH], Nat.le_refl _, Nat.le_refl _⟩

/-- The fallback is held until instance 0 takes something on time again. -/
def held : Nat → Nat → Prop := fun f t => NoOnTimeTakeBetween lateH.toTrace "n" "s" 0 0 f (t + 1)

/-- **The key is not discharged here**: the only reaction, at 12, precedes the
fault at 15. -/
theorem lateH_not_ftti : ¬ Ftti lateH.toTrace "h" 13 1 30 := by
  intro hf
  obtain ⟨t₂, ht₂, h15, _⟩ := hf 15 (by simp [Trace.Has, FTrace.toTrace, lateH]) (by decide)
  have : t₂ = 12 := by simpa [Trace.Has, FTrace.toTrace, lateH] using ht₂
  subst this
  exact absurd h15 (by decide)

/-- **Not vacuous**: B1 gives the safe state settled and held for the fault at
15. -/
theorem lateH_held : FttiOrHeld lateH.toTrace "h" 13 1 held 15 := by
  refine late_silence_ftti_or_held (σ := lateH.toTrace) (N := "n") (E := "s") (i := 0) (L := 0)
    (m := watchdog [2]) (k := Clock.ideal) (ρ := 0) (den := 1) (g := 0) (P := 0) (κ := 2)
    (Dref := 10) (R := 0) (by decide) (Clock.ideal_drift 1) lateH_watched (by decide) (by decide)
    lateH_reacts (fun f t _ _ hq => hq) (fun t_f ht => ?_) (by decide) 15
    (by simp [Trace.Has, FTrace.toTrace, lateH])
  have : t_f = 15 := by simpa [Trace.Has, FTrace.toTrace, lateH] using ht
  subst this
  refine ⟨0, by decide, .inr (mem_onTimeTakes .. |>.mp (by rw [onTimeTakes_lateH]; simp)),
    fun x hx _ hx' => ?_⟩
  have := lateH_take hx'
  omega

/-- The same silence with the fault declared at 5, before the watchdog's first
report at 12. -/
def earlyH : FTrace where
  events := [⟨.create "n" "s" 0, 0⟩, ⟨.pub "p" "o" "t" 1 0, 0⟩, ⟨.take "n" "s" 0 1, 0⟩,
    ⟨.fault "h", 5⟩, ⟨.react "h", 12⟩]
  horizon := 30

theorem onTimeTakes_earlyH : onTimeTakes earlyH "n" "s" 0 = [(0, 0)] := by decide

theorem earlyH_take {s : Nat} (hs : OnTimeTakeAt earlyH.toTrace "n" "s" 0 0 s) : s = 0 := by
  have := (mem_onTimeTakes ..).mpr hs
  rw [onTimeTakes_earlyH] at this
  simpa using this

theorem earlyH_watched : Watched earlyH.toTrace "n" "s" 0 0 (watchdog [2]) 2 0 where
  wakes := wakes_every _
  credits := by
    refine ⟨fun x hx => ?_, fun z hz _ => ?_⟩
    · have := (mem_onTimeTakes ..).mpr hx
      rw [onTimeTakes_earlyH] at this
      simp at this
      subst this
      exact ⟨2, rfl, by decide, by decide⟩
    · have hz2 : z = 2 := by simpa [watchdog] using hz
      subst hz2
      refine ⟨0, (mem_onTimeTakes ..).mp (by rw [onTimeTakes_earlyH]; simp), by decide, by decide⟩
  opens := by
    refine ⟨by simp [Trace.Has, FTrace.toTrace, earlyH, watchdog], fun c hc => ?_,
      fun x _ => Nat.zero_le _⟩
    simpa [Trace.Has, FTrace.toTrace, earlyH, watchdog] using hc

theorem earlyH_reacts :
    ReactsAfter earlyH.toTrace "n" "s" 0 0 (watchdog [2]) Clock.ideal
      (fun f => earlyH.toTrace.Has (.react "h") f) 0 := by
  intro s q hs hq hsq hfirst
  have hs0 : s = 0 := by
    rcases hs with h | h
    · simpa [watchdog] using h
    · exact earlyH_take h
  subst hs0
  have hq12 : q = 12 := by
    rcases Nat.lt_or_ge q 12 with h | h
    · exact absurd hq (detection_exceeds_charge.1 q h)
    · rcases Nat.lt_or_ge 12 q with h' | h'
      · exact absurd detection_exceeds_charge.2 (hfirst 12 (by decide) h')
      · omega
  subst hq12
  exact ⟨12, by simp [Trace.Has, FTrace.toTrace, earlyH], Nat.le_refl _, Nat.le_refl _⟩

/-- **Not vacuous**: B2, a fault declared before the first report, gets
`Keys.Ftti` itself. -/
theorem earlyH_ftti : Ftti earlyH.toTrace "h" 13 1 30 := by
  refine late_silence_within_ftti (σ := earlyH.toTrace) (N := "n") (E := "s") (i := 0) (L := 0)
    (m := watchdog [2]) (k := Clock.ideal) (ρ := 0) (den := 1) (g := 0) (P := 0) (κ := 2)
    (Dref := 10) (R := 0) (by decide) (Clock.ideal_drift 1) earlyH_watched (by decide) (by decide)
    earlyH_reacts (fun t_f ht => ?_) (by decide)
  have : t_f = 5 := by simpa [Trace.Has, FTrace.toTrace, earlyH] using ht
  subst this
  refine ⟨0, by decide, .inr (mem_onTimeTakes .. |>.mp (by rw [onTimeTakes_earlyH]; simp)),
    fun x hx _ hx' => ?_, fun q _ hq => detection_exceeds_charge.1 q (by omega)⟩
  have := earlyH_take hx'
  omega

end RlmProofs.Monitor.Example
