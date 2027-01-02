import RlmProofs.Monitor.SilenceFtti

/-!
# A silence's FTTI when the fault is declared after the silence began

`SilenceFtti.lean` takes a hazard's fault to be the start of the silence.
A fault can also be declared later, inside a gap that is already running:
an upstream stage found dead, say. The watchdog then reports within its
delay of the gap's start, so within that delay of the fault as well. But
its report, and the reaction it starts, may come **before** the fault
instant `t_f`.

`Keys.Ftti` asks for a reaction at or after each fault. A reaction that
came earlier cannot discharge it, and there is no recovery event in the
trace model to say the safe state was kept. So the two forms here answer
different questions, and a consumer states which one it used (#33,
ruling B):

* **B2** (`late_silence_within_ftti`): with no report between the gap's
  start and `t_f`, the first report, and so the reaction, comes at or after
  `t_f`, and `Keys.Ftti` holds.
* **B1** (`late_silence_ftti_or_held`): with the stated persistence premise
  `Persists` (a fallback is left only through an on-time take, which the
  gap excludes), each fault gets either `Keys.Ftti`'s reaction in its
  window, or the safe state **settled and held** at some instant between
  `t_f` and `t_f + ftti` (`SettledAt`). In the second case the key is not
  discharged. `settled_persists` is the lemma behind it.

What `SettledAt` proves in Lean is narrower than its name: a reaction
started after the gap began has settled by `t`. "Held" is the realizer's
claim, carried by `Persists`. The trace has no recovery events, so no
run can refute `held`, and `Persists` holds for `held := True`.

Whether `Keys.Ftti` should itself become a statement about the state
("settled and held by `t₀ + ftti`") needs recovery events in the trace, and
is left as a separate decision.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- `omega` after unfolding `Time` and `Duration`. -/
local macro "dur_omega" : tactic =>
  `(tactic| ((try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega))

/-- **The safe state of `H` is settled and held at `t`**: a reaction at some
`t_r` has settled by `t` (`t_r + settle ≤ t`), and the fallback it started is
still in force at `t`, as the realizer's `held t_r t` states.

Its Lean content is the first half only: a reaction, started after the gap
began, settled by `t`. `held` is arbitrary, and the trace has no recovery
events, so whether the fallback is really still in force is the realizer's
claim, carried by the `Persists` premise. -/
def SettledAt (σ : Trace) (H : HazardName) (settle : Nat) (held : Nat → Nat → Prop)
    (t : Nat) : Prop :=
  ∃ t_r, σ.Has (.react H) t_r ∧ t_r + settle ≤ t ∧ held t_r t

/-- **A fallback settled at `t_r + settle ≤ t_f` and held through `t_f` is
settled at `t_f`.** -/
theorem settled_persists {σ : Trace} {H : HazardName} {settle : Nat}
    {held : Nat → Nat → Prop} {t_r t_f : Nat} (hr : σ.Has (.react H) t_r)
    (hs : t_r + settle ≤ t_f) (hh : held t_r t_f) : SettledAt σ H settle held t_f :=
  ⟨t_r, hr, hs, hh⟩

/-- **The fallback persists** (a stated realizer premise, listed in the
realizer's certificate; rta-check has no FTTI format, so nothing echoes
it): a fallback started by a reaction at `f` is still in force at any
later `t` up to which instance `i` has taken nothing on time since `f`. It is
left only through an explicit recovery, which an on-time take starts, and
the gap excludes one. -/
def Persists (σ : Trace) (N : NodeName) (E : EndpointName) (i L : Nat) (H : HazardName)
    (held : Nat → Nat → Prop) : Prop :=
  ∀ f t, σ.Has (.react H) f → f ≤ t → NoOnTimeTakeBetween σ N E i L f (t + 1) → held f t

/-- **A late silence fault at `t_f`**: `t_f` lies in a gap that started at
`s ≤ t_f` (the watchdog's start, or an on-time take) and lasts, with no
on-time take, through `t_f` and through `s + W`. -/
def LateSilenceFault (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) (W t_f : Nat) : Prop :=
  ∃ s, s ≤ t_f ∧ (s = m.start ∨ OnTimeTakeAt σ N E i L s) ∧
    ∀ x, s < x → x ≤ max t_f (s + W) → ¬ OnTimeTakeAt σ N E i L x

/-- The gap's start, the first report after it, and the reaction that report
starts: the common part of B1 and B2. -/
theorem late_reaction {σ : Trace} {N : NodeName} {E : EndpointName} {i L : Nat}
    {m : OutageMonitor} {k : Clock} {H : HazardName} {ρ den g P κ Dref R : Nat}
    (hden : 0 < den) (hk : k.Drift ρ den g) (W : Watched σ N E i L m κ P)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) (hDpos : 0 < Dref)
    (hreact : ReactsAfter σ N E i L m k (fun f => σ.Has (.react H) f) R)
    {s t_f : Nat} (hst : s ≤ t_f) (hs : s = m.start ∨ OnTimeTakeAt σ N E i L s)
    (hquiet : ∀ x, s < x → x ≤ max t_f (s + (κ + Dref + P)) → ¬ OnTimeTakeAt σ N E i L x) :
    ∃ q₀ f, s < q₀ ∧ Reports m k q₀ ∧ (∀ q', s < q' → q' < q₀ → ¬ Reports m k q') ∧
      q₀ ≤ s + κ + Dref + P ∧ σ.Has (.react H) f ∧ q₀ ≤ f ∧ f ≤ q₀ + R := by
  obtain ⟨q, hq, hq₁, hq₂⟩ := quiet_reported hden hk W.wakes W.credits W.opens hD hs
    (fun x hx hx' => hquiet x hx (by dur_omega))
  obtain ⟨q₀, hq₀q, ⟨hq₀s, hq₀⟩, hmin⟩ :=
    exists_least (fun q => s < q ∧ Reports m k q) q ⟨q, Nat.le_refl _, by dur_omega, hq⟩
  obtain ⟨f, hf, hf₁, hf₂⟩ := hreact s q₀ hs hq₀ hq₀s
    (fun q' hq' hq'q hr => hmin q' hq'q ⟨hq', hr⟩)
  exact ⟨q₀, f, hq₀s, hq₀, fun q' hq' hq'q hr => hmin q' hq'q ⟨hq', hr⟩, by dur_omega, hf, hf₁, hf₂⟩

/-- **B2: a late silence's FTTI, with no report before the fault.** Each fault
of `H` is a late silence fault whose gap had no report before `t_f`. Then the
first report, and the reaction, come at or after `t_f`, and `Keys.Ftti` holds
when `κ + Dref + P + R + settle ≤ ftti`, as for a fault at the gap's start. -/
theorem late_silence_within_ftti {σ : Trace} {N : NodeName} {E : EndpointName} {i L : Nat}
    {m : OutageMonitor} {k : Clock} {H : HazardName} {ρ den g P κ Dref R ftti settle h : Nat}
    (hden : 0 < den) (hk : k.Drift ρ den g) (W : Watched σ N E i L m κ P)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) (hDpos : 0 < Dref)
    (hreact : ReactsAfter σ N E i L m k (fun f => σ.Has (.react H) f) R)
    (hfault : ∀ (t_f : Nat), σ.Has (.fault H) t_f →
      ∃ s, s ≤ t_f ∧ (s = m.start ∨ OnTimeTakeAt σ N E i L s) ∧
        (∀ x, s < x → x ≤ max t_f (s + (κ + Dref + P)) → ¬ OnTimeTakeAt σ N E i L x) ∧
        (∀ q, s < q → q < t_f → ¬ Reports m k q))
    (hfit : κ + Dref + P + R + settle ≤ ftti) : Ftti σ H ftti settle h := by
  intro (t_f : Nat) ht _
  obtain ⟨s, hst, hs, hquiet, hnone⟩ := hfault t_f ht
  obtain ⟨q₀, f, hq₀s, hq₀, _, hq₀₂, hf, hf₁, hf₂⟩ :=
    late_reaction hden hk W hD hDpos hreact hst hs hquiet
  -- no report came before `t_f`, so the first one is at or after it
  have hq₀t : t_f ≤ q₀ := by
    rcases Nat.lt_or_ge q₀ t_f with h' | h'
    · exact absurd hq₀ (hnone q₀ hq₀s h')
    · exact h'
  exact ⟨f, hf, by dur_omega, show f + settle ≤ t_f + ftti by dur_omega⟩

/-- For each fault of `H` at `t_f`: `Keys.Ftti`'s reaction in its window, or
the safe state settled and held at some instant between `t_f` and
`t_f + ftti`. -/
def FttiOrHeld (σ : Trace) (H : HazardName) (ftti settle : Nat) (held : Nat → Nat → Prop)
    (t_f : Nat) : Prop :=
  (∃ t₂, σ.Has (.react H) t₂ ∧ t_f ≤ t₂ ∧ t₂ + settle ≤ t_f + ftti) ∨
  (∃ t, t_f ≤ t ∧ t ≤ t_f + ftti ∧ SettledAt σ H settle held t)

/-- **B1: a late silence's FTTI, or the safe state held.** Each fault of `H`
is a late silence fault whose gap lasts through `t_f` and through
`s + κ + Dref + P + R + settle`; the watchdog meets its premises; the first
report after a gap's start starts the reaction within `R`; and the fallback
persists (`Persists`, a stated premise). Then, when
`κ + Dref + P + R + settle ≤ ftti`, each fault has a reaction in its window,
or the safe state settled and held at some instant in `[t_f, t_f + ftti]`.
The second case does not discharge `Keys.Ftti`. -/
theorem late_silence_ftti_or_held {σ : Trace} {N : NodeName} {E : EndpointName} {i L : Nat}
    {m : OutageMonitor} {k : Clock} {H : HazardName} {ρ den g P κ Dref R ftti settle : Nat}
    {held : Nat → Nat → Prop}
    (hden : 0 < den) (hk : k.Drift ρ den g) (W : Watched σ N E i L m κ P)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) (hDpos : 0 < Dref)
    (hreact : ReactsAfter σ N E i L m k (fun f => σ.Has (.react H) f) R)
    (hpersist : Persists σ N E i L H held)
    (hfault : ∀ (t_f : Nat), σ.Has (.fault H) t_f →
      LateSilenceFault σ N E i L m (κ + Dref + P + R + settle) t_f)
    (hfit : κ + Dref + P + R + settle ≤ ftti) :
    ∀ t_f, σ.Has (.fault H) t_f → FttiOrHeld σ H ftti settle held t_f := by
  intro t_f ht
  obtain ⟨s, hst, hs, hquiet⟩ := hfault t_f ht
  obtain ⟨q₀, f, hq₀s, _, _, hq₀₂, hf, hf₁, hf₂⟩ :=
    late_reaction hden hk W hD hDpos hreact hst hs
      (fun x hx hx' => hquiet x hx (by dur_omega))
  rcases Nat.lt_or_ge f t_f with hft | hft
  · -- the reaction came before the fault: the safe state is held once settled
    refine .inr ⟨max t_f (f + settle), Nat.le_max_left _ _, by dur_omega, ?_⟩
    refine settled_persists hf (Nat.le_max_right _ _)
      (hpersist f _ hf (by dur_omega) (fun x hx hx' hx'' => hquiet x (by dur_omega) (by dur_omega) hx''))
  · exact .inl ⟨f, hf, hft, by dur_omega⟩

end RlmProofs.Monitor
