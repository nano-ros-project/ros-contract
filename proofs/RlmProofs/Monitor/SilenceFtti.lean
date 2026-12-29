import RlmProofs.Keys.Safety
import RlmProofs.Monitor.Outage
import RlmProofs.Monitor.Latency
import RlmProofs.Monitor.Supervised

/-!
# A silence's FTTI: detection by the outage watchdog, then the reaction

The FTTI of a hazard whose faults are silences (4.3's `omission`, and `loss`
and `late`, which the outage watchdog also detects: a late take counts as
lost) holds on the run when the watchdog's detection delay, the reaction's
start and the settle fit it.

* The fault is the start of the silence: the subscription's creation, or its
  last on-time take, after which no on-time take comes until the watchdog
  has seen the gap (`SilenceFault`).
* The watchdog reports within `κ + Dref + P` (`quiet_reported`).
* The first report after the gap's start starts the reaction within `R`
  (`ReactsAfter`, a named premise: nano-ros reports once per outage, so the
  first report after a take is the one the reaction runs on).

`silence_within_ftti`: then `Keys.Ftti` holds when
`κ + Dref + P + R + settle ≤ ftti`. `silence_within_ftti_charged` states it
in the terms the static check charges (ros-contract #177): detection
`max_outage + allowance + κ + ε` with `ε = ⌈(B + A + g)·ρ/(den - ρ)⌉ + g`,
then the watchdog's check latency `P`, the reaction's start `R` and the
settle.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- **A silence fault at `t₀`**: `t₀` starts a gap (the watchdog's start, or
an on-time take), and no on-time take comes in `(t₀, t₀ + W]`. -/
def SilenceFault (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) (W t₀ : Nat) : Prop :=
  (t₀ = m.start ∨ OnTimeTakeAt σ N E i L t₀) ∧
    ∀ x, t₀ < x → x ≤ t₀ + W → ¬ OnTimeTakeAt σ N E i L x

/-- **The first report after a gap's start starts the reaction within `R`.** -/
def ReactsAfter (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) (k : Clock) (react : Nat → Prop) (R : Nat) : Prop :=
  ∀ s q, (s = m.start ∨ OnTimeTakeAt σ N E i L s) → Reports m k q → s < q →
    (∀ q', s < q' → q' < q → ¬ Reports m k q') → ∃ f, react f ∧ q ≤ f ∧ f ≤ q + R

/-- **A silence's FTTI.** Each fault of `H` is a silence of instance `i` that
lasts until the watchdog has seen it; the watchdog meets its premises; the
first report after a gap's start starts the reaction within `R`. Then the
hazard's FTTI holds when `κ + Dref + P + R + settle ≤ ftti`. -/
theorem silence_within_ftti {σ : Trace} {N : NodeName} {E : EndpointName} {i L : Nat}
    {m : OutageMonitor} {k : Clock} {H : HazardName} {ρ den g P κ Dref R ftti settle h : Nat}
    (hden : 0 < den) (hk : k.Drift ρ den g) (W : Watched σ N E i L m κ P)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) (hDpos : 0 < Dref)
    (hreact : ReactsAfter σ N E i L m k (fun f => σ.Has (.react H) f) R)
    (hfault : ∀ (t₀ : Nat), σ.Has (.fault H) t₀ → SilenceFault σ N E i L m (κ + Dref + P) t₀)
    (hfit : κ + Dref + P + R + settle ≤ ftti) : Ftti σ H ftti settle h := by
  intro (t₀ : Nat) ht₀ _
  obtain ⟨hs, hquiet⟩ := hfault t₀ ht₀
  obtain ⟨(q : Nat), hq, hq₁, hq₂⟩ := quiet_reported hden hk W.wakes W.credits W.opens hD hs
    (fun x hx hx' => hquiet x hx (by omega))
  -- the first report after the gap's start
  obtain ⟨(q₀ : Nat), hq₀q, ⟨hq₀t, hq₀⟩, hmin⟩ :=
    exists_least (fun q => t₀ < q ∧ Reports m k q) q ⟨q, Nat.le_refl _, by omega, hq⟩
  obtain ⟨(f : Nat), hf, hf₁, hf₂⟩ := hreact t₀ q₀ hs hq₀ hq₀t
    (fun q' hq' hq'q hr => hmin q' hq'q ⟨hq', hr⟩)
  exact ⟨f, hf, Nat.le_of_lt (Nat.lt_of_lt_of_le hq₀t hf₁), show f + settle ≤ t₀ + ftti by omega⟩

/-! ## In the static check's terms (rlm #177, register K59)

`consequence::detection_charge` charges a silence timed by a subscriber's
`max_outage` `B` as `fdti = B + κ + λ + ε`: the monitor's credit lag `κ`
(`monitor.credit_lag`), its check latency `λ` (`monitor.check_latency`) and
the receiver clock's error `ε = ⌈(B + g)·ρ/(den − ρ)⌉ + g`
(`clock_error_ms`, from `clock.drift` `ρ/den` and `clock.granularity` `g`).
The same names are used below; `λ` is spelled `lam`, since `λ` is Lean
syntax. The first gap after the subscription's creation also accrues the
discovery allowance `A`, so the charge's `B` is `B + A` there; with `A = 0`
it is the static charge exactly. -/

/-- `clock_error_ms`: `ε = ⌈(B + g)·ρ/(den − ρ)⌉ + g`. -/
def clockError (B ρ den g : Nat) : Nat := ceilDiv ((B + g) * ρ) (den - ρ) + g

/-- `detection_charge` for a silence: `fdti = B + κ + λ + ε`. -/
def detectionCharge (B κ lam ρ den g : Nat) : Nat := B + κ + lam + clockError B ρ den g

/-- **A silence's FTTI in the static check's terms.** Each fault of `H` is a
silence that lasts until the watchdog has seen it; the watchdog credits
within `κ`, checks within `lam` of any instant, and its first report starts
the reaction within `R`. Then `detection_charge + R + settle ≤ ftti`
(fdti + frti ≤ ftti, 4.3 `hazards.ftti`) gives `Keys.Ftti` on the run. -/
theorem silence_within_ftti_charged {σ : Trace} {N : NodeName} {E : EndpointName} {i L : Nat}
    {m : OutageMonitor} {k : Clock} {H : HazardName} {ρ den g lam κ R ftti settle h : Nat}
    (hρ : ρ < den) (hk : k.Drift ρ den g) (W : Watched σ N E i L m κ lam)
    (hpos : 0 < m.B + m.A + g)
    (hreact : ReactsAfter σ N E i L m k (fun f => σ.Has (.react H) f) R)
    (hfault : ∀ (t₀ : Nat), σ.Has (.fault H) t₀ →
      SilenceFault σ N E i L m (detectionCharge (m.B + m.A) κ lam ρ den g) t₀)
    (hfit : detectionCharge (m.B + m.A) κ lam ρ den g + R + settle ≤ ftti) :
    Ftti σ H ftti settle h := by
  have hD := outage_epsilon hρ (m.B + m.A) g
  have hε : 0 < m.B + m.A + clockError (m.B + m.A) ρ den g := by
    unfold clockError; omega
  have heq : detectionCharge (m.B + m.A) κ lam ρ den g =
      κ + (m.B + m.A + clockError (m.B + m.A) ρ den g) + lam := by
    unfold detectionCharge; omega
  rw [heq] at hfault hfit
  exact silence_within_ftti (Dref := m.B + m.A + clockError (m.B + m.A) ρ den g)
    (by omega) hk W (by simpa [clockError, Nat.add_assoc] using hD) hε hreact hfault (by omega)

end RlmProofs.Monitor
