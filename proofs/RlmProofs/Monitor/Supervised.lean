import RlmProofs.Keys.Paths
import RlmProofs.Keys.Safety
import RlmProofs.Monitor.Latency
import RlmProofs.Monitor.Gap

/-!
# Supervised bounds: `<bound>.supervise { reaction | enters }`

4.3: a supervised bound's own definition is checked while the system runs,
and a miss is detected within the platform mechanism's detection delay and
starts the named fallback (the reaction path released, or the level
entered). Statically, the overrun case (bound + detection + the fallback's
route and settle) must fit the hazard's `ftti`.

No `Keys` file defines it, so it is defined here, for two bounds:

* a node path's `max_latency` (`Keys.PathLatency`): `SupervisedPath`, every
  activation that misses the bound on an output is followed by a fallback
  event within `Δ` of the bound's end;
* a subscription's `max_latency` (`Keys.OnTime`): `SupervisedTake`, every
  late take is followed by a fallback event within `Δ`.

**The mechanism for a path** is a deadline monitor per activation, modelled
on nano-ros's dispatch timing: it reads the activation's start on its own
clock, up to `δ` after the release (nano-ros times a dispatch from the
callback's start, so the wait before it is in `δ`), sees each emit up to `κ`
after it, and reports at the first emit it sees, or at a check before any,
when its clock shows more than its bound since that start. A report starts
the fallback within `R`. `deadline_reported` and `supervised_path_met` give
`SupervisedPath` for the bound raised to `δ + Dref` with `Δ = P + R`;
`deadline_report_breach` is the converse, up to `κ` and the clock error.

**The static side** (`overrun_within_ftti`): with the hazard's fault at the
release of an activation that misses its bound, and the reaction as the
fallback, `Ftti` holds when bound + `Δ` + settle ≤ `ftti`.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-! ## The definitions -/

/-- Activation `a` of path `P`, released at `r`, misses `max_latency` `L` on
some output: no emit of it there within `[r, r + L]`. -/
def PathMiss (σ : Trace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Nat)
    (a r : Nat) : Prop :=
  σ.Has (.release N P a) r ∧ ∃ E ∈ outs, ∀ m (t : Nat), σ.Has (.emit N P a E m) t → ¬ (r ≤ t ∧ t ≤ r + L)

/-- **A supervised node path `max_latency`**, judged up to `h`: every
activation that misses the bound is followed, after its release and within
`Δ` of the bound's end, by an instant of `fallback` (a `react` event, or the
fallback level's `mode` event). -/
def SupervisedPath (σ : Trace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Nat)
    (fallback : Nat → Prop) (Δ h : Nat) : Prop :=
  ∀ a r, PathMiss σ N P outs L a r → r + L ≤ h → ∃ f, fallback f ∧ r ≤ f ∧ f ≤ r + L + Δ

/-- **A supervised subscription `max_latency`**: every take of `(N, E)` late
against `L` is followed, within `Δ`, by an instant of `fallback`. -/
def SupervisedTake (σ : Trace) (N : NodeName) (E : EndpointName) (L : Nat)
    (fallback : Nat → Prop) (Δ : Nat) : Prop :=
  ∀ i m (t : Nat), σ.Has (.take N E i m) t → ¬ OnTime σ L m t → ∃ f, fallback f ∧ t ≤ f ∧ f ≤ t + Δ

/-! ## A deadline monitor for one activation -/

/-- One activation's deadline monitor: when it checks, the start it reads,
when it sees an emit on the output it watches, and its bound. -/
structure DeadlineMonitor where
  wake : Nat → Bool
  start : Nat
  seen : Nat → Bool
  bound : Nat

/-- **It reports at `q`**, a check or the first emit it sees: nothing seen
before `q`, and its clock shows more than its bound since the start. -/
def DeadlineMonitor.Reports (m : DeadlineMonitor) (k : Clock) (q : Nat) : Prop :=
  (m.wake q = true ∨ m.seen q = true) ∧ (∀ z, z < q → m.seen z = false) ∧
    m.bound < k.read q - k.read m.start

instance DeadlineMonitor.decReports (m : DeadlineMonitor) (k : Clock) (q : Nat) :
    Decidable (m.Reports k q) := by
  unfold DeadlineMonitor.Reports; exact inferInstance

/-- **What the monitor watches**: activation `a` of `P` released at `r`, its
emits on `E`. It reads the start up to `δ` after the release, sees each emit
up to `κ` after it, and sees nothing that is not one. -/
structure DeadlineMonitor.Watches (m : DeadlineMonitor) (σ : Trace) (N : NodeName) (P : PathName)
    (a : Nat) (E : EndpointName) (r δ κ : Nat) : Prop where
  start_after : r ≤ m.start
  start_lag : m.start ≤ r + δ
  sees : ∀ msg (e : Nat), σ.Has (.emit N P a E msg) e → ∃ z, m.seen z = true ∧ e ≤ z ∧ z ≤ e + κ
  genuine : ∀ z, m.seen z = true → ∃ (msg : MsgId) (e : Nat), σ.Has (.emit N P a E msg) e ∧ e ≤ z
  /-- The activation's emits follow its release (`Trace.Causal` gives a
  release no later than each emit). -/
  after : ∀ msg (e : Nat), σ.Has (.emit N P a E msg) e → r ≤ e

/-- The least instant at which `p` holds, when one does up to `n`. -/
theorem exists_least (p : Nat → Prop) :
    ∀ n, (∃ x, x ≤ n ∧ p x) → ∃ x, x ≤ n ∧ p x ∧ ∀ y, y < x → ¬ p y := by
  intro n
  induction n with
  | zero =>
    rintro ⟨x, hx, hp⟩
    have : x = 0 := by omega
    subst this
    exact ⟨0, Nat.le_refl _, hp, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rintro ⟨x, hx, hp⟩
    by_cases hlow : ∃ y, y ≤ n ∧ p y
    · obtain ⟨z, hz, hpz, hmin⟩ := ih hlow
      exact ⟨z, by omega, hpz, hmin⟩
    · refine ⟨x, hx, hp, fun y hy hpy => hlow ⟨y, by omega, hpy⟩⟩

/-- **A missed deadline is reported.** If activation `a`'s emit on `E` does
not come within `[r, r + δ + Dref]`, where `Dref` is a reference span over
which the clock is sure to show more than the bound
(`den·(B + 1 + g) ≤ (den - ρ)·Dref`), the monitor reports by
`r + δ + Dref + P`. -/
theorem deadline_reported {σ : Trace} {N : NodeName} {P : PathName} {a : Nat} {E : EndpointName}
    {m : DeadlineMonitor} {k : Clock} {ρ den g Pw δ κ Dref r : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g) (hw : ∀ t, ∃ w, m.wake w = true ∧ t ≤ w ∧ w ≤ t + Pw)
    (hm : m.Watches σ N P a E r δ κ) (hD : den * (m.bound + 1 + g) ≤ (den - ρ) * Dref)
    (miss : ∀ msg (t : Nat), σ.Has (.emit N P a E msg) t → ¬ (r ≤ t ∧ t ≤ r + (δ + Dref))) :
    ∃ q, m.Reports k q ∧ q ≤ r + δ + Dref + Pw := by
  -- the clock shows more than the bound over any span of `Dref` from the start
  have shows : ∀ q, m.start + Dref ≤ q → m.bound < k.read q - k.read m.start := by
    intro q hq
    have hslow := hk.slow (show m.start ≤ q by omega)
    have h₂ : (den - ρ) * Dref ≤ (den - ρ) * (q - m.start) := Nat.mul_le_mul_left _ (by omega)
    have h₃ : den * (m.bound + 1 + g) ≤ den * (k.read q - k.read m.start + g) :=
      Nat.le_trans hD (Nat.le_trans h₂ hslow)
    have := Nat.le_of_mul_le_mul_left h₃ hden
    omega
  obtain ⟨w, hwk, hw₁, hw₂⟩ := hw (m.start + Dref)
  have hs₁ := hm.start_after
  have hs₂ := hm.start_lag
  by_cases hany : ∃ z, z ≤ w ∧ m.seen z = true
  · -- report at the first emit seen: it came after the deadline
    obtain ⟨z, hzw, hz, hmin⟩ := exists_least _ w hany
    obtain ⟨msg, e, he, hez⟩ := hm.genuine z hz
    have hlate : r + (δ + Dref) < e := by
      rcases Nat.lt_or_ge (r + (δ + Dref)) e with h | h
      · exact h
      · exact absurd ⟨hm.after msg e he, h⟩ (miss msg e he)
    refine ⟨z, ⟨.inr hz, fun y hy => ?_, shows z (by omega)⟩, by omega⟩
    cases hc : m.seen y
    · rfl
    · exact absurd hc (hmin y hy)
  · -- nothing seen by the check: report there
    refine ⟨w, ⟨.inl hwk, fun z hz => ?_, shows w hw₁⟩, by omega⟩
    cases hc : m.seen z
    · rfl
    · exact absurd ⟨z, by omega, hc⟩ hany

/-- A report comes after the start the monitor read. -/
theorem DeadlineMonitor.Reports.after_start {m : DeadlineMonitor} {k : Clock} {q : Nat}
    (hr : m.Reports k q) : m.start < q := by
  rcases Nat.lt_or_ge m.start q with h | h
  · exact h
  · have := k.mono h
    have := hr.2.2
    omega

/-- **The first report starts the fallback within `R`.** -/
def DeadlineMonitor.Reacts (m : DeadlineMonitor) (k : Clock) (fallback : Nat → Prop) (R : Nat) :
    Prop :=
  ∀ q, m.Reports k q → (∀ q', q' < q → ¬ m.Reports k q') → ∃ f, fallback f ∧ q ≤ f ∧ f ≤ q + R

/-- **The executor's deadline monitors meet `SupervisedPath`.** With one
monitor per activation and output, each reading its start within `δ` of the
release, seeing emits within `κ`, checking within `P` of any instant and
starting the fallback within `R` of its first report, a path supervised with
the bound raised to `δ + Dref` meets `SupervisedPath` with `Δ = P + R`. -/
theorem supervised_path_met {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {mon : Nat → EndpointName → DeadlineMonitor} {k : Clock} {fallback : Nat → Prop}
    {ρ den g Pw R δ κ Dref h : Nat} (hden : 0 < den) (hk : k.Drift ρ den g)
    (hm : ∀ a r, σ.Has (.release N P a) r → ∀ E ∈ outs,
      (mon a E).Watches σ N P a E r δ κ ∧ (∀ t, ∃ w, (mon a E).wake w = true ∧ t ≤ w ∧ w ≤ t + Pw) ∧
      (mon a E).Reacts k fallback R)
    (hD : ∀ a E, den * ((mon a E).bound + 1 + g) ≤ (den - ρ) * Dref) :
    SupervisedPath σ N P outs (δ + Dref) fallback (Pw + R) h := by
  intro a r ⟨hrel, E, hE, hmiss⟩ _
  obtain ⟨hW, hwk, hre⟩ := hm a r hrel E hE
  obtain ⟨q, hq, hqle⟩ := deadline_reported hden hk hwk hW (hD a E) hmiss
  -- the first report
  obtain ⟨q₀, hq₀le, hq₀, hmin⟩ := exists_least (fun q => (mon a E).Reports k q) q ⟨q, Nat.le_refl _, hq⟩
  obtain ⟨f, hf, hqf, hfq⟩ := hre q₀ hq₀ hmin
  have := hq₀.after_start
  have := hW.start_after
  exact ⟨f, hf, by omega, by omega⟩

/-- **A report names a real miss, up to `κ` and the clock error.** No emit of
the activation on the output comes in `[r, q - κ)`, and
`den·B < (den + ρ)·(q - r) + den·g`. -/
theorem deadline_report_breach {σ : Trace} {N : NodeName} {P : PathName} {a : Nat}
    {E : EndpointName} {m : DeadlineMonitor} {k : Clock} {ρ den g δ κ r : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g) (hm : m.Watches σ N P a E r δ κ) {q : Nat} (hr : m.Reports k q) :
    (∀ msg (e : Nat), σ.Has (.emit N P a E msg) e → ¬ (r ≤ e ∧ e + κ < q)) ∧
      den * m.bound < (den + ρ) * (q - r) + den * g := by
  have hs := hr.after_start
  refine ⟨fun msg e he ⟨_, hek⟩ => ?_, ?_⟩
  · obtain ⟨z, hz, hez, hze⟩ := hm.sees msg e he
    have := hr.2.1 z (by omega)
    rw [hz] at this
    exact absurd this (by decide)
  · have hfast := hk.fast (Nat.le_of_lt hs)
    have h₁ : den * m.bound < den * (k.read q - k.read m.start) :=
      Nat.mul_lt_mul_of_pos_left hr.2.2 hden
    have h₂ : (den + ρ) * (q - m.start) ≤ (den + ρ) * (q - r) :=
      Nat.mul_le_mul_left _ (by have := hm.start_after; omega)
    omega

/-! ## A supervised subscription `max_latency` -/

/-- **The late-take monitor meets `SupervisedTake`.** Every take is of a
message published no later, with a stamp no later than the publisher's clock
at the publish; a flagged take starts the fallback within `Δ`. Then a take
late against `L'`, with `den·(Lm + g + θ) ≤ (den - ρ)·L'`, is followed by the
fallback within `Δ`. -/
theorem supervised_take_met {σ : Trace} {N : NodeName} {E : EndpointName} {mon : LateMonitor}
    {S : Clock} {fallback : Nat → Prop} {ρ den g θ L' Δ : Nat} (hρ : ρ < den)
    (hk : mon.clock.Drift ρ den g) (ho : Offset S mon.clock θ)
    (hL : den * (mon.bound + g + θ) ≤ (den - ρ) * L')
    (hpub : ∀ i m (t : Nat), σ.Has (.take N E i m) t →
      ∃ (T : TopicName) (s tp : Nat), σ.Published T m s tp ∧ tp ≤ t ∧ mon.stamp m ≤ S.read tp)
    (hreact : ∀ i m (t : Nat), σ.Has (.take N E i m) t → mon.Flags m t →
      ∃ f, fallback f ∧ t ≤ f ∧ f ≤ t + Δ) :
    SupervisedTake σ N E L' fallback Δ := by
  intro i m t ht hlate
  obtain ⟨T, s, tp, hp, htp, hst⟩ := hpub i m t ht
  exact hreact i m t ht (late_take_flagged hρ hk ho hL hp htp hst hlate)

/-! ## The static side: the overrun case -/

/-- **The overrun case fits the FTTI.** If each fault of hazard `H` is the
release of an activation that misses the supervised bound, the reaction is
the fallback, and bound + `Δ` + settle ≤ `ftti`, then `Ftti` holds: the
reaction comes early enough for the safe state to be reached in time. -/
theorem overrun_within_ftti {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {H : HazardName} {L Δ ftti settle h : Nat}
    (hsup : SupervisedPath σ N P outs L (fun f => σ.Has (.react H) f) Δ h)
    (hfault : ∀ (t₀ : Nat), σ.Has (.fault H) t₀ → ∃ a, PathMiss σ N P outs L a t₀)
    (hfit : L + Δ + settle ≤ ftti) : Ftti σ H ftti settle h := by
  intro (t₀ : Nat) ht₀ (hh : t₀ + ftti ≤ h)
  obtain ⟨a, hmiss⟩ := hfault t₀ ht₀
  obtain ⟨f, hf, h₁, h₂⟩ := hsup a t₀ hmiss (by omega)
  exact ⟨f, hf, h₁, show f + settle ≤ t₀ + ftti by omega⟩

end RlmProofs.Monitor
