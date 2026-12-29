import RlmProofs.Keys.Outage
import RlmProofs.Monitor.Clock

/-!
# The outage watchdog: complete up to its detection delay, sound up to clock error

A run-time monitor for `sub.max_outage` (4.3, `Keys.MaxOutage`), modelled on
nano-ros's executor watchdog: it **checks** at wake-ups, **credits** each
on-time take some time after the take, and **reports** when its own clock
shows the window `B` elapsed since the last credit (`B` plus the discovery
allowance `A` since the subscription's creation, before any credit).

A sampling monitor cannot report *every* violation: a breach that ends
before the monitor's next look, or whose last take was credited late, is
never seen (`Example.short_breach_missed`). So monitor soundness (C1) is two
statements here:

* **complete up to a detection delay Δ** (`outage_reported`): a run that
  violates `max_outage` with the bound raised by `Δ = κ + Dref + P - B` is
  reported, before the end of the judged prefix;
* **sound up to clock error** (`report_has_gap`): a report at `w` implies a
  gap of the predicate's own kind (from the creation or an on-time take, with
  no on-time take after it) that the monitor's clock measured as at least
  `B`, so of reference length at least `den·(B - g)/(den + ρ)`, up to the
  last `κ` before the report, whose takes may not be credited yet.

The premises are named hypotheses, so a realizer can see which it must
monitor or argue (`Wakes`, `Credits`, `Clock.Drift`, and the instance's
single creation before every take). Outage accrues in every mode here
(`expected` holds of every mode); mode-dependent accrual is not covered.

**Against the static charge.** nano-ros's FTTI budget charges a silence's
detection as the subscriber's `max_outage`, `B`. The watchdog reports up to
`κ + Dref + P` after the last on-time take, where `Dref ≥ B` covers drift and
granularity, so detection exceeds the charge by up to `κ + (Dref - B) + P`:
the credit lag, the clock error and the wake latency
(`Example.detection_exceeds_charge`, a run that meets every premise and is
reported 2 later than `B` after the last take).
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- `omega`, after unfolding `Time`: `omega` reads only variables of type
`Nat`, and an instant bound by a `Keys` definition has type `Time`. -/
scoped macro "time_omega" : tactic => `(tactic| ((try unfold RlmProofs.Time at *) <;> omega))

/-- One instance's watchdog: when it checks, when it credits an on-time take,
when its window opens (the instance's creation), the window `B` and the first
window's allowance `A`. -/
structure OutageMonitor where
  wake : Nat → Bool
  credit : Nat → Bool
  start : Nat
  B : Nat
  A : Nat

/-- **The watchdog reports at `w`**: it checks at `w`, and its clock shows the
window elapsed since the last credit up to `w`, or, with no credit yet, the
window and the allowance since its start. -/
def Reports (m : OutageMonitor) (k : Clock) (w : Nat) : Prop :=
  m.wake w = true ∧ m.start ≤ w ∧
  ((∃ z, z < w + 1 ∧ (m.start ≤ z ∧ m.credit z = true ∧
      (∀ z', z' < w + 1 → m.start ≤ z' → m.credit z' = true → z' ≤ z) ∧
      m.B ≤ k.read w - k.read z)) ∨
   ((∀ z, z < w + 1 → m.start ≤ z → m.credit z = false) ∧ m.B + m.A ≤ k.read w - k.read m.start))

instance (m : OutageMonitor) (k : Clock) (w : Nat) : Decidable (Reports m k w) := by
  unfold Reports; exact inferInstance

/-! ## The premises -/

/-- **The watchdog wakes within `P`** of any instant. In nano-ros the
executor arms a wake for the earliest window close (`silence_next_due_us`),
so `P` is that wake's latency: the timer's release jitter plus the time to
reach the check at the start of a pass. -/
def Wakes (m : OutageMonitor) (P : Nat) : Prop :=
  ∀ t, ∃ w, m.wake w = true ∧ t ≤ w ∧ w ≤ t + P

/-- **Credits are the on-time takes, each within `κ`.** Every on-time take of
the instance is credited within `κ` (nano-ros credits a pass's takes at the
end of the pass, so `κ` is a pass's length), and every credit is one
(observation: the monitor sees every on-time take, and nothing else). -/
structure Credits (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) (κ : Nat) : Prop where
  credited : ∀ x, OnTimeTakeAt σ N E i L x → ∃ z, m.credit z = true ∧ x ≤ z ∧ z ≤ x + κ
  genuine : ∀ z, m.credit z = true → m.start ≤ z →
    ∃ x, OnTimeTakeAt σ N E i L x ∧ x ≤ z ∧ z ≤ x + κ

/-- **The window opens at the instance's only creation, before every take.** -/
structure Opens (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) : Prop where
  created : σ.Has (.create N E i) m.start
  once : ∀ c, σ.Has (.create N E i) c → c = m.start
  before : ∀ x, OnTimeTakeAt σ N E i L x → m.start ≤ x

/-! ## Helpers -/

/-- The largest instant up to `n` at which `p` holds, when one does. -/
theorem exists_greatest (p : Nat → Prop) :
    ∀ n, (∃ x, x ≤ n ∧ p x) → ∃ x, x ≤ n ∧ p x ∧ ∀ y, y ≤ n → p y → y ≤ x := by
  intro n
  induction n with
  | zero =>
    rintro ⟨x, hx, hp⟩
    refine ⟨x, hx, hp, fun y hy _ => ?_⟩
    time_omega
  | succ n ih =>
    intro h
    by_cases hn : p (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, hn, fun y hy _ => hy⟩
    · obtain ⟨x, hx, hp⟩ := h
      have hx' : x ≤ n := by
        rcases Nat.lt_or_ge n x with h' | h'
        · have : x = n + 1 := by time_omega
          subst this; exact absurd hp hn
        · exact h'
      obtain ⟨z, hz, hpz, hmax⟩ := ih ⟨x, hx', hp⟩
      refine ⟨z, by time_omega, hpz, fun y hy hpy => ?_⟩
      rcases Nat.lt_or_ge n y with h' | h'
      · have : y = n + 1 := by time_omega
        subst this; exact absurd hpy hn
      · exact hmax y h' hpy

theorem accrued_step (x y t : Nat) :
    (if y ≤ t then y else t) - x + (y - if x ≤ t then t else x) = y - x := by
  split <;> split <;> omega

/-- With every mode accruing, an interval accrues its length. -/
theorem accruedFrom_all {expected : ModeName → Bool} (hall : ∀ M, expected M = true) :
    ∀ (changes : List (Nat × ModeName)) (cur : ModeName) (x y : Nat),
      accruedFrom expected cur changes x y = y - x := by
  intro changes
  induction changes with
  | nil => intro cur x y; simp [accruedFrom, hall]
  | cons c rest ih =>
    intro cur x y
    obtain ⟨t, M⟩ := c
    simp only [accruedFrom, hall, ↓reduceIte, ih]
    simp only [Nat.min_def, Nat.max_def]
    exact accrued_step x y t

/-! ## Complete up to the detection delay -/

/-- **A quiet stretch is reported.** From a gap start `s` (the creation, or an
on-time take), when no on-time take follows up to `s + κ + Dref + P`, the
watchdog reports at a wake in `[s + κ + Dref, s + κ + Dref + P]`. `Dref` is a
reference length over which the clock is sure to show the window and the
allowance: `den·(B + A + g) ≤ (den - ρ)·Dref`. -/
theorem quiet_reported {σ : Trace} {N : NodeName} {E : EndpointName} {i : Nat} {L : Nat}
    {m : OutageMonitor} {k : Clock} {ρ den g P κ Dref : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g) (hw : Wakes m P) (hc : Credits σ N E i L m κ) (ho : Opens σ N E i L m)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) {s : Nat}
    (hs : s = m.start ∨ OnTimeTakeAt σ N E i L s)
    (quiet : ∀ x, s < x → x ≤ s + κ + Dref + P → ¬ OnTimeTakeAt σ N E i L x) :
    ∃ w, Reports m k w ∧ s + κ + Dref ≤ w ∧ w ≤ s + κ + Dref + P := by
  obtain ⟨w, hwk, hw₁, hw₂⟩ := hw (s + κ + Dref)
  have hstart : m.start ≤ s := by
    rcases hs with rfl | hs
    · exact Nat.le_refl _
    · exact ho.before s hs
  -- the clock shows at least `B + A` over any reference stretch of `Dref`
  have shows : ∀ z, z ≤ w → Dref ≤ w - z → m.B + m.A ≤ k.read w - k.read z := by
    intro z hz hd
    have h₁ := hk.slow hz
    have h₂ : (den - ρ) * Dref ≤ (den - ρ) * (w - z) := Nat.mul_le_mul_left _ hd
    have h₃ : den * (m.B + m.A + g) ≤ den * (k.read w - k.read z + g) :=
      Nat.le_trans hD (Nat.le_trans h₂ h₁)
    have := Nat.le_of_mul_le_mul_left h₃ hden
    time_omega
  refine ⟨w, ⟨hwk, by time_omega, ?_⟩, hw₁, hw₂⟩
  by_cases hany : ∃ z, z ≤ w ∧ (m.start ≤ z ∧ m.credit z = true)
  · obtain ⟨z, hz, ⟨hzs, hzc⟩, hmax⟩ := exists_greatest _ w hany
    -- the last credit is of a take no later than `s`
    obtain ⟨x, hx, hxz, hzx⟩ := hc.genuine z hzc hzs
    have hxs : x ≤ s := by
      rcases Nat.lt_or_ge s x with h | h
      · exact absurd hx (quiet x h (by time_omega))
      · exact h
    refine .inl ⟨z, by time_omega, hzs, hzc, fun z' hz' hz's hz'c => hmax z' (by time_omega) ⟨hz's, hz'c⟩, ?_⟩
    have := shows z hz (by time_omega)
    time_omega
  · refine .inr ⟨fun z hz hzs => ?_, shows m.start (by time_omega) (by time_omega)⟩
    cases hcz : m.credit z
    · rfl
    · exact absurd ⟨z, by time_omega, hzs, hcz⟩ hany

theorem gap_inside {s y x K : Nat} (hlong : ¬ y - s ≤ K) (hx : x ≤ s + K) : x < y := by omega

theorem gap_before {s y h w K : Nat} (hlong : ¬ y - s ≤ K) (hy : y ≤ h) (hw : w ≤ s + K) :
    w < h + 1 := by omega

/-- **The premises for one instance's watchdog**, bundled: it wakes within
`P`, credits within `κ`, and opens at the instance's creation. -/
structure Watched (σ : Trace) (N : NodeName) (E : EndpointName) (i : Nat) (L : Nat)
    (m : OutageMonitor) (κ P : Nat) : Prop where
  wakes : Wakes m P
  credits : Credits σ N E i L m κ
  opens : Opens σ N E i L m

/-- **C1 for `max_outage`, complete up to the detection delay.** With every
mode accruing, every created instance watched (`Watched`) and every instance
with an on-time take created, a run that violates `max_outage` with its bound
raised to `κ + Dref + P` (the watchdog's window `B` plus
`Δ = κ + Dref + P - B`) has a report from the violating instance's watchdog
before the end of the judged prefix. -/
theorem outage_reported {σ : Trace} {tl : ModeTimeline} {expected : ModeName → Bool}
    (hall : ∀ M, expected M = true) {N : NodeName} {E : EndpointName} {L : Nat}
    {mon : Nat → OutageMonitor} {k : Clock} {ρ den g P κ Dref h : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g)
    (hm : ∀ i, (∃ c, σ.Has (.create N E i) c) → Watched σ N E i L (mon i) κ P)
    (hcreated : ∀ i x, OnTimeTakeAt σ N E i L x → ∃ c, σ.Has (.create N E i) c)
    (hD : ∀ i, den * ((mon i).B + (mon i).A + g) ≤ (den - ρ) * Dref)
    {A : Nat}
    (hv : ¬ MaxOutage σ tl expected N E L (κ + Dref + P) (some A) h) :
    ∃ i w, Reports (mon i) k w ∧ w < h + 1 := by
  have acc := fun x y => accruedFrom_all hall tl.changes tl.initial x y
  unfold MaxOutage at hv
  simp only [ModeTimeline.accrued, acc, Option.getD_some] at hv
  rcases (Classical.not_and_iff_not_or_not.mp hv) with hv | hv
  · -- the first gap, from the creation
    simp only [Classical.not_forall] at hv
    obtain ⟨i, (c : Nat), (y : Nat), hcre, (hcy : c ≤ y), hend, hnb,
      (hlong : ¬ y - c ≤ κ + Dref + P + A)⟩ := hv
    have W := hm i ⟨c, hcre⟩
    have hcs := W.opens.once c hcre
    obtain ⟨w, hr, _, hw₂⟩ := quiet_reported hden hk W.wakes W.credits W.opens (hD i) (.inl hcs)
      (fun x hx hx' => hnb x hx (gap_inside hlong (Nat.le_trans hx' (by rw [hcs]; omega))))
    exact ⟨i, w, hr, gap_before hlong hend.1 (Nat.le_trans hw₂ (by rw [hcs]; omega))⟩
  · -- a later gap, from an on-time take
    simp only [Classical.not_forall] at hv
    obtain ⟨i, (x : Nat), (y : Nat), (hxh : x ≤ h), hx, (hxy : x ≤ y), hend, hnb,
      (hlong : ¬ y - x ≤ κ + Dref + P)⟩ := hv
    have W := hm i (hcreated i x hx)
    obtain ⟨w, hr, _, hw₂⟩ := quiet_reported hden hk W.wakes W.credits W.opens (hD i) (.inr hx)
      (fun x' hx' hx'' => hnb x' hx'
        (gap_inside hlong (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hx'')))
    exact ⟨i, w, hr, gap_before hlong hend.1 (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hw₂)⟩

/-! ## Sound up to clock error -/

/-- **C1 for `max_outage`, sound up to clock error.** A report at `w` names a
gap start `s` of the predicate's own kind, the creation or an on-time take,
after which no on-time take happens up to the last `κ` before `w`, and whose
reference length to `w` is at least the window less the clock's error:
`den·B ≤ (den + ρ)·(w - s) + den·g`. -/
theorem report_has_gap {σ : Trace} {N : NodeName} {E : EndpointName} {i : Nat} {L : Nat}
    {m : OutageMonitor} {k : Clock} {ρ den g κ : Nat} (hk : k.Drift ρ den g)
    (hc : Credits σ N E i L m κ) (ho : Opens σ N E i L m) {w : Nat} (hr : Reports m k w) :
    ∃ s, (s = m.start ∨ OnTimeTakeAt σ N E i L s) ∧ s ≤ w ∧
      NoOnTimeTakeBetween σ N E i L s (w + 1 - κ) ∧
      den * m.B ≤ (den + ρ) * (w - s) + den * g := by
  obtain ⟨_, hsw, hr⟩ := hr
  rcases hr with ⟨z, hz, hzs, hzc, hmax, hB⟩ | ⟨hnone, hB⟩
  · -- the last credit, of some on-time take; the gap starts at the last take up to it
    obtain ⟨x₀, hx₀, hx₀z, _⟩ := hc.genuine z hzc hzs
    obtain ⟨s, hsz, hs, hsmax⟩ := exists_greatest (fun x => OnTimeTakeAt σ N E i L x) z ⟨x₀, hx₀z, hx₀⟩
    refine ⟨s, .inr hs, by time_omega, fun x hsx hxw hx => ?_, ?_⟩
    · by_cases hxz : x ≤ z
      · have := hsmax x hxz hx; time_omega
      · -- a take after the last credit, early enough to be credited by `w`
        obtain ⟨z', hz'c, hxz', hz'x⟩ := hc.credited x hx
        have := hmax z' (by time_omega) (by have := ho.before x hx; time_omega) hz'c
        time_omega
    · have h₁ := hk.fast (show z ≤ w by time_omega)
      have h₂ : den * m.B ≤ den * (k.read w - k.read z) := Nat.mul_le_mul_left _ hB
      have h₃ : (den + ρ) * (w - z) ≤ (den + ρ) * (w - s) := Nat.mul_le_mul_left _ (by time_omega)
      time_omega
  · -- no credit yet: the gap runs from the creation
    refine ⟨m.start, .inl rfl, hsw, fun x hsx hxw hx => ?_, ?_⟩
    · obtain ⟨z', hz'c, hxz', hz'x⟩ := hc.credited x hx
      have := hnone z' (by time_omega) (by time_omega)
      rw [hz'c] at this
      exact absurd this (by decide)
    · have h₁ := hk.fast hsw
      have h₂ : den * m.B ≤ den * (k.read w - k.read m.start) :=
        Nat.mul_le_mul_left _ (by time_omega)
      time_omega

end RlmProofs.Monitor
