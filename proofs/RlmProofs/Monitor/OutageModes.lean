import RlmProofs.Monitor.Outage
import RlmProofs.Compose.Silence

/-!
# The outage watchdog across modes: accrual summed over interludes

`sub.max_outage` counts outage only while the current mode's contract has a
path publishing the topic, and it counts the time so spent since the gap
began, **summed across** any interlude in a mode without one
(`Keys.accruedFrom`). `Outage.lean` proves the watchdog for the case where
every mode accrues. This file covers modes.

**The watchdog's count is abstract.** `ModeWatchdog.meas z w` is the outage
the watchdog has counted from `z` when it looks at `w`. Two named premises
tie it to the run:

* `Stamped` (completeness): it counts at least what its clock shows in
  accruing modes from `z` up to `Lp` before the look. A watchdog that
  records the instant of each mode switch and applies it within `Lp` does
  this, because it accrues from the recorded instant, not from the look that
  noticed the switch. The poll lag `Lp` therefore only delays a report
  (nano-ros's executor after GitHub nano-ros #8286).
* `Bounded` (soundness): it never counts more than its clock's span.

A watchdog that **restarts** at each entry into an accruing mode meets
`Bounded` but not `Stamped`. `Example.restart_misses` is a run with a
100 ms bound, 40 ms accruing, an interlude, then 70 ms accruing, in which the
key counts 110 ms while the restarting count never reaches 100.

**What the delay charges.** The bound is raised to `Dref + κ + Lp + P`:
* `Dref` is the accrual over which the clock is sure to show the window and
  the allowance. With `n` accruing stretches in a window, each reading
  truncated to the clock's granularity, it must satisfy
  `den·(B + A + n·g) ≤ (den − ρ)·Dref`: granularity is lost once per
  stretch, not once per gap, because the watchdog reads each stretch's ends
  separately and each reading is floored. `n` is counted per gap, not over
  the run. On a monotonic clock read in nanoseconds `g` is 1 ns, so the term
  is negligible there; it matters for a watchdog that judges in coarser
  units;
* `κ` is the credit lag;
* `Lp` is the poll lag;
* `P` is the wake latency.

With every mode accruing and `Lp = 0`, this is `Outage.lean`'s
`κ + Dref + P`.

**A late-noticed exit over-counts.** A watchdog that notices a switch out
of an accruing mode late has counted the time between; that time is in no
accruing mode. This can only add a report, never lose one. It is allowed:
`Stamped` is a lower bound, and soundness is stated for a gap's length
(`report_has_gap_modes`), which a mode does not change.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- `omega` after unfolding both `Time` and `Duration`: accrual is a
`Duration`, which `Outage.lean`'s `time_omega` leaves folded. -/
local macro "dur_omega" : tactic =>
  `(tactic| ((try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega))

/-! ## Accrual: splitting, stepping, reaching a value -/

theorem accruedFrom_empty {ex : ModeName → Bool} {cur : ModeName}
    {changes : List (Time × ModeName)} {x y : Nat} (h : y ≤ x) :
    accruedFrom ex cur changes x y = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (RlmProofs.Compose.Silence.accrued_le (cur := cur) (changes := changes) (ex := ex) x y) (by dur_omega))

/-- **Accrual splits at any instant in between.** The changes need not be
sorted. -/
theorem accruedFrom_split {ex : ModeName → Bool} :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y z : Nat), x ≤ y → y ≤ z →
      accruedFrom ex cur changes x z =
        accruedFrom ex cur changes x y + accruedFrom ex cur changes y z := by
  intro changes
  induction changes with
  | nil =>
    intro cur x y z hxy hyz
    simp only [accruedFrom]
    split <;> dur_omega
  | cons c rest ih =>
    intro cur x y z hxy hyz
    obtain ⟨t, M⟩ := c
    simp only [accruedFrom]
    have hrec : accruedFrom ex M rest (max x t) z =
        accruedFrom ex M rest (max x t) y + accruedFrom ex M rest (max y t) z := by
      by_cases hty : t ≤ y
      · have e1 : max y t = y := by dur_omega
        rw [e1]
        exact ih M (max x t) y z (by dur_omega) hyz
      · have e1 : max y t = t := by dur_omega
        have e2 : max x t = t := by dur_omega
        rw [e1, e2, accruedFrom_empty (show y ≤ t by dur_omega), Nat.zero_add]
    rw [hrec]
    split <;> dur_omega

/-- Accrual grows with the window's end. -/
theorem accruedFrom_mono_right {ex : ModeName → Bool} {cur : ModeName}
    {changes : List (Time × ModeName)} {x y y' : Nat} (h : y ≤ y') :
    accruedFrom ex cur changes x y ≤ accruedFrom ex cur changes x y' := by
  by_cases hxy : x ≤ y
  · rw [accruedFrom_split changes cur x y y' hxy h]; exact Nat.le_add_right _ _
  · rw [accruedFrom_empty (show y ≤ x by dur_omega)]; exact Nat.zero_le _

/-- One more instant accrues at most one more unit. -/
theorem accruedFrom_succ_le {ex : ModeName → Bool} {cur : ModeName}
    {changes : List (Time × ModeName)} (x y : Nat) :
    accruedFrom ex cur changes x (y + 1) ≤ accruedFrom ex cur changes x y + 1 := by
  by_cases hxy : x ≤ y
  · rw [accruedFrom_split changes cur x y (y + 1) hxy (by dur_omega)]
    have := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := cur) (changes := changes) y (y + 1)
    dur_omega
  · have := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := cur) (changes := changes) x (y + 1)
    dur_omega

/-- **Accrual reaches every value on its way.** If `[s, y)` accrues at least
`D`, some `T` in between has `[s, T)` accrue exactly `D`. -/
theorem accruedFrom_reaches {ex : ModeName → Bool} {cur : ModeName}
    {changes : List (Time × ModeName)} (s D : Nat) :
    ∀ y, D ≤ accruedFrom ex cur changes s y →
      ∃ T, T ≤ y ∧ accruedFrom ex cur changes s T = D := by
  intro y
  induction y with
  | zero =>
    intro h
    change D ≤ accruedFrom ex cur changes s 0 at h
    refine ⟨0, Nat.le_refl _, ?_⟩
    have := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := cur) (changes := changes) s 0
    dur_omega
  | succ y ih =>
    intro h
    change D ≤ accruedFrom ex cur changes s (y + 1) at h
    show ∃ T, T ≤ y + 1 ∧ accruedFrom ex cur changes s T = D
    by_cases hy : D ≤ accruedFrom ex cur changes s y
    · obtain ⟨T, hT, hTD⟩ := ih hy
      exact ⟨T, by dur_omega, hTD⟩
    · have := accruedFrom_succ_le (ex := ex) (cur := cur) (changes := changes) s y
      exact ⟨y + 1, Nat.le_refl _, by dur_omega⟩

/-! ## What the clock shows in accruing modes -/

/-- What clock `k` shows, summed over the stretches of `[x, y)` spent in a
mode `ex` holds of: `accruedFrom` read on the clock. -/
def clockAccrued (k : Clock) (ex : ModeName → Bool) :
    ModeName → List (Time × ModeName) → Nat → Nat → Nat
  | cur, [], x, y => if ex cur then k.read y - k.read x else 0
  | cur, (t, M) :: rest, x, y =>
      (if ex cur then k.read (min y t) - k.read x else 0) + clockAccrued k ex M rest (max x t) y

/-- The number of accruing stretches of `[x, y)` that are not empty. -/
def stretches (ex : ModeName → Bool) :
    ModeName → List (Time × ModeName) → Nat → Nat → Nat
  | cur, [], x, y => if ex cur && decide (x < y) then 1 else 0
  | cur, (t, M) :: rest, x, y =>
      (if ex cur && decide (x < min y t) then 1 else 0) + stretches ex M rest (max x t) y

/-- A timeline has at most one stretch per mode it is in: the changes plus
one. -/
theorem stretches_le_length (ex : ModeName → Bool) :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y : Nat),
      stretches ex cur changes x y ≤ changes.length + 1 := by
  intro changes
  induction changes with
  | nil => intro cur x y; simp only [stretches]; split <;> simp
  | cons c rest ih =>
    intro cur x y
    obtain ⟨t, M⟩ := c
    simp only [stretches, List.length_cons]
    have := ih M (max x t) y
    split <;> dur_omega

/-- A window inside another has no more accruing stretches. -/
theorem stretches_mono (ex : ModeName → Bool) :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x x' y y' : Nat), x ≤ x' → y' ≤ y →
      stretches ex cur changes x' y' ≤ stretches ex cur changes x y := by
  intro changes
  induction changes with
  | nil =>
    intro cur x x' y y' hx hy
    simp only [stretches]
    cases ex cur
    · simp
    · by_cases h : x' < y'
      · have : x < y := by dur_omega
        simp [h, this]
      · simp [h]
  | cons c rest ih =>
    intro cur x x' y y' hx hy
    obtain ⟨t, M⟩ := c
    simp only [stretches]
    have hr := ih M (max x t) (max x' t) y y' (by dur_omega) hy
    cases ex cur
    · simpa using hr
    · by_cases h : x' < min y' t
      · have : x < min y t := by dur_omega
        simp only [h, this, decide_true, Bool.and_self, ↓reduceIte]
        dur_omega
      · simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        split <;> dur_omega

/-- One stretch: the clock's slow bound, or nothing for an empty one. -/
theorem stretch_slow {k : Clock} {ρ den g : Nat} (hk : k.Drift ρ den g) (a b : Nat) :
    (den - ρ) * (b - a) ≤ den * (k.read b - k.read a + (if decide (a < b) then g else 0)) := by
  by_cases hab : a < b
  · simp only [hab, decide_true, ↓reduceIte]
    exact hk.slow (Nat.le_of_lt hab)
  · have : b - a = 0 := by dur_omega
    rw [this, Nat.mul_zero]; exact Nat.zero_le _

/-- **The clock shows the accrual, up to drift and one granule per
stretch.** -/
theorem clockAccrued_slow {k : Clock} {ρ den g : Nat} (hk : k.Drift ρ den g)
    (ex : ModeName → Bool) :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y : Nat),
      (den - ρ) * accruedFrom ex cur changes x y ≤
        den * (clockAccrued k ex cur changes x y + stretches ex cur changes x y * g) := by
  intro changes
  induction changes with
  | nil =>
    intro cur x y
    simp only [accruedFrom, clockAccrued, stretches]
    cases hc : ex cur
    · simp
    · have := stretch_slow hk x y
      by_cases hxy : x < y
      · simp only [hxy, decide_true, ↓reduceIte, Bool.and_self] at this ⊢
        simpa using this
      · simp only [hxy, decide_false, ↓reduceIte, Bool.and_false] at this ⊢
        simpa using this
  | cons c rest ih =>
    intro cur x y
    obtain ⟨t, M⟩ := c
    simp only [accruedFrom, clockAccrued, stretches]
    have hr := ih M (max x t) y
    have hs := stretch_slow hk x (min y t)
    -- name the rest, so the sums below are linear in named atoms
    generalize accruedFrom ex M rest (max x t) y = ar at hr ⊢
    generalize clockAccrued k ex M rest (max x t) y = cr at hr ⊢
    generalize stretches ex M rest (max x t) y = sr at hr ⊢
    cases hc : ex cur
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_and]
      exact hr
    · simp only [↓reduceIte, Bool.true_and]
      generalize hA : k.read (min y t) - k.read x = ca at hs ⊢
      generalize hD : min y t - x = da at hs ⊢
      have hsum := Nat.add_le_add hs hr
      rw [← Nat.mul_add, ← Nat.mul_add] at hsum
      rw [Nat.mul_add]
      by_cases hxt : x < min y t
      · simp only [hxt, decide_true, ↓reduceIte] at hsum ⊢
        have e : ca + g + (cr + sr * g) = ca + cr + (1 + sr) * g := by
          rw [Nat.add_mul, Nat.one_mul]; dur_omega
        rw [e] at hsum
        rw [← Nat.mul_add]; exact hsum
      · simp only [hxt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          Nat.zero_add] at hsum ⊢
        have e : ca + (cr + sr * g) = ca + cr + sr * g := by dur_omega
        rw [e] at hsum
        rw [← Nat.mul_add]; exact hsum

/-- **The clock's accruing stretches never sum past its whole span.** -/
theorem clockAccrued_le_span (k : Clock) (ex : ModeName → Bool) :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y : Nat), x ≤ y →
      clockAccrued k ex cur changes x y ≤ k.read y - k.read x := by
  intro changes
  induction changes with
  | nil =>
    intro cur x y _
    simp only [clockAccrued]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  | cons c rest ih =>
    intro cur x y hxy
    obtain ⟨t, M⟩ := c
    simp only [clockAccrued]
    have m1 : k.read x ≤ k.read (min y t) ∨ y < x ∨ t < x := by
      by_cases h : x ≤ min y t
      · exact .inl (k.mono h)
      · dur_omega
    have hmx : k.read x ≤ k.read (max x t) := k.mono (Nat.le_max_left _ _)
    have hmy : k.read (min y t) ≤ k.read y := k.mono (Nat.min_le_left _ _)
    by_cases hty : max x t ≤ y
    · have hr := ih M (max x t) y hty
      have hmin : k.read (min y t) ≤ k.read (max x t) := k.mono (by dur_omega)
      have hxy' : k.read x ≤ k.read y := k.mono hxy
      split <;> dur_omega
    · have hr : clockAccrued k ex M rest (max x t) y = 0 :=
        clockAccrued_after k ex rest M (max x t) y (by dur_omega)
      have hxy' : k.read x ≤ k.read y := k.mono hxy
      rw [hr, Nat.add_zero]
      split <;> dur_omega
where
  /-- A window that ends before it starts shows nothing. -/
  clockAccrued_after (k : Clock) (ex : ModeName → Bool) :
      ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y : Nat), y ≤ x →
        clockAccrued k ex cur changes x y = 0 := by
    intro changes
    induction changes with
    | nil =>
      intro cur x y h
      simp only [clockAccrued]
      have := k.mono h
      split <;> dur_omega
    | cons c rest ih =>
      intro cur x y h
      obtain ⟨t, M⟩ := c
      simp only [clockAccrued]
      have h1 := ih M (max x t) y (by dur_omega)
      have h2 : k.read (min y t) ≤ k.read x := k.mono (by dur_omega)
      rw [h1]
      split <;> dur_omega

/-- What the clock shows in accruing modes grows with the window's end. -/
theorem clockAccrued_mono_right (k : Clock) (ex : ModeName → Bool) :
    ∀ (changes : List (Time × ModeName)) (cur : ModeName) (x y y' : Nat), y ≤ y' →
      clockAccrued k ex cur changes x y ≤ clockAccrued k ex cur changes x y' := by
  intro changes
  induction changes with
  | nil =>
    intro cur x y y' h
    simp only [clockAccrued]
    have := k.mono h
    split <;> dur_omega
  | cons c rest ih =>
    intro cur x y y' h
    obtain ⟨t, M⟩ := c
    simp only [clockAccrued]
    have hr := ih M (max x t) y y' h
    have hm : k.read (min y t) ≤ k.read (min y' t) := k.mono (by dur_omega)
    split <;> dur_omega

/-! ## The watchdog -/

/-- One instance's watchdog across modes: when it checks and credits, when
its window opens, its window `B` and first allowance `A`, and `meas z w`, the
outage it has counted from `z` when it looks at `w`. -/
structure ModeWatchdog where
  wake : Nat → Bool
  credit : Nat → Bool
  start : Nat
  B : Nat
  A : Nat
  meas : Nat → Nat → Nat

/-- The same watchdog seen as `Outage.lean`'s, for the premises that do not
involve modes (`Wakes`, `Credits`, `Opens`). -/
def ModeWatchdog.base (m : ModeWatchdog) : OutageMonitor :=
  ⟨m.wake, m.credit, m.start, m.B, m.A⟩

/-- **The watchdog reports at `w`**: it checks at `w`, and it has counted the
window since its last credit up to `w`, or, with no credit yet, the window
and the allowance since its start. -/
def ModeWatchdog.Reports (m : ModeWatchdog) (w : Nat) : Prop :=
  m.wake w = true ∧ m.start ≤ w ∧
  ((∃ z, z < w + 1 ∧ (m.start ≤ z ∧ m.credit z = true ∧
      (∀ z', z' < w + 1 → m.start ≤ z' → m.credit z' = true → z' ≤ z) ∧
      m.B ≤ m.meas z w)) ∨
   ((∀ z, z < w + 1 → m.start ≤ z → m.credit z = false) ∧ m.B + m.A ≤ m.meas m.start w))

/-- **Stamped within `Lp`**: from any `z`, the watchdog counts at least what
clock `k` shows in the accruing modes of timeline `tl` up to `Lp` before it
looks. -/
def Stamped (m : ModeWatchdog) (k : Clock) (tl : ModeTimeline) (ex : ModeName → Bool)
    (Lp : Nat) : Prop :=
  ∀ z w, z ≤ w → clockAccrued k ex tl.initial tl.changes z (w - Lp) ≤ m.meas z w

/-- **Bounded by the clock**: the watchdog never counts more than its clock
shows over the whole span. -/
def Bounded (m : ModeWatchdog) (k : Clock) : Prop :=
  ∀ z w, z ≤ w → m.meas z w ≤ k.read w - k.read z

/-- **A realizer exists.** The watchdog that counts exactly what its clock
shows in accruing modes, with the switch instants recorded, is stamped with
no lag and bounded. -/
theorem exact_stamped_bounded (wake credit : Nat → Bool) (start B A : Nat) (k : Clock)
    (tl : ModeTimeline) (ex : ModeName → Bool) :
    let m : ModeWatchdog :=
      ⟨wake, credit, start, B, A, fun z w => clockAccrued k ex tl.initial tl.changes z w⟩
    Stamped m k tl ex 0 ∧ Bounded m k :=
  ⟨fun z w _ => by simp, fun z w h => clockAccrued_le_span k ex tl.changes tl.initial z w h⟩

/-! ## Complete up to the detection delay -/

/-- **A gap that accrues enough is reported.** From a gap start `s` (the
creation, or an on-time take), when `[s, T)` accrues `Dref + κ` and no
on-time take follows up to `T + Lp + P`, the watchdog reports at a wake in
`[T + Lp, T + Lp + P]`. -/
theorem accrued_reported {σ : Trace} {tl : ModeTimeline} {ex : ModeName → Bool}
    {N : NodeName} {E : EndpointName} {i : Nat} {L : Nat}
    {m : ModeWatchdog} {k : Clock} {ρ den g n P κ Lp Dref : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g) (hw : Wakes m.base P) (hc : Credits σ N E i L m.base κ)
    (ho : Opens σ N E i L m.base) (hst : Stamped m k tl ex Lp)
    (hD : den * (m.B + m.A + n * g) ≤ (den - ρ) * Dref) {s T : Nat}
    (hs : s = m.start ∨ OnTimeTakeAt σ N E i L s) (hsT : s ≤ T)
    (hT : tl.accrued ex s T = Dref + κ)
    (hn : stretches ex tl.initial tl.changes s T ≤ n)
    (quiet : ∀ x, s < x → x ≤ T + Lp + P → ¬ OnTimeTakeAt σ N E i L x) :
    ∃ w, m.Reports w ∧ T + Lp ≤ w ∧ w ≤ T + Lp + P := by
  obtain ⟨w, hwk, hw₁, hw₂⟩ := hw (T + Lp)
  have hstart : m.start ≤ s := by
    rcases hs with h | h
    · exact Nat.le_of_eq h.symm
    · exact ho.before s h
  have hTs : s + Dref + κ ≤ T := by
    have := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := tl.initial) (changes := tl.changes) s T
    unfold ModeTimeline.accrued at hT; dur_omega
  -- from any `z` in `[s, s + κ]`, the clock shows the window and allowance by `w`
  have shows : ∀ z, s ≤ z → z ≤ s + κ → m.B + m.A ≤ m.meas z w := by
    intro z hsz hzk
    have hzT : z ≤ T := by dur_omega
    -- `[z, T)` accrues at least `Dref`: `[s, z)` accrues at most `κ`
    have hacc : Dref ≤ tl.accrued ex z T := by
      have hsplit := accruedFrom_split (ex := ex) tl.changes tl.initial s z T hsz hzT
      have hsz' := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := tl.initial)
        (changes := tl.changes) s z
      unfold ModeTimeline.accrued at hT ⊢
      dur_omega
    have h₁ := clockAccrued_slow hk ex tl.changes tl.initial z T
    -- `[z, T)` lies inside the gap's `[s, T)`, so it has no more stretches
    have h₂ : stretches ex tl.initial tl.changes z T ≤ n :=
      Nat.le_trans (stretches_mono ex tl.changes tl.initial s z T T hsz (Nat.le_refl _)) hn
    have h₃ : (den - ρ) * Dref ≤ (den - ρ) * tl.accrued ex z T :=
      Nat.mul_le_mul_left _ hacc
    have h₄ : den * (m.B + m.A + n * g) ≤
        den * (clockAccrued k ex tl.initial tl.changes z T + n * g) := by
      unfold ModeTimeline.accrued at h₃
      have h₅ : den * (clockAccrued k ex tl.initial tl.changes z T +
          stretches ex tl.initial tl.changes z T * g) ≤
          den * (clockAccrued k ex tl.initial tl.changes z T + n * g) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _)
      exact Nat.le_trans hD (Nat.le_trans h₃ (Nat.le_trans h₁ h₅))
    have hB := Nat.le_of_mul_le_mul_left h₄ hden
    -- the watchdog looks at `w ≥ T + Lp`, so it has counted `[z, T)` at least
    have hmono := clockAccrued_mono_right k ex tl.changes tl.initial z T (w - Lp)
      (by dur_omega)
    have := hst z w (by dur_omega)
    dur_omega
  refine ⟨w, ⟨hwk, by dur_omega, ?_⟩, hw₁, hw₂⟩
  by_cases hany : ∃ z, z ≤ w ∧ (m.start ≤ z ∧ m.credit z = true)
  · obtain ⟨z, hz, ⟨hzs, hzc⟩, hmax⟩ := exists_greatest _ w hany
    obtain ⟨x, hx, hxz, hzx⟩ := hc.genuine z hzc hzs
    have hxs : x ≤ s := by
      rcases Nat.lt_or_ge s x with h | h
      · exact absurd hx (quiet x h (by dur_omega))
      · exact h
    -- the last credit is no earlier than the gap's start
    have hsz : s ≤ z := by
      rcases hs with h | h
      · dur_omega
      · obtain ⟨z', hz'c, hsz', hz's⟩ := hc.credited s h
        have := hmax z' (by dur_omega) ⟨by dur_omega, hz'c⟩
        dur_omega
    refine .inl ⟨z, by dur_omega, hzs, hzc, fun z' hz' hz's hz'c => hmax z' (by dur_omega) ⟨hz's, hz'c⟩, ?_⟩
    have := shows z hsz (by dur_omega)
    dur_omega
  · have hss : s = m.start := by
      rcases hs with h | h
      · exact h
      · obtain ⟨z', hz'c, hsz', hz's⟩ := hc.credited s h
        exact absurd ⟨z', by dur_omega, by have := ho.before s h; dur_omega, hz'c⟩ hany
    refine .inr ⟨fun z hz hzs => ?_, ?_⟩
    · cases hcz : m.credit z
      · rfl
      · exact absurd ⟨z, by dur_omega, hzs, hcz⟩ hany
    · have := shows m.start (by dur_omega) (by dur_omega)
      exact this

/-- **C1 for `max_outage` across modes, complete up to the detection
delay.** Every created instance watched (`Watched` for the mode-free
premises) and stamped within `Lp`; every gap of the judged prefix (from a
creation or an on-time take, with no on-time take inside) holding at most
`n` accruing stretches, a count per gap, not over the run; every instance
with an on-time take created. Then a run that
violates `max_outage` with its bound raised to `Dref + κ + Lp + P` has a
report from the violating instance's watchdog before the end of the judged
prefix. Accrual is summed across interludes, as the key counts it. -/
theorem outage_reported_modes {σ : Trace} {tl : ModeTimeline} {ex : ModeName → Bool}
    {N : NodeName} {E : EndpointName} {L : Nat}
    {mon : Nat → ModeWatchdog} {k : Clock} {ρ den g n P κ Lp Dref h : Nat} (hden : 0 < den)
    (hk : k.Drift ρ den g)
    (hm : ∀ i, (∃ c, σ.Has (.create N E i) c) →
      Watched σ N E i L (mon i).base κ P ∧ Stamped (mon i) k tl ex Lp)
    (hcreated : ∀ i x, OnTimeTakeAt σ N E i L x → ∃ c, σ.Has (.create N E i) c)
    (hn : ∀ i s y, (s = (mon i).start ∨ OnTimeTakeAt σ N E i L s) → y ≤ h →
      NoOnTimeTakeBetween σ N E i L s y → stretches ex tl.initial tl.changes s y ≤ n)
    (hD : ∀ i, den * ((mon i).B + (mon i).A + n * g) ≤ (den - ρ) * Dref)
    {A : Nat}
    (hv : ¬ MaxOutage σ tl ex N E L (Dref + κ + Lp + P) (some A) h) :
    ∃ i w, (mon i).Reports w ∧ w < h + 1 := by
  -- one gap `[s, y)` that accrues more than the raised bound is reported
  have one : ∀ i s y, (∃ c, σ.Has (.create N E i) c) →
      (s = (mon i).start ∨ OnTimeTakeAt σ N E i L s) →
      y ≤ h → NoOnTimeTakeBetween σ N E i L s y →
      Dref + κ + Lp + P < tl.accrued ex s y → ∃ w, (mon i).Reports w ∧ w < h + 1 := by
    intro i s y hcr hs hyh hnb hlong
    obtain ⟨W, hst⟩ := hm i hcr
    obtain ⟨T₀, hT₀y, hT₀⟩ := accruedFrom_reaches (ex := ex) (cur := tl.initial)
      (changes := tl.changes) s (Dref + κ) y (by unfold ModeTimeline.accrued at hlong; dur_omega)
    have hsy : s ≤ y := by
      have := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := tl.initial)
        (changes := tl.changes) s y
      unfold ModeTimeline.accrued at hlong; dur_omega
    -- an instant no earlier than `s` at which `[s, ·)` has accrued `Dref + κ`
    obtain ⟨T, hTs, hTy, hT⟩ : ∃ T, s ≤ T ∧ T ≤ y ∧ accruedFrom ex tl.initial tl.changes s T = Dref + κ := by
      by_cases h : s ≤ T₀
      · exact ⟨T₀, h, hT₀y, hT₀⟩
      · refine ⟨s, Nat.le_refl _, hsy, ?_⟩
        rw [accruedFrom_empty (Nat.le_refl s)]
        rw [accruedFrom_empty (show T₀ ≤ s by dur_omega)] at hT₀
        exact hT₀
    -- what accrues after `T` is at most the time after it
    have hrest : Lp + P < y - T := by
      have hsplit := accruedFrom_split (ex := ex) tl.changes tl.initial s T y hTs hTy
      have hle := RlmProofs.Compose.Silence.accrued_le (ex := ex) (cur := tl.initial)
        (changes := tl.changes) T y
      unfold ModeTimeline.accrued at hlong
      dur_omega
    obtain ⟨w, hr, _, hw₂⟩ := accrued_reported hden hk W.wakes W.credits W.opens hst (hD i)
      hs hTs hT
      (Nat.le_trans (stretches_mono ex tl.changes tl.initial s s y T (Nat.le_refl _) hTy)
        (hn i s y hs hyh hnb)) (fun x hx hx' => hnb x hx (by dur_omega))
    exact ⟨w, hr, by dur_omega⟩
  unfold MaxOutage at hv
  rcases (Classical.not_and_iff_not_or_not.mp hv) with hv | hv
  · simp only [Classical.not_forall, Option.getD_some] at hv
    obtain ⟨i, c, y, hcre, _, hend, hnb, hlong⟩ := hv
    have W := (hm i ⟨c, hcre⟩).1
    have hcs := W.opens.once c hcre
    obtain ⟨w, hr, hw⟩ := one i c y ⟨c, hcre⟩ (.inl hcs) hend.1 hnb (by dur_omega)
    exact ⟨i, w, hr, hw⟩
  · simp only [Classical.not_forall] at hv
    obtain ⟨i, x, y, _, hx, _, hend, hnb, hlong⟩ := hv
    obtain ⟨w, hr, hw⟩ := one i x y (hcreated i x hx) (.inr hx) hend.1 hnb (by dur_omega)
    exact ⟨i, w, hr, hw⟩

/-! ## Sound up to clock error -/

/-- A bounded watchdog's report is a report of `Outage.lean`'s watchdog on
the same clock: what it counted is no more than what the clock shows. -/
theorem reports_base {m : ModeWatchdog} {k : Clock} (hb : Bounded m k) {w : Nat}
    (hr : m.Reports w) : Reports m.base k w := by
  obtain ⟨hwk, hsw, hr⟩ := hr
  refine ⟨hwk, hsw, ?_⟩
  rcases hr with ⟨z, hz, hzs, hzc, hmax, hB⟩ | ⟨hnone, hB⟩
  · exact .inl ⟨z, hz, hzs, hzc, hmax, Nat.le_trans hB (hb z w (by dur_omega))⟩
  · exact .inr ⟨hnone, Nat.le_trans hB (hb m.start w hsw)⟩

/-- **C1 for `max_outage` across modes, sound up to clock error.** A report
of a bounded watchdog at `w` names a gap start `s`, the creation or an
on-time take, with no on-time take after it up to the last `κ` before `w`,
and whose reference length to `w` is at least the window less the clock's
error. It bounds the gap's length, not its accrual: a switch out of an
accruing mode noticed late is counted as accruing, which can add a report
the key would not give (a false alarm), never lose one. -/
theorem report_has_gap_modes {σ : Trace} {N : NodeName} {E : EndpointName} {i : Nat}
    {L : Nat} {m : ModeWatchdog} {k : Clock} {ρ den g κ : Nat} (hk : k.Drift ρ den g)
    (hb : Bounded m k) (hc : Credits σ N E i L m.base κ) (ho : Opens σ N E i L m.base)
    {w : Nat} (hr : m.Reports w) :
    ∃ s, (s = m.start ∨ OnTimeTakeAt σ N E i L s) ∧ s ≤ w ∧
      NoOnTimeTakeBetween σ N E i L s (w + 1 - κ) ∧
      den * m.B ≤ (den + ρ) * (w - s) + den * g :=
  report_has_gap hk hc ho (reports_base hb hr)

/-! ## A watchdog that restarts at each entry misses a violation -/

namespace Example

/-- Accruing in `"on"`, not in `"off"`. -/
def onMode : ModeName → Bool := fun M => M == "on"

/-- 40 ms on, an interlude off from 40 to 100, on again from 100. -/
def tl : ModeTimeline := ⟨"on", [(40, "off"), (100, "on")]⟩

/-- The key counts 110 ms of outage over `[0, 170)`: 40 before the
interlude and 70 after it. Against a 100 ms bound that is a violation. -/
theorem key_counts_110 : tl.accrued onMode 0 170 = 110 := by decide

/-- A stamped watchdog on the ideal clock has counted the bound 60 ms after
the re-entry: 40 + 60 = 100. -/
theorem stamped_reaches_bound_at_160 :
    clockAccrued Clock.ideal onMode tl.initial tl.changes 0 160 = 100 := by decide

/-- What a watchdog that restarts its clock at each entry into an accruing
mode counts at `w`: the time since the last entry (or since `z`, if later),
while in `"on"`. -/
def restartMeas (z w : Nat) : Nat :=
  if w < 40 then w - z
  else if w < 100 then 0
  else w - max z 100

/-- **It never counts 100 over the run:** at every instant up to 170 the
restarting count from the start is below the bound, so it never reports,
while the key counts 110. -/
theorem restart_misses : ∀ w, w < 171 → restartMeas 0 w < 100 := by
  intro w hw
  unfold restartMeas
  split
  · dur_omega
  · split
    · dur_omega
    · dur_omega

/-- And it is not stamped: at 160 it counts 60 where the clock shows 100 in
accruing modes. -/
theorem restart_not_stamped :
    restartMeas 0 160 < clockAccrued Clock.ideal onMode tl.initial tl.changes 0 160 := by
  decide

end Example

end RlmProofs.Monitor
