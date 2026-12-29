import RlmProofs.Time

/-!
# A local clock

A monitor reads its own clock, not the reference time line every trace event
is stamped on. `Clock.read t` is what the clock shows at reference instant
`t`. Two things separate the two:

* **drift**: over a reference interval of length `d`, the clock advances
  between `(1 - ρ/den)·d` and `(1 + ρ/den)·d`;
* **granularity** `g`: a reading is truncated (nano-ros's executor judges
  outage in whole milliseconds), so an elapsed reading can be off by up to
  `g` either way.

Both are stated as inequalities on natural numbers, multiplied out by `den`,
so no division is needed (`Clock.Drift`). An offset between two nodes'
clocks matters only for a bound read across them, and is not modelled here.
-/

namespace RlmProofs.Monitor

/-- What a clock shows at each reference instant. It never runs backwards. -/
structure Clock where
  read : Nat → Nat
  mono : ∀ {a b : Nat}, a ≤ b → read a ≤ read b

/-- **Clock `k` keeps to drift `ρ/den` and granularity `g`** over every
reference interval `[a, b]`: it advances at least `(1 - ρ/den)·(b - a) - g`
and at most `(1 + ρ/den)·(b - a) + g`. -/
structure Clock.Drift (k : Clock) (ρ den g : Nat) : Prop where
  slow : ∀ {a b : Nat}, a ≤ b → (den - ρ) * (b - a) ≤ den * (k.read b - k.read a + g)
  fast : ∀ {a b : Nat}, a ≤ b → den * (k.read b - k.read a) ≤ (den + ρ) * (b - a) + den * g

/-- The reference time line itself, read exactly. -/
def Clock.ideal : Clock := ⟨fun t => t, fun h => h⟩

/-- The ideal clock keeps to no drift and no granularity. -/
theorem Clock.ideal_drift (den : Nat) : Clock.ideal.Drift 0 den 0 :=
  ⟨fun {a b} _ => by simp [Clock.ideal], fun {a b} _ => by simp [Clock.ideal]⟩

/-- A clock read in whole units of `u` (`t / u * u`), as nano-ros's executor
reads its microsecond clock in milliseconds: no drift, granularity `u`. -/
def Clock.truncated (u : Nat) : Clock :=
  ⟨fun t => t / u * u, fun h => Nat.mul_le_mul_right _ (Nat.div_le_div_right h)⟩

theorem Clock.truncated_drift {u : Nat} (hu : 0 < u) (den : Nat) : (Clock.truncated u).Drift 0 den u := by
  refine ⟨fun {a b} hab => ?_, fun {a b} hab => ?_⟩
  all_goals
    simp only [Clock.truncated, Nat.sub_zero, Nat.add_zero, ← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    have h₁ := Nat.div_mul_le_self a u
    have h₂ := Nat.div_mul_le_self b u
    have h₃ := Nat.lt_div_mul_add (a := a) hu
    have h₄ := Nat.lt_div_mul_add (a := b) hu
    have h₅ : a / u * u ≤ b / u * u := Nat.mul_le_mul_right _ (Nat.div_le_div_right hab)
    omega

end RlmProofs.Monitor
