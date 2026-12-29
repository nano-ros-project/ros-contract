import RlmProofs.Keys.Latency
import RlmProofs.Monitor.Clock

/-!
# The late-take monitor: arrival-only `max_latency`, across two clocks

A subscriber's take is late against `sub.max_latency` (4.3, `Keys.OnTime`)
when more than `L` passed from the message's publish to the take. A monitor
on the receiving node cannot see the publish instant: it sees the stamp the
publisher put on the message, read on the *publisher's* clock, and its own
clock at the take. nano-ros's `late-take-runtime` judges
`receive clock at the take - header.stamp` against the bound.

So the monitor's error has three sources:
* the two clocks disagree at one instant by up to `θ` (`Offset`);
* the receiving clock drifts by `ρ/den` and reads in units of `g`
  (`Clock.Drift`), over the span from publish to take;
* the stamp is the publisher's clock at the publish only if the publisher
  stamped it there. A node that copies its input's stamp to its output, the
  usual ROS convention, sends an *older* stamp, and the monitor then measures
  the age of the data, not the hop (`Example.copied_stamp_false_alarm`).

Two theorems, as for the outage watchdog:
* **complete up to the clock error** (`late_take_flagged`): a take late
  against `L'`, where `den·(Lm + g + θ) ≤ (den - ρ)·L'`, is flagged by a
  monitor with bound `Lm`, provided the stamp is no later than the
  publisher's clock at the publish;
* **sound up to the clock error** (`flagged_take_late`): a flagged take was
  late against `Lm` less the error, `den·Lm < (den + ρ)·(t - tp) + den·(g + θ)`,
  provided the stamp is no earlier than the publisher's clock at the publish.

`L' = Lm + ε` with `ε = ⌈(Lm + g + θ)·ρ/(den - ρ)⌉ + g + θ` meets the first
premise (`slack_sound`), the same form as the outage watchdog's
`ε = ⌈(B + g)·ρ/(den - ρ)⌉ + g`.

A flagged take is reported at the monitor's next check, once for a run of
late windows; when the report comes is not modelled here.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-! ## The error term -/

/-- `⌈x / d⌉` for `0 < d`. -/
def ceilDiv (x d : Nat) : Nat := (x + d - 1) / d

theorem le_mul_ceilDiv {x d : Nat} (hd : 0 < d) : x ≤ d * ceilDiv x d := by
  unfold ceilDiv
  have := Nat.div_add_mod (x + d - 1) d
  have := Nat.mod_lt (x + d - 1) hd
  omega

/-- **The reference span a drifting clock needs**: over `X + ⌈X·ρ/(den - ρ)⌉`
of reference time, a clock with drift `ρ/den` advances at least `X`, in the
multiplied form `Clock.Drift` uses. -/
theorem slack_sound {ρ den : Nat} (h : ρ < den) (X : Nat) :
    den * X ≤ (den - ρ) * (X + ceilDiv (X * ρ) (den - ρ)) := by
  have hc := le_mul_ceilDiv (x := X * ρ) (d := den - ρ) (by omega)
  have : den * X = (den - ρ) * X + X * ρ := by
    rw [Nat.mul_comm X ρ, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt h)]
  rw [this, Nat.mul_add]
  omega

/-- **The outage watchdog's error**: `ε = ⌈(B + g)·ρ/(den - ρ)⌉ + g` makes
`Dref = B + ε` meet `quiet_reported`'s premise `den·(B + g) ≤ (den - ρ)·Dref`.
`B` is the window, plus the allowance for the first gap. -/
theorem outage_epsilon {ρ den : Nat} (h : ρ < den) (B g : Nat) :
    den * (B + g) ≤ (den - ρ) * (B + (ceilDiv ((B + g) * ρ) (den - ρ) + g)) := by
  have := slack_sound h (B + g)
  rw [show B + (ceilDiv ((B + g) * ρ) (den - ρ) + g) = B + g + ceilDiv ((B + g) * ρ) (den - ρ) by
    omega]
  exact this

/-- `ε = ⌈B·ρ/(den - ρ)⌉ + g`, scaling the window but not the granularity,
is short: a clock read in units of 4 that drifts by 10/11 needs a reference
span of 583/1 to be sure of showing 49, and this `ε` gives 543. -/
theorem epsilon_without_granularity_short :
    ¬ (11 * (49 + 4) ≤ (11 - 10) * (49 + (ceilDiv (49 * 10) (11 - 10) + 4))) := by
  decide

/-! ## Two clocks -/

/-- **Clocks `S` and `R` agree to within `θ`** at every reference instant. -/
def Offset (S R : Clock) (θ : Nat) : Prop :=
  ∀ t, S.read t ≤ R.read t + θ ∧ R.read t ≤ S.read t + θ

/-- The receiving node's monitor: its clock, the stamp each message carries,
and the bound it judges a take against. -/
structure LateMonitor where
  clock : Clock
  stamp : MsgId → Nat
  bound : Nat

/-- **The monitor flags the take of `m` at `t`**: its clock at the take,
less the message's stamp, exceeds its bound. A stamp from the future counts
as 0. -/
def LateMonitor.Flags (mon : LateMonitor) (m : MsgId) (t : Nat) : Prop :=
  mon.bound < mon.clock.read t - mon.stamp m

instance (mon : LateMonitor) (m : MsgId) (t : Nat) : Decidable (mon.Flags m t) := by
  unfold LateMonitor.Flags; exact inferInstance

/-! ## Complete up to the clock error -/

/-- **A late take is flagged.** The take of `m` at `t` is late against `L'`
(no publish of `m` up to `t` is within `L'`), `m` was published at `tp ≤ t`,
its stamp is no later than the publisher's clock `S` at `tp`, and `L'` covers
the bound, the granularity and the offset under drift:
`den·(Lm + g + θ) ≤ (den - ρ)·L'`. -/
theorem late_take_flagged {σ : Trace} {mon : LateMonitor} {S : Clock} {ρ den g θ L' : Nat}
    (hρ : ρ < den) (hk : mon.clock.Drift ρ den g) (ho : Offset S mon.clock θ)
    (hL : den * (mon.bound + g + θ) ≤ (den - ρ) * L') {m : MsgId} {t tp : Nat} {T : TopicName}
    {s : Nat} (hpub : σ.Published T m s tp) (htp : tp ≤ t)
    (hstamp : mon.stamp m ≤ S.read tp) (hlate : ¬ OnTime σ L' m t) : mon.Flags m t := by
  have hlong : L' < t - tp := by
    rcases Nat.lt_or_ge L' (t - tp) with h | h
    · exact h
    · exact absurd ⟨T, s, tp, hpub, htp, h⟩ hlate
  unfold LateMonitor.Flags
  have hslow := hk.slow htp
  have hoff := (ho tp).1
  have h₁ : (den - ρ) * L' + (den - ρ) ≤ (den - ρ) * (t - tp) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlong
  have h₂ : den * (mon.bound + g + θ) < den * (mon.clock.read t - mon.clock.read tp + g) := by
    have : 0 < den - ρ := by omega
    omega
  have h₃ : mon.bound + θ < mon.clock.read t - mon.clock.read tp := by
    have := Nat.lt_of_mul_lt_mul_left h₂
    omega
  omega

/-! ## Sound up to the clock error -/

/-- **A flagged take was late, up to the clock error.** If the monitor flags
the take of `m` at `t`, `m` was published at `tp ≤ t`, and its stamp is no
earlier than the publisher's clock at `tp`, then the take came more than the
bound after the publish, less the error:
`den·Lm < (den + ρ)·(t - tp) + den·(g + θ)`. -/
theorem flagged_take_late {mon : LateMonitor} {S : Clock} {ρ den g θ : Nat} (hden : 0 < den)
    (hk : mon.clock.Drift ρ den g) (ho : Offset S mon.clock θ) {m : MsgId} {t tp : Nat}
    (htp : tp ≤ t) (hstamp : S.read tp ≤ mon.stamp m) (hf : mon.Flags m t) :
    den * mon.bound < (den + ρ) * (t - tp) + den * (g + θ) := by
  unfold LateMonitor.Flags at hf
  have hfast := hk.fast htp
  have hoff := (ho tp).2
  have h₁ : mon.clock.read t - mon.stamp m ≤ mon.clock.read t - mon.clock.read tp + θ := by omega
  have h₂ : den * mon.bound < den * (mon.clock.read t - mon.clock.read tp + θ) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hden
  rw [Nat.mul_add] at h₂ ⊢
  omega

end RlmProofs.Monitor
