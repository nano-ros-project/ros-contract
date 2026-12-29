import RlmProofs.Rta.Supply.AsTask
import RlmProofs.Rta.Counting

/-!
# One task charged by a work curve (ros-contract #208)

`Core.withCurve c m I` is the core `c` with task `m` charged by the curve `I`
instead of its cost times its releases: every other field of every task, the
critical sections and the lock protocol are `c`'s. A run keeps the rules of
the one core exactly when it keeps those of the other and the task's work in
every window is within the curve (`ObeysCutExcept.withCurve`): only
`curve_work` reads a task's curve.
-/

namespace RlmProofs.Rta

variable {n : Nat}

/-- `c` with task `m` charged by the curve `I`. -/
def Core.withCurve (c : Core n) (m : Fin n) (I : Curve) : Core n where
  task i := { c.task i with curve := if i = m then some I else (c.task i).curve }
  period_pos i := c.period_pos i
  threshold_le i := c.threshold_le i
  critical := c.critical
  inherit := c.inherit

@[simp] theorem Core.withCurve_curve_self (c : Core n) (m : Fin n) (I : Curve) :
    ((c.withCurve m I).task m).curve = some I := by
  simp [Core.withCurve]

/-- Every field but the curve is `c`'s. -/
@[simp] theorem Core.withCurve_level (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).level = (c.task i).level := rfl

@[simp] theorem Core.withCurve_rank (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).rank = (c.task i).rank := rfl

@[simp] theorem Core.withCurve_threshold (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).threshold = (c.task i).threshold := rfl

@[simp] theorem Core.withCurve_cost (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).cost = (c.task i).cost := rfl

@[simp] theorem Core.withCurve_period (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).period = (c.task i).period := rfl

@[simp] theorem Core.withCurve_jitter (c : Core n) (m i : Fin n) (I : Curve) :
    ((c.withCurve m I).task i).jitter = (c.task i).jitter := rfl

theorem Core.withCurve_curve_ne (c : Core n) {m i : Fin n} (I : Curve) (h : i ≠ m) :
    ((c.withCurve m I).task i).curve = (c.task i).curve := by
  simp [Core.withCurve, h]

end RlmProofs.Rta

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

variable {n : Nat}

/-- **The rules carry over**, given the task's work within its curve. -/
theorem ObeysCutExcept.withCurve {c : Core n} {r : CoreRun n} {U : Nat} {H : Nat → Prop}
    (h : ObeysCutExcept c r U H) {m : Fin n} {I : Curve}
    (hw : (c.task m).level ≤ U → ∀ a Δ N, r.windowWork m a Δ N ≤ I.bound Δ) :
    ObeysCutExcept (c.withCurve m I) r U H where
  releases := h.releases
  in_order := h.in_order
  cost_le := h.cost_le
  only_pending := h.only_pending
  never_idle := h.never_idle
  start := h.start
  preempt := h.preempt
  hold := h.hold
  frozen := h.frozen
  sections := h.sections
  curve_work i J hJ hU := by
    by_cases him : i = m
    · subst him
      simp only [Core.withCurve_curve_self, Option.some.injEq] at hJ
      subst hJ
      exact hw hU
    · rw [Core.withCurve_curve_ne c I him] at hJ
      exact h.curve_work i J hJ hU

end RlmProofs.Rta.Supply

namespace RlmProofs.Rta

open RlmProofs.Rta.Supply

variable {n : Nat}

/-- And `ObeysCut`. -/
theorem ObeysCut.withCurve {c : Core n} {r : CoreRun n} {U : Nat} (h : ObeysCut c r U)
    {m : Fin n} {I : Curve}
    (hw : (c.task m).level ≤ U → ∀ a Δ N, r.windowWork m a Δ N ≤ I.bound Δ) :
    ObeysCut (c.withCurve m I) r U :=
  (Supply.ObeysCut.except h |>.withCurve hw).obeysCut

end RlmProofs.Rta

/-! ## A handler of a set of instants -/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

theorem sum_range_eq_sumTo (h : Nat → Nat) (N : Nat) :
    ((List.range N).map h).sum = sumTo h N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.range_succ, List.sum_append, ih, sumTo]

theorem sumTo_add (f : Nat → Nat) (a Δ : Nat) :
    sumTo f (a + Δ) = sumTo f a + sumTo (fun e => f (a + e)) Δ := by
  induction Δ with
  | zero => rfl
  | succ Δ ih =>
    show sumTo f (a + Δ + 1) = _
    simp only [sumTo, ih]
    omega

theorem sumTo_congr {f g : Nat → Nat} (N : Nat) (h : ∀ k < N, f k = g k) : sumTo f N = sumTo g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumTo, ih fun k hk => h k (by omega), h N (by omega)]

theorem sumTo_zero_of (f : Nat → Nat) (N : Nat) (h : ∀ k < N, f k = 0) : sumTo f N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumTo, ih fun k hk => h k (by omega), h N (by omega)]

/-- **What a window of `[a, a + Δ)` takes of a function**, over any prefix. -/
theorem window_sum_le (g : Nat → Nat) (a Δ N : Nat) :
    ((List.range N).map fun k => if a ≤ k ∧ k < a + Δ then g k else 0).sum ≤
      sumTo (fun e => g (a + e)) Δ := by
  rw [sum_range_eq_sumTo]
  let h := fun k => if a ≤ k ∧ k < a + Δ then g k else 0
  show sumTo h N ≤ _
  have hle : sumTo h N ≤ sumTo h (a + Δ) := by
    rcases Nat.le_total N (a + Δ) with hN | hN
    · exact sumTo_mono h hN
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [sumTo_add h (a + Δ) d, sumTo_zero_of _ d fun k _ => by simp only [h]; split <;> omega]
      omega
  rw [sumTo_add h a Δ, sumTo_zero_of h a fun k hk => by simp [h]; omega] at hle
  refine Nat.le_trans hle (Nat.le_of_eq ?_)
  simp only [Nat.zero_add]
  exact sumTo_congr Δ fun e he => by simp only [h]; split <;> first | rfl | omega

/-- **A handler of a set of instants**: instance `k` arrives at `k` and runs
the one instant `k` when `B k`. -/
def Handler.ofSet (B : Nat → Bool) : Handler where
  cost := 1
  period := 1
  arrival k := k
  dur k := (B k).toNat
  period_pos := Nat.one_pos
  apart _ := Nat.le_refl _
  dur_le_cost k := by cases B k <;> simp
  dur_le_period k := by cases B k <;> simp

theorem Handler.ofSet_at (B : Nat → Bool) (t : Nat) : (Handler.ofSet B).At t ↔ B t = true := by
  constructor
  · rintro ⟨k, h₁, h₂⟩
    simp only [Handler.ofSet] at h₁ h₂
    cases hk : B k
    · simp [hk] at h₂; omega
    · simp only [hk, Bool.toNat_true] at h₂
      obtain rfl : k = t := by omega
      exact hk
  · intro h
    exact ⟨t, Nat.le_refl _, by simp [Handler.ofSet, h]⟩

/-- **The set's work in a window is its count there.** -/
theorem windowWork_ofSet {n : Nat} (r : CoreRun n) (B : Nat → Bool) (a Δ N : Nat) :
    (extendRun r (Handler.ofSet B)).windowWork (Fin.last n) a Δ N ≤ cnt B a Δ := by
  unfold CoreRun.windowWork
  have := window_sum_le (fun k => (B k).toNat) a Δ N
  refine Nat.le_trans (Nat.le_of_eq ?_) this
  congr 1
  apply List.map_congr_left
  intro k _
  simp [extendRun, Handler.ofSet, unemb, src]

end RlmProofs.Rta.Supply
