import RlmProofs.Rta.Supply.Levels

/-!
# Ticks and interrupts as lost supply (stage 3 of #32, the supply side of P8)

A **loss source** takes the processor away from every level: the scheduler
tick, or an interrupt source. Each has

* `cost` (`C`): how long one instance can keep the processor from the level,
  from its arrival on;
* `period` (`T`): the least time between two arrivals;
* `arrives`, `runs`: when it arrives, and the instants its handler holds the
  processor.

Its premises are `Sparse` (arrivals at least `T` apart) and `Prompt` (each
instant it runs lies within `C` of an arrival). Then in any window of length
`Δ` it runs for at most `C · ⌈Δ/T⌉` (`runs_le`), and a supply with a valid
SBF still has one when every source's instants are taken out of it:
`SBF Δ − Σ C · ⌈Δ/T⌉` (`valid_after_loss`, `unit_after_loss`), as Prosa's
`valid_pred_sbf_if_blackout_bounded` does for one blackout bound and
RefinedProsa charges overheads.

## The host terms (host-facts.md section 3)

The terms are named as the platform file names them, so a stated loss maps
one to one onto them:

* **the tick**: `period` is `requires.tick_us` (R.tick_us), and `cost` is
  `measured.overheads.tick_handler` (M.ovh.tick_handler), plus
  `overheads.interrupt` (M.ovh.interrupt) unless the platform file declares
  that `tick_handler` includes the entry and exit (`included_in`). A tickless
  target (`tick_us: none`) has no tick source. `tick` builds it, for a tick
  that arrives at every multiple of `T`.
* **an interrupt source**, one row of `measured.interrupts[]` (M.interrupts,
  cited by `name`): `period` is the row's `min_interarrival`
  (M.interrupts.min_interarrival), and `cost` is its `handler`
  (M.interrupts.handler) plus `overheads.interrupt`.

`Prompt` asks that an instance is done within `cost` of its arrival. For the
most urgent interrupt that is its cost. For one that other handlers can delay,
`cost` must be its response time among them, which is larger and still sound.

## Never charged twice

* Today's check charges each `interrupts[]` row as a sporadic task above
  every level (host-facts.md section 3.2). A row is charged by that route or
  as lost supply here, never both: a certificate that states a row as a loss
  source drops it from the task set.
* The same holds for `tick_handler` wherever a realizer charges the tick as
  interfering work.
* `tick_us`'s other charge, the widening of a timer's release (release
  jitter), is not processor time, so it stays in either route.
* The per-job overheads (`overheads.release`, `scheduling`,
  `context_switch`, `crpd`) are part of a task's cost, not a loss source.

`CoreRun` does not model handlers: losses compose at the level of supply.
`level_after_loss_valid` applies them to the supply a level gets (stage 2).
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

/-! ## Counting sparse instants -/

theorem cnt_split (p : Nat → Bool) (a x y : Nat) : cnt p a (x + y) = cnt p a x + cnt p (a + x) y := by
  rw [← countIn_eq_cnt, ← countIn_eq_cnt, ← countIn_eq_cnt, ← Nat.add_assoc]
  exact countIn_split p (Nat.le_add_right a x) (Nat.le_add_right _ y)

/-- `p` holds at instants at least `T` apart. -/
def SparseBy (p : Nat → Bool) (T : Nat) : Prop :=
  ∀ t t', t < t' → p t = true → p t' = true → t + T ≤ t'

theorem sparse_window_le_one {p : Nat → Bool} {T : Nat} (hs : SparseBy p T) (a : Nat) :
    ∀ Δ, Δ ≤ T → cnt p a Δ ≤ 1
  | 0, _ => Nat.zero_le _
  | Δ + 1, hΔ => by
    have ih := sparse_window_le_one hs a Δ (by omega)
    have e : cnt p a (Δ + 1) = cnt p a Δ + (p (a + Δ)).toNat := by simp [cnt, countTo, sumTo]
    rw [e]
    cases hp : p (a + Δ)
    · simp only [Bool.toNat_false]; omega
    · have h0 : cnt p a Δ = 0 := cnt_none Δ fun e' he' => by
        cases hq : p (a + e')
        · rfl
        · have := hs (a + e') (a + Δ) (by omega) hq hp
          omega
      rw [h0]; simp

/-- **A sparse predicate holds at most `⌈Δ/T⌉` times in a window of length `Δ`.** -/
theorem sparse_count {p : Nat → Bool} {T : Nat} (hT : 0 < T) (hs : SparseBy p T) (a Δ : Nat) :
    cnt p a Δ ≤ (Δ + T - 1) / T := by
  by_cases hle : Δ ≤ T
  · rcases Nat.eq_zero_or_pos Δ with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have h1 : 1 ≤ (Δ + T - 1) / T := (Nat.le_div_iff_mul_le hT).mpr (by omega)
      exact Nat.le_trans (sparse_window_le_one hs a Δ hle) h1
  · have hΔ : Δ = T + (Δ - T) := by omega
    have h2 := sparse_count hT hs (a + T) (Δ - T)
    have h1 := sparse_window_le_one hs a T (Nat.le_refl _)
    rw [hΔ, cnt_split]
    have he : T + (Δ - T) + T - 1 = (Δ - T + T - 1) + T := by omega
    rw [he, Nat.add_div_right _ hT]
    omega
termination_by Δ
decreasing_by omega

theorem sum_range_const (C k : Nat) : ((List.range C).map fun _ => k).sum = C * k := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.succ_mul]

/-! ## Loss sources -/

/-- **A source of lost supply**: the tick, or one interrupt source. -/
structure LossSource where
  /-- `C`: `tick_handler`, or a row's `handler`, each plus `overheads.interrupt`. -/
  cost : Nat
  /-- `T`: `tick_us`, or a row's `min_interarrival`. -/
  period : Nat
  arrives : Nat → Bool
  runs : Nat → Bool
  period_pos : 0 < period
  /-- Arrivals at least `period` apart. -/
  sparse : SparseBy arrives period
  /-- Each instant it runs is within `cost` of an arrival. -/
  prompt : ∀ t, runs t = true → ∃ d < cost, d ≤ t ∧ arrives (t - d) = true

/-- `C · ⌈Δ/T⌉`. -/
def LossSource.loss (x : LossSource) (Δ : Nat) : Nat := x.cost * ((Δ + x.period - 1) / x.period)

theorem LossSource.loss_mono (x : LossSource) {Δ Δ' : Nat} (h : Δ ≤ Δ') : x.loss Δ ≤ x.loss Δ' :=
  Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))

/-- **A source runs at most `C · ⌈Δ/T⌉` in a window of length `Δ`.** -/
theorem LossSource.runs_le (x : LossSource) (a Δ : Nat) : cnt x.runs a Δ ≤ x.loss Δ := by
  have hcover := cnt_cover (List.range x.cost)
    (fun d t => decide (d ≤ t) && x.arrives (t - d)) (p := x.runs) (a := a) Δ fun e _ he => by
      obtain ⟨d, hd, hdt, harr⟩ := x.prompt _ he
      exact ⟨d, List.mem_range.mpr hd, by simp [hdt, harr]⟩
  have hper : ∀ d, cnt (fun t => decide (d ≤ t) && x.arrives (t - d)) a Δ ≤
      (Δ + x.period - 1) / x.period := fun d =>
    sparse_count x.period_pos (fun t t' htt' hp hp' => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp hp'
      have := x.sparse (t - d) (t' - d) (by omega) hp.2 hp'.2
      omega) a Δ
  have := sum_le (List.range x.cost) hper
  rw [sum_range_const] at this
  exact Nat.le_trans hcover this

/-- **The tick**: one arrival at every multiple of `tick_us`, its handler
running for the first `tick_handler` of each. -/
def tick (T C : Nat) (hT : 0 < T) : LossSource where
  cost := C
  period := T
  arrives t := decide (t % T = 0)
  runs t := decide (t % T < C)
  period_pos := hT
  sparse t t' h ht ht' := by
    simp only [decide_eq_true_eq] at ht ht'
    have e := Nat.div_add_mod t T
    have e' := Nat.div_add_mod t' T
    rw [ht, Nat.add_zero] at e
    rw [ht', Nat.add_zero] at e'
    have hq : t / T < t' / T := by
      apply Nat.lt_of_mul_lt_mul_left (a := T)
      omega
    have := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this
    omega
  prompt t h := by
    simp only [decide_eq_true_eq] at h
    refine ⟨t % T, h, Nat.mod_le _ _, ?_⟩
    have e := Nat.div_add_mod t T
    simp only [decide_eq_true_eq]
    rw [show t - t % T = T * (t / T) by omega]
    exact Nat.mul_mod_right _ _

/-! ## Supply after the losses -/

/-- The supply left when every source's instants are taken out. -/
def afterLoss (supplied : Nat → Bool) (xs : List LossSource) (t : Nat) : Bool :=
  supplied t && !(xs.any fun x => x.runs t)

/-- `Σ C · ⌈Δ/T⌉` over the sources. -/
def lossOf (xs : List LossSource) (Δ : Nat) : Nat := (xs.map fun x => x.loss Δ).sum

theorem lossOf_mono (xs : List LossSource) {Δ Δ' : Nat} (h : Δ ≤ Δ') : lossOf xs Δ ≤ lossOf xs Δ' :=
  sum_le xs fun x => x.loss_mono h

/-- The supply over a window, less the sources' instants. -/
theorem cnt_after_loss (supplied : Nat → Bool) (xs : List LossSource) (a Δ : Nat) :
    cnt supplied a Δ ≤ cnt (afterLoss supplied xs) a Δ + lossOf xs Δ := by
  have hcover := cnt_cover (none :: xs.map some)
    (fun o t => match o with
      | none => afterLoss supplied xs t
      | some x => x.runs t) (p := supplied) (a := a) Δ fun e _ he => by
      cases hr : xs.any fun x => x.runs (a + e)
      · exact ⟨none, List.mem_cons_self, by simp [afterLoss, he, hr]⟩
      · obtain ⟨x, hx, hrx⟩ := List.any_eq_true.mp hr
        exact ⟨some x, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), hrx⟩
  simp only [List.map_cons, List.sum_cons, List.map_map] at hcover
  have hle := sum_le xs (g := fun x => cnt x.runs a Δ) (h := fun x => x.loss Δ) fun x => x.runs_le a Δ
  unfold lossOf
  refine Nat.le_trans hcover (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq ?_) hle) _)
  rfl

variable {Job : Type}

/-- **The SBF less the losses is valid** for the supply less the sources. -/
theorem valid_after_loss {s : Schedule Job} {d : Delays Job} {supplied : Nat → Bool}
    {ofTask : Job → Prop} {SBF : Nat → Nat} (hv : ValidBusySBF s d supplied ofTask SBF)
    (xs : List LossSource) :
    ValidBusySBF s d (afterLoss supplied xs) ofTask (fun Δ => SBF Δ - lossOf xs Δ) := by
  refine ⟨by simp [hv.1], fun j t₁ t₂ hj hb t h₁ h₂ => ?_⟩
  have hs := hv.2 j t₁ t₂ hj hb t h₁ h₂
  obtain ⟨Δ, rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [show t₁ + Δ - t₁ = Δ by omega] at hs ⊢
  rw [countIn_eq_cnt] at hs ⊢
  have := cnt_after_loss supplied xs t₁ Δ
  show SBF Δ - lossOf xs Δ ≤ _
  omega

theorem unit_after_loss {SBF : Nat → Nat} (hu : UnitSBF SBF) (xs : List LossSource) :
    UnitSBF (fun Δ => SBF Δ - lossOf xs Δ) := by
  intro Δ
  have := hu Δ
  have := lossOf_mono xs (Nat.le_add_right Δ 1)
  show SBF (Δ + 1) - lossOf xs (Δ + 1) ≤ SBF Δ - lossOf xs Δ + 1
  omega

/-- **A level's supply less the ticks and interrupts**: `Δ − Σ more urgent
demand − Σ C · ⌈Δ/T⌉` is a valid unit SBF in every busy interval of a job of
`i`. -/
theorem level_after_loss_valid {n : Nat} {c : Core n} {r : CoreRun n} {i : Fin n}
    (h : ObeysCut c r (c.task i).level) (xs : List LossSource) :
    ValidBusySBF r.schedule (delays c r) (afterLoss (levelSupplied c r i) xs) (fun j => j.task = i)
        (fun Δ => levelSBF c i Δ - lossOf xs Δ) ∧
      UnitSBF (fun Δ => levelSBF c i Δ - lossOf xs Δ) :=
  ⟨valid_after_loss (level_sbf_valid h) xs, unit_after_loss (level_sbf_unit i) xs⟩

/-! ## Not vacuous -/

namespace Example

/-- A tick every 10 units whose handler takes 2. -/
def tick10 : LossSource := tick 10 2 (by decide)

/-- Over 25 units it can take at most 3 handlers' worth, 6. -/
example : tick10.loss 25 = 6 := by decide

/-- And it does take that much: 6 in `[0, 25)`, so the bound is tight. -/
example : cnt tick10.runs 0 25 = 6 := by decide

end Example

end RlmProofs.Rta.Supply
