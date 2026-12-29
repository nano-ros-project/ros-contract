import RlmProofs.Rta.Supply.Server

/-!
# A periodic server's demand on the levels below it (P7, #35)

`Server.lean` bounds what a budget of `Q` per period `P` **gives** its own
level. This file bounds what it **takes** from the levels it preempts.

* `PeriodicDemandCap P Q runs`: the server runs at most `Q` instants in each
  period `[k·P, (k+1)·P)`, wherever they fall. That is what an enforced
  budget guarantees, replenished at each period's start, and it covers a
  deferrable server, the worst case: a budget kept until the end of one period
  and spent again at the start of the next.
* `window_align_demand`: per alignment, mirroring `alignSupply`, a window
  `h` short of the next boundary holds at most `min h Q` in its head, `Q` per
  full period, and `min τ Q` in its tail.
* `server_demand_window`: so every window of length `Δ` holds at most
  `serverDemand P Q Δ = min Δ (⌈(Δ + P − Q)/P⌉·Q)`, the demand of a task of
  cost `Q`, period `P` and release jitter `P − Q`
  (`align_le_jitter` carries each alignment to that form).
* `valid_after_runs`, `unit_after_runs`: any instants bounded so, taken out
  of a supply with a valid unit SBF, leave `SBF Δ − D Δ`, valid and unit.
  `level_after_server_valid` applies it to a level's supply (`levelSBF`).
* `ServerDemandExample`: the pair together, `P = 5`, `Q = 2` above a lower
  task bounded through aRSA.

Deferrable and sporadic servers are not told apart: the cap is what both
guarantee.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

/-- At most `Q` instants run in each period. -/
def PeriodicDemandCap (P Q : Nat) (runs : Nat → Bool) : Prop :=
  ∀ k, countIn runs (k * P) (k * P + P) ≤ Q

/-- The demand a window of length `Δ` can hold when it is `h` short of the
next period boundary: its head, `(Δ - h) / P` full periods, and its tail. -/
def alignDemand (P Q h Δ : Nat) : Nat :=
  if Δ ≤ h then min Δ Q
  else min h Q + (Δ - h) / P * Q + min ((Δ - h) % P) Q

/-- **A periodic server's demand bound**: at most the window, and at most a
task of cost `Q`, period `P` and jitter `P − Q`. -/
def serverDemand (P Q Δ : Nat) : Nat := min Δ ((Δ + (P - Q) + P - 1) / P * Q)

/-! ## Counting inside periods -/

/-- A stretch inside one period holds at most `Q`, and at most its length. -/
theorem inside_period_demand {P Q : Nat} {runs : Nat → Bool} (hc : PeriodicDemandCap P Q runs)
    {k x y : Nat} (hx : k * P ≤ x) (hxy : x ≤ y) (hy : y ≤ k * P + P) :
    countIn runs x y ≤ min (y - x) Q := by
  have h := hc k
  have e₁ := countIn_split runs hx (Nat.le_trans hxy hy)
  have e₂ := countIn_split runs hxy hy
  have hl := countIn_le_len runs x (y - x)
  rw [show x + (y - x) = y by omega] at hl
  exact Nat.le_min.mpr ⟨hl, by omega⟩

/-- `m` full periods hold at most `m·Q`. -/
theorem full_periods_demand {P Q : Nat} {runs : Nat → Bool} (hc : PeriodicDemandCap P Q runs) (k : Nat) :
    ∀ m, countIn runs (k * P) (k * P + m * P) ≤ m * Q
  | 0 => by simp [countIn]
  | m + 1 => by
    have ih := full_periods_demand hc k m
    have h := hc (k + m)
    have e := countIn_split runs (Nat.le_add_right (k * P) (m * P))
      (show k * P + m * P ≤ k * P + (m + 1) * P by rw [Nat.succ_mul]; omega)
    rw [show (k + m) * P = k * P + m * P by rw [Nat.add_mul]] at h
    rw [show k * P + (m + 1) * P = k * P + m * P + P by rw [Nat.succ_mul]; omega] at e ⊢
    rw [Nat.succ_mul]
    omega

/-- **Every window holds at most what its alignment allows.** -/
theorem window_align_demand {P Q : Nat} (hP : 0 < P) {runs : Nat → Bool}
    (hc : PeriodicDemandCap P Q runs) (a Δ : Nat) :
    countIn runs a (a + Δ) ≤ alignDemand P Q ((P - a % P) % P) Δ := by
  obtain ⟨kb, hkb, hhead, hlt⟩ := next_boundary hP a
  generalize (P - a % P) % P = h at hkb hhead hlt ⊢
  unfold alignDemand
  split
  · next hΔ =>
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · obtain rfl : Δ = 0 := by omega
      simp [countIn]
    · obtain ⟨hq, rfl⟩ := hhead hpos
      have := inside_period_demand hc (k := a / P) hq (Nat.le_add_right a Δ)
        (by rw [Nat.succ_mul] at hkb; omega)
      rwa [show a + Δ - a = Δ by omega] at this
  · next hΔ =>
    have e := Nat.div_add_mod (Δ - h) P
    have hτ := Nat.mod_lt (Δ - h) hP
    rw [Nat.mul_comm] at e
    generalize (Δ - h) / P = m at e ⊢
    generalize (Δ - h) % P = τ at e hτ ⊢
    -- the head
    have hd : countIn runs a (kb * P) ≤ min h Q := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · rw [show kb * P = a by omega]
        simp [countIn]
      · obtain ⟨hq, hk⟩ := hhead hpos
        have hkP : kb * P = a / P * P + P := by rw [hk, Nat.succ_mul]
        have := inside_period_demand hc (k := a / P) hq (show a ≤ kb * P by omega) (by omega)
        rwa [show kb * P - a = h by omega] at this
    -- the full periods
    have hm := full_periods_demand hc kb m
    -- the tail
    have ht := inside_period_demand hc (k := kb + m) (x := kb * P + m * P) (y := kb * P + m * P + τ)
      (Nat.le_of_eq (Nat.add_mul _ _ _)) (Nat.le_add_right _ _) (by rw [Nat.add_mul]; omega)
    rw [show kb * P + m * P + τ - (kb * P + m * P) = τ by omega,
      show kb * P + m * P + τ = a + Δ by omega] at ht
    have s₁ := countIn_split runs (show a ≤ kb * P by omega) (show kb * P ≤ a + Δ by omega)
    have s₂ := countIn_split runs (Nat.le_add_right (kb * P) (m * P))
      (show kb * P + m * P ≤ a + Δ by omega)
    omega

/-! ## To the jitter form -/

/-- `c ≤ ⌈x/P⌉` from `c·P < x + P`. -/
theorem le_ceil {P c x : Nat} (hP : 0 < P) (h : c * P + 1 ≤ x + P) : c ≤ (x + P - 1) / P :=
  (Nat.le_div_iff_mul_le hP).mpr (by omega)

/-- **Each alignment is within the jitter form.** -/
theorem align_le_jitter {P Q h : Nat} (hP : 0 < P) (hQ : Q ≤ P) (Δ : Nat) :
    alignDemand P Q h Δ ≤ (Δ + (P - Q) + P - 1) / P * Q := by
  unfold alignDemand
  split
  · next hΔ =>
    rcases Nat.eq_zero_or_pos Δ with rfl | hpos
    · simp
    · have := le_ceil (c := 1) (x := Δ + (P - Q)) hP (by omega)
      exact Nat.le_trans (Nat.min_le_right _ _) (by simpa using Nat.mul_le_mul_right Q this)
  · next hΔ =>
    have e := Nat.div_add_mod (Δ - h) P
    have hτ := Nat.mod_lt (Δ - h) hP
    rw [Nat.mul_comm] at e
    generalize (Δ - h) / P = m at e ⊢
    generalize (Δ - h) % P = τ at e hτ ⊢
    generalize hM : m * P = M at e
    -- head and tail together hold at most `c·Q`, where `c` periods of the
    -- jitter form cover them
    by_cases hsm : h + τ ≤ Q
    · rcases Nat.eq_zero_or_pos (h + τ) with h0 | hpos
      · have hc : m ≤ (Δ + (P - Q) + P - 1) / P := le_ceil hP (by rw [hM]; omega)
        have := Nat.mul_le_mul_right Q hc
        have : min h Q + min τ Q = 0 := by omega
        omega
      · have hc : m + 1 ≤ (Δ + (P - Q) + P - 1) / P :=
          le_ceil hP (by rw [Nat.succ_mul, hM]; omega)
        have := Nat.mul_le_mul_right Q hc
        rw [Nat.succ_mul] at this
        have : min h Q + min τ Q ≤ Q := by omega
        omega
    · have hc : m + 2 ≤ (Δ + (P - Q) + P - 1) / P :=
        le_ceil hP (by rw [Nat.add_mul, hM]; omega)
      have := Nat.mul_le_mul_right Q hc
      rw [Nat.add_mul] at this
      have : min h Q + min τ Q ≤ 2 * Q := by omega
      omega

/-- **Every window of a periodic server's runs holds at most
`serverDemand P Q Δ`.** -/
theorem server_demand_window {P Q : Nat} (hP : 0 < P) (hQ : Q ≤ P) {runs : Nat → Bool}
    (hc : PeriodicDemandCap P Q runs) (a Δ : Nat) : countIn runs a (a + Δ) ≤ serverDemand P Q Δ := by
  exact Nat.le_min.mpr ⟨countIn_le_len runs a Δ,
    Nat.le_trans (window_align_demand hP hc a Δ) (align_le_jitter hP hQ Δ)⟩

theorem serverDemand_mono (P Q : Nat) {Δ Δ' : Nat} (h : Δ ≤ Δ') : serverDemand P Q Δ ≤ serverDemand P Q Δ' :=
  Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h,
    Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega)))⟩

/-! ## The levels below lose it -/

/-- The supply left when the server's instants are taken out. -/
def afterRuns (supplied runs : Nat → Bool) (t : Nat) : Bool := supplied t && !runs t

variable {Job : Type}

/-- **A supply less any instants bounded by `D`** keeps a valid SBF: the old
one less `D`. -/
theorem valid_after_runs {s : Schedule Job} {d : Delays Job} {supplied runs : Nat → Bool}
    {ofTask : Job → Prop} {SBF D : Nat → Nat} (hv : ValidBusySBF s d supplied ofTask SBF)
    (hD : ∀ a Δ, countIn runs a (a + Δ) ≤ D Δ) :
    ValidBusySBF s d (afterRuns supplied runs) ofTask (fun Δ => SBF Δ - D Δ) := by
  refine ⟨by simp [hv.1], fun j t₁ t₂ hj hb t h₁ h₂ => ?_⟩
  have hs := hv.2 j t₁ t₂ hj hb t h₁ h₂
  obtain ⟨Δ, rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [show t₁ + Δ - t₁ = Δ by omega] at hs ⊢
  have := countIn_le_or (p := supplied) (q := afterRuns supplied runs) (r := runs)
    (fun t ht => by cases hr : runs t <;> simp [afterRuns, ht, hr]) t₁ Δ
  have := hD t₁ Δ
  show SBF Δ - D Δ ≤ _
  omega

theorem unit_after_runs {SBF D : Nat → Nat} (hu : UnitSBF SBF) (hD : ∀ Δ, D Δ ≤ D (Δ + 1)) :
    UnitSBF (fun Δ => SBF Δ - D Δ) := by
  intro Δ
  have := hu Δ
  have := hD Δ
  show SBF (Δ + 1) - D (Δ + 1) ≤ SBF Δ - D Δ + 1
  omega

/-- **A level below a periodic server**: `Δ − Σ more urgent demand −
serverDemand P Q Δ` is a valid unit SBF in every busy interval of a job of
`i`, for the level's supply less the server's instants. -/
theorem level_after_server_valid {n : Nat} {c : Core n} {r : CoreRun n} {i : Fin n}
    (h : ObeysCut c r (c.task i).level) {P Q : Nat} (hP : 0 < P) (hQ : Q ≤ P) {runs : Nat → Bool}
    (hcap : PeriodicDemandCap P Q runs) :
    ValidBusySBF r.schedule (delays c r) (afterRuns (levelSupplied c r i) runs) (fun j => j.task = i)
        (fun Δ => levelSBF c i Δ - serverDemand P Q Δ) ∧
      UnitSBF (fun Δ => levelSBF c i Δ - serverDemand P Q Δ) :=
  ⟨valid_after_runs (level_sbf_valid h) (server_demand_window hP hQ hcap),
    unit_after_runs (level_sbf_unit i) fun Δ => serverDemand_mono P Q (Nat.le_add_right Δ 1)⟩

/-! ## The pair together -/

namespace ServerDemandExample

open ServerExample

/-- `P = 5`, `Q = 2`: a window of 4 holds at most 4, one of 8 at most 6. -/
example : serverDemand 5 2 4 = 4 ∧ serverDemand 5 2 8 = 6 ∧ serverDemand 5 2 13 = 8 := by decide

/-- **The bound is attained**, by a deferrable server's worst case: its budget
spent at the end of one period and again at the start of the next,
`{3, 4}` then `{5, 6}`, every 10. -/
def deferred (t : Nat) : Bool := decide (3 ≤ t % 10 ∧ t % 10 ≤ 6)

theorem deferred_cap : PeriodicDemandCap 5 2 deferred := by
  intro k
  rw [period_count]
  have v : ∀ i, i < 5 → deferred (k * 5 + i) =
      decide ((k % 2 = 0 ∧ 3 ≤ i) ∨ (k % 2 = 1 ∧ i ≤ 1)) := by
    intro i hi
    unfold deferred
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [show k * 5 = k * 5 + 0 from rfl, v 0 (by decide), v 1 (by decide), v 2 (by decide), v 3 (by decide),
    v 4 (by decide)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

example : countIn deferred 3 (3 + 4) = serverDemand 5 2 4 := by decide

/-- **One budget pattern, both halves**: a server running at `{0, 1}` of every
5 supplies its own level 2 per period, and takes no more than 2 per period
from the levels below. -/
def first2 (t : Nat) : Bool := decide (t % 5 < 2)

theorem first2_v (k i : Nat) (hi : i < 5) : first2 (k * 5 + i) = decide (i < 2) := by
  unfold first2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem first2_supply : PeriodicSupply 5 2 first2 := by
  intro k
  rw [period_count, show k * 5 = k * 5 + 0 from rfl, first2_v k 0 (by decide), first2_v k 1 (by decide),
    first2_v k 2 (by decide), first2_v k 3 (by decide), first2_v k 4 (by decide)]
  decide

theorem first2_cap : PeriodicDemandCap 5 2 first2 := by
  intro k
  rw [period_count, show k * 5 = k * 5 + 0 from rfl, first2_v k 0 (by decide), first2_v k 1 (by decide),
    first2_v k 2 (by decide), first2_v k 3 (by decide), first2_v k 4 (by decide)]
  decide

/-- The whole processor: every instant is supply. -/
theorem countIn_all (a : Nat) : ∀ Δ, countIn (fun _ => true) a (a + Δ) = Δ
  | 0 => by simp [countIn]
  | Δ + 1 => by rw [countIn_snoc, countIn_all a Δ]; rfl

theorem all_valid {s : Schedule Job} {d : Delays Job} {ofTask : Job → Prop} :
    ValidBusySBF s d (fun _ => true) ofTask (fun Δ => Δ) := by
  refine ⟨rfl, fun _ t₁ _ _ _ t h₁ _ => ?_⟩
  have := countIn_all t₁ (t - t₁)
  rw [show t₁ + (t - t₁) = t by omega] at this
  show t - t₁ ≤ _
  omega

/-- A point is counted at most once. -/
theorem countIn_point (c a : Nat) : ∀ Δ, countIn (fun t => decide (t = c)) a (a + Δ) ≤ 1
  | 0 => by simp [countIn]
  | Δ + 1 => by
    have key : ∀ Δ, countIn (fun t => decide (t = c)) a (a + Δ) =
        if a ≤ c ∧ c < a + Δ then 1 else 0 := by
      intro Δ
      induction Δ with
      | zero => simp [countIn]
      | succ Δ ih =>
        rw [countIn_snoc, ih]
        by_cases h : a + Δ = c
        · simp only [h, decide_true, Bool.toNat_true]
          (repeat' split) <;> omega
        · simp only [h, decide_false, Bool.toNat_false, Nat.add_zero]
          (repeat' split) <;> omega
    rw [key]
    split <;> omega

/-- **aRSA below the server**: `Rta.Example`'s job, cost 2, its first 3
instants taken by more urgent work, now also below the server at `{0, 1}` of
every 5. It loses supply `Δ − serverDemand 5 2 Δ` and suffers one instant of
interference while supplied (at 2). It is bounded by `R = 9`: its first unit
by `F = 6`, where the supply left is sure of 2, and the other by `A + 9`,
sure of 3 for every `A < 5`. -/
example : Rta.Example.alone.completed_by () (Rta.Example.alone.arrival () + 9) := by
  refine response_time_bound_restricted_supply (d := Rta.Example.delays) (arrives := fun _ => True)
    (ofTask := fun _ => True) (supplied := afterRuns (fun _ => true) first2)
    (SBF := fun Δ => Δ - serverDemand 5 2 Δ) (intraIBF := fun _ _ => 1)
    (task_cost := 2) (task_rtct := 1) (L := 5)
    (fun _ _ => trivial) (fun _ _ => Nat.le_refl _) (fun j t₁ t₂ t _ _ _ _ _ => ?_)
    (fun _ _ _ => ⟨0, 5, Rta.Example.busy.1.1, Nat.le_refl _, Rta.Example.busy⟩)
    (valid_after_runs all_valid (server_demand_window (by decide) (by decide) first2_cap))
    (unit_after_runs (fun _ => by omega) fun Δ => serverDemand_mono 5 2 (Nat.le_add_right Δ 1))
    (fun t₁ t₂ Δ j _ hb h _ => ?_) (fun j t₁ t₂ t _ hb h₁ h₂ hs _ => ?_)
    (fun A hA => ⟨6, by omega, by decide, ?_⟩) () trivial
  · simp [Rta.Example.alone, Rta.Example.delays]
  · obtain ⟨rfl, rfl⟩ := busy_interval_is_unique Rta.Example.busy hb
    show _ ≤ 1
    -- interfered at 0, 1, 2 and from 5, supplied from 2 to 4 of each 5: in
    -- the busy interval, only 2
    refine Nat.le_trans (countIn_le_or (q := fun t => decide (t = 2)) (r := fun t => decide (5 ≤ t))
      (fun t ht => ?_) 0 Δ) ?_
    · simp only [intra, Rta.Example.delays, afterRuns, first2, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.true_and] at ht
      by_cases h5 : 5 ≤ t
      · exact Or.inr (by simp [h5])
      · exact Or.inl (by simp only [decide_eq_true_eq]; omega)
    · have := countIn_point 2 0 Δ
      have : countIn (fun t => decide (5 ≤ t)) 0 (0 + Δ) = 0 :=
        countIn_none Δ fun t _ ht => by simp only [decide_eq_false_iff_not]; omega
      omega
  · obtain ⟨rfl, ht₂⟩ := Supply.Example.prefix_bounds hb
    cases j
    -- service 1 by then, so `t ≥ 4`, where nothing interferes before 5
    have hg := Rta.Example.given t
    have h4 : 4 ≤ t := by
      by_cases ht3 : t ≤ 3
      · have h0 : Rta.Example.alone.service PUnit.unit t = 0 := by rw [hg]; simp [ht3]
        omega
      · omega
    simp only [intra, Rta.Example.delays, afterRuns, first2]
    simp [show 3 ≤ t by omega, show t < 5 by omega]
  · have : ∀ A, A < 5 → 3 ≤ A + 9 - serverDemand 5 2 (A + 9) := by decide
    have := this A hA
    have : 6 - serverDemand 5 2 6 = 2 := by decide
    omega

end ServerDemandExample

end RlmProofs.Rta.Supply
