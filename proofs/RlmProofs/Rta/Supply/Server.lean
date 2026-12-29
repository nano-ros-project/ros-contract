import RlmProofs.Rta.Supply.Overhead

/-!
# A periodic server's supply (P7, #35)

A **periodic server** gives its level at least `Q` instants of supply in each
period `[k·P, (k+1)·P)`, wherever in the period they fall (Shin and Lee's
periodic resource, RTSS 2003): `PeriodicSupply P Q supplied`. A budget the
executor or the kernel enforces, replenished at each period's start, meets it
while the server has work pending; that is the realizer's premise.

* `serverSBF P Q Δ`: the least supply a window of length `Δ` can get. It is
  the minimum, over the window's offset `h < P` to the next period boundary,
  of `alignSupply`: its head, its full periods and its tail, each period short
  of at most `P − Q`. Taking the minimum over every alignment makes it the
  exact staircase `⌊(Δ−(P−Q))/P⌋·Q + max(0, Δ − 2(P−Q) − P·⌊(Δ−(P−Q))/P⌋)`
  by construction, not by a closed-form proof.
* `server_window`: **every** window of a periodic server's supply holds at
  least `serverSBF P Q Δ` instants, so `server_sbf_valid` (`ValidBusySBF`,
  for any task) follows at once.
* `server_sbf_unit`: it grows by at most one a step.
* `server_sbf_linear`: the classic `(P−Q)`-shift bound,
  `Q·Δ ≤ 2·Q·(P−Q) + P·serverSBF P Q Δ`, i.e. `SBF Δ ≥ (Q/P)·(Δ − 2(P−Q))`.

A level under a server is aRSA (`response_time_bound_restricted_supply`) with
this SBF; ticks inside the server compose with `valid_after_loss`. Not here:
the server's own demand on the levels it preempts, deferrable and sporadic
servers, a checker route.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

/-- At least `Q` instants of supply in each period. -/
def PeriodicSupply (P Q : Nat) (supplied : Nat → Bool) : Prop :=
  ∀ k, Q ≤ countIn supplied (k * P) (k * P + P)

/-- The supply a window of length `Δ` is sure of when it is `h` short of the
next period boundary: its head, `(Δ - h) / P` full periods, and its tail. -/
def alignSupply (P Q h Δ : Nat) : Nat :=
  if Δ ≤ h then Δ - (P - Q)
  else (h - (P - Q)) + (Δ - h) / P * Q + ((Δ - h) % P - (P - Q))

/-- The least of `f 0, …, f n`. -/
def minUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => min (minUpTo f n) (f (n + 1))

theorem minUpTo_le (f : Nat → Nat) : ∀ n h, h ≤ n → minUpTo f n ≤ f h
  | 0, h, hh => by obtain rfl : h = 0 := by omega
                   exact Nat.le_refl _
  | n + 1, h, hh => by
    rcases Nat.lt_or_eq_of_le hh with hl | rfl
    · exact Nat.le_trans (Nat.min_le_left _ _) (minUpTo_le f n h (by omega))
    · exact Nat.min_le_right _ _

theorem minUpTo_attained (f : Nat → Nat) : ∀ n, ∃ h ≤ n, minUpTo f n = f h
  | 0 => ⟨0, Nat.le_refl _, rfl⟩
  | n + 1 => by
    obtain ⟨h, hh, he⟩ := minUpTo_attained f n
    simp only [minUpTo]
    rcases Nat.le_total (minUpTo f n) (f (n + 1)) with hl | hl
    · exact ⟨h, by omega, by rw [Nat.min_eq_left hl, he]⟩
    · exact ⟨n + 1, Nat.le_refl _, Nat.min_eq_right hl⟩

/-- **A periodic server's supply-bound function.** -/
def serverSBF (P Q Δ : Nat) : Nat := minUpTo (fun h => alignSupply P Q h Δ) (P - 1)

/-! ## Counting inside periods -/

/-- A stretch inside one period misses at most `P − Q` of its supply. -/
theorem inside_period {P Q : Nat} {supplied : Nat → Bool} (hs : PeriodicSupply P Q supplied)
    {k x y : Nat} (hx : k * P ≤ x) (hxy : x ≤ y) (hy : y ≤ k * P + P) :
    y - x - (P - Q) ≤ countIn supplied x y := by
  have h := hs k
  have e₁ := countIn_split supplied hx (Nat.le_trans hxy hy)
  have e₂ := countIn_split supplied hxy hy
  have l₁ : countIn supplied (k * P) x ≤ x - k * P := by
    have := countIn_le_len supplied (k * P) (x - k * P)
    rwa [show k * P + (x - k * P) = x by omega] at this
  have l₂ : countIn supplied y (k * P + P) ≤ k * P + P - y := by
    have := countIn_le_len supplied y (k * P + P - y)
    rwa [show y + (k * P + P - y) = k * P + P by omega] at this
  omega

/-- `m` full periods hold `m·Q`. -/
theorem full_periods {P Q : Nat} {supplied : Nat → Bool} (hs : PeriodicSupply P Q supplied) (k : Nat) :
    ∀ m, m * Q ≤ countIn supplied (k * P) (k * P + m * P)
  | 0 => by simp [countIn]
  | m + 1 => by
    have ih := full_periods hs k m
    have h := hs (k + m)
    have e := countIn_split supplied (Nat.le_add_right (k * P) (m * P))
      (show k * P + m * P ≤ k * P + (m + 1) * P by rw [Nat.succ_mul]; omega)
    rw [show (k + m) * P = k * P + m * P by rw [Nat.add_mul]] at h
    rw [show k * P + (m + 1) * P = k * P + m * P + P by rw [Nat.succ_mul]; omega] at e ⊢
    rw [Nat.succ_mul]
    omega

/-- A window starting at `a` is `(P − a % P) % P` short of the next period
boundary, which is a multiple of `P`. -/
theorem next_boundary {P : Nat} (hP : 0 < P) (a : Nat) :
    ∃ kb, kb * P = a + (P - a % P) % P ∧ (0 < (P - a % P) % P → a / P * P ≤ a ∧ kb = a / P + 1) ∧
      (P - a % P) % P < P := by
  have e := Nat.div_add_mod a P
  have hr := Nat.mod_lt a hP
  rw [Nat.mul_comm] at e
  by_cases h0 : a % P = 0
  · refine ⟨a / P, ?_, fun h => by rw [h0, Nat.sub_zero, Nat.mod_self] at h; omega, Nat.mod_lt _ hP⟩
    rw [h0, Nat.sub_zero, Nat.mod_self]
    omega
  · have hlt : P - a % P < P := by omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨a / P + 1, ?_, fun _ => ⟨by omega, rfl⟩, hlt⟩
    rw [Nat.succ_mul]
    omega

/-- **Every window holds what its alignment is sure of.** -/
theorem window_align {P Q : Nat} (hP : 0 < P) {supplied : Nat → Bool} (hs : PeriodicSupply P Q supplied)
    (a Δ : Nat) : alignSupply P Q ((P - a % P) % P) Δ ≤ countIn supplied a (a + Δ) := by
  obtain ⟨kb, hkb, hhead, hlt⟩ := next_boundary hP a
  generalize (P - a % P) % P = h at hkb hhead hlt ⊢
  unfold alignSupply
  split
  · next hΔ =>
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · obtain rfl : Δ = 0 := by omega
      rw [Nat.zero_sub]
      exact Nat.zero_le _
    · obtain ⟨hq, rfl⟩ := hhead hpos
      have := inside_period hs (k := a / P) hq (Nat.le_add_right a Δ)
        (by rw [Nat.succ_mul] at hkb; omega)
      rwa [show a + Δ - a = Δ by omega] at this
  · next hΔ =>
    have e := Nat.div_add_mod (Δ - h) P
    have hτ := Nat.mod_lt (Δ - h) hP
    rw [Nat.mul_comm] at e
    generalize (Δ - h) / P = m at e ⊢
    generalize (Δ - h) % P = τ at e hτ ⊢
    -- the head
    have hd : h - (P - Q) ≤ countIn supplied a (a + h) := by
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · rw [Nat.zero_sub]
        exact Nat.zero_le _
      · obtain ⟨hq, rfl⟩ := hhead hpos
        have := inside_period hs (k := a / P) hq (Nat.le_add_right a h)
          (by rw [Nat.succ_mul] at hkb; omega)
        rwa [show a + h - a = h by omega] at this
    -- the full periods
    have hm := full_periods hs kb m
    -- the tail
    have ht := inside_period hs (k := kb + m) (x := kb * P + m * P) (y := kb * P + m * P + τ)
      (Nat.le_of_eq (Nat.add_mul _ _ _)) (Nat.le_add_right _ _) (by rw [Nat.add_mul]; omega)
    rw [show kb * P + m * P + τ - (kb * P + m * P) = τ by omega] at ht
    rw [← hkb] at hd
    have s₁ := countIn_split supplied (show a ≤ kb * P by omega)
      (show kb * P ≤ a + Δ by omega)
    have s₂ := countIn_split supplied (Nat.le_add_right (kb * P) (m * P))
      (show kb * P + m * P ≤ a + Δ by omega)
    rw [show kb * P + m * P + τ = a + Δ by omega] at ht
    omega

/-- **Every window of a periodic server's supply holds at least
`serverSBF P Q Δ`.** -/
theorem server_window {P Q : Nat} (hP : 0 < P) {supplied : Nat → Bool} (hs : PeriodicSupply P Q supplied)
    (a Δ : Nat) : serverSBF P Q Δ ≤ countIn supplied a (a + Δ) := by
  obtain ⟨_, _, _, hlt⟩ := next_boundary hP a
  exact Nat.le_trans (minUpTo_le _ _ _ (by omega)) (window_align hP hs a Δ)

/-! ## Valid, unit, linear -/

theorem serverSBF_zero (P Q : Nat) : serverSBF P Q 0 = 0 := by
  have := minUpTo_le (fun h => alignSupply P Q h 0) (P - 1) 0 (Nat.zero_le _)
  unfold serverSBF
  simp only [alignSupply, Nat.zero_le, ↓reduceIte, Nat.zero_sub] at this ⊢
  omega

/-- **A valid supply-bound function**, in every busy interval of any task. -/
theorem server_sbf_valid {Job : Type} {P Q : Nat} (hP : 0 < P) {supplied : Nat → Bool}
    (hs : PeriodicSupply P Q supplied) (s : Schedule Job) (d : Delays Job) (ofTask : Job → Prop) :
    ValidBusySBF s d supplied ofTask (serverSBF P Q) := by
  refine ⟨serverSBF_zero P Q, fun _ t₁ _ _ _ t h₁ _ => ?_⟩
  have := server_window hP hs t₁ (t - t₁)
  rwa [show t₁ + (t - t₁) = t by omega] at this

/-- One step more of full periods and tail adds at most one. -/
theorem step_split {P Q : Nat} (hP : 0 < P) (hQ : Q ≤ P) (x : Nat) :
    (x + 1) / P * Q + ((x + 1) % P - (P - Q)) ≤ x / P * Q + (x % P - (P - Q)) + 1 := by
  have e := Nat.div_add_mod x P
  have hr := Nat.mod_lt x hP
  generalize x / P = q at e ⊢
  generalize x % P = r at e hr ⊢
  subst e
  by_cases h : r + 1 < P
  · have h₁ : (P * q + r + 1) / P = q := by
      rw [show P * q + r + 1 = (r + 1) + P * q by omega, Nat.add_mul_div_left _ _ hP,
        Nat.div_eq_of_lt h, Nat.zero_add]
    have h₂ : (P * q + r + 1) % P = r + 1 := by
      rw [show P * q + r + 1 = (r + 1) + P * q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [h₁, h₂]
    omega
  · have hr1 : r + 1 = P := by omega
    have h₁ : (P * q + r + 1) / P = q + 1 := by
      rw [show P * q + r + 1 = 0 + P * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ hP,
        Nat.zero_div, Nat.zero_add]
    have h₂ : (P * q + r + 1) % P = 0 := by
      rw [show P * q + r + 1 = 0 + P * (q + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left,
        Nat.zero_mod]
    rw [h₁, h₂, Nat.succ_mul]
    omega

theorem align_unit {P Q : Nat} (hP : 0 < P) (hQ : Q ≤ P) (h Δ : Nat) :
    alignSupply P Q h (Δ + 1) ≤ alignSupply P Q h Δ + 1 := by
  unfold alignSupply
  by_cases h₁ : Δ + 1 ≤ h
  · have h₁' : Δ ≤ h := by omega
    simp only [h₁, h₁', ↓reduceIte]
    omega
  · simp only [h₁, ↓reduceIte]
    by_cases h₂ : Δ ≤ h
    · simp only [h₂, ↓reduceIte]
      obtain rfl : Δ = h := by omega
      have := step_split hP hQ 0
      rw [show Δ + 1 - Δ = 0 + 1 by omega]
      simp only [Nat.zero_div, Nat.zero_mul, Nat.zero_mod, Nat.zero_sub, Nat.add_zero] at this
      omega
    · simp only [h₂, ↓reduceIte]
      have := step_split hP hQ (Δ - h)
      rw [show Δ + 1 - h = Δ - h + 1 by omega]
      omega

/-- **A unit supply-bound function.** -/
theorem server_sbf_unit {P Q : Nat} (hP : 0 < P) (hQ : Q ≤ P) : UnitSBF (serverSBF P Q) := by
  intro Δ
  obtain ⟨h, hh, he⟩ := minUpTo_attained (fun h => alignSupply P Q h Δ) (P - 1)
  have := minUpTo_le (fun h => alignSupply P Q h (Δ + 1)) (P - 1) h hh
  have := align_unit hP hQ h Δ
  unfold serverSBF
  rw [he]
  exact Nat.le_trans ‹_› this

/-- A stretch of `x` misses at most `P − Q`, so `Q·x` is covered. -/
theorem piece {P Q : Nat} (hQ : Q ≤ P) (x : Nat) : Q * x ≤ Q * (P - Q) + P * (x - (P - Q)) := by
  by_cases hx : x ≤ P - Q
  · exact Nat.le_trans (Nat.mul_le_mul_left Q hx) (Nat.le_add_right _ _)
  · obtain ⟨e, rfl⟩ : ∃ e, x = (P - Q) + e := ⟨x - (P - Q), by omega⟩
    rw [Nat.mul_add, show P - Q + e - (P - Q) = e by omega]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right e hQ) _

theorem align_linear {P Q : Nat} (hQ : Q ≤ P) (h Δ : Nat) :
    Q * Δ ≤ 2 * Q * (P - Q) + P * alignSupply P Q h Δ := by
  unfold alignSupply
  split
  · have := piece hQ Δ
    rw [Nat.mul_assoc, Nat.two_mul]
    omega
  · next hΔ =>
    have e := Nat.div_add_mod (Δ - h) P
    generalize (Δ - h) / P = m at e ⊢
    generalize (Δ - h) % P = τ at e ⊢
    have hΔe : Δ = h + P * m + τ := by omega
    have p₁ := piece hQ h
    have p₂ := piece hQ τ
    have hmid : Q * (P * m) = P * (m * Q) := by
      rw [Nat.mul_comm m Q, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm Q P]
    rw [hΔe, Nat.mul_add, Nat.mul_add, hmid, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
    omega

/-- **The classic linear bound**: `serverSBF P Q Δ ≥ (Q/P)·(Δ − 2(P−Q))`. -/
theorem server_sbf_linear {P Q : Nat} (hQ : Q ≤ P) (Δ : Nat) :
    Q * Δ ≤ 2 * Q * (P - Q) + P * serverSBF P Q Δ := by
  obtain ⟨h, _, he⟩ := minUpTo_attained (fun h => alignSupply P Q h Δ) (P - 1)
  unfold serverSBF
  rw [he]
  exact align_linear hQ h Δ

/-! ## The hypotheses can all hold -/

namespace ServerExample

/-- `P = 5`, `Q = 2`: no supply is sure in any window up to `2(P − Q) = 6`. -/
example : serverSBF 5 2 6 = 0 ∧ serverSBF 5 2 7 = 1 ∧ serverSBF 5 2 8 = 2 ∧
    serverSBF 5 2 12 = 3 ∧ serverSBF 5 2 13 = 4 := by decide

theorem countIn_snoc (p : Nat → Bool) (a n : Nat) :
    countIn p a (a + (n + 1)) = countIn p a (a + n) + (p (a + n)).toNat := by
  unfold countIn
  rw [show a + (n + 1) = (a + n) + 1 by omega]
  have := countTo_mono p (Nat.le_add_right a n)
  simp only [countTo, sumTo] at this ⊢
  omega

theorem period_count (p : Nat → Bool) (a : Nat) :
    countIn p a (a + 5) = (p a).toNat + (p (a + 1)).toNat + (p (a + 2)).toNat +
      (p (a + 3)).toNat + (p (a + 4)).toNat := by
  rw [show a + 5 = a + (4 + 1) from rfl, countIn_snoc, show a + 4 = a + (3 + 1) from rfl, countIn_snoc,
    show a + 3 = a + (2 + 1) from rfl, countIn_snoc, show a + 2 = a + (1 + 1) from rfl, countIn_snoc,
    show a + 1 = a + (0 + 1) from rfl, countIn_snoc]
  simp [countIn]

/-- **The bound is attained**: a server that supplies at the start of one
period and the end of the next, `{0, 1}` then `{8, 9}` every 10. -/
def edges (t : Nat) : Bool := decide (t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 8 ∨ t % 10 = 9)

theorem edges_periodic : PeriodicSupply 5 2 edges := by
  intro k
  rw [show k * 5 + 5 = k * 5 + 5 from rfl, period_count]
  have v : ∀ i, i < 5 → edges (k * 5 + i) =
      decide ((k % 2 = 0 ∧ i ≤ 1) ∨ (k % 2 = 1 ∧ 3 ≤ i)) := by
    intro i hi
    unfold edges
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [show k * 5 = k * 5 + 0 from rfl, v 0 (by decide), v 1 (by decide), v 2 (by decide), v 3 (by decide),
    v 4 (by decide)]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- From 2 for 6 instants nothing is supplied, and for 7 only one: `serverSBF`
is exact there. -/
example : countIn edges 2 (2 + 6) = serverSBF 5 2 6 ∧ countIn edges 2 (2 + 7) = serverSBF 5 2 7 := by
  decide

/-- **aRSA under a server**: `Rta.Abstract`'s example, its job served at 3
and 4, under a server that supplies `{3, 4}` of every 5. The job, cost 2, is
bounded by `R = 8`: one unit by `F = 7`, when the server is sure of 1, and
the other by `8`, when it is sure of 2. -/
def at34 (t : Nat) : Bool := decide (3 ≤ t % 5)

theorem at34_periodic : PeriodicSupply 5 2 at34 := by
  intro k
  rw [period_count]
  have v : ∀ i, i < 5 → at34 (k * 5 + i) = decide (3 ≤ i) := by
    intro i hi
    unfold at34
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [show k * 5 = k * 5 + 0 from rfl, v 0 (by decide), v 1 (by decide), v 2 (by decide), v 3 (by decide),
    v 4 (by decide)]
  decide

theorem fix_ok : ∀ A, A < 5 → 2 ≤ serverSBF 5 2 (A + 8) := by decide

open Rta.Example in
example : alone.completed_by () (alone.arrival () + 8) := by
  refine response_time_bound_restricted_supply (d := Rta.Example.delays) (arrives := fun _ => True)
    (ofTask := fun _ => True) (supplied := at34) (SBF := serverSBF 5 2) (intraIBF := fun _ _ => 0)
    (task_cost := 2) (task_rtct := 1) (L := 5)
    (fun _ _ => trivial) (fun _ _ => Nat.le_refl _) (fun j t₁ t₂ t _ _ _ _ _ => ?_)
    (fun _ _ _ => ⟨0, 5, busy.1.1, Nat.le_refl _, busy⟩)
    (server_sbf_valid (by decide) at34_periodic _ _ _) (server_sbf_unit (by decide) (by decide))
    (fun t₁ t₂ Δ j _ hb h _ => ?_) (fun j t₁ t₂ t _ hb h₁ h₂ _ _ => ?_)
    (fun A hA => ⟨7, by omega, by decide, by have := fix_ok A hA; have : serverSBF 5 2 7 = 1 := (by decide); omega⟩) () trivial
  · simp [alone, Rta.Example.delays]
  · obtain ⟨rfl, rfl⟩ := busy_interval_is_unique busy hb
    refine Nat.le_of_eq (countIn_none Δ fun t _ ht => ?_)
    simp only [intra, Rta.Example.delays, at34]
    by_cases h3 : 3 ≤ t <;> simp [h3] <;> omega
  · obtain ⟨rfl, ht₂⟩ := Supply.Example.prefix_bounds hb
    simp only [intra, Rta.Example.delays, at34]
    by_cases h3 : 3 ≤ t <;> simp [h3] <;> omega

end ServerExample

end RlmProofs.Rta.Supply
