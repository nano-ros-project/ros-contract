import RlmProofs.Rta.Global

/-!
# Global fixed priority with a dispatch lag `Δ` (#151)

No kernel moves a thread between CPUs at once: a release or a completion is
followed by an IPI or a push/pull before the CPUs hold the most urgent ready
jobs again. The user's decision of 2026-12-26 (proof plan §5) states that as
a platform fact, the **dispatch lag `Δ`**, in place of an ideal scheduler.

**The premise** ([`ObeysLag`], option A on #151): a released, unfinished job
`j` that does not run while some CPU idles or runs a job less urgent than `j`
is inside `[e, e + Δ)` for an **event of `j`**: the release or completion of
a job at least as urgent as `j`, `j` itself and ties included. A less urgent
event never makes a waiting `j` eligible: a CPU it frees while `j` waits was
already a violation, charged to an earlier event of `j`. With `Δ = 0` this is
`Obeys`'s work conservation exactly ([`obeys_iff_lag_zero`]).

**The charge.** In `j`'s window `[r, r + R)`, the instants where `j` does not
run split into *full* ones, where every CPU runs a job at least as urgent (v1's
argument, unchanged), and *lag* ones. Each lag instant is within `Δ` after an
event in `[r + 1 − Δ, r + R)`; task `i` has at most `η_i(R + Δ − 1)` releases
there and at most one completion more (a job carried in: no two jobs of a task
are unfinished together). So the lag instants number at most `Δ · E_k(R)` with

  `E_k(R) = Σ_{i at least as urgent as k} (2 · η_i(R + Δ − 1) + 1)`.

Bertogna and Cirinei's cap then applies to the full instants with
`B' = R − C − Δ · E_k(R) + 1`, and the test ([`claimTestLag`]) is

  `C + Δ · E_k(R) + ⌊(1/m) · Σ_i min (W_i(R)) B'⌋ ≤ R`, with `C + Δ · E_k(R) ≤ R`.

At `Δ = 0` it is `claimTest` ([`claimTestLag_zero`]). **Where `Δ` comes from**
is the realizer's: argued from an RTOS kernel's IPI path, or measured on Linux.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask} {g : GRun n m}

/-- `j`'s last unit runs in instant `e`. -/
def GRun.completesAt (g : GRun n m) (j : Job n) (e : Nat) : Prop :=
  g.service j e < g.cost j ∧ g.service j (e + 1) = g.cost j

instance (j : Job n) (e : Nat) : Decidable (g.completesAt j e) := by
  unfold GRun.completesAt; infer_instance

/-- An event of `j`: the release or completion of a job at least as urgent. -/
def LagEvent (τ : Fin n → GTask) (g : GRun n m) (j : Job n) (e : Nat) : Prop :=
  ∃ j' : Job n, (τ j'.task).prio ≤ (τ j.task).prio ∧
    (g.release j'.task j'.index = e ∨ g.completesAt j' e)

/-- **The rules of global fixed priority with dispatch lag `Δ`.** -/
structure ObeysLag (Δ : Nat) (τ : Fin n → GTask) (g : GRun n m) : Prop extends Basic τ g where
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    (∃ c, g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ (τ j.task).prio < (τ j'.task).prio) →
    ∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g j e

/-- **`Δ = 0` is work conservation, exactly.** -/
theorem obeys_iff_lag_zero : Obeys τ g ↔ ObeysLag 0 τ g := by
  constructor
  · intro h
    refine { toBasic := h.toBasic, lag := fun t j hr hs hoff ⟨c, hc⟩ => ?_ }
    obtain ⟨j', hj', hp⟩ := h.work_conserving t j hr hs hoff c
    rcases hc with hn | ⟨j'', h'', hlt⟩
    · rw [hj'] at hn; cases hn
    · rw [hj'] at h''; cases h''; omega
  · intro h
    refine { toBasic := h.toBasic, work_conserving := fun t j hr hs hoff c => ?_ }
    cases hc : g.runs t c with
    | none =>
      obtain ⟨e, _, hlt, _⟩ := h.lag t j hr hs hoff ⟨c, Or.inl hc⟩
      omega
    | some j' =>
      refine ⟨j', rfl, Nat.not_lt.mp fun hlt' => ?_⟩
      obtain ⟨e, _, hlt, _⟩ := h.lag t j hr hs hoff ⟨c, Or.inr ⟨j', hc, hlt'⟩⟩
      omega

/-! ## Events -/

theorem completesAt_on {j : Job n} {e : Nat} (h : g.completesAt j e) : g.on j e = true := by
  have hs : g.service j (e + 1) = g.service j e + (g.on j e).toNat := rfl
  have h1 := h.1
  have h2 := h.2
  cases hon : g.on j e
  · rw [hon] at hs; simp at hs; omega
  · rfl

theorem completesAt_unique {j : Job n} {a b : Nat} (ha : g.completesAt j a) (hb : g.completesAt j b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · have := service_mono (g := g) j (show a + 1 ≤ b by omega)
    have := ha.2; have := hb.1; omega
  · rfl
  · have := service_mono (g := g) j (show b + 1 ≤ a by omega)
    have := hb.2; have := ha.1; omega

theorem countTo_or_le {p q q' : Nat → Bool} :
    ∀ N, (∀ x < N, p x = true → q x = true ∨ q' x = true) → countTo p N ≤ countTo q N + countTo q' N
  | 0, _ => Nat.zero_le _
  | N + 1, h => by
    have ih := countTo_or_le N fun x hx => h x (by omega)
    simp only [countTo, sumTo] at ih ⊢
    cases hp : p N
    · simp only [Bool.toNat_false]; omega
    · rcases h N (by omega) hp with hq | hq <;> simp only [hq, Bool.toNat_true] <;>
        have := Bool.toNat_le (q N) <;> have := Bool.toNat_le (q' N) <;> omega

/-- Every CPU runs a job at least as urgent as `p`. -/
def allAtLeast (g : GRun n m) (τ : Fin n → GTask) (p : Nat) (t : Nat) : Bool :=
  (List.finRange m).all fun c => match g.runs t c with
    | some j' => decide ((τ j'.task).prio ≤ p)
    | none => false

theorem allAtLeast_spec {p t : Nat} (h : allAtLeast g τ p t = true) :
    ∀ c, ∃ j', g.runs t c = some j' ∧ (τ j'.task).prio ≤ p := by
  intro c
  have := List.all_eq_true.mp h c (List.mem_finRange _)
  revert this
  cases g.runs t c with
  | none => simp
  | some j' => simp

theorem slack_of_not_all {p t : Nat} (h : allAtLeast g τ p t = false) :
    ∃ c, g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ p < (τ j'.task).prio := by
  obtain ⟨c, _, hc⟩ := List.all_eq_false.mp h
  refine ⟨c, ?_⟩
  revert hc
  cases g.runs t c with
  | none => simp
  | some j' => simp only [decide_eq_true_eq]; intro hc; exact Or.inr ⟨j', rfl, by omega⟩

theorem cnt_and_split (p q : Nat → Bool) (a : Nat) :
    ∀ Δ, cnt (fun t => p t && q t) a Δ + cnt (fun t => p t && !q t) a Δ = cnt p a Δ
  | 0 => rfl
  | Δ + 1 => by
    have ih := cnt_and_split p q a Δ
    simp only [cnt, countTo, sumTo] at ih ⊢
    cases p (a + Δ) <;> cases q (a + Δ) <;> simp <;> omega

/-! ## The claims -/

/-- The tasks at least as urgent as `k`, `k` included. -/
def atLeast (τ : Fin n → GTask) (k : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide ((τ i).prio ≤ (τ k).prio)

theorem mem_atLeast {i k : Fin n} : i ∈ atLeast τ k ↔ (τ i).prio ≤ (τ k).prio := by
  simp [atLeast]

/-- The events of a job of `k` that may open a lag in its window of length `R`. -/
def lagEvents (τ : Fin n → GTask) (Δ : Nat) (k : Fin n) (R : Nat) : Nat :=
  ((atLeast τ k).map fun i => 2 * eta (τ i).period (τ i).jitter (R + Δ - 1) + 1).sum

/-- The test of one claim under dispatch lag `Δ`. -/
def claimTestLag (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (R : Fin n → Nat) (k : Fin n) : Bool :=
  decide (0 < (τ k).period) && decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) ≤ R k) &&
    decide (R k + (τ k).jitter ≤ (τ k).period) &&
    decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) +
      ((others τ k).map fun i =>
        min (work τ R i (R k)) (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) + 1)).sum / m ≤ R k)

/-- **At `Δ = 0` the test is v1's.** -/
theorem claimTestLag_zero (R : Fin n → Nat) (k : Fin n) : claimTestLag 0 τ m R k = claimTest τ m R k := by
  simp [claimTestLag, claimTest]

structure ClaimsLag (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (claimed : Fin n → Bool) (R : Fin n → Nat) :
    Prop where
  cpus : 0 < m
  test : ∀ k, claimed k = true → claimTestLag Δ τ m R k = true
  closed : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true

variable {Δ : Nat} {claimed : Fin n → Bool} {R : Fin n → Nat}

theorem ClaimsLag.facts (hc : ClaimsLag Δ τ m claimed R) {k : Fin n} (hk : claimed k = true) :
    0 < (τ k).period ∧ (τ k).cost + Δ * lagEvents τ Δ k (R k) ≤ R k ∧ R k + (τ k).jitter ≤ (τ k).period ∧
    (τ k).cost + Δ * lagEvents τ Δ k (R k) +
      ((others τ k).map fun i =>
        min (work τ R i (R k)) (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) + 1)).sum / m ≤ R k := by
  have := hc.test k hk
  simp only [claimTestLag, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem ClaimsLag.shape (hc : ClaimsLag Δ τ m claimed R) : Shape τ claimed R := fun _ hi =>
  have h := hc.facts hi
  ⟨h.1, by omega, h.2.2.1⟩

/-! ## The lag instants -/

/-- Task `i`'s job `idx` released within `Δ` before `t`. -/
def relNear (g : GRun n m) (Δ : Nat) (i : Fin n) (idx t : Nat) : Bool :=
  decide (g.release i idx ≤ t ∧ t < g.release i idx + Δ)

/-- Task `i`'s job `idx` completing within `Δ` before `t`. -/
def comNear (g : GRun n m) (Δ : Nat) (i : Fin n) (idx t : Nat) : Bool :=
  (List.range Δ).any fun q => decide (q ≤ t ∧ g.completesAt ⟨i, idx⟩ (t - q))

/-- **A task's events reach at most `Δ · (2 · η(R + Δ − 1) + 1)` instants of
the window `[r, r + R)`.** -/
theorem task_events (h : Basic τ g) (hs : Shape τ claimed R) {d : Nat} (hd : DoneBefore g claimed R d)
    {i : Fin n} (hi : claimed i = true) {r Rk : Nat} (hRd : r + Rk ≤ d) (hR : 0 < Rk) :
    cnt (fun t => (List.range (r + Rk)).any fun idx => relNear g Δ i idx t || comNear g Δ i idx t) r Rk ≤
      Δ * (2 * eta (τ i).period (τ i).jitter (Rk + Δ - 1) + 1) := by
  obtain ⟨hT, _, _⟩ := hs i hi
  have hr := h.releases i
  by_cases hΔ : Δ = 0
  · subst hΔ
    rw [Nat.zero_mul]
    refine Nat.le_of_eq (cnt_none Rk fun e _ => ?_)
    simp [relNear, comNear]
  -- the span the events lie in
  generalize hsd : r + 1 - Δ = s
  generalize hL : r + Rk - s = L
  have hLle : L ≤ Rk + Δ - 1 := by omega
  have hsr : s ≤ r := by omega
  have hcov := cnt_cover (List.range (r + Rk)) (fun idx t => relNear g Δ i idx t || comNear g Δ i idx t)
    (p := fun t => (List.range (r + Rk)).any fun idx => relNear g Δ i idx t || comNear g Δ i idx t) (a := r) Rk
    fun e _ hq => by
      obtain ⟨idx, hidx, hx⟩ := List.any_eq_true.mp hq
      exact ⟨idx, hidx, hx⟩
  refine Nat.le_trans hcov ?_
  let KR : Nat → Bool := fun idx => decide (s ≤ g.release i idx ∧ g.release i idx < s + L)
  let KC : Nat → Bool := fun idx => (List.range L).any fun q => decide (g.completesAt ⟨i, idx⟩ (s + q))
  have hrel : ∀ idx, cnt (relNear g Δ i idx) r Rk ≤ if KR idx then Δ else 0 := by
    intro idx
    cases hk : KR idx
    · refine Nat.le_of_eq (cnt_none Rk fun e he => ?_)
      simp only [KR, decide_eq_false_iff_not] at hk
      simp only [relNear, decide_eq_false_iff_not]
      omega
    · have := cnt_le_inside (p := relNear g Δ i idx) (a := r) (lo := g.release i idx)
        (hi := g.release i idx + Δ) Rk fun e _ hp => by
          simp only [relNear, decide_eq_true_eq] at hp; exact hp
      simp only [↓reduceIte]
      omega
  have hcom : ∀ idx, cnt (comNear g Δ i idx) r Rk ≤ if KC idx then Δ else 0 := by
    intro idx
    cases hk : KC idx
    · refine Nat.le_of_eq (cnt_none Rk fun e he => ?_)
      simp only [comNear, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and]
      intro q hq hqt hc
      have := List.any_eq_false.mp hk (r + e - q - s) (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at this
      exact this (by rw [show s + (r + e - q - s) = r + e - q by omega]; exact hc)
    · obtain ⟨q0, _, hq0⟩ := List.any_eq_true.mp hk
      simp only [decide_eq_true_eq] at hq0
      have := cnt_le_inside (p := comNear g Δ i idx) (a := r) (lo := s + q0) (hi := s + q0 + Δ) Rk
        fun e _ hp => by
          obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp hp
          simp only [decide_eq_true_eq] at hc
          have := completesAt_unique hc.2 hq0
          have := List.mem_range.mp hq
          omega
      simp only [↓reduceIte]
      omega
  have hsplit := sum_le (List.range (r + Rk)) (g := fun idx => cnt (fun t => relNear g Δ i idx t ||
      comNear g Δ i idx t) r Rk) (h := fun idx => (if KR idx then Δ else 0) + (if KC idx then Δ else 0))
    fun idx => Nat.le_trans (cnt_or _ _ r Rk) (Nat.add_le_add (hrel idx) (hcom idx))
  refine Nat.le_trans hsplit ?_
  rw [sum_add, sum_range_const, sum_range_const]
  -- releases in the span
  have hKR : countTo KR (r + Rk) ≤ eta (τ i).period (τ i).jitter (Rk + Δ - 1) :=
    Nat.le_trans (hr.releases_in_window hT s L (r + Rk)) (eta_mono _ _ hLle)
  -- completions in the span: released in it, or the one carried in
  have hKC : countTo KC (r + Rk) ≤ eta (τ i).period (τ i).jitter (Rk + Δ - 1) + 1 := by
    let carry : Nat → Bool := fun idx => decide (g.release i idx < s) && KC idx
    have hsplit := countTo_or_le (p := KC) (q := KR) (q' := carry) (r + Rk) fun idx _ hk => by
      obtain ⟨q0, hq0, hc⟩ := List.any_eq_true.mp hk
      simp only [decide_eq_true_eq] at hc
      have hon := completesAt_on hc
      obtain ⟨c, hcr⟩ := runs_of_on hon
      have hle := (h.only_pending _ c _ hcr).1
      dsimp only at hle
      have := List.mem_range.mp hq0
      by_cases hlt : g.release i idx < s
      · exact Or.inr (by simp [carry, hlt, hk])
      · exact Or.inl (by simp only [KR, decide_eq_true_eq]; omega)
    have hcarry : countTo carry (r + Rk) ≤ 1 := countTo_le_span (fun a b ha hb => by
      simp only [carry, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      apply Nat.lt_succ_of_le
      apply Nat.le_of_not_lt
      intro hab
      -- both unfinished at `s`
      obtain ⟨q0, hq0, hc⟩ := List.any_eq_true.mp ha.2
      simp only [decide_eq_true_eq] at hc
      have := service_mono (g := g) ⟨i, a⟩ (show s ≤ s + q0 by omega)
      exact not_both h hs hd hi hab (t := s) (by omega) (by have := hc.1; omega) (by omega)) _
    have := Nat.le_trans (hr.releases_in_window hT s L (r + Rk)) (eta_mono _ _ hLle)
    omega
  have h1 := Nat.mul_le_mul_left Δ hKR
  have h2 := Nat.mul_le_mul_left Δ hKC
  rw [Nat.mul_add, Nat.mul_one] at h2
  rw [Nat.mul_comm (countTo KR _) Δ, Nat.mul_comm (countTo KC _) Δ, Nat.mul_add, Nat.mul_one,
    Nat.mul_left_comm Δ 2]
  omega

/-- **The lag instants of a job of `k` are at most `Δ · E_k(R)`.** -/
theorem lag_instants (h : ObeysLag Δ τ g) (hs : Shape τ claimed R)
    (hcl : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true) {k : Fin n}
    (hk : claimed k = true) (idx : Nat) {r Rk : Nat} (hrel : g.release k idx = r)
    (hd : DoneBefore g claimed R (r + Rk))
    (hpend : ∀ e < Rk, g.service ⟨k, idx⟩ (r + e) < g.cost ⟨k, idx⟩) :
    cnt (fun t => !g.on ⟨k, idx⟩ t && !allAtLeast g τ (τ k).prio t) r Rk ≤ Δ * lagEvents τ Δ k Rk := by
  by_cases hR : Rk = 0
  · subst hR; exact Nat.zero_le _
  have hcov := cnt_cover (atLeast τ k)
    (fun i t => (List.range (r + Rk)).any fun idx => relNear g Δ i idx t || comNear g Δ i idx t)
    (p := fun t => !g.on ⟨k, idx⟩ t && !allAtLeast g τ (τ k).prio t) (a := r) Rk fun e he hq => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      obtain ⟨ev, hev, hlt, j', hp, hkind⟩ :=
        h.lag (r + e) ⟨k, idx⟩ (by dsimp only; omega) (hpend e he) hq.1 (slack_of_not_all hq.2)
      obtain ⟨i, jx⟩ := j'
      dsimp only at hp hkind
      have hic := hcl i k hk hp
      obtain ⟨hT, _, _⟩ := hs i hic
      -- its release is no later than the event
      have hre : g.release i jx ≤ ev := by
        rcases hkind with he' | hc
        · omega
        · obtain ⟨c, hcr⟩ := runs_of_on (completesAt_on hc)
          exact (h.only_pending _ c _ hcr).1
      have := index_le_nominal (h.releases i) hT jx
      have := (h.releases i).not_early jx
      refine ⟨i, mem_atLeast.mpr hp, List.any_eq_true.mpr ⟨jx, List.mem_range.mpr (by omega), ?_⟩⟩
      rcases hkind with he' | hc
      · simp only [relNear, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (by omega)
      · simp only [comNear, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
        exact Or.inr ⟨r + e - ev, by omega, by omega, by rw [show r + e - (r + e - ev) = ev by omega]; exact hc⟩
  refine Nat.le_trans hcov ?_
  unfold lagEvents
  rw [← sum_mul_left]
  refine sum_le_mem fun i hi => ?_
  exact task_events h.toBasic hs hd (hcl i k hk (mem_atLeast.mp hi)) (Nat.le_refl _) (by omega)

/-! ## The bound -/

/-- **One claimed job, due at `d`, is done by then** if every claimed job due
before `d` is, under dispatch lag `Δ`. -/
theorem one_job_lag (h : ObeysLag Δ τ g) (hc : ClaimsLag Δ τ m claimed R) {k : Fin n} (hk : claimed k = true)
    (idx : Nat) (hd : DoneBefore g claimed R (g.release k idx + R k)) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  obtain ⟨hT, hCE, hRJ, hrec⟩ := hc.facts hk
  have hs := hc.shape
  have hcl := h.cost_le ⟨k, idx⟩
  generalize hrel : g.release k idx = r at hd
  generalize hRk : R k = Rk at hCE hRJ hrec hd
  generalize hE : lagEvents τ Δ k Rk = E at hCE hrec
  apply Classical.byContradiction
  intro hlt
  have hlt : g.service ⟨k, idx⟩ (r + Rk) < g.cost ⟨k, idx⟩ := by omega
  let j : Job n := ⟨k, idx⟩
  have hcl' : g.cost j ≤ (τ k).cost := hcl
  have hpend : ∀ e < Rk, g.service j (r + e) < g.cost j := fun e _ =>
    Nat.lt_of_le_of_lt (service_mono j (by omega)) hlt
  -- blocked instants: full, or lag
  have hblk := cnt_not (g.on j) r Rk
  have hon : cnt (g.on j) r Rk < g.cost j := Nat.lt_of_le_of_lt (cnt_le_countTo _ r Rk) hlt
  have hsplit := cnt_and_split (fun t => !g.on j t) (allAtLeast g τ (τ k).prio) r Rk
  have hlag : cnt (fun t => !g.on j t && !allAtLeast g τ (τ k).prio t) r Rk ≤ Δ * E := by
    have := lag_instants h hs hc.closed hk idx hrel hd hpend
    rw [hE] at this
    exact this
  generalize hx : cnt (fun t => !g.on j t && allAtLeast g τ (τ k).prio t) r Rk = x at hsplit
  have hxB : Rk - (τ k).cost - Δ * E + 1 ≤ x := by omega
  let I : Fin n → Nat := fun i => cnt (fun t => (!g.on j t && allAtLeast g τ (τ k).prio t) && g.onTask i t) r Rk
  have hIx : ∀ i, I i ≤ x := fun i => hx ▸ cnt_mono Rk fun e _ hq => by
    simp only [Bool.and_eq_true] at hq ⊢; exact hq.1
  have hIW : ∀ i ∈ others τ k, I i ≤ work τ R i Rk := by
    intro i hi
    have hic := hc.closed i k hk (mem_others.mp hi).2
    refine Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) ?_
    exact task_work h.toBasic hs hd hic (Nat.le_refl _)
  -- at each full instant, the `m` CPUs run `m` other tasks at least as urgent
  have hsum : m * x ≤ ((others τ k).map I).sum := by
    rw [sum_cnt, ← hx, cnt, countTo, ← sumTo_mul]
    refine sumTo_le Rk fun e he => ?_
    cases hfull : (!g.on j (r + e) && allAtLeast g τ (τ k).prio (r + e)) with
    | false => simp
    | true =>
      simp only [Bool.true_and, Bool.toNat_true, Nat.mul_one]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfull
      obtain ⟨hj, hall⟩ := hfull
      have hwc := allAtLeast_spec hall
      have hother : ∀ c j', g.runs (r + e) c = some j' → j'.task ≠ k := by
        intro c j' hc' hjk
        obtain ⟨jt, jk⟩ := j'
        dsimp only at hjk
        subst hjk
        have hp := h.only_pending _ c _ hc'
        dsimp only at hp
        rcases Nat.lt_trichotomy jk idx with hlt' | heq | hgt
        · exact not_both h.toBasic hs hd hk hlt' (by omega) hp.2 (by omega)
        · subst heq
          have := on_of_runs hc'
          rw [hj] at this
          cases this
        · exact not_both h.toBasic hs hd hk hgt (by omega) (hpend e he) (by omega)
      refine cpus_le_tasks (others_nodup τ k) (g.taskAt (r + e)) (fun c => ?_) (fun c c' i hci hci' => ?_)
      · obtain ⟨j', hj', hpr⟩ := hwc c
        exact ⟨j'.task, mem_others.mpr ⟨hother c j' hj', hpr⟩, by simp [GRun.taskAt, hj']⟩
      · simp only [GRun.taskAt, Option.map_eq_some_iff] at hci hci'
        obtain ⟨j1, h1, rfl⟩ := hci
        obtain ⟨j2, h2, ht2⟩ := hci'
        by_cases hjj : j1 = j2
        · subst hjj; exact h.one_cpu _ c c' j1 h1 h2
        · exfalso
          obtain ⟨t1, k1⟩ := j1
          obtain ⟨t2, k2⟩ := j2
          dsimp only at ht2
          rw [ht2] at h2
          have hne : k1 ≠ k2 := fun he => hjj (by rw [he, ht2])
          have hic : claimed t1 = true := hc.closed t1 k hk (by
            obtain ⟨j', hj', hpr⟩ := hwc c
            rw [h1] at hj'
            cases hj'
            exact hpr)
          have hp1 := h.only_pending _ c _ h1
          have hp2 := h.only_pending _ c' _ h2
          dsimp only at hp1 hp2
          rcases Nat.lt_or_gt_of_ne hne with h12 | h21
          · exact not_both h.toBasic hs hd hic h12 (by omega) hp1.2 hp2.1
          · exact not_both h.toBasic hs hd hic h21 (by omega) hp2.2 hp1.1
  have hcap := capped_sum (others τ k) I (work τ R · Rk) hxB (by omega) (fun i _ => hIx i) hIW hsum
  have hdiv : Rk - (τ k).cost - Δ * E + 1 ≤
      ((others τ k).map fun i => min (work τ R i Rk) (Rk - (τ k).cost - Δ * E + 1)).sum / m :=
    (Nat.le_div_iff_mul_le hc.cpus).mpr (by rw [Nat.mul_comm]; exact hcap)
  omega

/-- **Bertogna and Cirinei on `m` CPUs with dispatch lag `Δ`.** On a run that
keeps the rules with lag `Δ`, every job of a claimed task is done, its actual
cost served, within its claim of its release. -/
theorem global_lag_sound (h : ObeysLag Δ τ g) (hc : ClaimsLag Δ τ m claimed R) {k : Fin n}
    (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  have hall : ∀ d, DoneBefore g claimed R d := by
    intro d
    induction d with
    | zero => intro i idx _ h0; omega
    | succ d ih =>
      intro i idx hi hlt
      by_cases hlt' : g.release i idx + R i < d
      · exact ih i idx hi hlt'
      · have hdue : g.release i idx + R i = d := by omega
        exact one_job_lag h hc hi idx (hdue ▸ ih)
  exact one_job_lag h hc hk idx (hall _)

end RlmProofs.Rta.Global
