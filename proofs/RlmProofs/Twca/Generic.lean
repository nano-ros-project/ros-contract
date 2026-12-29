import RlmProofs.Keys.Miss

/-!
# Typical worst-case analysis, generic (stage 1 of #35)

TWCA bounds the deadline misses of a task among `K` consecutive activations
(its deadline miss model, `dmm(K)`) on a system whose load is a typical part,
under which the task meets its deadlines, plus sporadic overload (Quinton,
Hanke and Ernst, DATE 2012; Xu, Hammadeh, Kröller, Ernst and Quinton, ECRTS
2015). The generic Coq proof of Fradet, Lesourd, Monin and Quinton (RTSS
2018) abstracts the properties the bound needs. This file states those
properties as **hypotheses of an abstract model** and proves the bound from
them, with nothing of scheduling in it; stage 2 shows a fixed-priority level
meets them.

The model: activations `k = 0, 1, …` of the task under analysis, in order,
each in a busy window `win k`. Window `v` is impacted by a **combination**
of overload activations, `c v j` of overload task `j < m`.

**The hypotheses**, all in `Hyps` so they can be renamed after the paper's
names in one place:

* `win_mono`: activations are in the order of their busy windows;
* `jobs_per_window` (`N_b`): a busy window holds at most `N_b` activations;
* `miss_unschedulable`: a window that holds a miss is impacted by an
  unschedulable combination;
* `overload_bound` (`Ω`): the windows of `K` consecutive activations are
  impacted by at most `Ω j K` overload activations of task `j`. Each overload
  activation impacts one window (`win`'s windows are disjoint), which is what
  makes this a sum over the windows.

**The packing bound by a dual certificate** (`DualCert`): TWCA's `dmm(K)` is
`N_b` times the most unschedulable combinations that fit in `Ω`, an integer
program. Rather than solve it, weights `y j` and a scale `s > 0` with
`s ≤ Σ_j y j · c j` for every unschedulable `c` bound it by
`⌊Σ_j y j · Ω j K / s⌋`: a checker tests the certificate, never solves.

`dmm_bound`: the misses among any `K` consecutive activations are at most
`N_b · ⌊Σ_j y j · Ω j K / s⌋`.
-/

namespace RlmProofs.Twca

open RlmProofs.Keys

/-! ## Sums over a range -/

/-- `Σ_{i < n} f (a + i)`. -/
def sumUp (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUp f a n + f (a + n)

theorem sumUp_le {f g : Nat → Nat} {a : Nat} :
    ∀ n, (∀ i, i < n → f (a + i) ≤ g (a + i)) → sumUp f a n ≤ sumUp g a n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumUp_le n fun i hi => h i (by omega)) (h n (by omega))

theorem sumUp_add (f g : Nat → Nat) (a : Nat) :
    ∀ n, sumUp (fun i => f i + g i) a n = sumUp f a n + sumUp g a n
  | 0 => rfl
  | n + 1 => by simp only [sumUp, sumUp_add f g a n]; omega

theorem sumUp_mul_left (k : Nat) (f : Nat → Nat) (a : Nat) :
    ∀ n, sumUp (fun i => k * f i) a n = k * sumUp f a n
  | 0 => by simp [sumUp]
  | n + 1 => by simp only [sumUp, sumUp_mul_left k f a n, Nat.mul_add]

/-- Two sums over ranges commute. -/
theorem sumUp_swap (g : Nat → Nat → Nat) (a b m : Nat) :
    ∀ n, sumUp (fun v => sumUp (fun j => g v j) b m) a n =
      sumUp (fun j => sumUp (fun v => g v j) a n) b m
  | 0 => by
    simp only [sumUp]
    induction m with
    | zero => rfl
    | succ m ih => simp only [sumUp, ← ih]
  | n + 1 => by
    simp only [sumUp]
    rw [sumUp_swap g a b m n, ← sumUp_add]

/-- An indicator summed over a range is 1 inside it and 0 outside. -/
theorem sumUp_indicator (x a : Nat) :
    ∀ n, sumUp (fun v => if x = v then 1 else 0) a n = if a ≤ x ∧ x < a + n then 1 else 0
  | 0 => by simp [sumUp]
  | n + 1 => by
    simp only [sumUp, sumUp_indicator x a n]
    by_cases h₁ : a ≤ x ∧ x < a + n
    · have : x ≠ a + n := by omega
      simp [h₁, this, show a ≤ x ∧ x < a + (n + 1) by omega]
    · by_cases h₂ : x = a + n
      · simp [h₂]
      · simp only [h₁, h₂, ↓reduceIte]
        have : ¬ (a ≤ x ∧ x < a + (n + 1)) := by omega
        simp [this]

/-! ## Counting activations by window -/

theorem countWin_succ (p : Nat → Bool) (w K : Nat) :
    countWin p w (K + 1) = countWin p w K + (if p (w + K) then 1 else 0) := by
  unfold countWin
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : p (w + K) <;> simp [h]

theorem countWin_mono {p q : Nat → Bool} (h : ∀ k, p k = true → q k = true) (w : Nat) :
    ∀ K, countWin p w K ≤ countWin q w K
  | 0 => Nat.le_refl _
  | K + 1 => by
    rw [countWin_succ, countWin_succ]
    have := countWin_mono h w K
    cases hp : p (w + K)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    · simp [h _ hp]; omega

theorem countWin_pos {p : Nat → Bool} {w K : Nat} (h : 0 < countWin p w K) :
    ∃ j, j < K ∧ p (w + j) = true := by
  induction K with
  | zero => simp [countWin] at h
  | succ K ih =>
    rw [countWin_succ] at h
    by_cases hp : p (w + K) = true
    · exact ⟨K, by omega, hp⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨j, hj, hpj⟩ := ih h
      exact ⟨j, by omega, hpj⟩

/-- **Counting by window**: with every activation's window in `[a, a + n)`,
the count is the sum over the windows of the count in each. -/
theorem countWin_by_window (q : Nat → Bool) (win : Nat → Nat) (w a n : Nat) :
    ∀ K, (∀ j, j < K → a ≤ win (w + j) ∧ win (w + j) < a + n) →
      countWin q w K = sumUp (fun v => countWin (fun k => q k && win k == v) w K) a n
  | 0, _ => by
    simp only [countWin, List.range_zero, List.filter_nil, List.length_nil]
    induction n with
    | zero => rfl
    | succ n ih => simp [sumUp, ← ih]
  | K + 1, h => by
    rw [countWin_succ, countWin_by_window q win w a n K (fun j hj => h j (by omega))]
    simp only [countWin_succ]
    rw [sumUp_add]
    congr 1
    have hin := h K (by omega)
    cases hq : q (w + K)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      clear hin h
      induction n with
      | zero => rfl
      | succ n ih => simp [sumUp, ← ih]
    · simp only [Bool.true_and, beq_iff_eq, ↓reduceIte]
      rw [sumUp_indicator]
      simp [hin]

/-! ## The model and its hypotheses -/

/-- A combination is a count of overload activations per overload task. -/
abbrev Combination := Nat → Nat

/-- **The hypotheses TWCA needs**, gathered here for renaming after the
generic Coq proof's names. `miss k`: activation `k` misses its deadline.
`win k`: its busy window. `c v j`: the overload activations of task `j`
impacting window `v`. `Unsched`: the combinations under which the typical
analysis no longer meets the deadline. -/
structure Hyps (miss : Nat → Bool) (win : Nat → Nat) (c : Nat → Combination)
    (Unsched : Combination → Prop) (m Nb : Nat) (Ω : Nat → Nat → Nat) : Prop where
  /-- Activations are in the order of their busy windows. -/
  win_mono : ∀ k, win k ≤ win (k + 1)
  /-- A busy window holds at most `N_b` activations. -/
  jobs_per_window : ∀ v w K, countWin (fun k => win k == v) w K ≤ Nb
  /-- A window holding a miss is impacted by an unschedulable combination. -/
  miss_unschedulable : ∀ k, miss k = true → Unsched (c (win k))
  /-- The windows of `K ≥ 1` consecutive activations from `w` are impacted by
  at most `Ω j K` overload activations of task `j < m`. -/
  overload_bound : ∀ w K j, 0 < K → j < m →
    sumUp (fun v => c v j) (win w) (win (w + K - 1) + 1 - win w) ≤ Ω j K

/-- The weight of a combination: `Σ_{j < m} y j · c j`. -/
def weight (m : Nat) (y : Nat → Nat) (cc : Combination) : Nat := sumUp (fun j => y j * cc j) 0 m

/-- **A dual certificate**: every unschedulable combination weighs at least
`s`. -/
def DualCert (Unsched : Combination → Prop) (m : Nat) (y : Nat → Nat) (s : Nat) : Prop :=
  0 < s ∧ ∀ cc, Unsched cc → s ≤ weight m y cc

theorem win_mono_le {win : Nat → Nat} (h : ∀ k, win k ≤ win (k + 1)) {i k : Nat} (hik : i ≤ k) :
    win i ≤ win k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (h _)

/-! ## The bound -/

/-- **TWCA's deadline miss model, by a dual certificate.** Among any `K`
consecutive activations, at most `N_b · ⌊Σ_j y j · Ω j K / s⌋` miss. -/
theorem dmm_bound {miss : Nat → Bool} {win : Nat → Nat} {c : Nat → Combination}
    {Unsched : Combination → Prop} {m Nb : Nat} {Ω : Nat → Nat → Nat} {y : Nat → Nat} {s : Nat}
    (H : Hyps miss win c Unsched m Nb Ω) (D : DualCert Unsched m y s) (w K : Nat) :
    countWin miss w K ≤ Nb * (sumUp (fun j => y j * Ω j K) 0 m / s) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [countWin]
  -- the windows of the activations, `[a, a + n)`
  let a := win w
  let n := win (w + K - 1) + 1 - win w
  have hspan : ∀ j, j < K → a ≤ win (w + j) ∧ win (w + j) < a + n := by
    intro j hj
    have h₁ := win_mono_le H.win_mono (show w ≤ w + j by omega)
    have h₂ := win_mono_le H.win_mono (show w + j ≤ w + K - 1 by omega)
    have h₃ := win_mono_le H.win_mono (show w ≤ w + K - 1 by omega)
    exact ⟨h₁, by omega⟩
  -- misses in window `v`, and whether there is one
  let mw : Nat → Nat := fun v => countWin (fun k => miss k && win k == v) w K
  let ind : Nat → Nat := fun v => if 0 < mw v then 1 else 0
  have htotal : countWin miss w K = sumUp mw a n := countWin_by_window miss win w a n K hspan
  -- each window holds at most `N_b` misses, and none unless it is missing
  have hper : ∀ v, mw v ≤ Nb * ind v := by
    intro v
    by_cases h : 0 < mw v
    · have hle : mw v ≤ countWin (fun k => win k == v) w K :=
        countWin_mono (fun k hk => by simp only [Bool.and_eq_true] at hk; exact hk.2) w K
      simp only [ind, h, ↓reduceIte, Nat.mul_one]
      exact Nat.le_trans hle (H.jobs_per_window v w K)
    · simp only [ind, h, ↓reduceIte, Nat.mul_zero]; omega
  -- a missing window weighs at least `s`
  have hweight : ∀ v, s * ind v ≤ weight m y (c v) := by
    intro v
    by_cases h : 0 < mw v
    · obtain ⟨j, _, hj⟩ := countWin_pos h
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      have := D.2 _ (hj.2 ▸ H.miss_unschedulable _ hj.1)
      simp only [ind, h, ↓reduceIte, Nat.mul_one]
      exact this
    · simp only [ind, h, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  -- the missing windows, weighed, fit in `Ω`
  have hfit : s * sumUp ind a n ≤ sumUp (fun j => y j * Ω j K) 0 m := by
    rw [← sumUp_mul_left]
    calc sumUp (fun v => s * ind v) a n
        ≤ sumUp (fun v => weight m y (c v)) a n := sumUp_le n fun i _ => hweight _
      _ = sumUp (fun j => y j * sumUp (fun v => c v j) a n) 0 m := by
          simp only [weight]
          rw [sumUp_swap (fun v j => y j * c v j)]
          congr 1; funext j; exact sumUp_mul_left _ _ _ _
      _ ≤ sumUp (fun j => y j * Ω j K) 0 m := sumUp_le m fun j hj => by
          rw [Nat.zero_add]
          exact Nat.mul_le_mul_left _ (H.overload_bound w K j hK hj)
  have hcount : sumUp ind a n ≤ sumUp (fun j => y j * Ω j K) 0 m / s :=
    (Nat.le_div_iff_mul_le D.1).mpr (by rw [Nat.mul_comm]; exact hfit)
  calc countWin miss w K = sumUp mw a n := htotal
    _ ≤ sumUp (fun v => Nb * ind v) a n := sumUp_le n fun i _ => hper _
    _ = Nb * sumUp ind a n := sumUp_mul_left _ _ _ _
    _ ≤ Nb * (sumUp (fun j => y j * Ω j K) 0 m / s) := Nat.mul_le_mul_left _ hcount

/-! ## The hypotheses can all hold -/

namespace Example

/-- Each activation is its own busy window; overload task 0 impacts every
fifth window, and exactly there the activation misses. -/
def hit (k : Nat) : Bool := k % 5 == 0

def comb (v : Nat) : Combination := fun _ => if hit v then 1 else 0

theorem countWin_eq (v w : Nat) :
    ∀ K, countWin (fun k => k == v) w K = if w ≤ v ∧ v < w + K then 1 else 0
  | 0 => by simp [countWin]
  | K + 1 => by
    rw [countWin_succ, countWin_eq v w K]
    by_cases h₁ : w ≤ v ∧ v < w + K
    · have : (w + K == v) = false := by simp; omega
      simp [h₁, this, show w ≤ v ∧ v < w + (K + 1) by omega]
    · by_cases h₂ : w + K = v
      · simp [h₂]
        omega
      · have : (w + K == v) = false := by simp; omega
        have h₃ : ¬ (w ≤ v ∧ v < w + (K + 1)) := by omega
        simp [h₁, this, h₃]

theorem sumUp_le_n (f : Nat → Nat) (hf : ∀ i, f i ≤ 1) (a : Nat) : ∀ n, sumUp f a n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := sumUp_le_n f hf a n; have := hf (a + n); simp only [sumUp]; omega

theorem hyps : Hyps hit id comb (fun cc => 1 ≤ cc 0) 1 1 (fun _ K => K) where
  win_mono := fun k => Nat.le_succ k
  jobs_per_window := fun v w K => by
    have := countWin_eq v w K
    simp only [id] at *
    rw [this]; split <;> omega
  miss_unschedulable := fun k hk => by simp [comb, hk]
  overload_bound := fun w K j hK _ => by
    have := sumUp_le_n (fun v => comb v j) (fun v => by simp only [comb]; split <;> omega) w
      (id (w + K - 1) + 1 - id w)
    simp only [id] at this ⊢
    omega

theorem cert : DualCert (fun cc => 1 ≤ cc 0) 1 (fun _ => 1) 1 :=
  ⟨by decide, fun cc hcc => by simp [weight, sumUp]; omega⟩

/-- **Not vacuous**: the bound applies, and the run meets it (2 misses among
activations 0 to 9). -/
example : countWin hit 0 10 ≤ 1 * (sumUp (fun j => (fun _ => 1) j * (fun _ K => K) j 10) 0 1 / 1) :=
  dmm_bound hyps cert 0 10

example : countWin hit 0 10 = 2 := by decide

end Example

end RlmProofs.Twca
