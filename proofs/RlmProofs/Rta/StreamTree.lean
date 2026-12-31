import RlmProofs.Rta.Arrivals

/-!
# A stream tree's work in a window (rlm #230, format 21)

A **stream tree** is a set of same-core tasks reached from one proved periodic
root: each root job releases one **chain**, the jobs of every member that the
root job's messages trigger. Format 13 charges an equal-rank consumer for each
member separately, with that member's whole holistic jitter, so on seed 2741
(six callbacks, three threads of one priority, chained from one 7000 ns timer)
the responses feed each other and the fixed point never settles.

This file proves the bound format 21 charges a tree instead. Chains of one
tree may overlap: with root jitter `J` a root job can be released as little as
`P - J` after the previous one, and a chain may take longer than that (seed
2741: `P - J = 3078`, a path of 3451 before blocking).

* `tree_work_le_overlap` (**Lemma A**): if every chain released before `a`
  ends within `R` of its root release, the tree's chains do at most
  `eta T J (Δ + R) * C` work in `[a, a + Δ)`: the chains with work there
  were released in `[a - (R - 1), a + Δ)`.
* `trees_done_within` (**Theorem B**): every tree of a core meets that premise
  jointly, by the earliest violation on global time, given the per-chain
  busy-window bound `hcore`.
* `MemberWindow.done_within`: the per-member bound `hcore` is built from.
* `tree_work_le`: the special case with no overlap, `fin k ≤ rel (k + 1)`
  and jitter below the period, where the bound is `(eta T J Δ + 1) * C`.
-/

namespace RlmProofs.Rta

/-! ## Counting helpers -/

/-- A sum of terms each at most `C` when `p` holds and zero otherwise is at
most `C` times the count of `p`. -/
theorem sumTo_le_mul_countTo {f : Nat → Nat} {p : Nat → Bool} {C : Nat} :
    ∀ N, (∀ k < N, f k ≤ C * (p k).toNat) → sumTo f N ≤ C * countTo p N
  | 0, _ => Nat.zero_le _
  | N + 1, h => by
    have ih := sumTo_le_mul_countTo N fun k hk => h k (by omega)
    have hN := h N (by omega)
    simp only [countTo, sumTo] at ih ⊢
    rw [Nat.mul_add]
    omega

/-- A predicate that implies one of two counts at most their sum. -/
theorem countTo_le_or {p q q' : Nat → Bool} :
    ∀ N, (∀ k < N, p k = true → q k = true ∨ q' k = true) →
      countTo p N ≤ countTo q N + countTo q' N
  | 0, _ => Nat.zero_le _
  | N + 1, h => by
    have ih := countTo_le_or N fun k hk => h k (by omega)
    have e : ∀ r : Nat → Bool, countTo r (N + 1) = countTo r N + (r N).toNat := fun _ => rfl
    rw [e p, e q, e q']
    cases hp : p N
    · simp only [Bool.toNat_false]
      omega
    · rcases h N (by omega) hp with hq | hq <;> rw [hq] <;> simp only [Bool.toNat_true] <;> omega

theorem countTo_false : ∀ N, countTo (fun _ => false) N = 0
  | 0 => rfl
  | N + 1 => by
    show countTo (fun _ => false) N + 0 = 0
    rw [countTo_false N]

/-- A sum over a window `[a, a + Δ)` that has a nonzero term has one at some
instant of the window. -/
theorem exists_ne_zero_of_sumTo {g : Nat → Nat} :
    ∀ Δ, sumTo g Δ ≠ 0 → ∃ t < Δ, g t ≠ 0
  | 0, h => absurd rfl h
  | Δ + 1, h => by
    have h' : sumTo g Δ + g Δ ≠ 0 := h
    by_cases hg : g Δ = 0
    · rw [hg, Nat.add_zero] at h'
      obtain ⟨t, ht, hgt⟩ := exists_ne_zero_of_sumTo Δ h'
      exact ⟨t, by omega, hgt⟩
    · exact ⟨Δ, by omega, hg⟩

theorem sumTo_add_fn (f g : Nat → Nat) :
    ∀ L, sumTo (fun e => f e + g e) L = sumTo f L + sumTo g L
  | 0 => rfl
  | L + 1 => by
    show sumTo (fun e => f e + g e) L + (f L + g L) = sumTo f L + f L + (sumTo g L + g L)
    rw [sumTo_add_fn f g L]
    omega

theorem sumTo_congr_lt {f g : Nat → Nat} : ∀ L, (∀ e < L, f e = g e) → sumTo f L = sumTo g L
  | 0, _ => rfl
  | L + 1, h => by
    show sumTo f L + f L = sumTo g L + g L
    rw [sumTo_congr_lt L fun e he => h e (by omega), h L (by omega)]

/-- Two finite sums swap. -/
theorem sumTo_comm (f : Nat → Nat → Nat) (A : Nat) :
    ∀ K, sumTo (fun k => sumTo (f k) A) K = sumTo (fun t => sumTo (fun k => f k t) K) A
  | 0 => by
    show 0 = sumTo (fun _ => 0) A
    induction A with
    | zero => rfl
    | succ A ih => show 0 = sumTo (fun _ => 0) A + 0; omega
  | K + 1 => by
    show sumTo (fun k => sumTo (f k) A) K + sumTo (f K) A =
      sumTo (fun t => sumTo (fun k => f k t) K + f K t) A
    rw [sumTo_comm f A K, sumTo_add_fn]

/-- A sum with one `1`, at `c`. -/
theorem sumTo_indicator (c : Nat) : ∀ N, sumTo (fun k => if c = k then 1 else 0) N =
    if c < N then 1 else 0
  | 0 => by simp [sumTo]
  | N + 1 => by
    show sumTo (fun k => if c = k then 1 else 0) N + (if c = N then 1 else 0) = _
    rw [sumTo_indicator c N]
    by_cases h₁ : c < N
    · have : c ≠ N := by omega
      simp [h₁, this, show c < N + 1 by omega]
    · by_cases h₂ : c = N
      · simp [h₂]
      · simp [h₁, h₂, show ¬ c < N + 1 by omega]

namespace Releases

variable {T J : Nat} {nominal release : Nat → Nat}

/-- **With jitter below the period, releases are in job order.** -/
theorem releases_monotone (h : Releases T J nominal release) (hJ : J < T)
    {k k' : Nat} (hk : k < k') : release k < release k' := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h₁ := h.nominal_apart k (q + 1)
  have h₂ := h.late_by k
  have h₃ := h.not_early (k + q + 1)
  rw [show k + q + 1 = k + (q + 1) by omega] at h₃ ⊢
  have : T ≤ (q + 1) * T := Nat.le_mul_of_pos_left T (by omega)
  omega

end Releases

/-! ## Lemma A -/

/-- The work chain `k` does in `[a, a + Δ)`. -/
def chainWorkIn (w : Nat → Nat → Nat) (a Δ k : Nat) : Nat :=
  sumTo (fun t => w k (a + t)) Δ

/-- **Lemma A** (rlm #230). A tree whose root has period `T`, jitter `J < T`
and releases `release`, whose chain `k` works only in
`[release k, fin k)` (`w k t` is its work at instant `t`) and at most `C` in
any window, and whose chains released before `a` each finish before the next
root job is released (`fin k ≤ release (k + 1)`): its first `N` chains do at
most `(eta T J Δ + 1) * C` work in the window `[a, a + Δ)`, whatever `N` is.

The premise is asked only of chains released before the window, because only
those can carry in; that is what lets the joint proof use it at the earliest
violation, where it is known for exactly those. -/
theorem tree_work_le {T J C : Nat} {nominal release fin : Nat → Nat}
    {w : Nat → Nat → Nat}
    (hrel : Releases T J nominal release) (hT : 0 < T) (hJ : J < T)
    (hafter : ∀ k t, w k t ≠ 0 → release k ≤ t)
    (hbefore : ∀ k t, w k t ≠ 0 → t < fin k)
    (a : Nat) (hprem : ∀ k, release k < a → fin k ≤ release (k + 1))
    (hC : ∀ k a Δ, chainWorkIn w a Δ k ≤ C)
    (Δ N : Nat) :
    sumTo (chainWorkIn w a Δ) N ≤ (eta T J Δ + 1) * C := by
  -- chains with work in the window
  let active : Nat → Bool := fun k => decide (chainWorkIn w a Δ k ≠ 0)
  -- ...that start in it, and that started before it
  let starts : Nat → Bool := fun k => decide (a ≤ release k ∧ release k < a + Δ)
  let carry : Nat → Bool := fun k => decide (release k < a ∧ a < fin k)
  have hsum : sumTo (chainWorkIn w a Δ) N ≤ C * countTo active N := by
    refine sumTo_le_mul_countTo N fun k _ => ?_
    by_cases hk : chainWorkIn w a Δ k = 0
    · rw [hk]; exact Nat.zero_le _
    · simp only [active, hk, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true,
        Nat.mul_one]
      exact hC k a Δ
  have hsplit : countTo active N ≤ countTo starts N + countTo carry N := by
    refine countTo_le_or N fun k _ hk => ?_
    have hk := of_decide_eq_true hk
    obtain ⟨t, ht, hw⟩ := exists_ne_zero_of_sumTo Δ hk
    have h₁ := hafter k (a + t) hw
    have h₂ := hbefore k (a + t) hw
    by_cases hs : a ≤ release k
    · exact Or.inl (decide_eq_true ⟨hs, by omega⟩)
    · exact Or.inr (decide_eq_true ⟨by omega, by omega⟩)
  have hstarts : countTo starts N ≤ eta T J Δ := hrel.releases_in_window hT a Δ N
  -- two chains carrying in would overlap: the earlier is done by the later's
  -- release, which is before the window
  have hcarry : countTo carry N ≤ 1 := by
    refine countTo_le_span (fun k k' hk hk' => ?_) N
    have hk := of_decide_eq_true hk
    have hk' := of_decide_eq_true hk'
    by_cases hlt : k < k'
    · have hmono : release (k + 1) ≤ release k' := by
        by_cases he : k + 1 = k'
        · subst he; exact Nat.le_refl _
        · exact Nat.le_of_lt (hrel.releases_monotone hJ (by omega))
      have := hprem k hk.1
      omega
    · omega
  calc sumTo (chainWorkIn w a Δ) N
      ≤ C * countTo active N := hsum
    _ ≤ C * (eta T J Δ + 1) :=
        Nat.mul_le_mul_left C (Nat.le_trans hsplit (by omega))
    _ = (eta T J Δ + 1) * C := Nat.mul_comm _ _

/-! ## Lemma A with overlapping chains -/

/-- **Lemma A** (rlm #230, chains may overlap). A tree whose root has period
`T`, jitter `J` and releases `release`, whose chain `k` works only in
`[release k, fin k)` and at most `C` in any window, and whose chains released
before `a` each end within `R` of their root release: its first `N` chains do
at most `eta T J (Δ + R) * C` work in `[a, a + Δ)`.

A chain with work in the window either was released in it, or was released
before `a` and had not ended at `a`, so was released after `a - R`. Either way
its root job was released in `[a - (R - 1), a + Δ)`, a window of length at most
`Δ + R`. No order between root releases is needed. -/
theorem tree_work_le_overlap {T J C R : Nat} {nominal release fin : Nat → Nat}
    {w : Nat → Nat → Nat}
    (hrel : Releases T J nominal release) (hT : 0 < T)
    (hafter : ∀ k t, w k t ≠ 0 → release k ≤ t)
    (hbefore : ∀ k t, w k t ≠ 0 → t < fin k)
    (a : Nat) (hprem : ∀ k, release k < a → fin k ≤ release k + R)
    (hC : ∀ k a Δ, chainWorkIn w a Δ k ≤ C)
    (Δ N : Nat) :
    sumTo (chainWorkIn w a Δ) N ≤ eta T J (Δ + R) * C := by
  let active : Nat → Bool := fun k => decide (chainWorkIn w a Δ k ≠ 0)
  let inWin : Nat → Bool := fun k =>
    decide (a - (R - 1) ≤ release k ∧ release k < (a - (R - 1)) + (a + Δ - (a - (R - 1))))
  have hsum : sumTo (chainWorkIn w a Δ) N ≤ C * countTo active N := by
    refine sumTo_le_mul_countTo N fun k _ => ?_
    by_cases hk : chainWorkIn w a Δ k = 0
    · rw [hk]; exact Nat.zero_le _
    · simp only [active, hk, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true,
        Nat.mul_one]
      exact hC k a Δ
  have hsub : countTo active N ≤ countTo inWin N := by
    have h := countTo_le_or (p := active) (q := inWin) (q' := fun _ => false) N fun k _ hk => by
      have hk := of_decide_eq_true hk
      obtain ⟨t, ht, hw⟩ := exists_ne_zero_of_sumTo Δ hk
      have h₁ := hafter k (a + t) hw
      have h₂ := hbefore k (a + t) hw
      refine Or.inl (decide_eq_true ⟨?_, by omega⟩)
      by_cases hs : a ≤ release k
      · omega
      · have := hprem k (by omega)
        omega
    have h0 := countTo_false N
    omega
  have hcount : countTo inWin N ≤ eta T J (Δ + R) :=
    Nat.le_trans (hrel.releases_in_window hT (a - (R - 1)) (a + Δ - (a - (R - 1))) N)
      (eta_mono T J (by omega))
  calc sumTo (chainWorkIn w a Δ) N
      ≤ C * countTo active N := hsum
    _ ≤ C * eta T J (Δ + R) := Nat.mul_le_mul_left C (Nat.le_trans hsub hcount)
    _ = eta T J (Δ + R) * C := Nat.mul_comm _ _

theorem sumTo_le_pt {f g : Nat → Nat} : ∀ N, (∀ e < N, f e ≤ g e) → sumTo f N ≤ sumTo g N
  | 0, _ => Nat.le_refl _
  | N + 1, h => by
    show sumTo f N + f N ≤ sumTo g N + g N
    have := sumTo_le_pt N fun e he => h e (by omega)
    have := h N (by omega)
    omega

theorem sumTo_mul_toNat (C : Nat) (p : Nat → Bool) :
    ∀ N, sumTo (fun k => C * (p k).toNat) N = C * countTo p N
  | 0 => rfl
  | N + 1 => by
    show sumTo (fun k => C * (p k).toNat) N + C * (p N).toNat = C * (countTo p N + (p N).toNat)
    rw [sumTo_mul_toNat C p N, Nat.mul_add]

/-- A sum under a pointwise bound, with slack `x` at one term. -/
theorem sumTo_add_le_of_le {f g : Nat → Nat} {k0 x : Nat} :
    ∀ N, k0 < N → (∀ k < N, f k ≤ g k) → f k0 + x ≤ g k0 → sumTo f N + x ≤ sumTo g N
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, hk, hle, h0 => by
    show sumTo f N + f N + x ≤ sumTo g N + g N
    by_cases hN : k0 = N
    · subst hN
      have := sumTo_le_pt (f := f) (g := g) k0 fun k hk => hle k (by omega)
      omega
    · have ih := sumTo_add_le_of_le N (by omega) (fun k hk => hle k (by omega)) h0
      have := hle N (by omega)
      omega

/-- **Lemma A with one chain held back** (rlm #230): under Lemma A's premises,
if chain `k0`, released at the window's start, did at most `C - x` work in the
window, then all chains together did at most `eta T J (Δ + R) * C - x`. A
member whose job is still unfinished at the window's end has at least one unit
of its chain's cost left, so `x = 1` there (`MemberWindow.own_lt`). -/
theorem tree_work_le_overlap_but {T J C R : Nat} {nominal release fin : Nat → Nat}
    {w : Nat → Nat → Nat}
    (hrel : Releases T J nominal release) (hT : 0 < T)
    (hafter : ∀ k t, w k t ≠ 0 → release k ≤ t)
    (hbefore : ∀ k t, w k t ≠ 0 → t < fin k)
    (a : Nat) (hprem : ∀ k, release k < a → fin k ≤ release k + R)
    (hC : ∀ k a Δ, chainWorkIn w a Δ k ≤ C)
    (Δ N : Nat) (hΔ : 0 < Δ) {k0 x : Nat} (hk0 : k0 < N) (hk0a : release k0 = a)
    (hx : chainWorkIn w a Δ k0 + x ≤ C) :
    sumTo (chainWorkIn w a Δ) N + x ≤ eta T J (Δ + R) * C := by
  let inWin : Nat → Bool := fun k =>
    decide (a - (R - 1) ≤ release k ∧ release k < (a - (R - 1)) + (a + Δ - (a - (R - 1))))
  let g : Nat → Nat := fun k => C * (inWin k).toNat
  have hle : ∀ k < N, chainWorkIn w a Δ k ≤ g k := fun k _ => by
    by_cases hk : chainWorkIn w a Δ k = 0
    · rw [hk]; exact Nat.zero_le _
    · obtain ⟨t, ht, hw⟩ := exists_ne_zero_of_sumTo Δ hk
      have h₁ := hafter k (a + t) hw
      have h₂ := hbefore k (a + t) hw
      have hin : inWin k = true := by
        refine decide_eq_true ⟨?_, by omega⟩
        by_cases hs : a ≤ release k
        · omega
        · have := hprem k (by omega)
          omega
      simp only [g, hin, Bool.toNat_true, Nat.mul_one]
      exact hC k a Δ
  have h0 : chainWorkIn w a Δ k0 + x ≤ g k0 := by
    have hin : inWin k0 = true := decide_eq_true ⟨by omega, by omega⟩
    simp only [g, hin, Bool.toNat_true, Nat.mul_one]
    exact hx
  have hsum := sumTo_add_le_of_le N hk0 hle h0
  have hg : sumTo g N = C * countTo inWin N := sumTo_mul_toNat C inWin N
  have hcount : countTo inWin N ≤ eta T J (Δ + R) :=
    Nat.le_trans (hrel.releases_in_window hT (a - (R - 1)) (a + Δ - (a - (R - 1))) N)
      (eta_mono T J (by omega))
  have := Nat.mul_le_mul_left C hcount
  rw [Nat.mul_comm (eta T J (Δ + R)) C]
  omega

/-! ## The joint premise (Theorem B) -/

/-- One stream tree of a core, as the joint theorem reads it: its root's
period `T`, jitter `J` and releases, its chains' finish times `fin` and work
`w`, the most work `C` one chain does (the members' WCETs summed, under
`OneJobPerMember`), and the bound `R` the check computed for its chains (the
largest over its members' paths). -/
structure TreeRun where
  T : Nat
  J : Nat
  C : Nat
  R : Nat
  nominal : Nat → Nat
  release : Nat → Nat
  fin : Nat → Nat
  w : Nat → Nat → Nat

/-- What a run gives each tree. -/
structure TreeRun.Kept (tr : TreeRun) : Prop where
  releases : Releases tr.T tr.J tr.nominal tr.release
  pos : 0 < tr.T
  after : ∀ k t, tr.w k t ≠ 0 → tr.release k ≤ t
  before : ∀ k t, tr.w k t ≠ 0 → t < tr.fin k
  cost : ∀ k a Δ, chainWorkIn tr.w a Δ k ≤ tr.C

/-- `hcore`'s premise for chain `k` of tree `i`: over the chain's window
`[release k, release k + R_i)`, every tree `j` of the core (tree `i`
included, chain `k` among its chains) did at most
`eta T_j J_j (R_i + R_j) * C_j` work. -/
def TreesWithin (tr : Nat → TreeRun) (m i k : Nat) : Prop :=
  ∀ j < m, ∀ N,
    sumTo (chainWorkIn (tr j).w ((tr i).release k) (tr i).R) N ≤
      eta (tr j).T (tr j).J ((tr i).R + (tr j).R) * (tr j).C

/-- **Theorem B** (rlm #230): every chain of every tree of a core ends within
its tree's `R` of its root release, jointly.

`hcore` is the core's busy-window analysis for one chain, the part the
format-21 check computes as a fixed point: chain `k` of tree `i` ends within
`R_i` whenever every tree is within `TreesWithin` over its window.

Proof by the earliest violation on global time. Suppose every chain released
before `H` ends within its bound. For a chain released at `H`, every tree's
chains released before `H` meet Lemma A's premise, so Lemma A bounds that
tree's work over the chain's window, `hcore` applies, and it ends within its
bound too. -/
theorem trees_done_within (tr : Nat → TreeRun) (m : Nat)
    (hkept : ∀ i < m, (tr i).Kept)
    (hcore : ∀ i < m, ∀ k, TreesWithin tr m i k →
      (tr i).fin k ≤ (tr i).release k + (tr i).R) :
    ∀ i < m, ∀ k, (tr i).fin k ≤ (tr i).release k + (tr i).R := by
  have step : ∀ H, ∀ i < m, ∀ k, (tr i).release k < H →
      (tr i).fin k ≤ (tr i).release k + (tr i).R := by
    intro H
    induction H with
    | zero => intro i _ k hk; omega
    | succ H ih =>
      intro i hi k hk
      by_cases hlt : (tr i).release k < H
      · exact ih i hi k hlt
      have hH : (tr i).release k = H := by omega
      refine hcore i hi k fun j hj N => ?_
      have htj := hkept j hj
      exact tree_work_le_overlap htj.releases htj.pos htj.after htj.before
        ((tr i).release k) (fun k' hk' => ih j hj k' (by omega)) htj.cost (tr i).R N
  intro i hi k
  exact step ((tr i).release k + 1) i hi k (Nat.lt_succ_self _)

/-! ## One member's bound along its path (the per-member theorem) -/

/-- The instants of `[a, a + Δ)` at which `p` holds. -/
def winCount (p : Nat → Bool) (a Δ : Nat) : Nat := countTo (fun t => p (a + t)) Δ

theorem winCount_le_or {p q q' : Nat → Bool} {a Δ : Nat}
    (h : ∀ t < Δ, p (a + t) = true → q (a + t) = true ∨ q' (a + t) = true) :
    winCount p a Δ ≤ winCount q a Δ + winCount q' a Δ :=
  countTo_le_or Δ h

theorem winCount_all {p : Nat → Bool} {a : Nat} :
    ∀ Δ, (∀ t < Δ, p (a + t) = true) → winCount p a Δ = Δ
  | 0, _ => rfl
  | Δ + 1, h => by
    have ih := winCount_all Δ fun t ht => h t (by omega)
    have e : winCount p a (Δ + 1) = winCount p a Δ + (p (a + Δ)).toNat := rfl
    rw [e, ih, h Δ (by omega)]
    rfl

/-- **What the core gives one member of a tree in one chain's window**
(rlm #230). The member `m` sits `hops` hops below the root on its path; the
chain's root job is released at `a`, and `m`'s job of that chain finishes at
`fin`. Each instant from `a` until `fin` is one of:

* `transit`: a message of the path is on its way, no job of the path pending
  (at most `D`, the path's summed `dmax`, in the window);
* `own`: a job of this tree runs (at most `C`: the tree's chains with work in
  the window, `eta P J (R + R_T) * C_T`, chain `k` among them, and one less
  while `m`'s job is unfinished, since its last unit is still to run);
* `other`: a task that may delay the path runs: another tree, or a non-tree
  task at or above the tree's lowest member level (at most `I`). The window
  starts at the root release, not at a quiet instant, so `I` must count
  carry-in: another tree's chain released before `a` (Lemma A's `+ 1`), and
  a non-tree task's jobs released before `a` and not yet done, which with
  that task's own bound `R_τ` are released in `[a - R_τ, a + R)`: at most
  `eta P_τ J_τ (R + R_τ)` of them;
* `block`: a less urgent task the path's pending job cannot preempt runs
  (at most each path member's own blocking term once, after its job's
  release: `Bpath`, their sum; `(hops + 1) * B` with one bound `B` for all).

The core's executor rules give the classification; the counts are what the
format-21 equation charges. Only the instants before `a + R` are asked
about, the window the equation is solved over. Later chains of the same tree
may be released inside it (chains overlap); their work is in the own-tree
budget `C`, with chain `k`'s. -/
structure MemberWindow where
  a : Nat
  R : Nat
  fin : Nat
  D : Nat
  Bpath : Nat
  C : Nat
  I : Nat
  transit : Nat → Bool
  own : Nat → Bool
  other : Nat → Bool
  block : Nat → Bool
  covers : ∀ t, a ≤ t → t < fin → t < a + R → transit t || own t || other t || block t
  transit_le : winCount transit a R ≤ D
  own_lt : a + R < fin → winCount own a R + 1 ≤ C
  other_le : winCount other a R ≤ I
  block_le : winCount block a R ≤ Bpath

/-- **The per-member theorem** (rlm #230): where `R` covers the format-21
equation `D + Bpath + C + I ≤ R`, the member's job is done within `R` of its
chain's root release. -/
theorem MemberWindow.done_within (mw : MemberWindow)
    (heq : mw.D + mw.Bpath + mw.C + mw.I ≤ mw.R) : mw.fin ≤ mw.a + mw.R := by
  refine Nat.le_of_not_lt fun hlate => ?_
  let any : Nat → Bool := fun t => mw.transit t || mw.own t || mw.other t || mw.block t
  have hall : winCount any mw.a mw.R = mw.R :=
    winCount_all mw.R fun t ht => mw.covers (mw.a + t) (by omega) (by omega) (by omega)
  have h₁ : winCount any mw.a mw.R ≤
      winCount (fun t => mw.transit t || mw.own t || mw.other t) mw.a mw.R +
        winCount mw.block mw.a mw.R :=
    winCount_le_or fun t _ h => by simpa [any, Bool.or_eq_true] using h
  have h₂ : winCount (fun t => mw.transit t || mw.own t || mw.other t) mw.a mw.R ≤
      winCount (fun t => mw.transit t || mw.own t) mw.a mw.R + winCount mw.other mw.a mw.R :=
    winCount_le_or fun t _ h => by simpa [Bool.or_eq_true] using h
  have h₃ : winCount (fun t => mw.transit t || mw.own t) mw.a mw.R ≤
      winCount mw.transit mw.a mw.R + winCount mw.own mw.a mw.R :=
    winCount_le_or fun t _ h => by simpa [Bool.or_eq_true] using h
  have := mw.transit_le
  have := mw.own_lt hlate
  have := mw.other_le
  have := mw.block_le
  omega

/-- **One job per member per root job** (rlm #230, nros 241's scope rule): a
tree member is released only by its parent's messages on one stream, and each
parent job publishes at most one message to each child. So one root job
releases at most one job of each member, and a chain's cost is at most the sum
of the members' WCETs, which is what `TreeRun.C` stands for. The decoder
refuses a tree where this cannot be stated: a member with a second producer (a
publisher outside the tree, a second subscription, a timer on the same
callback), a join, or a parent that may publish several messages per job.

`released k m` counts the jobs of member `m` that root job `k` releases. -/
def OneJobPerMember (members : Nat) (released : Nat → Nat → Nat) : Prop :=
  ∀ k, ∀ m < members, released k m ≤ 1

/-- **A member's own response** (rlm #230): a member's job is released no
earlier than its chain's root job (it is released by a message its producer
sends after its own release, back to the root), so its response from its own
release is within `R_m` too. This is what lets the check answer a member's own
claim `bounded` with any `R ≥ R_m`, given that every job of the member belongs
to some chain: a member consumes one listed stream and nothing else. -/
theorem MemberWindow.response_within (mw : MemberWindow) {relm : Nat} (hrel : mw.a ≤ relm)
    (heq : mw.D + mw.Bpath + mw.C + mw.I ≤ mw.R) : mw.fin ≤ relm + mw.R := by
  have := mw.done_within heq
  omega

/-! ## Transit along a path -/

/-- **An instant with no path job pending is in transit** (rlm #230). Along a
path of `h` hops, job `i` released at `rel i` and done from some instant on
(`done i`), where hop `i + 1`'s message is emitted at `e (i + 1)`, no later
than any instant job `i` is done at, and delivered `d (i + 1)` later: an
instant from the root's release on, at which the last job is not done and no
job of the path is pending, lies in some hop's delivery
`[e (i + 1), e (i + 1) + d (i + 1))`. -/
theorem in_transit {a t : Nat} {rel e d : Nat → Nat} {done : Nat → Nat → Prop}
    (hroot : rel 0 = a) (hat : a ≤ t) :
    ∀ h, (∀ i < h, ∀ u, done i u → e (i + 1) ≤ u) →
      (∀ i < h, rel (i + 1) = e (i + 1) + d (i + 1)) →
      ¬ done h t → (∀ i ≤ h, ¬ (rel i ≤ t ∧ ¬ done i t)) →
      ∃ i < h, e (i + 1) ≤ t ∧ t < e (i + 1) + d (i + 1)
  | 0, _, _, hfin, hnone => absurd ⟨by omega, hfin⟩ (hnone 0 (Nat.le_refl 0))
  | h + 1, hemit, hdel, hfin, hnone => by
    -- the last job is not released yet: it would be pending
    have hlast : t < rel (h + 1) := by
      apply Nat.lt_of_not_le
      intro hle
      exact hnone (h + 1) (Nat.le_refl _) ⟨hle, hfin⟩
    by_cases hdone : done h t
    · refine ⟨h, Nat.lt_succ_self h, hemit h (Nat.lt_succ_self h) t hdone, ?_⟩
      rw [← hdel h (Nat.lt_succ_self h)]
      exact hlast
    · obtain ⟨i, hi, hin⟩ := in_transit hroot hat h (fun i hi => hemit i (by omega))
        (fun i hi => hdel i (by omega)) hdone (fun i hi => hnone i (by omega))
      exact ⟨i, by omega, hin⟩

/-- A count of instants each in one of `h` windows is at most their lengths
summed. -/
theorem winCount_le_windows {p : Nat → Bool} {e d : Nat → Nat} (a R : Nat) :
    ∀ h, (∀ t, a ≤ t → t < a + R → p t = true → ∃ i < h, e (i + 1) ≤ t ∧ t < e (i + 1) + d (i + 1)) →
      winCount p a R ≤ sumTo (fun i => d (i + 1)) h
  | 0, hp => by
    have : winCount p a R = 0 := by
      unfold winCount
      have := countTo_le_or (p := fun t => p (a + t)) (q := fun _ => false) (q' := fun _ => false) R
        fun t ht hpt => by
          obtain ⟨i, hi, _⟩ := hp (a + t) (by omega) (by omega) hpt
          omega
      have h0 := countTo_false R
      omega
    rw [this]; exact Nat.zero_le _
  | h + 1, hp => by
    let q : Nat → Bool := fun t => decide (e (h + 1) ≤ a + t ∧ a + t < e (h + 1) + d (h + 1))
    let p' : Nat → Bool := fun t => p t && !decide (e (h + 1) ≤ t ∧ t < e (h + 1) + d (h + 1))
    have hsplit := countTo_le_or (p := fun t => p (a + t)) (q := fun t => p' (a + t)) (q' := q) R
      fun t _ hpt => by
        by_cases hq : e (h + 1) ≤ a + t ∧ a + t < e (h + 1) + d (h + 1)
        · exact Or.inr (decide_eq_true hq)
        · exact Or.inl (by simp only [p', hpt, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]; exact hq)
    have ih := winCount_le_windows (p := p') a R h fun t h₁ h₂ hpt => by
      simp only [p', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpt
      obtain ⟨i, hi, hin⟩ := hp t h₁ h₂ hpt.1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact ⟨i, hlt, hin⟩
      · subst heq; exact absurd hin hpt.2
    have hq : countTo q R ≤ d (h + 1) := by
      refine countTo_le_span (fun k k' hk hk' => ?_) R
      have hk := of_decide_eq_true hk
      have hk' := of_decide_eq_true hk'
      omega
    show countTo (fun t => p (a + t)) R ≤ sumTo (fun i => d (i + 1)) h + d (h + 1)
    unfold winCount at ih
    omega

/-- **`hcore` from the members' windows** (rlm #230). For tree `i` of a core
with `M` members: if, whenever every tree is within `TreesWithin` over chain
`k`'s window, the core gives each member a `MemberWindow` for chain `k` whose
`R_m` solves its equation, and the chain ends within the tree's `R` once every
member ends within its own `R_m` (which holds for `R_T = max_m R_m`), then
`trees_done_within`'s `hcore` holds for `i`. -/
theorem hcore_of_members (tr : Nat → TreeRun) (m i : Nat) (M : Nat)
    (finM : Nat → Nat → Nat) (Rm : Nat → Nat)
    (hchain : ∀ k, (∀ mem < M, finM k mem ≤ (tr i).release k + Rm mem) →
      (tr i).fin k ≤ (tr i).release k + (tr i).R)
    (hwin : ∀ k, TreesWithin tr m i k →
      ∀ mem < M, ∃ mw : MemberWindow, mw.a = (tr i).release k ∧ mw.fin = finM k mem ∧
        mw.R = Rm mem ∧ mw.D + mw.Bpath + mw.C + mw.I ≤ mw.R) :
    ∀ k, TreesWithin tr m i k → (tr i).fin k ≤ (tr i).release k + (tr i).R := by
  intro k hwithin
  refine hchain k fun mem hmem => ?_
  obtain ⟨mw, ha, hf, hR, heq⟩ := hwin k hwithin mem hmem
  have := mw.done_within heq
  rw [ha, hf, hR] at this
  exact this

end RlmProofs.Rta
