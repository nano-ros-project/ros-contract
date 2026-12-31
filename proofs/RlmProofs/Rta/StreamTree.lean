import RlmProofs.Rta.Arrivals

/-!
# A stream tree's work in a window (rlm #230, format 21)

A **stream tree** is a set of same-core tasks reached from one proved periodic
root: each root job releases one **chain**, the jobs of every member that the
root job's messages trigger. Format 13 charges an equal-rank consumer for each
member separately, with that member's whole holistic jitter, so on seed 2741
(six callbacks, three threads of one priority, chained from one 7000 ns timer)
the responses feed each other and the fixed point never settles.

This file proves the bound format 21 charges a tree instead, from the
**premise** that each root job's chain is done before the next root job is
released:

* `releases_monotone`: with jitter below the period, root releases are in job
  order;
* `tree_work_le` (**Lemma A**): if chain `k` works only in `[rel k, fin k)`,
  does at most `C` work, and `fin k ≤ rel (k + 1)`, then all chains together do
  at most `(eta T J Δ + 1) * C` work in any window `[a, a + Δ)`: at most
  `eta T J Δ` chains start in it, and at most one carries in.

The premise is per root job. It is assumed here and established jointly for
every tree of a core, by the earliest violation on global time, in the
format-21 soundness theorem.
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

/-! ## The joint premise (Theorem B) -/

/-- One stream tree of a core, as the joint theorem reads it: its root's
period `T`, jitter `J` and releases, its chains' finish times `fin` and work
`w`, the most work `C` one chain does, and the response bound `R` the check
computed for its chains (the largest over its members' paths). -/
structure TreeRun where
  T : Nat
  J : Nat
  C : Nat
  R : Nat
  nominal : Nat → Nat
  release : Nat → Nat
  fin : Nat → Nat
  w : Nat → Nat → Nat

/-- What a run gives each tree, and what the check verified of it. -/
structure TreeRun.Kept (tr : TreeRun) : Prop where
  releases : Releases tr.T tr.J tr.nominal tr.release
  pos : 0 < tr.T
  /-- The check: `R ≤ T - J`, and `R > 0`. -/
  fits : tr.R + tr.J ≤ tr.T
  R_pos : 0 < tr.R
  after : ∀ k t, tr.w k t ≠ 0 → tr.release k ≤ t
  before : ∀ k t, tr.w k t ≠ 0 → t < tr.fin k
  cost : ∀ k a Δ, chainWorkIn tr.w a Δ k ≤ tr.C

theorem TreeRun.Kept.jitter_lt {tr : TreeRun} (h : tr.Kept) : tr.J < tr.T := by
  have := h.fits; have := h.R_pos; omega

/-- A chain done within `R` of its root release is done before the next root
release: the premise, from the check `R ≤ T - J`. -/
theorem TreeRun.Kept.premise_of_bound {tr : TreeRun} (h : tr.Kept) {k : Nat}
    (hk : tr.fin k ≤ tr.release k + tr.R) : tr.fin k ≤ tr.release (k + 1) := by
  have h₁ := h.releases.late_by k
  have h₂ := h.releases.apart k
  have h₃ := h.releases.not_early (k + 1)
  have := h.fits
  omega

/-- **Theorem B** (rlm #230): the premise holds for every tree of a core,
jointly.

`hcore` is the core's busy-window analysis for one chain, the part the
format-21 check computes as a fixed point (transit along each member's path,
blocking once per hop, non-tree tasks with their own jitter, other trees each
charged `(η + 1) · C`): chain `k` of tree `i` is done within `R` of its root
release whenever, over the window `[release k, release k + R)`, every other
tree did at most `(η_j(R) + 1) · C_j` work and tree `i`'s own previous chain
was done by this release.

Proof by the earliest violation on global time. Suppose every chain released
before `H` is done within its bound. A chain of tree `i` released at `H` then
meets `hcore`'s conditions: the other trees' chains released before `H` meet
their premise, so Lemma A bounds their work, and tree `i`'s previous chain was
released before `H`. So it is done within its bound too. -/
theorem trees_done_within (tr : Nat → TreeRun) (m : Nat)
    (hkept : ∀ i < m, (tr i).Kept)
    (hcore : ∀ i < m, ∀ k,
      (∀ j < m, j ≠ i → ∀ N,
        sumTo (chainWorkIn (tr j).w ((tr i).release k) (tr i).R) N ≤
          (eta (tr j).T (tr j).J (tr i).R + 1) * (tr j).C) →
      (∀ k', k' + 1 = k → (tr i).fin k' ≤ (tr i).release k) →
      (tr i).fin k ≤ (tr i).release k + (tr i).R) :
    ∀ i < m, ∀ k, (tr i).fin k ≤ (tr i).release k + (tr i).R := by
  -- every chain released before `H` is done within its bound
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
      refine hcore i hi k (fun j hj _ N => ?_) (fun k' hk' => ?_)
      · -- the other trees, by Lemma A: their chains released before `H`
        -- are done within their bounds, so before their next releases
        have htj := hkept j hj
        exact tree_work_le htj.releases htj.pos htj.jitter_lt htj.after htj.before
          ((tr i).release k) (fun k' hk' => htj.premise_of_bound (ih j hj k' (by omega)))
          htj.cost (tr i).R N
      · -- tree `i`'s previous chain was released before `H`
        have hti := hkept i hi
        subst hk'
        have hmono := hti.releases.releases_monotone hti.jitter_lt (show k' < k' + 1 by omega)
        exact hti.premise_of_bound (ih i hi k' (by omega))
  intro i hi k
  exact step ((tr i).release k + 1) i hi k (Nat.lt_succ_self _)

/-- The premise itself, for every tree and every root job. -/
theorem trees_premise (tr : Nat → TreeRun) (m : Nat)
    (hkept : ∀ i < m, (tr i).Kept)
    (hcore : ∀ i < m, ∀ k,
      (∀ j < m, j ≠ i → ∀ N,
        sumTo (chainWorkIn (tr j).w ((tr i).release k) (tr i).R) N ≤
          (eta (tr j).T (tr j).J (tr i).R + 1) * (tr j).C) →
      (∀ k', k' + 1 = k → (tr i).fin k' ≤ (tr i).release k) →
      (tr i).fin k ≤ (tr i).release k + (tr i).R) :
    ∀ i < m, ∀ k, (tr i).fin k ≤ (tr i).release (k + 1) := fun i hi k =>
  (hkept i hi).premise_of_bound (trees_done_within tr m hkept hcore i hi k)

end RlmProofs.Rta
