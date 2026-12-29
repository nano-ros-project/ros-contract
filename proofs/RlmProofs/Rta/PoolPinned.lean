import RlmProofs.Rta.PoolSporadic

/-!
# A pinned pool's work on one of its CPUs (rlm #208)

Work below the pool's priority on a CPU `c` of the pool's set is delayed by
everything `c` runs at the pool's priority or above: the `above` and `equal`
loads pinned to `c`, and the pool's jobs that run on `c`. `Pool.lean` charges
the pool as a whole. Its work conservation is the pool-wide instant form: a
pool job may wait while `c` runs `above` work and another CPU is free, then
start on `c` much later. So without more, the pool's work on `c` has to be
charged by each job's whole response window.

**A pinned pool** ([`Pinned`]), groups of one. One worker per CPU, each
confined to its CPU; the dispatch is work-conserving per worker. Its
premises:
* a job runs on one CPU only: the worker that takes a callback runs it to
  the end;
* a started job keeps its CPU busy until it is done: the worker runs it, or
  the CPU runs work at the pool's priority or above, never anything else
  (the callback does not suspend);
* **per-worker work conservation**: while `c` runs nothing at the pool's
  priority or above, every released job of the pool that has not started
  was released less than `w` before. `w` covers the take of a ready job by
  a free worker: the kernel's wake-up latency and the longest less urgent
  non-preemptible section, the pool's `wake`. A job whose group-mate runs
  elsewhere is pending and may not be taken, which this premise does not
  allow: the result is for groups of one.

**The bound** ([`pinned_cpu`]): in any window of length `L`, `c` runs work
at the pool's priority or above for at most

  `Σ_{above on c} (eta + b − 1) · cost + Σ_{equal on c} within(…) + D(L + w)`,

the pool's whole demand released in a window `w` longer. The window is no
busier than the one of the same length from the start `s` of `c`'s busy
stretch containing it (`cnt_shift`). At `s − 1` the CPU is free, so no
`above` job on `c` is pending (`above_first`), and every pool job that runs
on `c` after `s` was either not started then, so released less than `w`
before, or started on `c` already, which would have kept `c` busy. So the
pool's jobs on `c` from `s` were released in `[s − w, s + L)`.
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta

variable {n : Nat}

/-- **The premises of a pinned pool**, with groups of one and the take
bound `w`. -/
structure Pinned (r : PoolRun n) (w : Nat) : Prop where
  one_cpu : ∀ j c c' t t', r.slot c t = .pool j → r.slot c' t' = .pool j → c = c'
  keeps : ∀ j c t' t, t' < t → r.slot c t' = .pool j → exec r j t < r.cost j → r.slot c t ≠ .other
  takes : ∀ c ∈ r.cpus, ∀ t j, r.slot c t = .other → r.release j ≤ t → exec r j t = 0 → 0 < r.cost j →
    t < r.release j + w

/-- CPU `c` runs work at the pool's priority or above at `t`. -/
def busyOn (r : PoolRun n) (c t : Nat) : Bool := decide (r.slot c t ≠ .other)

/-- CPU `c` runs a job of the pool at `t`. -/
def poolOn (r : PoolRun n) (c t : Nat) : Bool :=
  match r.slot c t with
  | .pool _ => true
  | _ => false

/-- What the `above` and `equal` loads pinned to `c` run in a window of
length `L`. -/
def loadsOn (f : PoolFacts) (c L : Nat) : Nat :=
  (f.above.map fun x => aboveCharge x L * (decide (x.cpu = c)).toNat).sum +
    (f.equal.map fun x => equalWork x L * (decide (x.cpu = c)).toNat).sum

/-- **The charge on a pinned pool's CPU `c`** in a window of length `L`. -/
def pinnedCharge (f : PoolFacts) (w c L : Nat) : Nat := loadsOn f c L + demandAt f (L + w)

variable {r : PoolRun n} {f : PoolFacts} {w : Nat}

/-! ## Service -/

theorem exec_pos_ran {j : Fin n} {u : Nat} (h : 0 < exec r j u) :
    ∃ t' < u, ∃ c' ∈ r.cpus, r.slot c' t' = .pool j := by
  apply Classical.byContradiction
  intro hno
  have : exec r j u = 0 := sumTo_zero fun t' ht' => execAt_zero r fun c' hc' hs => hno ⟨t', ht', c', hc', hs⟩
  omega

/-- Instants at which `c` runs `j` are at most `j`'s service. -/
theorem cnt_on_le_cost (h : Premises r) (j : Fin n) (c : Nat) (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (fun t => decide (r.slot c t = .pool j)) a L ≤ r.cost j := by
  have hle : cnt (fun t => decide (r.slot c t = .pool j)) a L ≤ execIn r j a L := by
    unfold cnt countTo execIn
    refine Global.sumTo_le L fun e _ => ?_
    by_cases hs : r.slot c (a + e) = .pool j
    · simp only [hs, decide_true, Bool.toNat_true]
      exact execAt_pos r hc hs
    · simp [hs]
  have hsplit := exec_split r j a L
  have := h.cost_le j (a + L)
  omega

/-! ## The equal loads on one CPU -/

theorem equal_on_cpu (s : Sporadic r f) (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true)
    {c : Nat} (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (equalOn s c) a L ≤ (f.equal.map fun x => equalWork x L * (decide (x.cpu = c)).toNat).sum := by
  have h1 : cnt (equalOn s c) a L ≤
      ((List.finRange f.equal.length).map fun q => cnt (equalAt s c q) a L).sum :=
    cnt_cover _ _ L fun e _ hp => by
      unfold equalOn at hp
      have hp := of_decide_eq_true hp
      cases ho : s.owner c (a + e) with
      | above q o =>
        rw [ho] at hp
        exact absurd hp.2 (by simp [Owner.eq?])
      | equal q o =>
        refine ⟨q, List.mem_finRange q, ?_⟩
        unfold equalAt
        exact decide_eq_true ⟨s.equal_cpu c hc (a + e) q o hp.1 ho, hp.1, by rw [ho]; rfl⟩
  refine Nat.le_trans h1 (Nat.le_trans (Global.sum_le_mem fun q _ => ?_)
    (Nat.le_of_eq (sum_finRange_getElem f.equal fun x => equalWork x L * (decide (x.cpu = c)).toNat)))
  by_cases hcq : f.equal[q].cpu = c
  · rw [decide_eq_true hcq, Bool.toNat_true, Nat.mul_one]
    have hc' : f.equal[q].cpu ∈ r.cpus := hcq ▸ hc
    refine Nat.le_trans (cnt_mono L fun e _ h => ?_) (equal_task s q (hok q) hc' a L)
    unfold equalAt at h
    unfold equalOf
    have h := of_decide_eq_true h
    rw [hcq]
    exact decide_eq_true ⟨h.2.1, h.2.2⟩
  · rw [cnt_none L fun e _ => by unfold equalAt; exact decide_eq_false fun h => hcq h.1]
    exact Nat.zero_le _

/-! ## The pool's jobs on `c` from a free instant -/

/-- **From the start of `c`'s busy stretch, the pool's jobs on `c` were
released at most `w` before it.** -/
theorem pool_from_free (h : Premises r) (p : Pinned r w) {c : Nat} (hc : c ∈ r.cpus) {u : Nat}
    (hfree : u = 0 ∨ r.slot c (u - 1) = .other) (L : Nat) :
    cnt (poolOn r c) u L ≤ ((releasedIn r (u - w) (L + w)).map r.cost).sum := by
  have hcov := cnt_cover (releasedIn r (u - w) (L + w)) (fun j t => decide (r.slot c t = .pool j))
    (p := poolOn r c) (a := u) L fun e he hp => by
      unfold poolOn at hp
      split at hp
      · next j hs =>
        refine ⟨j, ?_, decide_eq_true hs⟩
        have hrel := h.only_released c (u + e) j hs
        -- released at most `w` before `u`
        have hlate : u - w ≤ r.release j := by
          apply Classical.byContradiction
          intro hlt
          have hlt : r.release j + w < u := by omega
          rcases hfree with hu | hfree
          · omega
          have hrun := execAt_pos r hc hs
          have hcost : exec r j (u + e) < r.cost j := by
            have := h.cost_le j (u + e + 1)
            have : exec r j (u + e + 1) = exec r j (u + e) + execAt r j (u + e) := rfl
            omega
          have hmono := exec_mono r j (show u - 1 ≤ u + e by omega)
          by_cases h0 : exec r j (u - 1) = 0
          · have := p.takes c hc (u - 1) j hfree (by omega) h0 (by omega)
            omega
          · obtain ⟨t', ht', c', hc', hs'⟩ := exec_pos_ran (Nat.pos_of_ne_zero h0)
            have hcc := p.one_cpu j c' c t' (u + e) hs' hs
            subst hcc
            exact p.keeps j c' t' (u - 1) ht' hs' (by omega) hfree
        unfold releasedIn
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        omega
      · cases hp
  refine Nat.le_trans hcov (Global.sum_le_mem fun j _ => cnt_on_le_cost h j c hc u L)

/-! ## The bound -/

/-- **A pinned pool's CPU `c` runs work at the pool's priority or above for
at most `pinnedCharge f w c L` instants of any window of length `L`.** -/
theorem pinned_cpu (h : Premises r) (s : Sporadic r f) (p : Pinned r w)
    (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true) {c : Nat} (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (busyOn r c) a L ≤ pinnedCharge f w c L := by
  -- the start of `c`'s busy stretch containing `a`
  obtain ⟨u, hua, hqu, hmax⟩ := last_holds (fun u => u = 0 ∨ r.slot c (u - 1) = .other) (Or.inl rfl) a
  have hbusy : ∀ e < a - u, busyOn r c (u + e) = true := fun e he => by
    have := hmax (u + e + 1) (by omega) (by omega)
    simp only [not_or, Nat.add_sub_cancel] at this
    exact decide_eq_true this.2
  have hshift := cnt_shift (busyOn r c) hbusy L
  rw [show u + (a - u) = a by omega] at hshift
  refine Nat.le_trans hshift ?_
  -- at `u` the `above` loads on `c` are quiet
  have hq : AQuiet s c u := by
    intro q k hcq hrel
    apply Classical.byContradiction
    intro hlt
    have hlt : countTo (aboveJob s q k) u < s.aCost q k := Nat.lt_of_not_le hlt
    rcases hqu with hu | hfree
    · omega
    have hmono : countTo (aboveJob s q k) (u - 1) ≤ countTo (aboveJob s q k) u :=
      sumTo_mono _ (by omega)
    subst hcq
    have := s.above_first q k (u - 1) hc (by omega) (Nat.lt_of_le_of_lt hmono hlt)
    rw [hfree] at this
    cases this.1
  -- split `c`'s busy instants by owner
  have hsplit : cnt (busyOn r c) u L ≤
      cnt (strictOn s c) u L + cnt (equalOn s c) u L + cnt (poolOn r c) u L := by
    refine Nat.le_trans (cnt_mono (q := fun t => (strictOn s c t || equalOn s c t) || poolOn r c t) L
      fun e _ hb => ?_) (Nat.le_trans (cnt_or _ _ u L) (Nat.add_le_add_right (cnt_or _ _ u L) _))
    have hb := of_decide_eq_true hb
    cases hs : r.slot c (u + e) with
    | other => exact absurd hs hb
    | pool j => simp [poolOn, hs]
    | above =>
      cases ho : s.owner c (u + e) with
      | above q k =>
        have : strictOn s c (u + e) = true := by
          unfold strictOn; exact decide_eq_true ⟨hs, by rw [ho]; rfl⟩
        simp [this]
      | equal q k =>
        have : equalOn s c (u + e) = true := by
          unfold equalOn; exact decide_eq_true ⟨hs, by rw [ho]; rfl⟩
        simp [this]
  have habove := above_from_quiet s hc hq L
  rw [sum_finRange_getElem f.above fun x => aboveCharge x L * (decide (x.cpu = c)).toNat] at habove
  have hequal := equal_on_cpu s hok hc u L
  have hpool := Nat.le_trans (pool_from_free h p hc hqu L) (sporadic_demand s (u - w) (L + w))
  unfold pinnedCharge loadsOn
  omega

end RlmProofs.Rta.Pool
