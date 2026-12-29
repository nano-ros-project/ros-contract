import RlmProofs.Rta.PoolPinned

/-!
# The pool's work on one of its CPUs, from its response bound (ros-contract #208)

What a CPU `c` of a pool's set runs at the pool's priority or above in a
window of length `L`: the `above` and `equal` loads on `c`, as in
`PoolPinned.lean`, plus the pool's jobs that run on `c` there. A pool job that
runs at `t` is not done at `t`, so when every job is done within `R` of its
release (`poolCheck_sound`) it was released in `(t − R, t]`. The pool's jobs on
`c` in the window were therefore released in a window `R − 1` longer, and cost
at most the pool's demand there, `demandAt f (L + R − 1)`
(`pool_carry_cpu`).

No pinning premise: this holds for a pinned pool and a free one alike. It is
the charge a core below the pool on `c` pays for the pool (`PoolBelow.lean`).
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta

variable {n : Nat}

/-! ## Growing with the window -/

theorem sum_map_mono {α : Type} (l : List α) {g h : α → Nat} (hg : ∀ x ∈ l, g x ≤ h x) :
    (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hg x (List.mem_cons_self ..)) (ih fun y hy => hg y (List.mem_cons_of_mem _ hy))

theorem demandAt_mono {f : PoolFacts} {L L' : Nat} (h : L ≤ L') : demandAt f L ≤ demandAt f L' :=
  sum_map_mono _ fun _ _ => Nat.mul_le_mul_right _ (Nat.add_le_add_right (eta_mono _ _ h) _)

theorem aboveCharge_mono (x : AboveFact) {L L' : Nat} (h : L ≤ L') : aboveCharge x L ≤ aboveCharge x L' :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (eta_mono _ _ h) _)

theorem loadsOn_mono {f : PoolFacts} (hok : f.ok = true) (c : Nat) {L L' : Nat} (h : L ≤ L') :
    loadsOn f c L ≤ loadsOn f c L' := by
  unfold PoolFacts.ok at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  refine Nat.add_le_add (sum_map_mono _ fun x _ => Nat.mul_le_mul_right _ (aboveCharge_mono x h))
    (sum_map_mono _ fun x hx => Nat.mul_le_mul_right _ ?_)
  have := of_decide_eq_true (hok.2 x hx)
  exact within_mono this.1 this.2.1 h

/-! ## The charge -/

/-- **The carry-in charge on CPU `c`** in a window of length `L`, for a pool
whose jobs are done within `R` of their release: the loads on `c` plus the
pool's demand in a window `R − 1` longer. -/
def carryCharge (f : PoolFacts) (R c L : Nat) : Nat := loadsOn f c L + demandAt f (L + R - 1)

/-- For `R > 0` it is `pinnedCharge` with `w = R − 1`. -/
theorem carryCharge_eq (f : PoolFacts) {R : Nat} (hR : 0 < R) (c L : Nat) :
    carryCharge f R c L = pinnedCharge f (R - 1) c L := by
  unfold carryCharge pinnedCharge
  rw [show L + R - 1 = L + (R - 1) by omega]

theorem carryCharge_mono {f : PoolFacts} (hok : f.ok = true) (R c : Nat) {L L' : Nat} (h : L ≤ L') :
    carryCharge f R c L ≤ carryCharge f R c L' :=
  Nat.add_le_add (loadsOn_mono hok c h) (demandAt_mono (by omega))

variable {r : PoolRun n} {f : PoolFacts}

/-! ## The pool's jobs on `c` -/

/-- **The pool's jobs that run on `c` in `[u, u + L)` were released in the `R − 1`
before `u` or in the window**, when every job is done within `R` of its release. -/
theorem pool_carry (h : Premises r) {R : Nat} (hR : ∀ j, Done r j (r.release j + R))
    {c : Nat} (hc : c ∈ r.cpus) (u L : Nat) :
    cnt (poolOn r c) u L ≤ ((releasedIn r (u + 1 - R) (L + R - 1)).map r.cost).sum := by
  have hcov := cnt_cover (releasedIn r (u + 1 - R) (L + R - 1)) (fun j t => decide (r.slot c t = .pool j))
    (p := poolOn r c) (a := u) L fun e he hp => by
      unfold poolOn at hp
      split at hp
      · next j hs =>
        refine ⟨j, ?_, decide_eq_true hs⟩
        have hrel := h.only_released c (u + e) j hs
        have hrun := execAt_pos r hc hs
        have hcost : exec r j (u + e) < r.cost j := by
          have := h.cost_le j (u + e + 1)
          have : exec r j (u + e + 1) = exec r j (u + e) + execAt r j (u + e) := rfl
          omega
        -- not done at `u + e`, so `u + e < release + R`
        have hlive : u + e < r.release j + R := by
          apply Classical.byContradiction
          intro hle
          have := exec_mono r j (show r.release j + R ≤ u + e by omega)
          have := hR j
          unfold Done at this
          omega
        unfold releasedIn
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        omega
      · cases hp
  exact Nat.le_trans hcov (Global.sum_le_mem fun j _ => cnt_on_le_cost h j c hc u L)

/-! ## The bound -/

/-- **A CPU `c` of the pool's set runs work at the pool's priority or above for
at most `carryCharge f R c L` instants of any window of length `L`**, when
every job of the pool is done within `R` of its release. No pinning premise. -/
theorem pool_carry_cpu (h : Premises r) (s : Sporadic r f)
    (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true) {R : Nat}
    (hR : ∀ j, Done r j (r.release j + R)) {c : Nat} (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (busyOn r c) a L ≤ carryCharge f R c L := by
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
  have hpool := Nat.le_trans (pool_carry h hR hc u L) (sporadic_demand s (u + 1 - R) (L + R - 1))
  unfold carryCharge loadsOn
  omega

/-- **The same with the format 11 check**: a pool answered `bounded` at `R`
by `poolCheck` charges `carryCharge f R c` on each of its CPUs. -/
theorem pool_carry_check (h : Premises r) (s : Sporadic r f)
    (hwake : ∀ a L, cnt r.blocked a L ≤ (3 * (releasedIn r a L).length + 1) * f.wake)
    {R : Nat} (hcheck : poolCheck f R = true) {c : Nat} (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (busyOn r c) a L ≤ carryCharge f R c L := by
  have hok : f.ok = true := by
    simp only [poolCheck, Bool.and_eq_true] at hcheck
    exact hcheck.1.1
  have hok' : ∀ q : Fin f.equal.length, f.equal[q].ok = true := fun q => by
    unfold PoolFacts.ok at hok
    simp only [Bool.and_eq_true] at hok
    exact ok_all hok.2 q
  exact pool_carry_cpu h s hok' (poolCheck_sound h s hwake hcheck) hc a L

end RlmProofs.Rta.Pool
