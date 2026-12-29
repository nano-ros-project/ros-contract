import RlmProofs.Rta.Supply.Levels

/-!
# A level's intra-supply interference (stage 2's owed bound, #32)

aRSA asks a bound on the delay a job suffers **while its level is supplied**,
`intra_interference_is_bounded_by`, as a function of the job's arrival `A`
after its busy interval starts and the length `Δ`. For a job of task `i`, the
supply is the instants no more urgent level runs (`levelSupplied`), so what
delays it there is its own level and what blocks it:

`levelIntraA c i B X A Δ = B + total X + (demand c i (A + 1) − C_i) + Σ_{same level, ahead} demand Δ`

* `B`: blocking, `total X`: what starts behind it under the dispatch rule
  (`Order`), as in `delay_bound`;
* `demand c i (A + 1) − C_i`: its task's earlier jobs, all released in
  `[t₁, t₁ + A]` with the job itself (Prosa's `task_rbf (A + ε) − task_cost`);
* the tasks of its level that may start before it, released in the window.

`intra_bound` proves it for one busy interval; `level_intra_bounded` states
it in aRSA's form for every job of `i`, given that the busy intervals are no
longer than `L`, the dispatch rule's `Order` at every horizon, and the
blocking bound. `level_response_time_bound` then puts stage 1 and 2
together: aRSA on a level's supply, with every premise discharged from the
run's rules but the fixed point.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

variable {n : Nat} {c : Core n} {r : CoreRun n} {U : Nat}

/-- **aRSA's intra-supply bound for a level**. -/
def levelIntraA (c : Core n) (i : Fin n) (B : Nat) (X : Fin n → Nat) (A Δ : Nat) : Nat :=
  B + total X + (demand c i (A + 1) - (c.task i).cost) +
    sumOver n (sameAhead c i) (fun m => demand c m Δ)

/-- **An abstract busy interval prefix is a `Busy` one** for a job not done. -/
theorem busy_of_prefix {j : Job n} {a b : Nat}
    (hb : busy_interval_prefix r.schedule (delays c r) j a b) (hpos : 0 < r.cost j) : Busy c r j a b := by
  obtain ⟨⟨ha, hab⟩, hq, hin⟩ := hb
  refine ⟨(quiet_iff j a).mp hq, fun t h₁ h₂ hqt => hin t h₁ h₂ ((quiet_iff j t).mpr hqt), fun _ => ?_⟩
  by_cases h1 : a + 1 < b
  · have hnq := hin (a + 1) (Nat.lt_succ_self _) h1
    rw [quiet_iff] at hnq
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hnq
    obtain ⟨hcomp, hp⟩ := Classical.not_imp.mp hp
    obtain ⟨hrel, hnc⟩ := Classical.not_imp.mp hp
    have hsince : a ≤ r.release p.task p.index := Nat.not_lt.mp fun hl =>
      hnc (completed_mono (Nat.le_succ a) ((quiet_iff j a).mp hq p hcomp hl))
    refine ⟨p, hcomp, by omega, Nat.pos_of_ne_zero fun h0 => hnc ?_⟩
    show r.cost p ≤ _
    rw [h0]
    exact Nat.zero_le _
  · exact ⟨j, not_behind_self j, by simp [CoreRun.schedule] at ha hab; omega, hpos⟩

/-- Its earlier jobs and itself are released in `[a, a + A]`. -/
theorem own_le_demand (h : ObeysCut c r U) {j : Job n} (hU : (c.task j.task).level ≤ U) {a : Nat}
    (ha : a ≤ r.release j.task j.index) (hn : (c.task j.task).curve = none) :
    countTo (earlierOwn r j a) j.index * (c.task j.task).cost ≤
      demand c j.task (r.release j.task j.index - a + 1) - (c.task j.task).cost := by
  have hmono : ∀ N, N ≤ j.index → countTo (earlierOwn r j a) N ≤
      countTo (releasedIn r j.task a (r.release j.task j.index - a + 1)) N := by
    intro N
    induction N with
    | zero => intro _; exact Nat.le_refl _
    | succ N ih =>
      intro hN
      have ih := ih (by omega)
      simp only [countTo, sumTo] at ih ⊢
      cases he : earlierOwn r j a N
      · simp only [Bool.toNat_false]; omega
      · have he' := of_decide_eq_true he
        have hrm := release_mono h j.task (Nat.le_of_lt he'.2)
        have : releasedIn r j.task a (r.release j.task j.index - a + 1) N = true :=
          decide_eq_true ⟨he'.1, by omega⟩
        rw [this]
        simp only [Bool.toNat_true]
        omega
  have hlast : releasedIn r j.task a (r.release j.task j.index - a + 1) j.index = true :=
    decide_eq_true ⟨ha, by omega⟩
  have hcount : countTo (earlierOwn r j a) j.index + 1 ≤
      countTo (releasedIn r j.task a (r.release j.task j.index - a + 1)) (j.index + 1) := by
    have := hmono j.index (Nat.le_refl _)
    simp only [countTo, sumTo, hlast, Bool.toNat_true] at this ⊢
    omega
  have hdem := released_count h j.task hU a (r.release j.task j.index - a + 1) (j.index + 1) hn
  have := Nat.mul_le_mul_right (c.task j.task).cost hcount
  rw [Nat.succ_mul] at this
  omega

/-- **The intra-supply interference of a job of `i` in its busy interval.** -/
theorem intra_bound (h : ObeysCut c r U) {j : Job n} (hU : (c.task j.task).level ≤ U)
    {L T : Nat} {X : Fin n → Nat} (ho : Order c r j.task L X T)
    {a b B Δ : Nat} (hb : Busy c r j a b) (hbL : b ≤ a + L) (hbT : b ≤ T) (hΔ : a + Δ ≤ b)
    (hnd : ¬ r.schedule.completed_by j (a + Δ)) (hB : Blocking c j.task B)
    (ha : a ≤ r.release j.task j.index) (hn : (c.task j.task).curve = none) :
    cnt (intra (delays c r) (levelSupplied c r j.task) j) a Δ ≤
      levelIntraA c j.task B X (r.release j.task j.index - a) Δ := by
  have hnd' : ∀ e < Δ, ¬ r.schedule.completed_by j (a + e) := fun e he hc =>
    hnd (completed_mono (by omega) hc)
  let own : Nat → Bool := runsSome r fun y => y ≠ j ∧ ¬ Behind c j y ∧ y.task = j.task
  let others : Nat → Bool := runsSome r fun y => ¬ Behind c j y ∧ y.task ≠ j.task ∧
    ¬ (c.task y.task).level < (c.task j.task).level
  have hsplit : cnt (intra (delays c r) (levelSupplied c r j.task) j) a Δ ≤
      cnt (fun t => runsSome r (Behind c j) t || (own t || others t)) a Δ := by
    refine cnt_mono Δ fun e he hd => ?_
    simp only [intra, delays, Bool.and_eq_true] at hd
    obtain ⟨hdel, hsup⟩ := hd
    obtain ⟨y, _, _, hy⟩ := hb.waiting h (Nat.le_add_right a e) (by omega)
    cases hr : r.runs (a + e) with
    | none => exact absurd hr (h.never_idle y _ hy)
    | some z =>
      have hne : z ≠ j := by
        rintro rfl
        simp [delayed, CoreRun.schedule, hr] at hdel
      by_cases hz : Behind c j z
      · simp [runsSome_of hr hz]
      · by_cases ht : z.task = j.task
        · have : own (a + e) = true := runsSome_of hr ⟨hne, hz, ht⟩
          simp [this]
        · have hnu : ¬ (c.task z.task).level < (c.task j.task).level := fun hlt => by
            have : runsSome r (fun x => (c.task x.task).level < (c.task j.task).level) (a + e) = true :=
              runsSome_of (P := fun x => (c.task x.task).level < (c.task j.task).level) hr hlt
            simp [levelSupplied, this] at hsup
          have : others (a + e) = true := runsSome_of hr ⟨hz, ht, hnu⟩
          simp [this]
  have hor₁ := cnt_or (runsSome r (Behind c j)) (fun t => own t || others t) a Δ
  have hor₂ := cnt_or own others a Δ
  have hbehind := behind_count h ho hb hbL hbT hΔ hB (p := runsSome r (Behind c j))
    fun e _ he => runsSome_iff.mp he
  have hown := (task_count h j.task (earlierOwn r j a) j.index (p := own) (a := a) (Δ := Δ)
    fun e he hpe => by
      obtain ⟨y, hr, hne, hy, ht⟩ := runsSome_iff.mp hpe
      have hlt := own_is_earlier h ho.own (by omega) hr hne ht (hnd' e he)
      have hsince := hb.released_since h (Nat.le_add_right a e) hr hy
      refine ⟨y.index, hlt, decide_eq_true ⟨ht ▸ hsince, hlt⟩, ?_⟩
      rw [← ht]
      exact hr).1
  have hownD := own_le_demand h hU ha hn
  have hcover := cnt_cover (List.finRange n)
    (fun m t => sameAhead c j.task m && runsSome r (fun y => ¬ Behind c j y ∧ y.task = m) t)
    (p := others) (a := a) Δ fun e _ he => by
      obtain ⟨y, hr, hy, ht, hnu⟩ := runsSome_iff.mp he
      refine ⟨y.task, List.mem_finRange _, ?_⟩
      have hsa : sameAhead c j.task y.task = true := by
        simp only [sameAhead, urgent, before_of_competing hy ht, Bool.true_and]
        simpa using hnu
      rw [hsa, Bool.true_and]
      exact runsSome_of hr ⟨hy, rfl⟩
  have hothers : cnt others a Δ ≤ sumOver n (sameAhead c j.task) (fun m => demand c m Δ) := by
    refine Nat.le_trans hcover (sum_le _ fun m => ?_)
    cases hm : sameAhead c j.task m with
    | false => simp [cnt_none]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      have hbm : before c j.task m = true := by
        simp only [sameAhead, Bool.and_eq_true] at hm
        exact hm.1
      exact runs_le_demand h hb m (Nat.le_trans (level_le_of_before hbm) hU)
        fun e he _ _ _ => he
  unfold levelIntraA
  omega

/-- **aRSA's intra-supply premise holds for every job of `i`**, given its busy
intervals are no longer than `L`, the dispatch rule's `Order` at every
horizon, and the blocking bound. -/
theorem level_intra_bounded {i : Fin n} (h : ObeysCut c r (c.task i).level) {L B : Nat} {X : Fin n → Nat}
    (ho : ∀ T, Order c r i L X T) (hB : Blocking c i B)
    (hL : busy_intervals_are_bounded_by r.schedule (delays c r) (fun j => j.task = i) L)
    (hn : (c.task i).curve = none) :
    intra_interference_is_bounded_by r.schedule (delays c r) (levelSupplied c r i) (fun j => j.task = i)
      (levelIntraA c i B X) := by
  intro t₁ t₂ Δ j hj hbusy hΔ hnd
  subst hj
  have hpos : 0 < r.cost j := Nat.pos_of_ne_zero fun h0 => hnd (by
    show r.cost j ≤ _
    rw [h0]
    exact Nat.zero_le _)
  obtain ⟨u₁, u₂, _, hLu, hbu⟩ := hL j rfl hpos
  obtain ⟨rfl, rfl⟩ := busy_interval_is_unique hbu hbusy
  have hb := busy_of_prefix hbusy.1 hpos
  rw [countIn_eq_cnt]
  exact intra_bound h (Nat.le_refl _) (ho u₂) hb hLu (Nat.le_refl _) (Nat.le_of_lt hΔ) hnd hB
    hbusy.1.1.1 hn

/-- **aRSA on a level's supply**: with the busy intervals no longer than `L`,
the dispatch rule's `Order`, the blocking bound, threshold equal to level, and
the fixed point
`∀ A < L, ∃ F ≤ A + R, 1 + levelIntraA A F ≤ levelSBF F ∧ levelSBF F + (C − 1) ≤ levelSBF (A + R)`,
every job of `i` is done within `R` of its release. -/
theorem level_response_time_bound {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (hth : (c.task i).threshold = (c.task i).level) {L B R : Nat} {X : Fin n → Nat}
    (ho : ∀ T, Order c r i L X T) (hB : Blocking c i B)
    (hL : busy_intervals_are_bounded_by r.schedule (delays c r) (fun j => j.task = i) L)
    (hn : (c.task i).curve = none)
    (hfix : ∀ A < L, ∃ F ≤ A + R, 1 + levelIntraA c i B X A F ≤ levelSBF c i F ∧
      levelSBF c i F + ((c.task i).cost - 1) ≤ levelSBF c i (A + R)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (r.release i k + R) := fun k =>
  response_time_bound_restricted_supply (arrives := fun _ => True) (ofTask := fun j => j.task = i)
    (task_cost := (c.task i).cost) (task_rtct := 1)
    (fun _ _ => trivial) (fun j hj => hj ▸ h.cost_le j) work_conserving_run hL
    (level_sbf_valid h) (level_sbf_unit i) (level_intra_bounded h ho hB hL hn)
    (no_intra_after_start h hth) hfix ⟨i, k⟩ rfl

/-! ## Not vacuous -/

namespace Example

open Rta.Example

/-- In `Rta.Response`'s one-task run every instant is quiet. -/
theorem run_quiet (j : Job 1) (t : Nat) : Quiet single run j t := by
  rintro ⟨i, k⟩ _ hrel
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show run.cost ⟨0, k⟩ ≤ run.schedule.service ⟨0, k⟩ t
  rw [run_service]
  simp only [run] at hrel ⊢
  split <;> omega

theorem run_bounded : busy_intervals_are_bounded_by run.schedule (delays single run)
    (fun j => j.task = 0) 1 := by
  rintro ⟨i, k⟩ _ _
  refine ⟨2 * k, 2 * k + 1, ⟨by simp [CoreRun.schedule, run], by simp [CoreRun.schedule, run]⟩,
    Nat.le_refl _, ⟨⟨⟨by simp [CoreRun.schedule, run], by simp [CoreRun.schedule, run]⟩,
      (quiet_iff _ _).mpr (run_quiet _ _), fun t h₁ h₂ => by omega⟩,
      (quiet_iff _ _).mpr (run_quiet _ _)⟩⟩

theorem blocking_zero : Blocking single 0 0 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun hc => ?_⟩
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    simp [blocks, single] at hm
  · obtain rfl : m = 0 := Subsingleton.elim _ _
    simp [lockBlocks, single] at hm
  · simp [single] at hc

/-- **The level route answers 1**, which is when each job is done: every
premise of `level_response_time_bound` holds of this run. -/
example (k : Nat) : run.schedule.completed_by ⟨0, k⟩ (run.release 0 k + 1) :=
  level_response_time_bound (run_obeys.cut _) rfl (X := fun _ => 0)
    (fun T => order_of_rank (run_obeys.cut 0) ((run_in_rank_order _).before T)) blocking_zero
    run_bounded rfl (fun A hA => by
      obtain rfl : A = 0 := by omega
      exact ⟨1, by omega, by decide, by decide⟩) k

end Example

end RlmProofs.Rta.Supply
