import RlmProofs.Twca.Generic
import RlmProofs.Rta.Response

/-!
# Typical worst-case analysis on a fixed-priority level (stage 2 of #35)

The extended response check: the core's analysis with each overload task's
demand replaced by its combination count times its cost (`demandO`,
`SolvesO`). An overload task is an index of its own (`over`), released under
`Releases` like any task (a token bucket gives one, `Rta.bucket_releases`),
so the run keeps every rule `ObeysCut` asks; only the check charges it
differently. In the busy window of the job under analysis, which starts at
the last quiet instant before its release, overload task `m` releases at
most `cc m` jobs (`WindowCount`).

`finishO` is `Rta.finish` with that check: the same proof, with
`runs_le_demandO` and `quiet_byO` charging an overload task `cc m` jobs.
`Order` stays a premise, as in `Rta.finish`: on an orderly level
`order_of_rank` gives it with nothing behind. On a level that works in
passes, the count of what starts behind is taken over the competing jobs
released in the busy period, and same-level overload jobs raise it; so stage
2 covers overload at more urgent levels or on orderly levels only.
-/

namespace RlmProofs.Twca

open RlmProofs.Rta

variable {n : Nat} {c : Core n} {r : CoreRun n} {U : Nat}

/-- **The extended demand**: an overload task's combination count times its
cost; any other task's demand. -/
def demandO (c : Core n) (over : Fin n → Bool) (cc : Fin n → Nat) (m : Fin n) (Δ : Nat) : Nat :=
  if over m then cc m * (c.task m).cost else demand c m Δ

/-- **The extended check** for task `i`: `SolvesUpTo` with `demandO`. -/
structure SolvesO (c : Core n) (over : Fin n → Bool) (cc : Fin n → Nat) (i : Fin n) (B : Nat)
    (X : Fin n → Nat) (L : Nat) (s f : Nat → Nat) (p : Nat) : Prop where
  blocking : Blocking c i B
  length_pos : 0 < L
  length : B + total X + sumOver n (competes c i) (fun m => demandO c over cc m L) ≤ L
  start : ∀ q < eta (c.task i).period (c.task i).jitter L,
    B + total X + q * (c.task i).cost + sumOver n (before c i) (fun m => demandO c over cc m (s q + 1)) ≤ s q
  finish : ∀ q < eta (c.task i).period (c.task i).jitter L,
    s q + p + sumOver n (preempts c i) (fun m => demandO c over cc m (f q) - demandO c over cc m (s q + 1)) ≤ f q

/-- **The combination of the window at `a`**: while the interval from `a` is
busy for `j`, each overload task `m` releases at most `cc m` jobs in it. -/
def WindowCount (c : Core n) (r : CoreRun n) (over : Fin n → Bool) (cc : Fin n → Nat) (j : Job n)
    (a : Nat) : Prop :=
  ∀ m, over m = true → ∀ Δ, Busy c r j a (a + Δ) → ∀ M, countTo (releasedIn r m a Δ) M ≤ cc m

/-- `released_count` with the extended demand. -/
theorem releasedO (h : ObeysCut c r U) {over : Fin n → Bool} {cc : Fin n → Nat} {j : Job n}
    (m : Fin n) (hm : (c.task m).level ≤ U) {a Δ : Nat} (hW : WindowCount c r over cc j a)
    (hb : Busy c r j a (a + Δ)) (M : Nat) (hn : (c.task m).curve = none) :
    countTo (releasedIn r m a Δ) M * (c.task m).cost ≤ demandO c over cc m Δ := by
  unfold demandO
  cases ho : over m
  · exact released_count h m hm a Δ M hn
  · exact Nat.mul_le_mul_right _ (hW m ho Δ hb M)

/-- `task_demand` with the extended demand. -/
theorem task_demandO (h : ObeysCut c r U) {over : Fin n → Bool} {cc : Fin n → Nat} {j : Job n}
    (m : Fin n) (hm : (c.task m).level ≤ U) {a Δ : Nat} (hW : WindowCount c r over cc j a)
    (hb : Busy c r j a (a + Δ)) (N : Nat) {p : Nat → Bool}
    (hp : ∀ e < Δ, p (a + e) = true →
      ∃ k < N, releasedIn r m a Δ k = true ∧ r.runs (a + e) = some ⟨m, k⟩) :
    cnt p a Δ ≤ demandO c over cc m Δ ∧
      ((∃ k < N, releasedIn r m a Δ k = true ∧ cnt (isRun r ⟨m, k⟩) a Δ < r.cost ⟨m, k⟩) →
        cnt p a Δ + 1 ≤ demandO c over cc m Δ) := by
  unfold demandO
  cases ho : over m
  · exact task_demand h m hm a Δ N hp
  · have ht := task_count h m (releasedIn r m a Δ) N hp
    have hc := Nat.mul_le_mul_right (c.task m).cost (hW m ho Δ hb N)
    exact ⟨Nat.le_trans ht.1 hc, fun ⟨k, hk, hK, hlt⟩ =>
      Nat.le_trans (ht.2 ⟨k, hk, hK, Nat.lt_of_lt_of_le hlt (h.cost_le _)⟩) hc⟩

/-- `runs_le_demand` with the extended demand. -/
theorem runs_le_demandO (h : ObeysCut c r U) {over : Fin n → Bool} {cc : Fin n → Nat} {j : Job n}
    {a b Δ E : Nat} (hb : Busy c r j a b) (hW : WindowCount c r over cc j a) (m : Fin n)
    (hm : (c.task m).level ≤ U) (hΔ : a + Δ ≤ b)
    (hE : ∀ e < Δ, ∀ y : Job n, r.runs (a + e) = some y → y.task = m → e < E) :
    cnt (runsSome r fun y => ¬ Behind c j y ∧ y.task = m) a Δ ≤ demandO c over cc m E := by
  unfold demandO
  cases ho : over m
  · exact runs_le_demand h hb m hm hE
  · refine Nat.le_trans (task_count h m (releasedIn r m a Δ) (a + Δ) fun e he hpe => ?_).1
      (Nat.mul_le_mul_right _ (hW m ho Δ (hb.cut hΔ) _))
    obtain ⟨y, hr, hy, rfl⟩ := runsSome_iff.mp hpe
    have h₁ := hb.released_since h (Nat.le_add_right a e) hr hy
    have h₂ := (h.only_pending y _ hr).1
    have h₃ := index_le_release h y.task hm y.index
    exact ⟨y.index, by omega, decide_eq_true ⟨h₁, by omega⟩, hr⟩

theorem quiet_byO (h : ObeysCut c r U) {j : Job n} (hU : (c.task j.task).level ≤ U)
    {X : Fin n → Nat} {a B L T : Nat}
    (ho : Order c r j.task L X T) (hT : a + L ≤ T)
    (hB : Blocking c j.task B)
    (hL : B + total X + sumOver n (competes c j.task) (fun m => demandO c over cc m L) ≤ L)
    (hb : Busy c r j a (a + L)) (hW : WindowCount c r over cc j a) : Quiet c r j (a + L) := by
  apply Classical.byContradiction
  intro hnq
  obtain ⟨x, hx⟩ := Classical.not_forall.mp hnq
  obtain ⟨hcomp, hx⟩ := Classical.not_imp.mp hx
  obtain ⟨hrel, hnc⟩ := Classical.not_imp.mp hx
  have hsince : a ≤ r.release x.task x.index := Nat.not_lt.mp fun hlt =>
    hnc (completed_mono (Nat.le_add_right a L) (hb.quiet x hcomp hlt))
  have hall := cnt_all (p := fun _ => true) (a := a) L fun _ _ => rfl
  have hsplit := cnt_mono (p := fun _ => true)
    (q := fun t => runsSome r (Behind c j) t || runsSome r (fun y => ¬ Behind c j y) t)
    (a := a) L fun e he _ => by
      obtain ⟨y, _, _, hy⟩ := hb.waiting h (Nat.le_add_right a e) (Nat.add_lt_add_left he a)
      cases hr : r.runs (a + e) with
      | none => exact absurd hr (h.never_idle y _ hy)
      | some z =>
        by_cases hz : Behind c j z
        · rw [runsSome_of hr hz, Bool.true_or]
        · rw [runsSome_of (P := fun y => ¬ Behind c j y) hr hz, Bool.or_true]
  have hor := cnt_or (fun t => runsSome r (Behind c j) t)
    (fun t => runsSome r (fun y => ¬ Behind c j y) t) a L
  have hbehind := behind_count h ho hb (Nat.le_refl _) hT (Nat.le_refl _) hB
    (p := fun t => runsSome r (Behind c j) t) fun e _ he => runsSome_iff.mp he
  have hcover := cnt_cover (List.finRange n)
    (fun m t => runsSome r (fun y => ¬ Behind c j y ∧ y.task = m) t)
    (p := fun t => runsSome r (fun y => ¬ Behind c j y) t) (a := a) L fun e _ he => by
      obtain ⟨y, hr, hy⟩ := runsSome_iff.mp he
      exact ⟨y.task, List.mem_finRange _, runsSome_of hr ⟨hy, rfl⟩⟩
  have hindex : ∀ {e : Nat} {y : Job n}, e < L → r.runs (a + e) = some y → ¬ Behind c j y →
      y.index < a + L ∧ releasedIn r y.task a L y.index = true := fun {e y} he hr hy => by
    have h₁ := hb.released_since h (Nat.le_add_right a e) hr hy
    have h₂ := (h.only_pending y _ hr).1
    have h₃ := index_le_release h y.task
      (Nat.le_trans (level_le_of_competing hy) hU) y.index
    exact ⟨by omega, decide_eq_true ⟨h₁, by omega⟩⟩
  have htask : ∀ m, (c.task m).level ≤ U → _ := fun m hm => task_demandO h m hm hW hb (a + L)
    (p := fun t => runsSome r (fun y => ¬ Behind c j y ∧ y.task = m) t)
    fun e he hpe => by
      obtain ⟨y, hr, hy, rfl⟩ := runsSome_iff.mp hpe
      exact ⟨y.index, (hindex he hr hy).1, (hindex he hr hy).2, hr⟩
  have hle : ∀ m, cnt (fun t => runsSome r (fun y => ¬ Behind c j y ∧ y.task = m) t) a L ≤
      if competes c j.task m then demandO c over cc m L else 0 := fun m => by
    cases hm : competes c j.task m with
    | true => exact (htask m (Nat.le_trans (level_le_of_competes hm) hU)).1
    | false =>
      refine Nat.le_of_eq (cnt_none L fun e _ => Bool.eq_false_iff.mpr fun hrun => ?_)
      obtain ⟨y, _, hy, rfl⟩ := runsSome_iff.mp hrun
      rw [competes_of_competing hy] at hm
      exact absurd hm (by decide)
  have hstrict : cnt (fun t => runsSome r (fun y => ¬ Behind c j y ∧ y.task = x.task) t) a L <
      if competes c j.task x.task then demandO c over cc x.task L else 0 := by
    rw [competes_of_competing hcomp]
    refine (htask x.task (Nat.le_trans (level_le_of_competing hcomp) hU)).2
      ⟨x.index, ?_, decide_eq_true ⟨hsince, hrel⟩, ?_⟩
    · have := index_le_release h x.task (Nat.le_trans (level_le_of_competing hcomp) hU) x.index
      omega
    · have h₁ := cnt_isRun_le_service (r := r) x a L
      have h₃ : ¬ r.cost x ≤ r.schedule.service x (a + L) := hnc
      show cnt (isRun r x) a L < r.cost x
      omega
  have hsum := sum_step _ _ _ hle (List.mem_finRange x.task) hstrict
  unfold sumOver at hL
  dsimp only at hL
  omega

theorem finish_uptoO (h : ObeysCut c r U) {j : Job n} (hU : (c.task j.task).level ≤ U)
    {X : Fin n → Nat} {B L T : Nat}
    (ho : Order c r j.task L X T) {s f : Nat → Nat}
    {p : Nat} (hs : SolvesO c over cc j.task B X L s f p) (hpos : 0 < r.cost j)
    (hrT : r.release j.task j.index ≤ T)
    (hfT : ∀ a q, a ≤ r.release j.task j.index →
      q < eta (c.task j.task).period (c.task j.task).jitter L →
      a + q * (c.task j.task).period ≤ r.nominal j.task j.index + (c.task j.task).jitter →
      a + f q ≤ T)
    (hcc : ∀ a, a ≤ r.release j.task j.index → Quiet c r j a →
      (∀ t, a < t → t ≤ r.release j.task j.index → ¬ Quiet c r j t) → WindowCount c r over cc j a) :
    ∃ a, ∃ q < eta (c.task j.task).period (c.task j.task).jitter L,
      a ≤ r.release j.task j.index ∧
      a + q * (c.task j.task).period ≤ r.nominal j.task j.index + (c.task j.task).jitter ∧
      (r.schedule.completed_by j (a + f q) ∨ p ≤ r.schedule.service j (a + f q)) := by
  obtain ⟨a, ha, hqa, hlast⟩ := last_upto (P := Quiet c r j) (quiet_zero j) (r.release j.task j.index)
  have hbeg : ∃ p, ¬ Behind c j p ∧ r.release p.task p.index = a ∧ 0 < r.cost p := by
    rcases Nat.lt_or_eq_of_le ha with hlt | heq
    · obtain ⟨p, hp⟩ := Classical.not_forall.mp (hlast (a + 1) (Nat.lt_succ_self _) hlt)
      obtain ⟨hcomp, hp⟩ := Classical.not_imp.mp hp
      obtain ⟨hrel, hnc⟩ := Classical.not_imp.mp hp
      have hsince : a ≤ r.release p.task p.index := Nat.not_lt.mp fun hl =>
        hnc (completed_mono (Nat.le_succ a) (hqa p hcomp hl))
      refine ⟨p, hcomp, by omega, Nat.pos_of_ne_zero fun h0 => hnc ?_⟩
      show r.cost p ≤ _
      rw [h0]
      exact Nat.zero_le _
    · exact ⟨j, not_behind_self j, heq.symm, hpos⟩
  have hW := hcc a ha hqa hlast
  have busy_of : ∀ b, (∀ t, a < t → t < b → ¬ Quiet c r j t) → Busy c r j a b :=
    fun _ hin => ⟨hqa, hin, fun _ => hbeg⟩
  have hL0 := hs.length_pos
  -- It is released within `L` of `a`: else the interval is quiet by `a + L`,
  -- before its release, and `a` was not the last quiet instant.
  have hrel : r.release j.task j.index < a + L := Nat.not_le.mp fun hle => by
    have hq := quiet_byO h hU ho (by omega) hs.blocking hs.length
      (busy_of (a + L) fun t h₁ h₂ => hlast t h₁ (by omega)) hW
    exact hlast (a + L) (by omega) hle hq
  have hown := own_count h hU ha
  have hnom := (h.releases j.task hU).not_early j.index
  have hq : countTo (earlierOwn r j a) j.index < eta (c.task j.task).period (c.task j.task).jitter L :=
    le_eta (c.period_pos _) (by omega)
  refine ⟨a, countTo (earlierOwn r j a) j.index, hq, ha, hown, ?_⟩
  have hstart := hs.start _ hq
  have hfinish := hs.finish _ hq
  have hfT' := hfT a _ ha hq hown
  generalize hqq : countTo (earlierOwn r j a) j.index = q at *
  -- A quiet instant by `a + f q` comes after its release, so it is done.
  by_cases hquiet : ∃ t, a < t ∧ t ≤ a + f q ∧ Quiet c r j t
  · obtain ⟨t, h₁, h₂, h₃⟩ := hquiet
    have hlt : r.release j.task j.index < t := Nat.not_le.mp fun hle => hlast t h₁ hle h₃
    exact Or.inl (completed_mono h₂ (h₃ j (not_behind_self j) hlt))
  have hnone : ∀ t, a < t → t ≤ a + f q → ¬ Quiet c r j t := fun t h₁ h₂ h₃ =>
    hquiet ⟨t, h₁, h₂, h₃⟩
  -- None, so `f q < L`: else the interval is quiet by `a + L`.
  have hfL : f q < L := Nat.not_le.mp fun hle => by
    have hq := quiet_byO h hU ho (by omega) hs.blocking hs.length
      (busy_of (a + L) fun t h₁ h₂ => hnone t h₁ (by omega)) hW
    exact hnone (a + L) (by omega) (by omega) hq
  -- Busy up to the later of its release and `a + f q`, which is before `T`.
  have hinside : ∀ t, a < t → t < max (a + f q) (r.release j.task j.index) + 1 →
      ¬ Quiet c r j t := fun t h₁ h₂ => by
    by_cases hle : t ≤ r.release j.task j.index
    · exact hlast t h₁ hle
    · exact hnone t h₁ (by omega)
  have hbusy := busy_of _ hinside
  have habs : busy_interval_prefix r.schedule (delays c r) j a
      (max (a + f q) (r.release j.task j.index) + 1) :=
    ⟨⟨ha, Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩, (quiet_iff j a).mpr hqa, fun t h₁ h₂ hqt =>
      hinside t h₁ h₂ ((quiet_iff j t).mp hqt)⟩
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · exact Or.inr (hp0 ▸ Nat.zero_le _)
  refine progress_in_busy_prefix (progress := p) (rtct := 1) (F := s q + 1)
    (ibfP := fun Δ => B + total X + q * (c.task j.task).cost + sumOver n (before c j.task) fun m => demandO c over cc m Δ)
    (ibfNP := fun Δ => s q +
      sumOver n (preempts c j.task) fun m => demandO c over cc m Δ - demandO c over cc m (s q + 1))
    work_conserving_run trivial hpos habs (by omega) (fun Δ hΔ hnd => ?_)
    (fun hserv Δ hΔ hnd => ?_) (by omega) (by omega) (by omega)
  · -- before its start: all that is ahead of it
    show countIn (delayed r j) a (a + Δ) ≤ _
    rw [countIn_eq_cnt, ← hqq]
    exact delay_bound h ho (hbusy.cut (b' := a + Δ) (by omega)) (by omega) (by omega)
      (Nat.le_refl _) hnd hs.blocking fun m hm => runs_le_demandO h hbusy hW m (Nat.le_trans (level_le_of_before hm) hU) (by omega)
        fun e he _ _ _ => he
  · -- after: only what preempts it is still released
    show countIn (delayed r j) a (a + Δ) ≤ _
    rw [countIn_eq_cnt]
    have hbound := delay_bound h ho (hbusy.cut (b' := a + Δ) (by omega)) (by omega) (by omega)
      (Nat.le_refl _) hnd hs.blocking
      (W := fun m => demandO c over cc m (s q + 1) +
        if preempts c j.task m then demandO c over cc m Δ - demandO c over cc m (s q + 1) else 0) fun m hm => by
      cases hp : preempts c j.task m with
      | true =>
        have := runs_le_demandO h hbusy hW m (Nat.le_trans (level_le_of_before hm) hU) (Δ := Δ) (E := Δ)
          (by omega) fun e he _ _ _ => he
        simp only [ite_true]
        omega
      | false =>
        -- it does not run once `j` has started, which is by `s q`
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine runs_le_demandO h hbusy hW m (Nat.le_trans (level_le_of_before hm) hU) (by omega)
          fun e he y hr hy => Nat.not_le.mp fun hle => ?_
        have hst : r.started j (a + e) := started_mono (by omega) hserv
        have hm' := of_decide_eq_true hm
        have hne : j ≠ y := by
          rintro rfl
          exact hm'.1 hy.symm
        have hhold := Nat.lt_of_lt_of_le (h.hold j y (a + e) hr hne hst
          ⟨Nat.le_of_lt (release_le_of_started h hst), fun hc => hnd (completed_mono (by omega) hc)⟩)
          (held_le_threshold c r j (a + e))
        rw [hy] at hhold
        have : preempts c j.task m = true := decide_eq_true ⟨hm'.1, hhold⟩
        rw [hp] at this
        exact absurd this (by decide)
    rw [hqq] at hbound
    have hsum : sumOver n (before c j.task) (fun m => demandO c over cc m (s q + 1) +
          if preempts c j.task m then demandO c over cc m Δ - demandO c over cc m (s q + 1) else 0) =
        sumOver n (before c j.task) (fun m => demandO c over cc m (s q + 1)) +
          sumOver n (preempts c j.task) fun m => demandO c over cc m Δ - demandO c over cc m (s q + 1) := by
      unfold sumOver
      rw [← sum_add]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      cases hb : before c j.task m with
      | true => simp
      | false =>
        have : preempts c j.task m = false := by
          cases hp : preempts c j.task m with
          | false => rfl
          | true => rw [before_of_preempts hp] at hb; exact absurd hb (by decide)
        simp [this]
    rw [hsum] at hbound
    omega

theorem finishO (h : ObeysCut c r U) {j : Job n} (hU : (c.task j.task).level ≤ U)
    {X : Fin n → Nat} {B L T : Nat}
    (ho : Order c r j.task L X T) {s f : Nat → Nat}
    (hs : SolvesO c over cc j.task B X L s f (c.task j.task).cost) (hpos : 0 < r.cost j)
    (hrT : r.release j.task j.index ≤ T)
    (hfT : ∀ a q, a ≤ r.release j.task j.index →
      q < eta (c.task j.task).period (c.task j.task).jitter L →
      a + q * (c.task j.task).period ≤ r.nominal j.task j.index + (c.task j.task).jitter →
      a + f q ≤ T)
    (hcc : ∀ a, a ≤ r.release j.task j.index → Quiet c r j a →
      (∀ t, a < t → t ≤ r.release j.task j.index → ¬ Quiet c r j t) → WindowCount c r over cc j a) :
    ∃ a, ∃ q < eta (c.task j.task).period (c.task j.task).jitter L,
      a ≤ r.release j.task j.index ∧
      a + q * (c.task j.task).period ≤ r.nominal j.task j.index + (c.task j.task).jitter ∧
      r.schedule.completed_by j (a + f q) := by
  obtain ⟨a, q, hq, ha, hn, hdone⟩ := finish_uptoO h hU ho hs hpos hrT hfT hcc
  refine ⟨a, q, hq, ha, hn, ?_⟩
  rcases hdone with hc | hserv
  · exact hc
  · exact Nat.le_trans (h.cost_le j) hserv

/-- **From the actual release, under the extended check**: on a level in
rank order, `R` bounds the response of job `k` when the combination of its
busy window is within `cc`. -/
theorem response_from_releaseO {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (ho : InRankOrder c r (c.task i).level) {over : Fin n → Bool} {cc : Fin n → Nat}
    {B L R k : Nat} {s f : Nat → Nat} (hs : SolvesO c over cc i B (fun _ => 0) L s f (c.task i).cost)
    (hR : ∀ q < eta (c.task i).period (c.task i).jitter L,
      f q ≤ R + (q * (c.task i).period - (c.task i).jitter))
    (hcc : ∀ a, a ≤ r.release i k → Quiet c r ⟨i, k⟩ a →
      (∀ t, a < t → t ≤ r.release i k → ¬ Quiet c r ⟨i, k⟩ t) → WindowCount c r over cc ⟨i, k⟩ a) :
    r.schedule.completed_by ⟨i, k⟩ (r.release i k + R) := by
  rcases Nat.eq_zero_or_pos (r.cost ⟨i, k⟩) with h0 | hpos
  · show r.cost ⟨i, k⟩ ≤ _
    rw [h0]
    exact Nat.zero_le _
  have h₁ := (h.releases i (Nat.le_refl _)).not_early k
  obtain ⟨a, q, hq, ha, hn, hdone⟩ := finishO h (j := ⟨i, k⟩) (Nat.le_refl _)
    (order_of_rank h (ho.before (r.release i k + R))) hs hpos (Nat.le_add_right _ _)
    (fun a q ha hq hn => by
      have := hR q hq
      dsimp only at ha hn
      omega) hcc
  have h₂ := hR q hq
  dsimp only at ha hn
  exact completed_mono (by omega) hdone

/-- **The extended check passes for combination `cc`** against deadline `D`:
some busy period, starts and finishes meet `SolvesO` with nothing behind, and
every job of it responds within `D` from its release. -/
def CheckPasses (c : Core n) (over : Fin n → Bool) (i : Fin n) (D : Nat) (cc : Fin n → Nat) : Prop :=
  ∃ B L : Nat, ∃ s f : Nat → Nat, SolvesO c over cc i B (fun _ => 0) L s f (c.task i).cost ∧
    ∀ q < eta (c.task i).period (c.task i).jitter L,
      f q ≤ D + (q * (c.task i).period - (c.task i).jitter)

/-- **A miss means an unschedulable combination**: if job `k` misses its
deadline `D`, the extended check fails for any `cc` that bounds the
combination of its busy window. This is TWCA's `miss_unschedulable`, on a
fixed-priority level in rank order. -/
theorem miss_unschedulableO {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (ho : InRankOrder c r (c.task i).level) {over : Fin n → Bool} {cc : Fin n → Nat} {D k : Nat}
    (hcc : ∀ a, a ≤ r.release i k → Quiet c r ⟨i, k⟩ a →
      (∀ t, a < t → t ≤ r.release i k → ¬ Quiet c r ⟨i, k⟩ t) → WindowCount c r over cc ⟨i, k⟩ a)
    (hmiss : ¬ r.schedule.completed_by ⟨i, k⟩ (r.release i k + D)) :
    ¬ CheckPasses c over i D cc := fun ⟨_, _, _, _, hs, hR⟩ =>
  hmiss (response_from_releaseO h ho hs hR hcc)

/-! ## The busy windows of a task, and TWCA's hypotheses on them -/

section Windows

open Classical RlmProofs.Keys

/-- Quiet for task `i`: whether an instant is quiet depends on a job only
through its task. -/
def QuietT (c : Core n) (r : CoreRun n) (i : Fin n) (t : Nat) : Prop := Quiet c r ⟨i, 0⟩ t

theorem quiet_task {i : Fin n} {k t : Nat} : Quiet c r ⟨i, k⟩ t ↔ QuietT c r i t := Iff.rfl

/-- The last quiet instant up to `t`: the start of the busy window holding
`t`. -/
noncomputable def lastQ (c : Core n) (r : CoreRun n) (i : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 => if QuietT c r i (t + 1) then t + 1 else lastQ c r i t

theorem lastQ_le (i : Fin n) : ∀ t, lastQ c r i t ≤ t
  | 0 => Nat.le_refl _
  | t + 1 => by
    simp only [lastQ]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (lastQ_le i t) (Nat.le_succ t)

theorem lastQ_quiet (i : Fin n) : ∀ t, QuietT c r i (lastQ c r i t)
  | 0 => quiet_zero _
  | t + 1 => by
    simp only [lastQ]; split
    · assumption
    · exact lastQ_quiet i t

theorem lastQ_last (i : Fin n) : ∀ t u, lastQ c r i t < u → u ≤ t → ¬ QuietT c r i u
  | 0, u, h₁, h₂ => by simp only [lastQ] at h₁; omega
  | t + 1, u, h₁, h₂ => by
    simp only [lastQ] at h₁
    split at h₁
    · omega
    · next hq =>
      rcases Nat.lt_or_ge u (t + 1) with h | h
      · exact lastQ_last i t u h₁ (by omega)
      · rw [show u = t + 1 by omega]; exact hq

/-- The last quiet instant is the only one with nothing quiet after it. -/
theorem lastQ_unique (i : Fin n) {a t : Nat} (ha : a ≤ t) (hq : QuietT c r i a)
    (hl : ∀ u, a < u → u ≤ t → ¬ QuietT c r i u) : lastQ c r i t = a := by
  have h₁ := lastQ_le (c := c) (r := r) i t
  rcases Nat.lt_trichotomy (lastQ c r i t) a with h | h | h
  · exact absurd hq (lastQ_last i t a h ha)
  · exact h
  · exact absurd (lastQ_quiet i t) (hl _ h h₁)

theorem lastQ_mono (i : Fin n) {t t' : Nat} (h : t ≤ t') : lastQ c r i t ≤ lastQ c r i t' := by
  apply Classical.byContradiction
  intro hlt
  have := lastQ_last (c := c) (r := r) i t' (lastQ c r i t) (by omega)
    (Nat.le_trans (lastQ_le i t) h)
  exact this (lastQ_quiet i t)

/-- **Busy windows end within `Lmax`**: after any quiet instant, another
comes within `Lmax`. The core's own analysis with every task at its full
demand gives one (`Rta.quiet_by`); it is a premise here. -/
def WindowsEnd (c : Core n) (r : CoreRun n) (i : Fin n) (Lmax : Nat) : Prop :=
  ∀ a, QuietT c r i a → ∃ d, 0 < d ∧ d ≤ Lmax ∧ QuietT c r i (a + d)

/-- An instant in the window starting at `a` is less than `Lmax` after it. -/
theorem in_window_lt {i : Fin n} {Lmax : Nat} (hE : WindowsEnd c r i Lmax) {t : Nat} :
    t < lastQ c r i t + Lmax := by
  obtain ⟨d, hd, hdL, hq⟩ := hE _ (lastQ_quiet (c := c) (r := r) i t)
  apply Nat.lt_of_not_le
  intro hle
  exact lastQ_last i t (lastQ c r i t + d) (by omega) (by omega) hq

/-- `win k`: the start of the busy window of job `k` of task `i`. -/
noncomputable def win (c : Core n) (r : CoreRun n) (i : Fin n) (k : Nat) : Nat :=
  lastQ c r i (r.release i k)

/-- The combination of the window starting at `a`: the jobs of overload task
`j` released in it, that is, whose own window starts at `a`. Counted over
indices below `a + Lmax`, since a job's index is at most its release. -/
noncomputable def comb (c : Core n) (r : CoreRun n) (over : Fin n → Bool) (i : Fin n) (Lmax : Nat)
    (a : Nat) : Combination := fun j =>
  if h : j < n then
    if over ⟨j, h⟩ then countTo (fun k => decide (lastQ c r i (r.release ⟨j, h⟩ k) = a)) (a + Lmax) else 0
  else 0

/-- Job `k` of task `i` misses its deadline `D`. -/
noncomputable def missO (_c : Core n) (r : CoreRun n) (i : Fin n) (D : Nat) (k : Nat) : Bool :=
  decide (¬ r.schedule.completed_by ⟨i, k⟩ (r.release i k + D))

/-- **Unschedulable**: the extended check fails. -/
def UnschedO (c : Core n) (over : Fin n → Bool) (i : Fin n) (D : Nat) (cc : Combination) : Prop :=
  ¬ CheckPasses c over i D (fun m => cc m.val)

theorem countTo_succ (p : Nat → Bool) (N : Nat) : countTo p (N + 1) = countTo p N + (p N).toNat := rfl

theorem countTo_mono_pred {p q : Nat → Bool} (h : ∀ k, p k = true → q k = true) :
    ∀ N, countTo p N ≤ countTo q N
  | 0 => Nat.le_refl _
  | N + 1 => by
    rw [countTo_succ, countTo_succ]
    have := countTo_mono_pred h N
    cases hp : p N
    · simp only [Bool.toNat_false]; omega
    · simp [h N hp]; omega

/-- Past every index it holds of, a count stops growing. -/
theorem countTo_stop {p : Nat → Bool} {N : Nat} (h : ∀ k, p k = true → k < N) :
    ∀ M, countTo p M ≤ countTo p N := by
  have hext : ∀ d, countTo p (N + d) = countTo p N := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show N + (d + 1) = (N + d) + 1 by omega, countTo_succ, ih]
      cases hp : p (N + d)
      · simp
      · exact absurd (h _ hp) (by omega)
  intro M
  rcases Nat.le_total M N with hM | hM
  · exact sumTo_mono _ hM
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [hext]
    exact Nat.le_refl _

theorem countWin_le_countTo {p q : Nat → Bool} {w : Nat} :
    ∀ K, (∀ j, j < K → p (w + j) = true → q (w + j) = true) → countWin p w K ≤ countTo q (w + K)
  | 0, _ => by simp [countWin]
  | K + 1, h => by
    rw [countWin_succ, show w + (K + 1) = (w + K) + 1 by omega, countTo_succ]
    have := countWin_le_countTo K fun j hj => h j (by omega)
    cases hp : p (w + K)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp [h K (by omega) hp]; omega

/-- **A fixed-priority level in rank order meets TWCA's hypotheses**, with
`N_b = eta(T, J, Lmax)` and the combination of a window counted from the
overload releases inside it. `Ω` stays a premise (#35). -/
theorem hyps_fp {i : Fin n} (h : ObeysCut c r (c.task i).level) (ho : InRankOrder c r (c.task i).level)
    {over : Fin n → Bool} {D Lmax : Nat} (hE : WindowsEnd c r i Lmax)
    (hover : ∀ m, over m = true → (c.task m).level ≤ (c.task i).level) {Ω : Nat → Nat → Nat}
    (hΩ : ∀ w K j, 0 < K → j < n →
      sumUp (fun v => comb c r over i Lmax v j) (win c r i w)
        (win c r i (w + K - 1) + 1 - win c r i w) ≤ Ω j K) :
    Hyps (missO c r i D) (win c r i) (comb c r over i Lmax) (UnschedO c over i D) n
      (eta (c.task i).period (c.task i).jitter Lmax) Ω where
  win_mono k := lastQ_mono i (h.in_order i k)
  jobs_per_window v w K := by
    refine Nat.le_trans (countWin_le_countTo (q := releasedIn r i v Lmax) K fun j _ hj => ?_)
      ((h.releases i (Nat.le_refl _)).releases_in_window (c.period_pos i) v Lmax _)
    have hv : win c r i (w + j) = v := by simpa using hj
    have h₁ := lastQ_le (c := c) (r := r) i (r.release i (w + j))
    have h₂ := in_window_lt (c := c) (r := r) hE (t := r.release i (w + j))
    simp only [win] at hv
    rw [hv] at h₁ h₂
    exact decide_eq_true ⟨h₁, h₂⟩
  miss_unschedulable k hk := by
    have hmiss : ¬ r.schedule.completed_by ⟨i, k⟩ (r.release i k + D) := by simpa [missO] using hk
    refine miss_unschedulableO h ho (fun a ha hq hl => ?_) hmiss
    -- `a` is the window's start
    have hwa : win c r i k = a := lastQ_unique i ha hq hl
    intro m hm Δ hb M
    rw [hwa]
    simp only [comb, m.isLt, ↓reduceDIte, Fin.eta, hm, ↓reduceIte]
    have hmU : (c.task m).level ≤ (c.task i).level := hover m hm
    -- every job counted is released inside the window, below `a + Lmax`
    have hΔ : Δ ≤ Lmax := by
      apply Classical.byContradiction
      intro hlt
      obtain ⟨d, hd, hdL, hqd⟩ := hE a (hwa ▸ lastQ_quiet i _)
      exact hb.inside (a + d) (by omega) (by omega) hqd
    refine Nat.le_trans (countTo_stop (N := a + Lmax) (fun x hx => ?_) M)
      (countTo_mono_pred (fun x hx => ?_) _)
    · obtain ⟨_, hx₂⟩ := of_decide_eq_true hx
      have := index_le_release h m hmU x
      omega
    · obtain ⟨hx₁, hx₂⟩ := of_decide_eq_true hx
      refine decide_eq_true (lastQ_unique i hx₁ hb.quiet fun u h₁ h₂ => ?_)
      exact hb.inside u h₁ (by omega)
  overload_bound := hΩ

/-- **TWCA on a fixed-priority level**: among any `K` consecutive jobs of
task `i`, at most `eta(T, J, Lmax) · ⌊Σ_j y j · Ω j K / s⌋` miss `D`, for any
dual certificate on the extended check's unschedulable combinations. -/
theorem dmm_fp {i : Fin n} (h : ObeysCut c r (c.task i).level) (ho : InRankOrder c r (c.task i).level)
    {over : Fin n → Bool} {D Lmax : Nat} (hE : WindowsEnd c r i Lmax)
    (hover : ∀ m, over m = true → (c.task m).level ≤ (c.task i).level) {Ω : Nat → Nat → Nat}
    (hΩ : ∀ w K j, 0 < K → j < n →
      sumUp (fun v => comb c r over i Lmax v j) (win c r i w)
        (win c r i (w + K - 1) + 1 - win c r i w) ≤ Ω j K)
    {y : Nat → Nat} {s : Nat} (hD : DualCert (UnschedO c over i D) n y s) (w K : Nat) :
    countWin (missO c r i D) w K ≤
      eta (c.task i).period (c.task i).jitter Lmax * (sumUp (fun j => y j * Ω j K) 0 n / s) :=
  dmm_bound (hyps_fp h ho hE hover hΩ) hD w K

end Windows

/-! ## The extended check on numbers -/

namespace Example

/-- `Rta.Response`'s example core, with task 0, the more urgent one, as an
overload source. -/
def over : Fin 3 → Bool := fun m => m = 0

/-- **Not vacuous**: with at most two overload jobs in its window, task 1's
extended check passes with deadline 7: it starts by 5 and 7, and is done by
7 and 9. -/
theorem passes : CheckPasses Rta.Example.core over 1 7 (fun _ => 2) :=
  ⟨3, 10, (fun q => if q = 0 then 5 else 7), (fun q => if q = 0 then 7 else 9),
    ⟨⟨by unfold blocks; decide, fun _ _ => Nat.zero_le _, fun h => absurd h (by decide)⟩,
      by decide, by decide, by decide, by decide⟩, by decide⟩

/-- So on any run in rank order whose window holds at most two overload jobs,
task 1's job is done within 7 of its release. -/
example {r : CoreRun 3} (h : Obeys Rta.Example.core r) (ho : InRankOrder Rta.Example.core r 1) (k : Nat)
    (hcc : ∀ a, a ≤ r.release 1 k → Quiet Rta.Example.core r ⟨1, k⟩ a →
      (∀ t, a < t → t ≤ r.release 1 k → ¬ Quiet Rta.Example.core r ⟨1, k⟩ t) →
      WindowCount Rta.Example.core r over (fun _ => 2) ⟨1, k⟩ a) :
    r.schedule.completed_by ⟨1, k⟩ (r.release 1 k + 7) :=
  let ⟨_, _, _, _, hs, hR⟩ := passes
  response_from_releaseO (h.cut 1) ho hs hR hcc

end Example

end RlmProofs.Twca
