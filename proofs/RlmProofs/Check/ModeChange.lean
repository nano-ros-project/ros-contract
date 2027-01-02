import RlmProofs.Check.CoreSound
import RlmProofs.Check.Releases

/-!
# Across a mode change (P1b, #35)

A mode change is requested, and from the instant `t` it takes effect the
old mode's tasks release no more work, the new mode's tasks release from
`t + ω` (`ω`, the offset, is the realizer's to state, and 0 when it has
none), and the tasks of both modes keep releasing. Jobs of the old mode
released before `t` run to completion: the carry-over.

## The general case, any `ω` (asynchronous)

Every task of either mode is a task of one core, the **union**: a job an old
task would release from `t`, and a job a new task would release before
`t + ω`, is a job of cost 0. Its release times keep the task's period, as
every phantom release can be placed so, and a job of cost 0 never waits,
never runs and delays nothing. So a run across the change is a run of the
union core (`Obeys`, with each task's stated cost as the most a job costs),
and the check of the union's facts (format 5) bounds **every job across the
transient**, old and new (`answer_sound`, `answerTaskTailRel_sound`): nothing
more is needed, and nothing here is new. The bound is pessimistic, as it
charges each mode's work as if the other's never stopped.

## From an idle instant (`ω` at least the drain)

When the new mode's work starts at an **idle instant** `s` — every job
released before `s` is done by `s`; with an idle-time protocol, `s = t + ω`
and `ω` is at least the time the carry-over takes to drain — a job released
at `s` or later is bounded by the check of **the new mode's facts** alone:
the union's tasks, an old one stated with cost 0 (`restart_sound`,
`answerTaskTailRel_restart_sound`). The premise on the run is the rules of
the core with the new mode's costs from `s` on only (`ObeysCutFrom`): before
`s` a job may cost what the old mode let it.

The proof restarts the run at `s` (`CoreRun.restartAt`): every job released
before `s` becomes a job of cost 0, so the restarted run is idle before `s`
and, as nothing was left waiting at `s`, keeps every rule from the start
(`restart_obeysCut`, `restart_in_rank_order`, `restart_passes`). A job
released at `s` or later has the same service in both runs.

## Scope

A non-preemptive level across the change is charged as any level is: by the
existing blocking term, one started callback of a less urgent level. A
sharper charge of the carry-over, as supply the new mode loses until it
drains, is not here.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

variable {n : Nat}

/-! ## The run restarted at `s` -/

/-- **The run restarted at `s`**: every job released before `s` costs 0,
never runs and holds no lock. -/
def _root_.RlmProofs.Rta.CoreRun.restartAt (r : CoreRun n) (s : Nat) : CoreRun n where
  nominal := r.nominal
  release := r.release
  cost j := if r.release j.task j.index < s then 0 else r.cost j
  runs t := (r.runs t).bind fun j => if r.release j.task j.index < s then none else some j
  elevated j t := if r.release j.task j.index < s then none else r.elevated j t

section Restart

variable {r : CoreRun n} {s : Nat}

theorem restart_runs {t : Nat} {j : Job n} :
    (r.restartAt s).runs t = some j ↔ r.runs t = some j ∧ s ≤ r.release j.task j.index := by
  simp only [CoreRun.restartAt]
  cases h : r.runs t with
  | none => simp
  | some y =>
    simp only [Option.bind_some]
    by_cases hy : r.release y.task y.index < s
    · simp only [hy, ite_true, reduceCtorEq, false_iff, not_and, Nat.not_le, Option.some.injEq]
      rintro rfl
      exact hy
    · simp only [hy, ite_false, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, Nat.le_of_not_lt hy⟩
      · rintro ⟨rfl, _⟩
        rfl

theorem restart_service (j : Job n) (t : Nat) :
    (r.restartAt s).schedule.service j t =
      if r.release j.task j.index < s then 0 else r.schedule.service j t := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, service_succ, ih]
    by_cases hj : r.release j.task j.index < s
    · have : ¬ (r.restartAt s).runs t = some j := fun h => by
        have := (restart_runs.mp h).2
        omega
      simp [hj, this]
    · have : (r.restartAt s).runs t = some j ↔ r.runs t = some j := by
        rw [restart_runs]
        exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_of_not_lt hj⟩⟩
      simp only [hj, ite_false]
      by_cases hr : r.runs t = some j
      · simp [hr, this.mpr hr]
      · have : ¬ (r.restartAt s).runs t = some j := fun h => hr (this.mp h)
        simp [hr, this]

theorem restart_pending {j : Job n} {t : Nat} :
    (r.restartAt s).pending j t ↔ s ≤ r.release j.task j.index ∧ r.pending j t := by
  simp only [CoreRun.pending, Schedule.completed_by]
  have hs := restart_service (r := r) (s := s) j t
  simp only [CoreRun.schedule] at hs ⊢
  rw [hs]
  simp only [CoreRun.restartAt]
  by_cases hj : r.release j.task j.index < s
  · simp only [hj, ite_true, Nat.le_refl, not_true_eq_false, and_false, false_iff, not_and]
    intro h
    omega
  · simp only [hj, ite_false]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨Nat.le_of_not_lt hj, h₁, h₂⟩
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨h₁, h₂⟩

theorem restart_started {j : Job n} {t : Nat} :
    (r.restartAt s).started j t ↔ s ≤ r.release j.task j.index ∧ r.started j t := by
  simp only [CoreRun.started]
  rw [restart_service]
  by_cases hj : r.release j.task j.index < s
  · simp only [hj, ite_true, Nat.lt_irrefl, false_iff, not_and]
    intro h
    omega
  · simp only [hj, ite_false]
    exact ⟨fun h => ⟨Nat.le_of_not_lt hj, h⟩, fun h => h.2⟩

theorem restart_elevated {j : Job n} {t : Nat} (hj : s ≤ r.release j.task j.index) :
    (r.restartAt s).elevated j t = r.elevated j t := by
  simp only [CoreRun.restartAt]
  simp only [Nat.not_lt.mpr hj, ite_false]

theorem restart_held (c : Core n) {j : Job n} {t : Nat} (hj : s ≤ r.release j.task j.index) :
    held c (r.restartAt s) j t = held c r j t := by
  unfold held
  rw [restart_elevated hj]

/-- **A job released at `s` or later is done in the real run when it is done in
the restarted one.** -/
theorem completed_of_restart {j : Job n} {t : Nat} (hj : s ≤ r.release j.task j.index)
    (h : (r.restartAt s).schedule.completed_by j t) : r.schedule.completed_by j t := by
  unfold Schedule.completed_by at *
  rw [restart_service] at h
  simp only [Nat.not_lt.mpr hj, ite_false] at h
  simpa [CoreRun.schedule, CoreRun.restartAt, Nat.not_lt.mpr hj] using h

theorem restart_windowWork_le (m : Fin n) (a Δ N : Nat) :
    (r.restartAt s).windowWork m a Δ N ≤ r.windowWork m a Δ N := by
  unfold CoreRun.windowWork
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have : (if a ≤ (r.restartAt s).release m N ∧ (r.restartAt s).release m N < a + Δ then
        (r.restartAt s).cost ⟨m, N⟩ else 0) ≤
        (if a ≤ r.release m N ∧ r.release m N < a + Δ then r.cost ⟨m, N⟩ else 0) := by
      by_cases hP : a ≤ r.release m N ∧ r.release m N < a + Δ <;>
        by_cases hs : r.release m N < s <;> simp [CoreRun.restartAt, hP, hs]
    omega

end Restart

/-! ## The rules from `s`, and what they give the restarted run -/

/-- **The rules of the scheduler, costs kept from `s` on**: every rule of
`ObeysCut`, except that a job released before `s` may cost more than its
task's `cost` (the old mode's costs); and `s` is an idle instant: every job
released before it is done by it. -/
structure ObeysCutFrom (c : Core n) (r : CoreRun n) (U s : Nat) : Prop where
  releases : ∀ i, (c.task i).level ≤ U →
    Releases (c.task i).period (c.task i).jitter (r.nominal i) (r.release i)
  in_order : ∀ i k, r.release i k ≤ r.release i (k + 1)
  /-- Rule 1, for the jobs released at `s` or later. -/
  cost_le : ∀ j, s ≤ r.release j.task j.index → r.cost j ≤ (c.task j.task).cost
  only_pending : ∀ j t, r.runs t = some j → r.pending j t
  never_idle : ∀ j t, r.pending j t → r.runs t ≠ none
  start : ∀ j j' t, r.runs t = some j → ¬ r.started j t → r.pending j' t →
    ¬ (c.task j'.task).level < (c.task j.task).level
  preempt : ∀ j j' t, r.runs t = some j → r.started j t → r.pending j' t →
    ¬ (c.task j'.task).level < held c r j t
  hold : ∀ j j' t, r.runs t = some j' → j ≠ j' → r.started j t → r.pending j t →
    (c.task j'.task).level < held c r j t
  frozen : c.inherit = false → ∀ j t, r.runs t ≠ some j → r.elevated j (t + 1) = r.elevated j t
  sections : ∀ (x : Job n) (l u v : Nat), l < (c.task x.task).threshold →
    (∀ t, u ≤ t → t < v → r.runs t = some x → held c r x t ≤ l) →
    (∀ t, u ≤ t → t < v → ∃ p : Job n, r.pending p t ∧ (c.task p.task).level ≤ l) →
    r.schedule.service x v ≤ r.schedule.service x u + c.critical x.task l
  curve_work : ∀ m (I : Curve), (c.task m).curve = some I → (c.task m).level ≤ U →
    ∀ a Δ N, r.windowWork m a Δ N ≤ I.bound Δ
  /-- **`s` is idle**: nothing released before it is left at it. -/
  idle : ∀ j, r.release j.task j.index < s → r.schedule.completed_by j s

section Carry

variable {c : Core n} {r : CoreRun n} {U s : Nat}

/-- A job released before `s` does not run from `s` on. -/
theorem not_runs_after_idle (h : ObeysCutFrom c r U s) {j : Job n} {t : Nat}
    (hj : r.release j.task j.index < s) (ht : s ≤ t) : r.runs t ≠ some j := fun hr =>
  (h.only_pending j t hr).2 (completed_mono ht (h.idle j hj))

/-- **The restarted run keeps every rule** (`ObeysCut`). -/
theorem restart_obeysCut (h : ObeysCutFrom c r U s) : ObeysCut c (r.restartAt s) U where
  releases := h.releases
  in_order := h.in_order
  cost_le j := by
    simp only [CoreRun.restartAt]
    split
    · exact Nat.zero_le _
    · exact h.cost_le j (Nat.le_of_not_lt ‹_›)
  only_pending j t hr := by
    obtain ⟨hr, hj⟩ := restart_runs.mp hr
    exact restart_pending.mpr ⟨hj, h.only_pending j t hr⟩
  never_idle j t hp := by
    obtain ⟨hj, hp⟩ := restart_pending.mp hp
    intro hn
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (h.never_idle j t hp)
    have hst : s ≤ t := Nat.le_trans hj hp.1
    by_cases hys : r.release y.task y.index < s
    · exact not_runs_after_idle h hys hst hy
    · have := restart_runs.mpr ⟨hy, Nat.le_of_not_lt hys⟩
      rw [hn] at this
      exact absurd this (by simp)
  start j j' t hr hns hp := by
    obtain ⟨hr, hj⟩ := restart_runs.mp hr
    exact h.start j j' t hr (fun hs => hns (restart_started.mpr ⟨hj, hs⟩)) (restart_pending.mp hp).2
  preempt j j' t hr hs hp := by
    obtain ⟨hr, hj⟩ := restart_runs.mp hr
    rw [restart_held c hj]
    exact h.preempt j j' t hr (restart_started.mp hs).2 (restart_pending.mp hp).2
  hold j j' t hr hne hs hp := by
    obtain ⟨hr, _⟩ := restart_runs.mp hr
    obtain ⟨hj, hp⟩ := restart_pending.mp hp
    rw [restart_held c hj]
    exact h.hold j j' t hr hne (restart_started.mp hs).2 hp
  frozen hc j t hn := by
    by_cases hj : r.release j.task j.index < s
    · simp [CoreRun.restartAt, hj]
    · have hj' := Nat.le_of_not_lt hj
      rw [restart_elevated hj', restart_elevated hj']
      exact h.frozen hc j t fun hr => hn (restart_runs.mpr ⟨hr, hj'⟩)
  sections x l u v hl hr hp := by
    rw [restart_service, restart_service]
    by_cases hx : r.release x.task x.index < s
    · simp [hx]
    · have hx' := Nat.le_of_not_lt hx
      simp only [hx, ite_false]
      refine h.sections x l u v hl (fun t h₁ h₂ hrt => ?_) fun t h₁ h₂ => ?_
      · have := hr t h₁ h₂ (restart_runs.mpr ⟨hrt, hx'⟩)
        rwa [restart_held c hx'] at this
      · obtain ⟨p, hpp, hpl⟩ := hp t h₁ h₂
        exact ⟨p, (restart_pending.mp hpp).2, hpl⟩
  curve_work m I hI hm a Δ N :=
    Nat.le_trans (restart_windowWork_le m a Δ N) (h.curve_work m I hI hm a Δ N)

theorem restart_not_started {j : Job n} {t : Nat} (hj : s ≤ r.release j.task j.index)
    (hns : ¬ (r.restartAt s).started j t) : ¬ r.started j t := fun hs =>
  hns (restart_started.mpr ⟨hj, hs⟩)

/-- The restarted run keeps rank order inside a level. -/
theorem restart_in_rank_order {l : Nat} (h : InRankOrder c r l) :
    InRankOrder c (r.restartAt s) l := fun j j' t hr hns hp => by
  obtain ⟨hr, hj⟩ := restart_runs.mp hr
  exact h j j' t hr (restart_not_started hj hns) (restart_pending.mp hp).2

theorem restart_starts {x : Job n} {u : Nat} (h : StartsAt (r.restartAt s) x u) : StartsAt r x u := by
  obtain ⟨hr, hj⟩ := restart_runs.mp h.1
  exact ⟨hr, restart_not_started hj h.2⟩

/-- **The restarted run keeps the passes of a level.** -/
def restart_passes {l T : Nat} {E : Job n → Nat → Prop} {slot : Fin n → Nat}
    (hset : ∀ j t, r.runs t = some j → r.release j.task j.index < s → t < s)
    (h : Passes c r l T E slot) :
    Passes c (r.restartAt s) l T E slot where
  pass := h.pass
  slot_same := h.slot_same
  mono := h.mono
  once hx hy huv hvT hl hxy hp := h.once (restart_starts hx) (restart_starts hy) huv hvT hl hxy hp
  own i hi x y t ht hr hns hp hx hy := by
    obtain ⟨hr, hj⟩ := restart_runs.mp hr
    exact h.own i hi x y t ht hr (restart_not_started hj hns) (restart_pending.mp hp).2 hx hy
  front {x y f u} hx huT hl hfu hpass hfirst hp hns hz hbeh := by
    obtain ⟨hy, hpr⟩ := restart_pending.mp hp
    refine h.front (restart_starts hx) huT hl hfu hpass hfirst hpr (restart_not_started hy hns) ?_ hbeh
    intro z v hzv hslot hfv hvu
    by_cases hzs : r.release z.task z.index < s
    · -- `z` was done by `s`, and `v ≥ f ≥ s`
      have := hset z v hzv.1 hzs
      have := hpr.1
      omega
    · have hz' := Nat.le_of_not_lt hzs
      exact hz z v ⟨restart_runs.mpr ⟨hzv.1, hz'⟩,
        fun hs => hzv.2 (restart_started.mp hs).2⟩ hslot hfv hvu

end Carry

/-! ## The check of the new mode's facts -/

/-- **The premises about the executor from an idle instant `s`**: `RunsCut`'s,
with `ObeysCutFrom` in place of `ObeysCut`. -/
structure RunsFrom (f : CoreFacts n) (c : Core n) (r : CoreRun n) (U s : Nat) : Prop where
  /-- Nothing released before `s` runs from `s` on. -/
  settled : ∀ j t, r.runs t = some j → r.release j.task j.index < s → t < s
  rules : (∀ m, f.budgeted m = some false) → (∀ m, f.suspends m = some false) →
    locksOk f = true → f.tail = some false → ObeysCutFrom c r U s
  in_order : ∀ l, orderly f l = true → InRankOrder c r l
  in_passes : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
    ∀ T, Nonempty (Passes c r l T (fun _ _ => False) f.slotFn)

theorem origin_restart {r : CoreRun n} {s : Nat} (o : Origin) (i : Fin n) (k : Nat) :
    o.of (r.restartAt s) i k = o.of r i k := by
  cases o <;> rfl

theorem runsCut_restart {f : CoreFacts n} {c : Core n} {r : CoreRun n} {U s : Nat}
    (hr : RunsFrom f c r U s) : RunsCut f c (r.restartAt s) U :=
  ⟨fun hb hs hl ht => restart_obeysCut (hr.rules hb hs hl ht),
    fun l hl => restart_in_rank_order (hr.in_order l hl),
    fun l hn ho T =>
      let ⟨P⟩ := hr.in_passes l hn ho T
      ⟨restart_passes hr.settled P⟩⟩

/-- **What `bounded` means from an idle instant**: a `bounded` answer holds of
every job of the claim's task released at `s` or later, in every run that
keeps the executor's rules with these facts' costs from `s` on, `s` idle
(`RunsFrom`). With the new mode's facts (an old task stated with cost 0) and
`s` the idle instant the new mode starts at, it bounds every job of the new
mode's work. -/
theorem restart_sound {f : CoreFacts n} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f i w o R = .bounded) :
    ∃ c : Core n, c.task = f.task ∧ ∀ (r : CoreRun n) (s : Nat),
      RunsFrom f c r (c.task i).level s → ∀ k, s ≤ r.release i k →
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨c, _, hc, hall⟩ := answer_sound_core ha
  refine ⟨c, hc, fun r s hr k hk => ?_⟩
  have := hall (r.restartAt s) (runsCut_restart hr) k
  rw [origin_restart] at this
  exact completed_of_restart hk this

/-- **Format 5's check from an idle instant** (`answerTaskTailRel`,
`r_ends: "tail"`, `check: "answer"`): as `restart_sound`. -/
theorem answerTaskTailRel_restart_sound {f : CoreFacts n} {rel : Fin n → Bool}
    {tc : Option (Fin n → Nat)} {tl : Option (TailLock n)} {i : Fin n} {w : Found} {o : Origin}
    {R : Nat} (ha : answerTaskTailRel f rel tc tl i w o R = .bounded) :
    (∀ m, (f.task m).level ≤ (f.task i).level → rel m = true) ∧
    ∃ c : Core n, c.task = (effectiveTask f tc).task ∧ ∀ (r : CoreRun n) (s : Nat),
      RunsFrom (effectiveTask f tc) c r (c.task i).level s → ∀ k, s ≤ r.release i k →
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨hrel, c, hc, hall⟩ := answerTaskTailRel_sound ha
  refine ⟨hrel, c, hc, fun r s hr k hk => ?_⟩
  have := hall (r.restartAt s) (runsCut_restart hr) k
  rw [origin_restart] at this
  exact completed_of_restart hk this

end RlmProofs.Check
