import RlmProofs.Check.Budget

/-!
# A budgeted task that overruns every job, and the bound it cannot break

Two tasks on one core, every 4:

| task | level | C | T | budgeted |
|---|---|---|---|---|
| 0 | 0 | 1 | 4 | yes |
| 1 | 1 | 1 | 4 | no |

Format 5 refuses task 1's claim, `unanalysable budget`; with the budget
stated enforced (format 23) it is `bounded` at 2.

Then a run in which **every job of task 0 costs 3**, three times its budget:
it runs at its release, task 1 runs next, and task 0's job runs its last two
instants past its budget, demoted, when nothing else waits. No job of task 0
keeps its stated cost, so `Obeys` fails and `answer_sound` says nothing about
this run; enforcement holds, and `answerTaskTailRel_budget_sound` still bounds
every job of task 1 within 2 of its release. Task 0's own claim says nothing
here: every job overruns.
-/

namespace RlmProofs.Check.BudgetExample

open RlmProofs.Rta RlmProofs.Rta.Supply

def task : Fin 2 → Task
  | 0 => ⟨0, 0, 0, 1, 4, 0, none⟩
  | 1 => ⟨1, 0, 1, 1, 4, 0, none⟩

def facts : CoreFacts 2 where
  task := task
  budgeted m := some (m = 0)
  suspends _ := some false
  waits _ := some false
  bursts _ := some false
  locks := some false
  tail := some false
  slot := some fun m => m.val

def found : Found := ⟨0, 2, [1], [2]⟩

/-- Format 5: the budget refuses every claim of the core. -/
example : answerTaskTailRel facts (fun _ => true) none none 1 found .nominal 2 =
    .unanalysable .budget := by decide
/-- Format 23: with the budget enforced, task 1 is bounded at 2. -/
example : answerTaskTailRel facts.unbudgeted (fun _ => true) none none 1 found .nominal 2 =
    .bounded := by decide

/-! ## The run -/

/-- Task 0 is budgeted. -/
def B (m : Fin 2) : Bool := m = 0

/-- Each period: task 0's job, task 1's job, then task 0's job again, twice,
past its budget. -/
def run : CoreRun 2 where
  nominal _ k := 4 * k
  release _ k := 4 * k
  cost j := if j.task = 0 then 3 else 1
  runs t := if t % 4 = 1 then some ⟨1, t / 4⟩ else some ⟨0, t / 4⟩

theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

theorem runs_eq (t : Nat) (j : Job 2) :
    run.runs t = some j ↔ (j.task = 1 ∧ t = 4 * j.index + 1) ∨
      (j.task = 0 ∧ 4 * j.index ≤ t ∧ t < 4 * j.index + 4 ∧ t ≠ 4 * j.index + 1) := by
  rcases j with ⟨i, k⟩
  simp only [run]
  rcases fin2 i with rfl | rfl <;> split <;> simp <;> omega

theorem runs_zero (t k : Nat) :
    run.runs t = some ⟨0, k⟩ ↔ 4 * k ≤ t ∧ t < 4 * k + 4 ∧ t ≠ 4 * k + 1 := by
  simp only [run]
  split <;> simp <;> omega

theorem runs_one (t k : Nat) : run.runs t = some ⟨1, k⟩ ↔ t = 4 * k + 1 := by
  simp only [run]
  split <;> simp <;> omega

theorem service_zero (k t : Nat) : run.schedule.service ⟨0, k⟩ t =
    (if 4 * k < t then 1 else 0) + (if 4 * k + 2 < t then 1 else 0) +
      (if 4 * k + 3 < t then 1 else 0) := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : run.runs t = some ⟨0, k⟩
    · have := (runs_zero t k).mp h
      simp only [h, ite_true]
      (repeat' split) <;> omega
    · have : ¬ (4 * k ≤ t ∧ t < 4 * k + 4 ∧ t ≠ 4 * k + 1) := fun h' => h ((runs_zero t k).mpr h')
      simp only [h, ite_false]
      (repeat' split) <;> omega

theorem service_one (k t : Nat) : run.schedule.service ⟨1, k⟩ t = if 4 * k + 1 < t then 1 else 0 := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : run.runs t = some ⟨1, k⟩
    · have := (runs_one t k).mp h
      simp only [h, ite_true]
      (repeat' split) <;> omega
    · have : t ≠ 4 * k + 1 := fun h' => h ((runs_one t k).mpr h')
      simp only [h, ite_false]
      (repeat' split) <;> omega

variable {c : Core 2}

/-- Past its budget: task 0's job in the last two instants of its period. -/
theorem past_iff (hc : c.task = task) (t : Nat) (j : Job 2) (h : run.runs t = some j) :
    pastBudget c B run j t = true ↔ j.task = 0 ∧ t % 4 ≥ 2 := by
  rcases (runs_eq t j).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · rcases j with ⟨i, k⟩
    dsimp only at h₁ h₂
    subst h₁
    simp [pastBudget, B]
  · rcases j with ⟨i, k⟩
    dsimp only at h₁ h₂ h₃ h₄
    subst h₁
    simp only [pastBudget, B, hc, task, decide_true, Bool.true_and, decide_eq_true_eq, true_and]
    rw [service_zero]
    (repeat' split) <;> omega

/-- The truncated run: task 0's job at its release, task 1's next, idle for
the rest of the period. -/
theorem truncate_runs_eq (hc : c.task = task) (t : Nat) (j : Job 2) :
    (run.truncate c B).runs t = some j ↔ (j.task = 0 ∧ t = 4 * j.index) ∨
      (j.task = 1 ∧ t = 4 * j.index + 1) := by
  rw [truncate_runs]
  constructor
  · rintro ⟨h, hp⟩
    have hp' : ¬ (j.task = 0 ∧ t % 4 ≥ 2) := fun h' => by
      rw [(past_iff hc t j h).mpr h'] at hp
      exact absurd hp (by simp)
    rcases (runs_eq t j).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, by omega⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · have h : run.runs t = some j := (runs_eq t j).mpr (Or.inr ⟨h₁, by omega, by omega, by omega⟩)
      refine ⟨h, ?_⟩
      cases hp : pastBudget c B run j t with
      | false => rfl
      | true => have := ((past_iff hc t j h).mp hp).2; omega
    · have h : run.runs t = some j := (runs_eq t j).mpr (Or.inl ⟨h₁, h₂⟩)
      refine ⟨h, ?_⟩
      cases hp : pastBudget c B run j t with
      | false => rfl
      | true => have := ((past_iff hc t j h).mp hp).1; rw [h₁] at this; exact absurd this (by decide)

theorem truncate_service_eq (k t : Nat) (i : Fin 2) (hc : c.task = task) :
    (run.truncate c B).schedule.service ⟨i, k⟩ t =
      if i = 0 then (if 4 * k < t then 1 else 0) else (if 4 * k + 1 < t then 1 else 0) := by
  rw [truncate_service]
  rcases fin2 i with rfl | rfl
  · simp only [B, hc, task, decide_true, ite_true, service_zero]
    (repeat' split) <;> omega
  · simp [B, service_one]

theorem truncate_cost (hc : c.task = task) (j : Job 2) : (run.truncate c B).cost j = 1 := by
  rcases j with ⟨i, k⟩
  rcases fin2 i with rfl | rfl <;> simp [CoreRun.truncate, run, B, hc, task]

/-- In the truncated run a job waits at its release only, or from it to the
next instant for task 1. -/
theorem truncate_pending_eq (hc : c.task = task) (j : Job 2) (t : Nat) :
    (run.truncate c B).pending j t ↔ (j.task = 0 ∧ t = 4 * j.index) ∨
      (j.task = 1 ∧ 4 * j.index ≤ t ∧ t ≤ 4 * j.index + 1) := by
  rcases j with ⟨i, k⟩
  simp only [CoreRun.pending, Schedule.completed_by]
  have hcost : (run.truncate c B).schedule.cost ⟨i, k⟩ = 1 := truncate_cost hc _
  rw [hcost, truncate_service_eq k t i hc]
  show 4 * k ≤ t ∧ _ ↔ _
  rcases fin2 i with rfl | rfl <;> simp <;> (repeat' split) <;> omega

theorem pending_of_runs (hc : c.task = task) {j : Job 2} {t : Nat}
    (h : (run.truncate c B).runs t = some j) : (run.truncate c B).pending j t := by
  refine (truncate_pending_eq hc j t).mpr ?_
  rcases (truncate_runs_eq hc t j).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, by omega, by omega⟩

/-- No job of the truncated run has started while it waits. -/
theorem not_started (hc : c.task = task) {j : Job 2} {t : Nat}
    (hp : (run.truncate c B).pending j t) : ¬ (run.truncate c B).started j t := by
  rcases j with ⟨i, k⟩
  unfold CoreRun.started
  rw [truncate_service_eq k t i hc]
  rcases (truncate_pending_eq hc ⟨i, k⟩ t).mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · dsimp only at h₁ h₂
    subst h₁
    simp only [ite_true]
    split <;> omega
  · dsimp only at h₁ h₂ h₃
    subst h₁
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ite_false]
    split <;> omega

/-- **The executor's rules hold of the truncated run**, idle allowed at the
overrun instants, with releases kept up to task 1's level. -/
theorem obeys_except (hc : c.task = task) :
    ObeysCutExcept c (run.truncate c B) 1 (overrun c B run) := by
  refine ⟨fun i _ => ?_, fun i k => ?_, fun j => ?_, fun j t h => ?_, fun j t hp => ?_,
    fun j j' t h hns hp => ?_, fun j j' t h hs _ => ?_, fun j j' t _ _ hs hp => ?_,
    fun _ _ _ _ => rfl, fun x l u v hl hh _ => ?_, fun m I hI => ?_⟩
  · rcases fin2 i with rfl | rfl <;>
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      simp [CoreRun.truncate, run, hc, task] <;> omega
  · show 4 * k ≤ 4 * (k + 1)
    omega
  · rw [truncate_cost hc]
    rcases j with ⟨i, k⟩
    rcases fin2 i with rfl | rfl <;> simp [hc, task]
  · exact pending_of_runs hc h
  · left
    rcases (truncate_pending_eq hc j t).mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
    · intro hn
      have := (truncate_runs_eq hc t ⟨0, j.index⟩).mpr (Or.inl ⟨rfl, h₂⟩)
      rw [hn] at this
      exact absurd this (by simp)
    · intro hn
      rcases Nat.lt_or_eq_of_le h₃ with h₄ | h₄
      · have := (truncate_runs_eq hc t ⟨0, j.index⟩).mpr (Or.inl ⟨rfl, show t = 4 * j.index by omega⟩)
        rw [hn] at this
        exact absurd this (by simp)
      · have := (truncate_runs_eq hc t ⟨1, j.index⟩).mpr (Or.inr ⟨rfl, h₄⟩)
        rw [hn] at this
        exact absurd this (by simp)
  · -- only task 1 can be the less urgent one, and only task 1 waits then
    rcases (truncate_runs_eq hc t j).mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · simp [hc, h₁, task]
    · rcases (truncate_pending_eq hc j' t).mp hp with ⟨h₃, h₄⟩ | ⟨h₃, _, _⟩
      · omega
      · simp [hc, h₁, h₃, task]
  · exact absurd hs (not_started hc (pending_of_runs hc h))
  · exact absurd hs (not_started hc hp)
  · refine Nat.le_trans (service_le_of_not_runs fun w h₁ h₂ hw => ?_) (Nat.le_add_right _ _)
    have := hh w h₁ h₂ hw
    rw [held_of_none rfl] at this
    omega
  · rcases fin2 m with rfl | rfl <;> simp [hc, task] at hI

/-- **Enforcement holds**: past its budget, task 0's job runs when no other
job waits. -/
theorem enforced (hc : c.task = task) : Enforced c B run := by
  refine ⟨fun j t h hpb p hne hp => ?_⟩
  obtain ⟨hj, ht⟩ := (past_iff hc t j h).mp hpb
  rcases (runs_eq t j).mp h with ⟨h₁, _⟩ | ⟨_, h₂, h₃, _⟩
  · rw [hj] at h₁; exact absurd h₁ (by decide)
  · obtain ⟨hrel, hnd⟩ := hp
    unfold Schedule.completed_by at hnd
    rcases j with ⟨ji, jk⟩
    dsimp only at hj h₂ h₃
    subst hj
    rcases p with ⟨i, k'⟩
    have hrel' : 4 * k' ≤ t := hrel
    rcases fin2 i with rfl | rfl
    · rw [service_zero] at hnd
      have hk : k' ≠ jk := fun he => hne (by rw [he])
      have hc3 : run.schedule.cost ⟨0, k'⟩ = 3 := rfl
      rw [hc3] at hnd
      (repeat' split at hnd) <;> omega
    · rw [service_one] at hnd
      have hc1 : run.schedule.cost ⟨1, k'⟩ = 1 := rfl
      rw [hc1] at hnd
      split at hnd <;> omega

theorem in_rank_order (hc : c.task = task) (l : Nat) : InRankOrder c (run.truncate c B) l := by
  intro j j' t h _ hp hl hl' ha
  rcases j with ⟨i, k⟩
  rcases j' with ⟨i', k'⟩
  have hr := (truncate_runs_eq hc t ⟨i, k⟩).mp h
  have hq := (truncate_pending_eq hc ⟨i', k'⟩ t).mp hp
  simp only [ahead, hc] at ha hl hl'
  rcases fin2 i with rfl | rfl <;> rcases fin2 i' with rfl | rfl <;>
    simp [task] at ha hl hl' hr hq <;> omega

/-- **The premises of the budget theorem hold** in this run. -/
theorem runs_budget (hc : c.task = task) : RunsBudgetCut facts c B run 1 where
  enforced := enforced hc
  rules _ _ _ := obeys_except hc
  in_order l _ := in_rank_order hc l
  in_passes l _ ho := by
    have h₁ : noneOn facts.task facts.bursts l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₂ : noneOn facts.task facts.waits l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₃ : sharedSlotOn facts l = false :=
      decide_eq_false fun ⟨_, _, hne, _, _, hs⟩ => hne (Fin.ext hs)
    simp [orderly, calm, h₁, h₂, h₃] at ho

/-- **Every job of task 0 breaks its stated cost**, so the run meets no
premise of the format 5 theorem. -/
theorem overruns (hc : c.task = task) : ¬ Obeys c run := fun h => by
  have := h.cost_le ⟨0, 0⟩
  simp [run, hc, task] at this

/-- **And yet every job of task 1 is done within 2 of its release.** -/
example : ∀ k, run.schedule.completed_by ⟨1, k⟩ (run.nominal 1 k + 2) := by
  have ha : answerTaskTailRel facts.unbudgeted (fun _ => true) none none 1 found .nominal 2 = .bounded := by
    decide
  obtain ⟨_, c, hc, hall⟩ := answerTaskTailRel_budget_sound ha
  have hc' : c.task = task := hc
  have hl : (c.task 1).level = 1 := by rw [hc']; rfl
  intro k
  have hr : RunsBudgetCut (effectiveTask facts none) c B run (c.task 1).level := by
    rw [hl]
    exact runs_budget hc'
  exact hall B run hr k (fun h => absurd h (by decide))

end RlmProofs.Check.BudgetExample
