import RlmProofs.Check.ModeChange

/-!
# A mode change through an idle instant

Two tasks on one core, every 4. Task 0 belongs to the old mode only: its
job released at 0 costs 2, and it releases no work after it. Task 1 belongs
to the new mode only, and releases from 4: its job at 0 is a phantom of cost
0. The instant 4 is idle.

| task | level | T | cost in the old mode | cost in the new mode |
|---|---|---|---|---|
| 0 | 0 | 4 | 2 | 0 (gone) |
| 1 | 1 | 4 | 0 (not yet) | 1 |

The union's facts (each task at its larger cost) bound task 1 at 3, not at
1. The new mode's facts (task 0 at cost 0) bound it at 1, and
`restart_sound` says that bound holds of every job of task 1 released from
the idle instant 4 on. The run breaks the new mode's facts before 4 (task 0's
job costs 2), so `answer_sound` says nothing about it.
-/

namespace RlmProofs.Check.ModeChangeExample

open RlmProofs.Rta

/-- The new mode's tasks: task 0 gone, at cost 0. -/
def task : Fin 2 → Task
  | 0 => ⟨0, 0, 0, 0, 4, 0, none⟩
  | 1 => ⟨1, 0, 1, 1, 4, 0, none⟩

def facts : CoreFacts 2 where
  task := task
  budgeted _ := some false
  suspends _ := some false
  waits _ := some false
  bursts _ := some false
  locks := some false
  tail := some false
  slot := some fun m => m.val

/-- The union: task 0 at its old cost. -/
def union : CoreFacts 2 := { facts with task := fun m => if m = 0 then { task 0 with cost := 2 } else task m }

/-- The union bounds task 1 at 3 but not at 1. -/
example : answer union 1 ⟨0, 3, [2], [3]⟩ .nominal 3 = .bounded := by decide
example : answer union 1 ⟨0, 1, [0], [1]⟩ .nominal 1 = .not_shown := by decide
/-- The new mode's facts bound it at 1. -/
example : answer facts 1 ⟨0, 1, [0], [1]⟩ .nominal 1 = .bounded := by decide

/-! ## The run -/

def run : CoreRun 2 where
  nominal _ k := 4 * k
  release _ k := 4 * k
  cost j := if j.task = 0 then (if j.index = 0 then 2 else 0) else (if j.index = 0 then 0 else 1)
  runs t := if t < 2 then some ⟨0, 0⟩ else if t % 4 = 0 then some ⟨1, t / 4⟩ else none

theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

theorem runs_eq (t : Nat) (i : Fin 2) (k : Nat) :
    run.runs t = some ⟨i, k⟩ ↔ (i = 0 ∧ k = 0 ∧ t < 2) ∨ (i = 1 ∧ 1 ≤ k ∧ t = 4 * k) := by
  simp only [run]
  rcases fin2 i with rfl | rfl <;> (repeat' split) <;> simp <;> omega

theorem service_eq (i : Fin 2) (k t : Nat) : run.schedule.service ⟨i, k⟩ t =
    if i = 0 then (if k = 0 then min t 2 else 0) else (if 1 ≤ k ∧ 4 * k < t then 1 else 0) := by
  induction t with
  | zero => rcases fin2 i with rfl | rfl <;> simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    have := runs_eq t i k
    rcases fin2 i with rfl | rfl
    · by_cases h : run.runs t = some ⟨0, k⟩
      · have := this.mp h
        simp only [h, ite_true]
        simp at this
        (repeat' split) <;> omega
      · have h' : ¬ (k = 0 ∧ t < 2) := fun h' => h (this.mpr (Or.inl ⟨rfl, h'⟩))
        simp only [h, ite_false, ite_true]
        (repeat' split) <;> omega
    · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      by_cases h : run.runs t = some ⟨1, k⟩
      · have := this.mp h
        simp only [h, ite_true, h10, ite_false]
        simp [h10] at this
        (repeat' split) <;> omega
      · have h' : ¬ (1 ≤ k ∧ t = 4 * k) := fun h' => h (this.mpr (Or.inr ⟨rfl, h'⟩))
        simp only [h, ite_false, h10]
        (repeat' split) <;> omega

theorem pending_eq (i : Fin 2) (k t : Nat) :
    run.pending ⟨i, k⟩ t ↔ (i = 0 ∧ k = 0 ∧ t < 2) ∨ (i = 1 ∧ 1 ≤ k ∧ t = 4 * k) := by
  simp only [CoreRun.pending, Schedule.completed_by]
  rw [service_eq]
  show 4 * k ≤ t ∧ _ ↔ _
  simp only [CoreRun.schedule, run]
  rcases fin2 i with rfl | rfl <;> simp <;> (repeat' split) <;> omega

theorem not_started_of_pending {i : Fin 2} {k t : Nat} (hp : run.pending ⟨i, k⟩ t) (h1 : i = 1) :
    ¬ run.started ⟨i, k⟩ t := by
  subst h1
  unfold CoreRun.started
  rw [service_eq]
  have := (pending_eq 1 k t).mp hp
  simp at this
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [h10, ite_false]
  split <;> omega

variable {c : Core 2}

/-- **The executor's rules from 4**, with the new mode's costs. -/
theorem obeys_from (hc : c.task = task) : ObeysCutFrom c run 1 4 := by
  refine ⟨fun i _ => ?_, fun i k => ?_, fun ⟨i, k⟩ hk => ?_, fun ⟨i, k⟩ t h => ?_,
    fun ⟨i, k⟩ t hp => ?_, fun ⟨i, k⟩ ⟨i', k'⟩ t h hns hp => ?_,
    fun ⟨i, k⟩ j' t h hs _ => ?_, fun ⟨i, k⟩ ⟨i', k'⟩ t h hne hs hp => ?_,
    fun _ _ _ _ => rfl, fun x l u v hl hh _ => ?_, fun m I hI => ?_, fun ⟨i, k⟩ hk => ?_⟩
  · rcases fin2 i with rfl | rfl <;>
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> simp [run, hc, task] <;> omega
  · show 4 * k ≤ 4 * (k + 1)
    omega
  · have : 1 ≤ k := by simp only [run] at hk; omega
    have hk0 : k ≠ 0 := by omega
    rcases fin2 i with rfl | rfl <;> simp [run, hc, task, hk0]
  · exact (pending_eq i k t).mpr ((runs_eq t i k).mp h)
  · rcases (pending_eq i k t).mp hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · subst h₁ h₂
      intro hn
      have := (runs_eq t 0 0).mpr (Or.inl ⟨rfl, rfl, h₃⟩)
      rw [hn] at this
      exact absurd this (by simp)
    · subst h₁
      intro hn
      have := (runs_eq t 1 k).mpr (Or.inr ⟨rfl, h₂, h₃⟩)
      rw [hn] at this
      exact absurd this (by simp)
  · rcases (runs_eq t i k).mp h with ⟨h₁, _, _⟩ | ⟨h₁, h₂, h₃⟩
    · subst h₁
      simp [hc, task]
    · subst h₁
      rcases (pending_eq i' k' t).mp hp with ⟨_, _, h₄⟩ | ⟨h₄, _, _⟩
      · omega
      · subst h₄
        simp [hc, task]
  · rcases (runs_eq t i k).mp h with ⟨h₁, _, _⟩ | ⟨h₁, _, _⟩
    · subst h₁
      simp [held, run, hc, task]
    · exact absurd hs (not_started_of_pending ((pending_eq i k t).mpr ((runs_eq t i k).mp h)) h₁)
  · -- the one job that waits once started is task 0's, and only it runs then
    rcases (pending_eq i k t).mp hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, _, _⟩
    · subst h₁ h₂
      have := (runs_eq t i' k').mp h
      rcases this with ⟨h₄, h₅, _⟩ | ⟨_, _, h₅⟩
      · subst h₄ h₅
        exact absurd rfl hne
      · omega
    · exact absurd hs (not_started_of_pending hp h₁)
  · refine Nat.le_trans (service_le_of_not_runs fun w h₁ h₂ hw => ?_) (Nat.le_add_right _ _)
    have := hh w h₁ h₂ hw
    rw [held_of_none rfl] at this
    omega
  · rcases fin2 m with rfl | rfl <;> simp [hc, task] at hI
  · have hk0 : k = 0 := by simp only [run] at hk; omega
    subst hk0
    unfold Schedule.completed_by
    rw [service_eq]
    rcases fin2 i with rfl | rfl <;> simp [CoreRun.schedule, run]

theorem in_rank_order (hc : c.task = task) (l : Nat) : InRankOrder c run l := by
  intro ⟨i, k⟩ ⟨i', k'⟩ t h _ hp hl hl' ha
  have hr := (runs_eq t i k).mp h
  have hq := (pending_eq i' k' t).mp hp
  simp only [ahead, hc] at ha hl hl'
  rcases fin2 i with rfl | rfl <;> rcases fin2 i' with rfl | rfl <;>
    simp [task] at ha hl hl' hr hq <;> omega

/-- **The premises of the new mode's bound hold from 4.** -/
theorem runs_from (hc : c.task = task) : RunsFrom facts c run 1 4 where
  settled := fun ⟨i, k⟩ t h hk => by
    have hk0 : k = 0 := by simp only [run] at hk; omega
    subst hk0
    rcases (runs_eq t i 0).mp h with ⟨_, _, h₃⟩ | ⟨_, h₂, _⟩ <;> omega
  rules _ _ _ _ := obeys_from hc
  in_order l _ := in_rank_order hc l
  in_passes l _ ho := by
    have h₁ : noneOn facts.task facts.bursts l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₂ : noneOn facts.task facts.waits l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₃ : sharedSlotOn facts l = false :=
      decide_eq_false fun ⟨_, _, hne, _, _, hs⟩ => hne (Fin.ext hs)
    simp [orderly, calm, h₁, h₂, h₃] at ho

/-- **The run breaks the new mode's facts before 4**, so the format 5 theorem
says nothing about it. -/
theorem breaks_before (hc : c.task = task) : ¬ Obeys c run := fun h => by
  have := h.cost_le ⟨0, 0⟩
  simp [run, hc, task] at this

/-- **Every job of task 1 released from 4 on is done within 1 of its release.** -/
example : ∀ k, 4 ≤ run.release 1 k → run.schedule.completed_by ⟨1, k⟩ (run.nominal 1 k + 1) := by
  have ha : answer facts 1 ⟨0, 1, [0], [1]⟩ .nominal 1 = .bounded := by decide
  obtain ⟨c, hc, hall⟩ := restart_sound ha
  have hc' : c.task = task := hc
  have hl : (c.task 1).level = 1 := by rw [hc']; rfl
  have hr : RunsFrom facts c run (c.task 1).level 4 := by
    rw [hl]
    exact runs_from hc'
  exact hall run 4 hr

end RlmProofs.Check.ModeChangeExample
