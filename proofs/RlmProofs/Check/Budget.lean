import RlmProofs.Check.CoreSound
import RlmProofs.Check.Releases
import RlmProofs.Rta.Supply.AsTask

/-!
# An enforced budget isolates the other tasks (P7, #35)

A task whose executor or kernel enforces a **budget** of its charged cost per
job may run longer than that. Past its budget the job is stopped for good, or
demoted so that it runs only when no other job of the core waits
(`Enforced.alone`). `answer` refuses a budgeted task (`Why.budget`); this
file proves that, under enforcement, the check of the facts with every budget
cleared (`CoreFacts.unbudgeted`) is sound for the real run, whatever a
budgeted job's real demand (`answer_budget_sound`,
`answerTaskTailRel_budget_sound`).

* A claim of a task that is not budgeted holds of every job.
* A claim of a budgeted task holds of each job whose demand is within its
  budget. A job that overruns gets no claim.

## What the premises say

Cut each budgeted job at its budget (`CoreRun.truncate`): the instants it runs
past it become idle, and its cost becomes at most the budget. The executor's
rules are asked of that run, idle allowed at those instants
(`RunsBudgetCut`): they govern the work within budgets. They cannot be asked
of the real run, where a demoted job still waits at its task's level and a
less urgent job that starts meanwhile would break rule 5.

`Enforced.alone`: at an instant where a budgeted job runs past its budget, no
other job of the core waits. Demotion to a level below every task of the core
meets it; demotion to a middle level, above some task that still waits, does
not, and is not covered. A job stopped at its budget for good never runs past
it.

With that, the truncated run keeps every rule, `never_idle` included
(`truncate_obeysCut`), and a job that was not cut has the same service in both
runs (`completed_of_truncate`).

A job stopped at its budget that resumes after a replenishment, at its own
level (Linux `SCHED_DEADLINE`), is not covered: its remainder then competes as
more work, which is the periodic server (`Supply/Server.lean`,
`Supply/ServerDemand.lean`).
-/

namespace RlmProofs.Check

open RlmProofs.Rta RlmProofs.Rta.Supply

variable {n : Nat}

/-! ## Past the budget, and the run cut there -/

/-- Job `j` of a budgeted task (`B`) has had its task's `cost` by `t`. -/
def pastBudget (c : Core n) (B : Fin n → Bool) (r : CoreRun n) (j : Job n) (t : Nat) : Bool :=
  B j.task && decide ((c.task j.task).cost ≤ r.schedule.service j t)

/-- **The run with each budgeted job cut at its budget**: the instants it runs
past it are idle, and its cost is at most the budget. -/
def _root_.RlmProofs.Rta.CoreRun.truncate (c : Core n) (B : Fin n → Bool) (r : CoreRun n) :
    CoreRun n where
  nominal := r.nominal
  release := r.release
  cost j := if B j.task then min (r.cost j) (c.task j.task).cost else r.cost j
  runs t := (r.runs t).bind fun j => if pastBudget c B r j t then none else some j
  elevated := r.elevated

section Truncate

variable {c : Core n} {B : Fin n → Bool} {r : CoreRun n}

theorem truncate_runs {t : Nat} {j : Job n} :
    (r.truncate c B).runs t = some j ↔ r.runs t = some j ∧ pastBudget c B r j t = false := by
  simp only [CoreRun.truncate]
  cases h : r.runs t with
  | none => simp
  | some y =>
    simp only [Option.bind_some, Option.some.injEq]
    by_cases hp : pastBudget c B r y t = true
    · simp only [hp, ite_true, reduceCtorEq, false_iff, not_and, Bool.not_eq_false]
      rintro rfl
      exact hp
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ite_false, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, hp⟩
      · rintro ⟨rfl, _⟩
        rfl

theorem truncate_service (j : Job n) (t : Nat) :
    (r.truncate c B).schedule.service j t =
      if B j.task then min (r.schedule.service j t) (c.task j.task).cost
      else r.schedule.service j t := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, service_succ, ih]
    cases hB : B j.task with
    | false =>
      have : (r.truncate c B).runs t = some j ↔ r.runs t = some j := by
        rw [truncate_runs]
        simp [pastBudget, hB]
      by_cases hr : r.runs t = some j
      · simp [hr, this.mpr hr]
      · have : ¬ (r.truncate c B).runs t = some j := fun h => hr (this.mp h)
        simp [hr, this]
    | true =>
      simp only [ite_true]
      by_cases hr : r.runs t = some j
      · by_cases hC : (c.task j.task).cost ≤ r.schedule.service j t
        · have : ¬ (r.truncate c B).runs t = some j := by
            rw [truncate_runs]
            simp [pastBudget, hB, hC]
          simp only [hr, this, ite_true, ite_false]
          omega
        · have : (r.truncate c B).runs t = some j := by
            rw [truncate_runs]
            simp [pastBudget, hB, hC, hr]
          simp only [hr, this, ite_true]
          omega
      · have : ¬ (r.truncate c B).runs t = some j := fun h => hr (truncate_runs.mp h).1
        simp only [hr, this, ite_false, Nat.add_zero]

/-- A job that runs in the truncated run runs in the real one, within its
budget. -/
theorem truncate_runs_within {t : Nat} {j : Job n} (h : (r.truncate c B).runs t = some j) :
    r.runs t = some j ∧ (B j.task = true → r.schedule.service j t < (c.task j.task).cost) := by
  obtain ⟨hr, hp⟩ := truncate_runs.mp h
  refine ⟨hr, fun hB => ?_⟩
  simp only [pastBudget, hB, Bool.true_and, decide_eq_false_iff_not] at hp
  omega

theorem truncate_pending {j : Job n} {t : Nat} :
    (r.truncate c B).pending j t ↔
      r.pending j t ∧ (B j.task = true → r.schedule.service j t < (c.task j.task).cost) := by
  simp only [CoreRun.pending, Schedule.completed_by, CoreRun.schedule] at *
  have hs := truncate_service (c := c) (B := B) (r := r) j t
  simp only [CoreRun.schedule] at hs
  rw [hs]
  simp only [CoreRun.truncate]
  cases hB : B j.task with
  | false => simp
  | true =>
    simp only [ite_true, forall_const]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨h₁, ?_⟩, ?_⟩ <;> simp only [Nat.not_le] at h₂ ⊢ <;> omega
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨h₁, ?_⟩
      simp only [Nat.not_le] at h₂ ⊢
      omega

/-- The instants a job is served in the truncated run are among those of the
real run. -/
theorem truncate_service_le (j : Job n) (t : Nat) :
    (r.truncate c B).schedule.service j t ≤ r.schedule.service j t := by
  rw [truncate_service]
  split <;> omega

/-- **A job that was not cut is done in the real run when it is done in the
truncated one.** -/
theorem completed_of_truncate {j : Job n} {t : Nat}
    (hj : B j.task = true → r.cost j ≤ (c.task j.task).cost)
    (h : (r.truncate c B).schedule.completed_by j t) : r.schedule.completed_by j t := by
  unfold Schedule.completed_by at *
  have hs := truncate_service_le (c := c) (B := B) (r := r) j t
  have hc : (r.truncate c B).schedule.cost j = r.schedule.cost j := by
    simp only [CoreRun.schedule, CoreRun.truncate]
    cases hB : B j.task with
    | false => rfl
    | true => simp only [ite_true]; exact Nat.min_eq_left (hj hB)
  omega

end Truncate

/-! ## Enforcement, and the rules of the truncated run -/

/-- The instants a budgeted job runs past its budget. -/
def overrun (c : Core n) (B : Fin n → Bool) (r : CoreRun n) (t : Nat) : Prop :=
  ∃ j, r.runs t = some j ∧ pastBudget c B r j t = true

/-- **Budget enforcement**, the premise a realizer states as `budget_enforced`:
past its budget (its task's charged cost), a job of a budgeted task (`B`) is
stopped, or runs only while no other job of the core waits. -/
structure Enforced (c : Core n) (B : Fin n → Bool) (r : CoreRun n) : Prop where
  alone : ∀ j t, r.runs t = some j → pastBudget c B r j t = true → ∀ p, p ≠ j → ¬ r.pending p t

section Rules

variable {c : Core n} {B : Fin n → Bool} {r : CoreRun n}

/-- **With enforcement, the truncated run keeps every rule** (`ObeysCut`),
`never_idle` included, when it keeps them idle at the overrun instants. -/
theorem truncate_obeysCut {U : Nat} (h : ObeysCutExcept c (r.truncate c B) U (overrun c B r))
    (he : Enforced c B r) : ObeysCut c (r.truncate c B) U where
  releases := h.releases
  in_order := h.in_order
  cost_le := h.cost_le
  only_pending := h.only_pending
  never_idle j t hp := by
    rcases h.never_idle j t hp with hn | ⟨y, hy, hpb⟩
    · exact hn
    · obtain ⟨hpr, hw⟩ := truncate_pending.mp hp
      by_cases hjy : j = y
      · subst hjy
        simp only [pastBudget, Bool.and_eq_true, decide_eq_true_eq] at hpb
        have := hw hpb.1
        omega
      · exact absurd hpr (he.alone y t hy hpb j hjy)
  start := h.start
  preempt := h.preempt
  hold := h.hold
  frozen := h.frozen
  sections x l u v hl hr hp := h.sections x l u v hl hr fun t h₁ h₂ => Or.inl (hp t h₁ h₂)
  curve_work := h.curve_work

end Rules

/-! ## The check, budgets cleared -/

/-- The facts with every budget cleared: what the check answers when the case
states that budgets are enforced. -/
def CoreFacts.unbudgeted (f : CoreFacts n) : CoreFacts n := { f with budgeted := fun _ => some false }

/-- **The premises about the executor, budgets enforced**: enforcement, and
`RunsCut`'s premises of the run with each budgeted job cut at its budget
(`CoreRun.truncate`), idle allowed at the instants a job runs past its budget.
The executor's rules govern the work within budgets; past it, a job is
nobody's concern but its own. -/
structure RunsBudgetCut (f : CoreFacts n) (c : Core n) (B : Fin n → Bool) (r : CoreRun n) (U : Nat) :
    Prop where
  enforced : Enforced c B r
  rules : (∀ m, f.suspends m = some false) → locksOk f = true → f.tail = some false →
    ObeysCutExcept c (r.truncate c B) U (overrun c B r)
  in_order : ∀ l, orderly f l = true → InRankOrder c (r.truncate c B) l
  in_passes : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
    ∀ T, Nonempty (Passes c (r.truncate c B) l T (fun _ _ => False) f.slotFn)

/-- **The truncated run meets `RunsCut` of the facts with budgets cleared.** -/
theorem runsCut_truncate {f : CoreFacts n} {c : Core n} {B : Fin n → Bool} {r : CoreRun n} {U : Nat}
    (hr : RunsBudgetCut f c B r U) : RunsCut f.unbudgeted c (r.truncate c B) U :=
  ⟨fun _ hs hl ht => truncate_obeysCut (hr.rules hs hl ht) hr.enforced, hr.in_order, hr.in_passes⟩

theorem origin_truncate {c : Core n} {B : Fin n → Bool} {r : CoreRun n} (o : Origin) (i : Fin n) (k : Nat) :
    o.of (r.truncate c B) i k = o.of r i k := by
  cases o <;> rfl

/-- **What `bounded` means with budgets enforced**: a `bounded` answer for the
facts with every budget cleared holds of every run of the core in which the
tasks `B` have an enforced budget of their stated `cost`, whatever their jobs
really cost. Of the claim's own task, when it is budgeted, it holds of every
job whose demand is within its budget; a job that overruns gets no claim. -/
theorem answer_budget_sound {f : CoreFacts n} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f.unbudgeted i w o R = .bounded) :
    ∃ c : Core n, c.task = f.task ∧ ∀ (B : Fin n → Bool) (r : CoreRun n),
      RunsBudgetCut f c B r (c.task i).level → ∀ k,
        (B i = true → r.cost ⟨i, k⟩ ≤ (c.task i).cost) →
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨c, _, hc, hall⟩ := answer_sound_core ha
  refine ⟨c, hc, fun B r hr k hk => ?_⟩
  have := hall (r.truncate c B) (runsCut_truncate hr) k
  rw [origin_truncate] at this
  exact completed_of_truncate hk this

theorem effectiveTask_unbudgeted (f : CoreFacts n) (tc : Option (Fin n → Nat)) :
    effectiveTask f.unbudgeted tc = (effectiveTask f tc).unbudgeted := by
  unfold effectiveTask CoreFacts.unbudgeted
  cases f with
  | mk task budgeted suspends waits bursts locks tail slot lockFacts nested =>
    rcases tail with _ | _ | _ <;> rcases tc with _ | t <;> rfl

/-- **Format 23's check** (`answerTaskTailRel` of the facts with budgets
cleared, `r_ends: "tail"`, `check: "answer"`): a `bounded` holds of every run
in which the tasks `B` have an enforced budget of their charged cost (the
task's `cost`, plus its tail cost when a tail is charged), whatever their jobs
really cost; of the claim's own task, when it is budgeted, it holds of every
job whose demand is within that budget, and of no other. -/
theorem answerTaskTailRel_budget_sound {f : CoreFacts n} {rel : Fin n → Bool}
    {tc : Option (Fin n → Nat)} {tl : Option (TailLock n)} {i : Fin n} {w : Found} {o : Origin}
    {R : Nat} (ha : answerTaskTailRel f.unbudgeted rel tc tl i w o R = .bounded) :
    (∀ m, (f.task m).level ≤ (f.task i).level → rel m = true) ∧
    ∃ c : Core n, c.task = (effectiveTask f tc).task ∧ ∀ (B : Fin n → Bool) (r : CoreRun n),
      RunsBudgetCut (effectiveTask f tc) c B r (c.task i).level → ∀ k,
        (B i = true → r.cost ⟨i, k⟩ ≤ (c.task i).cost) →
        r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨hrel, c, hc, hall⟩ := answerTaskTailRel_sound ha
  rw [effectiveTask_unbudgeted] at hc hall
  refine ⟨hrel, c, hc, fun B r hr k hk => ?_⟩
  have := hall (r.truncate c B) (runsCut_truncate hr) k
  rw [origin_truncate] at this
  exact completed_of_truncate hk this

end RlmProofs.Check
