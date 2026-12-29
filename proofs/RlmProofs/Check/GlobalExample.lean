import RlmProofs.Check.Global

/-!
# Global fixed priority on two CPUs: a check, and a run that meets it (#151)

Three tasks, all every 4 with no jitter, on two CPUs: task 0 (most urgent)
costs 1, task 1 costs 1, task 2 costs 2. The claims 1, 1 and 3 pass the test.
In the run below the cluster keeps every rule, task 2 waits at the first
instant of each period while tasks 0 and 1 hold both CPUs, and ends 3 after
its release: the claim is met exactly, so the bound is not vacuous and is
tight here. A claim of 2 for task 2 is not shown.
-/

namespace RlmProofs.Check.GlobalExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global

def tasks : Fin 3 → GTask
  | 0 => ⟨0, 1, 4, 0⟩
  | 1 => ⟨1, 1, 4, 0⟩
  | 2 => ⟨2, 2, 4, 0⟩

def facts : GFacts 3 := { cpus := 2, task := tasks }

def claims : Fin 3 → Option Nat
  | 0 => some 1
  | 1 => some 1
  | 2 => some 3

theorem bounded : answerGlobal facts claims = .bounded := by decide

/-- Task 2 waits 1 and runs 2: a claim of 2 is not shown. -/
example : answerGlobal facts (fun i => if i = 2 then some 2 else claims i) = .not_shown 2 := by decide

/-- A claim reads the claims above it. -/
example : answerGlobal facts (fun i => if i = 2 then some 3 else none) = .unclaimed 0 2 := by decide

/-- On one CPU the same claims fail. -/
example : answerGlobal { facts with cpus := 1 } claims = .not_shown 1 := by decide

/-! ## The run -/

/-- CPU 0 runs task 0 at `4k`, then task 2 at `4k + 1` and `4k + 2`; CPU 1
runs task 1 at `4k`. -/
def run : GRun 3 2 where
  nominal _ k := 4 * k
  release _ k := 4 * k
  runs t c :=
    if c.val = 0 then
      (if t % 4 = 0 then some ⟨0, t / 4⟩ else if t % 4 = 1 ∨ t % 4 = 2 then some ⟨2, t / 4⟩ else none)
    else (if t % 4 = 0 then some ⟨1, t / 4⟩ else none)
  cost j := (tasks j.task).cost

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem fin2 (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c, hc⟩
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem on_eq (j : Job 3) (t : Nat) :
    run.on j t = (decide (run.runs t 0 = some j) || decide (run.runs t 1 = some j)) := by
  simp [GRun.on, List.finRange_succ]

theorem on0 (k t : Nat) : run.on ⟨0, k⟩ t = true ↔ t = 4 * k := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem on1 (k t : Nat) : run.on ⟨1, k⟩ t = true ↔ t = 4 * k := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem on2 (k t : Nat) : run.on ⟨2, k⟩ t = true ↔ t / 4 = k ∧ (t % 4 = 1 ∨ t % 4 = 2) := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem service_succ (j : Job 3) (t : Nat) : run.service j (t + 1) = run.service j t + (run.on j t).toNat := rfl

/-- Tasks 0 and 1: one instant, at the release. -/
theorem service01 {i : Fin 3} (hi : i = 0 ∨ i = 1) (k : Nat) :
    ∀ t, run.service ⟨i, k⟩ t = if 4 * k < t then 1 else 0 := by
  have hon : ∀ t, run.on ⟨i, k⟩ t = true ↔ t = 4 * k := by
    intro t; rcases hi with rfl | rfl
    · exact on0 k t
    · exact on1 k t
  intro t
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨i, k⟩ t
    · have : ¬ t = 4 * k := fun he => by rw [(hon t).mpr he] at h; cases h
      simp only [Bool.toNat_false]
      split <;> split <;> omega
    · have := (hon t).mp h
      simp only [Bool.toNat_true]
      split <;> split <;> omega

/-- Task 2: at `4k + 1` and `4k + 2`. -/
theorem service2 (k t : Nat) :
    run.service ⟨2, k⟩ t = if t ≤ 4 * k + 1 then 0 else if 4 * k + 3 ≤ t then 2 else t - (4 * k + 1) := by
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨2, k⟩ t
    · have : ¬ (t / 4 = k ∧ (t % 4 = 1 ∨ t % 4 = 2)) := fun he => by rw [(on2 k t).mpr he] at h; cases h
      simp only [Bool.toNat_false]
      (repeat' split) <;> omega
    · have := (on2 k t).mp h
      simp only [Bool.toNat_true]
      (repeat' split) <;> omega

theorem rcost (j : Job 3) : run.cost j = (facts.task j.task).cost := rfl

theorem cost_eq (i : Fin 3) : (facts.task i).cost = if i = 2 then 2 else 1 := by
  rcases fin3 i with rfl | rfl | rfl <;> rfl

theorem prio_eq (i : Fin 3) : (facts.task i).prio = i.val := by
  rcases fin3 i with rfl | rfl | rfl <;> rfl

/-- **The run keeps the rules** of work-conserving global fixed priority. -/
theorem obeys : Obeys facts.task run where
  cost_le _ := Nat.le_refl _
  releases i := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      rcases fin3 i with rfl | rfl | rfl <;> simp [run, facts, tasks] <;> omega
  only_pending := by
    intro t c j h
    rcases fin2 c with rfl | rfl
    · by_cases h0 : t % 4 = 0
      · simp [run, h0] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service01 (Or.inl rfl), rcost, cost_eq]
        simp; omega
      · by_cases h12 : t % 4 = 1 ∨ t % 4 = 2
        · simp [run, h0, h12] at h
          subst h
          refine ⟨by simp [run]; omega, ?_⟩
          rw [service2, rcost, cost_eq]
          simp; (repeat' split) <;> omega
        · simp [run, h0, h12] at h
    · by_cases h0 : t % 4 = 0
      · simp [run, h0] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service01 (Or.inr rfl), rcost, cost_eq]
        simp; omega
      · simp [run, h0] at h
  one_cpu := by
    intro t c c' j h h'
    rcases fin2 c with rfl | rfl <;> rcases fin2 c' with rfl | rfl
    · rfl
    · by_cases h0 : t % 4 = 0
      · simp [run, h0] at h h'
        rw [← h] at h'
        simp at h'
      · simp [run, h0] at h'
    · by_cases h0 : t % 4 = 0
      · simp [run, h0] at h h'
        rw [← h] at h'
        simp at h'
      · simp [run, h0] at h
    · rfl
  work_conserving := by
    rintro t ⟨i, k⟩ hrel hpend hoff c
    simp only [run] at hrel
    rcases fin3 i with rfl | rfl | rfl
    · rw [service01 (Or.inl rfl), rcost, cost_eq] at hpend
      have : t = 4 * k := by simp at hpend; omega
      rw [(on0 k t).mpr this] at hoff
      cases hoff
    · rw [service01 (Or.inr rfl), rcost, cost_eq] at hpend
      have : t = 4 * k := by simp at hpend; omega
      rw [(on1 k t).mpr this] at hoff
      cases hoff
    · rw [service2, rcost, cost_eq] at hpend
      simp only [↓reduceIte] at hpend
      have hnot : ¬ (t / 4 = k ∧ (t % 4 = 1 ∨ t % 4 = 2)) := fun he => by
        rw [(on2 k t).mpr he] at hoff; cases hoff
      -- task 2 waits only at its release, while tasks 0 and 1 hold both CPUs
      have ht : t = 4 * k := by (repeat' split at hpend) <;> omega
      subst ht
      rcases fin2 c with rfl | rfl
      · exact ⟨⟨0, k⟩, by simp [run], by rw [prio_eq, prio_eq]; simp⟩
      · exact ⟨⟨1, k⟩, by simp [run], by rw [prio_eq, prio_eq]; simp⟩

/-- **The check's bound holds of the run**: task 2's jobs are done within 3 of
their release. -/
theorem task2_bound (k : Nat) : 2 ≤ run.service ⟨2, k⟩ (run.release 2 k + 3) :=
  answer_global_sound_wc bounded rfl run obeys (k := 2) rfl k

/-- **And 3 is reached**: done at 3, not at 2. -/
example (k : Nat) : run.service ⟨2, k⟩ (4 * k + 3) = 2 ∧ run.service ⟨2, k⟩ (4 * k + 2) = 1 := by
  rw [service2, service2]
  constructor <;> (repeat' split) <;> omega

end RlmProofs.Check.GlobalExample
