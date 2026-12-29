import RlmProofs.Check.GlobalExample

/-!
# A dispatch lag of 1 on two CPUs: a check, and a run that lags (#151)

Three tasks, all every 40 with no jitter, on two CPUs: task 0 (most urgent)
costs 1, task 1 costs 1, task 2 costs 2, and the cluster's dispatch lag is 1.
Task 0's lag events are its own releases and completions; task 2's are those
of all three. The claims 4, 7 and 12 pass `claimTestLag 1`.

In the run below, nothing is dispatched in the instant of each release: both
CPUs idle while all three jobs wait. That breaks work conservation, so v1 does
not cover the run; it keeps `ObeysLag 1`, each idle instant being within 1 of
the waiting job's own release, and every claim holds of it.
-/

namespace RlmProofs.Check.GlobalLagExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalExample (fin2 fin3)

def tasks : Fin 3 → GTask
  | 0 => ⟨0, 1, 40, 0⟩
  | 1 => ⟨1, 1, 40, 0⟩
  | 2 => ⟨2, 2, 40, 0⟩

def facts : GFacts 3 := { cpus := 2, task := tasks, lag := 1 }

def claims : Fin 3 → Option Nat
  | 0 => some 4
  | 1 => some 7
  | 2 => some 12

theorem bounded : answerGlobal facts claims = .bounded := by decide

/-- One less for task 2 is not shown. -/
example : answerGlobal facts (fun i => if i = 2 then some 11 else claims i) = .not_shown 2 := by decide

/-- A claim of 3 for task 0 covers its cost, not its lag events. -/
example : answerGlobal facts (fun i => if i = 0 then some 3 else claims i) = .lag_exceeds 0 := by decide

/-- Without the lag, the v1 claims of the same tasks pass, and a lag of 0
answers as v1. -/
example : answerGlobal { facts with lag := 0 } (fun i => if i = 2 then some 3 else some 1) = .bounded := by
  decide

/-! ## The run -/

/-- Both CPUs idle at `40k`; at `40k + 1` CPU 0 runs task 0 and CPU 1 task 1;
at `40k + 2` and `40k + 3` CPU 0 runs task 2. -/
def run : GRun 3 2 where
  nominal _ k := 40 * k
  release _ k := 40 * k
  runs t c :=
    if c.val = 0 then
      (if t % 40 = 1 then some ⟨0, t / 40⟩ else if t % 40 = 2 ∨ t % 40 = 3 then some ⟨2, t / 40⟩ else none)
    else (if t % 40 = 1 then some ⟨1, t / 40⟩ else none)
  cost j := (tasks j.task).cost

theorem on_eq (j : Job 3) (t : Nat) :
    run.on j t = (decide (run.runs t 0 = some j) || decide (run.runs t 1 = some j)) := by
  simp [GRun.on, List.finRange_succ]

theorem on0 (k t : Nat) : run.on ⟨0, k⟩ t = true ↔ t = 40 * k + 1 := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem on1 (k t : Nat) : run.on ⟨1, k⟩ t = true ↔ t = 40 * k + 1 := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem on2 (k t : Nat) : run.on ⟨2, k⟩ t = true ↔ t / 40 = k ∧ (t % 40 = 2 ∨ t % 40 = 3) := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem service_succ (j : Job 3) (t : Nat) : run.service j (t + 1) = run.service j t + (run.on j t).toNat := rfl

theorem service01 {i : Fin 3} (hi : i = 0 ∨ i = 1) (k : Nat) :
    ∀ t, run.service ⟨i, k⟩ t = if 40 * k + 1 < t then 1 else 0 := by
  have hon : ∀ t, run.on ⟨i, k⟩ t = true ↔ t = 40 * k + 1 := by
    intro t; rcases hi with rfl | rfl
    · exact on0 k t
    · exact on1 k t
  intro t
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨i, k⟩ t
    · have : ¬ t = 40 * k + 1 := fun he => by rw [(hon t).mpr he] at h; cases h
      simp only [Bool.toNat_false]
      split <;> split <;> omega
    · have := (hon t).mp h
      simp only [Bool.toNat_true]
      split <;> split <;> omega

theorem service2 (k t : Nat) :
    run.service ⟨2, k⟩ t = if t ≤ 40 * k + 2 then 0 else if 40 * k + 4 ≤ t then 2 else t - (40 * k + 2) := by
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨2, k⟩ t
    · have : ¬ (t / 40 = k ∧ (t % 40 = 2 ∨ t % 40 = 3)) := fun he => by rw [(on2 k t).mpr he] at h; cases h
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

/-- **The run keeps the rules with lag 1**, and idles at each release. -/
theorem obeys : ObeysLag facts.lag facts.task run where
  releases i := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      rcases fin3 i with rfl | rfl | rfl <;> simp [run, facts, tasks] <;> omega
  cost_le _ := Nat.le_refl _
  only_pending := by
    intro t c j h
    rcases fin2 c with rfl | rfl
    · by_cases h1 : t % 40 = 1
      · simp [run, h1] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service01 (Or.inl rfl), rcost, cost_eq]
        simp; omega
      · by_cases h23 : t % 40 = 2 ∨ t % 40 = 3
        · simp [run, h1, h23] at h
          subst h
          refine ⟨by simp [run]; omega, ?_⟩
          rw [service2, rcost, cost_eq]
          simp; (repeat' split) <;> omega
        · simp [run, h1, h23] at h
    · by_cases h1 : t % 40 = 1
      · simp [run, h1] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service01 (Or.inr rfl), rcost, cost_eq]
        simp; omega
      · simp [run, h1] at h
  one_cpu := by
    intro t c c' j h h'
    rcases fin2 c with rfl | rfl <;> rcases fin2 c' with rfl | rfl
    · rfl
    · by_cases h1 : t % 40 = 1
      · simp [run, h1] at h h'
        rw [← h] at h'
        simp at h'
      · simp [run, h1] at h'
    · by_cases h1 : t % 40 = 1
      · simp [run, h1] at h h'
        rw [← h] at h'
        simp at h'
      · simp [run, h1] at h
    · rfl
  lag := by
    rintro t ⟨i, k⟩ hrel hpend hoff ⟨c, hslack⟩
    simp only [run] at hrel
    -- the waiting job's own release opens the lag
    have own : t = 40 * k → ∃ e, e ≤ t ∧ t < e + facts.lag ∧ LagEvent facts.task run ⟨i, k⟩ e :=
      fun ht => ⟨t, Nat.le_refl _, by simp [facts], ⟨i, k⟩, Nat.le_refl _, Or.inl (by simp [run, ht])⟩
    rcases fin3 i with rfl | rfl | rfl
    · rw [service01 (Or.inl rfl), rcost, cost_eq] at hpend
      have hne : ¬ t = 40 * k + 1 := fun he => by rw [(on0 k t).mpr he] at hoff; cases hoff
      exact own (by simp at hpend; omega)
    · rw [service01 (Or.inr rfl), rcost, cost_eq] at hpend
      have hne : ¬ t = 40 * k + 1 := fun he => by rw [(on1 k t).mpr he] at hoff; cases hoff
      exact own (by simp at hpend; omega)
    · rw [service2, rcost, cost_eq] at hpend
      simp only [↓reduceIte] at hpend
      have hnot : ¬ (t / 40 = k ∧ (t % 40 = 2 ∨ t % 40 = 3)) := fun he => by
        rw [(on2 k t).mpr he] at hoff; cases hoff
      have ht : t = 40 * k ∨ t = 40 * k + 1 := by (repeat' split at hpend) <;> omega
      rcases ht with ht | ht
      · exact own ht
      · -- at `40k + 1` both CPUs run more urgent jobs: no slack
        exfalso
        have h1 : t % 40 = 1 := by omega
        rcases fin2 c with rfl | rfl <;> simp [run, h1, prio_eq] at hslack

/-- **The claims hold of the run**: task 2 is done within 12 of its release. -/
theorem task2_bound (k : Nat) : run.cost ⟨2, k⟩ ≤ run.service ⟨2, k⟩ (run.release 2 k + 12) :=
  answer_global_sound bounded run obeys (k := 2) rfl k

/-- **And the run is not work conserving**: at `40k` task 2's job waits
while CPU 0 idles. -/
example (k : Nat) : run.on ⟨2, k⟩ (40 * k) = false ∧ run.runs (40 * k) 0 = none ∧
    run.service ⟨2, k⟩ (40 * k) < run.cost ⟨2, k⟩ := by
  refine ⟨?_, by simp [run], by rw [service2, rcost, cost_eq]; simp⟩
  cases h : run.on ⟨2, k⟩ (40 * k)
  · rfl
  · have := (on2 k _).mp h; omega

end RlmProofs.Check.GlobalLagExample
