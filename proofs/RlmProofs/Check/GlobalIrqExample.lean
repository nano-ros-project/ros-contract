import RlmProofs.Check.GlobalIrq
import RlmProofs.Check.GlobalExample

/-!
# An interrupt that holds a job on two CPUs: a check, and a run (#151)

Two tasks, both every 40 with no jitter, on two CPUs and no dispatch lag:
task 0 (more urgent) costs 2, task 1 costs 1. One interrupt line, cost 1,
every 40, response 1, lands on CPU 0. Its held charge in a window of 3 is 1,
so the claims 3 and 3 pass `claimTestIrq`; a claim of 2 for task 0 covers its
cost and not the interrupt, and is answered `irq_exceeds`.

In the run below the line fires on CPU 0 at each `40k` while task 0's job is
released. That job waits on CPU 0, held by the handler, while CPU 1 runs
task 1, which is less urgent. Work conservation does not allow that; the
interrupt rule does, and the claims hold of the run.
-/

namespace RlmProofs.Check.GlobalIrqExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalExample (fin2)

def tasks : Fin 2 → GTask
  | 0 => ⟨0, 2, 40, 0⟩
  | 1 => ⟨1, 1, 40, 0⟩

def facts : GFacts 2 := { cpus := 2, task := tasks }

def line : IrqSrc := { cost := 1, period := 40, jitter := 0, resp := 1 }

def srcs : List IrqSrc := [line]

def claims : Fin 2 → Option Nat
  | 0 => some 3
  | 1 => some 3

theorem bounded : answerIrq facts srcs claims = .answer .bounded := by decide

/-- A claim of 2 for task 0 covers its cost, not the interrupt. -/
example : answerIrq facts srcs (fun i => if i = 0 then some 2 else claims i) = .irq_exceeds 0 := by decide

/-- A claim of 2 for task 1 covers its cost and the interrupt, not task 0. -/
example : answerIrq facts srcs (fun i => if i = 1 then some 2 else claims i) = .answer (.not_shown 1) := by
  decide

/-- With no sources the check answers as format 9, and the claims of 2 and 1
pass there. -/
example : answerIrq facts [] (fun i => if i = 0 then some 2 else some 1) = .answer .bounded := by decide

/-- A tick on each CPU, every 10, and the shared line. Every source is
charged undivided to a held job, so task 0 pays both CPUs' ticks though it
runs on one CPU at a time: sound and loose. Claims of 6 pass; 5 is not shown;
at 4 the held charge alone overruns task 0's claim. -/
def tick : IrqSrc := { cost := 1, period := 10, jitter := 0, resp := 1 }

example : answerIrq facts [tick, tick, line] (fun _ => some 6) = .answer .bounded := by decide

example : answerIrq facts [tick, tick, line] (fun _ => some 5) = .answer (.not_shown 0) := by decide

example : answerIrq facts [tick, tick, line] (fun _ => some 4) = .irq_exceeds 0 := by decide

/-! ## The run -/

/-- At `40k` CPU 0 is in the line's handler and CPU 1 runs task 1; at
`40k + 1` and `40k + 2` CPU 0 runs task 0. -/
def run : IRun 2 2 srcs.length where
  nominal _ k := 40 * k
  release _ k := 40 * k
  runs t c :=
    if c.val = 0 then (if t % 40 = 1 ∨ t % 40 = 2 then some ⟨0, t / 40⟩ else none)
    else (if t % 40 = 0 then some ⟨1, t / 40⟩ else none)
  cost j := (tasks j.task).cost
  irq t c := if c.val = 0 ∧ t % 40 = 0 then some ⟨0, by decide⟩ else none
  srcNominal _ k := 40 * k
  srcRelease _ k := 40 * k
  srcOwn _ t := t / 40

theorem on_eq (j : Job 2) (t : Nat) :
    run.on j t = (decide (run.runs t 0 = some j) || decide (run.runs t 1 = some j)) := by
  simp [GRun.on, List.finRange_succ]

theorem on0 (k t : Nat) : run.on ⟨0, k⟩ t = true ↔ t / 40 = k ∧ (t % 40 = 1 ∨ t % 40 = 2) := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem on1 (k t : Nat) : run.on ⟨1, k⟩ t = true ↔ t = 40 * k := by
  rw [on_eq]
  simp only [run, Bool.or_eq_true]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem service_succ (j : Job 2) (t : Nat) : run.service j (t + 1) = run.service j t + (run.on j t).toNat :=
  rfl

theorem service0 (k t : Nat) :
    run.service ⟨0, k⟩ t = if t ≤ 40 * k + 1 then 0 else if 40 * k + 3 ≤ t then 2 else t - (40 * k + 1) := by
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨0, k⟩ t
    · have : ¬ (t / 40 = k ∧ (t % 40 = 1 ∨ t % 40 = 2)) := fun he => by rw [(on0 k t).mpr he] at h; cases h
      simp only [Bool.toNat_false]
      (repeat' split) <;> omega
    · have := (on0 k t).mp h
      simp only [Bool.toNat_true]
      (repeat' split) <;> omega

theorem service1 (k t : Nat) : run.service ⟨1, k⟩ t = if 40 * k < t then 1 else 0 := by
  induction t with
  | zero => simp [GRun.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    cases h : run.on ⟨1, k⟩ t
    · have : ¬ t = 40 * k := fun he => by rw [(on1 k t).mpr he] at h; cases h
      simp only [Bool.toNat_false]
      split <;> split <;> omega
    · have := (on1 k t).mp h
      simp only [Bool.toNat_true]
      split <;> split <;> omega

theorem rcost (j : Job 2) : run.cost j = (facts.task j.task).cost := rfl

theorem cost_eq (i : Fin 2) : (facts.task i).cost = if i = 0 then 2 else 1 := by
  rcases fin2 i with rfl | rfl <;> rfl

theorem prio_eq (i : Fin 2) : (facts.task i).prio = i.val := by
  rcases fin2 i with rfl | rfl <;> rfl

theorem src_eq (s : Fin srcs.length) : srcs[s] = line := by
  rcases s with ⟨_ | k, hk⟩
  · rfl
  · simp [srcs] at hk

theorem active_iff (s : Fin srcs.length) (t : Nat) : run.active s t = true ↔ t % 40 = 0 := by
  have hs : s = ⟨0, by decide⟩ := Fin.ext (by have := s.isLt; simp [srcs] at this; omega)
  subst hs
  by_cases h : t % 40 = 0 <;> simp [IRun.active, run, List.finRange_succ, h]

theorem releases40 : Releases 40 0 (fun k => 40 * k) (fun k => 40 * k) :=
  ⟨fun k => by omega, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- **The run keeps the interrupt rule**, and holds task 0's job at each
release while CPU 1 runs task 1. -/
theorem obeys : ObeysIrq facts.lag facts.task srcs run where
  releases i := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      rcases fin2 i with rfl | rfl <;> simp [run, facts, tasks] <;> omega
  cost_le _ := Nat.le_refl _
  only_pending := by
    intro t c j h
    rcases fin2 c with rfl | rfl
    · by_cases h12 : t % 40 = 1 ∨ t % 40 = 2
      · simp [run, h12] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service0, rcost, cost_eq]
        simp; (repeat' split) <;> omega
      · simp [run, h12] at h
    · by_cases h0 : t % 40 = 0
      · simp [run, h0] at h
        subst h
        refine ⟨by simp [run]; omega, ?_⟩
        rw [service1, rcost, cost_eq]
        simp; omega
      · simp [run, h0] at h
  one_cpu := by
    intro t c c' j h h'
    rcases fin2 c with rfl | rfl <;> rcases fin2 c' with rfl | rfl
    · rfl
    · by_cases h12 : t % 40 = 1 ∨ t % 40 = 2
      · have h0 : ¬ t % 40 = 0 := by omega
        simp [run, h12, h0] at h h'
      · simp [run, h12] at h
    · by_cases h12 : t % 40 = 1 ∨ t % 40 = 2
      · have h0 : ¬ t % 40 = 0 := by omega
        simp [run, h0] at h h'
      · simp [run, h12] at h'
    · rfl
  handler_free t c s h := by
    rcases fin2 c with rfl | rfl
    · by_cases h0 : t % 40 = 0
      · have : ¬ (t % 40 = 1 ∨ t % 40 = 2) := by omega
        simp [run, this]
      · simp [run, h0] at h
    · simp [run] at h
  nonreentrant t c c' s h h' := by
    rcases fin2 c with rfl | rfl <;> rcases fin2 c' with rfl | rfl
    · rfl
    · simp [run] at h'
    · simp [run] at h
    · rfl
  src_releases s := by rw [src_eq]; exact releases40
  src_live s t h := by
    have := (active_iff s t).mp h
    rw [src_eq]
    simp only [run, line]
    omega
  src_cost s k M := by
    rw [src_eq]
    exact countTo_le_span (m := 1) (fun t t' ht ht' => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ht'
      have := (active_iff s t).mp ht.1
      have := (active_iff s t').mp ht'.1
      have h1 : t / 40 = k := ht.2
      have h2 : t' / 40 = k := ht'.2
      omega) M
  lag := by
    rintro t ⟨i, k⟩ hrel hpend hoff _
    simp only [run] at hrel
    right
    rcases fin2 i with rfl | rfl
    · rw [service0, rcost, cost_eq] at hpend
      simp only [↓reduceIte] at hpend
      have hnot : ¬ (t / 40 = k ∧ (t % 40 = 1 ∨ t % 40 = 2)) := fun he => by
        rw [(on0 k t).mpr he] at hoff; cases hoff
      have ht : t = 40 * k := by (repeat' split at hpend) <;> omega
      have h0 : t % 40 = 0 := by omega
      simp [IRun.inHandler, run, List.finRange_succ, h0]
    · rw [service1, rcost, cost_eq] at hpend
      have hne : ¬ t = 40 * k := fun he => by rw [(on1 k t).mpr he] at hoff; cases hoff
      exfalso
      simp at hpend
      omega

/-- **The claims hold of the run**: task 0 is done within 3 of its release. -/
theorem task0_bound (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_irq_sound bounded run obeys (k := 0) rfl k

/-- **And the run is not work conserving**: at `40k` task 0's job waits
while CPU 1 runs task 1, which is less urgent. -/
example (k : Nat) : run.on ⟨0, k⟩ (40 * k) = false ∧ run.runs (40 * k) 1 = some ⟨1, k⟩ ∧
    run.service ⟨0, k⟩ (40 * k) < run.cost ⟨0, k⟩ := by
  refine ⟨?_, by simp [run], by rw [service0, rcost, cost_eq]; simp⟩
  cases h : run.on ⟨0, k⟩ (40 * k)
  · rfl
  · have := (on0 k _).mp h; omega

end RlmProofs.Check.GlobalIrqExample
