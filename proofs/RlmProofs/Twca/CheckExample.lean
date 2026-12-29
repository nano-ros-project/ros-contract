import RlmProofs.Twca.Check

/-!
# `twcaCheck`'s premises can hold, in a run that misses (#32)

Task 0, the overload source: level 0, cost 1, at least 8 apart, released at
`8k`. Task 1, the claim: a timer, level 1, cost 2, released every 4 at `4j`,
deadline 2. Every other claim job shares its release with an overload job,
runs after it and ends 1 late: 5 misses in any 10, never 2 in a row.

`twcaCheck` certifies `miss { max = 6, in = 10, max_consecutive = 2 }`, and
the run below meets every premise of `twca_check_sound`: the executor's rules
(`Runs`), the claim's periodic releases. So the certified bound is a fact
about this run, which really misses.
-/

namespace RlmProofs.Twca.CheckExample

open RlmProofs.Rta RlmProofs.Check RlmProofs.Keys

def facts : CoreFacts 2 where
  task
    | 0 => ⟨0, 0, 0, 1, 8, 0, none⟩
    | 1 => ⟨1, 0, 1, 2, 4, 0, none⟩
  budgeted _ := some false
  suspends _ := some false
  waits _ := some false
  bursts _ := some false
  locks := some false
  tail := some false
  slot := none

def core : Core 2 where
  task := facts.task
  period_pos := by decide
  threshold_le := by decide
  critical := criticalOf facts
  inherit := inheritOf facts

theorem core_eq : facts.core? = some core := by
  unfold CoreFacts.core?
  rw [dite_eq_left (by decide)]
  rfl

def block : TwcaBlock 2 where
  over m := m == 0
  omega _ := none
  periodic := true
  deadline := 2
  max := 6
  window := 10
  consecutive := 2
  y _ := 1
  s := 1

/-- `dmm(10) = 6`, `dmm(3) = 2`. -/
theorem certified : twcaCheck facts 1 block 10 = .certified 6 2 := by decide +kernel

/-! ## The run -/

/-- Where claim job `j` starts: after the overload job it shares its release
with, when `j` is even. -/
def startOf (j : Nat) : Nat := if j % 2 = 0 then 4 * j + 1 else 4 * j

def run : CoreRun 2 where
  nominal i k := if i = 0 then 8 * k else 4 * k
  release i k := if i = 0 then 8 * k else 4 * k
  cost j := if j.task = 0 then 1 else 2
  runs t :=
    if t % 8 = 0 then some ⟨0, t / 8⟩
    else if t % 8 = 1 ∨ t % 8 = 2 then some ⟨1, 2 * (t / 8)⟩
    else if t % 8 = 4 ∨ t % 8 = 5 then some ⟨1, 2 * (t / 8) + 1⟩
    else none
  elevated _ _ := none

theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem runs0 (k t : Nat) : run.runs t = some ⟨0, k⟩ ↔ t = 8 * k := by
  simp only [run]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem runs1 (j t : Nat) : run.runs t = some ⟨1, j⟩ ↔ startOf j ≤ t ∧ t < startOf j + 2 := by
  simp only [run, startOf]
  (repeat' split) <;> simp [Job.mk.injEq] <;> omega

theorem service0 (k t : Nat) : run.schedule.service ⟨0, k⟩ t = if 8 * k < t then 1 else 0 := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : run.runs t = some ⟨0, k⟩
    · rw [ite_eq_left h]; rw [runs0] at h; split <;> split <;> omega
    · rw [ite_eq_right h]; rw [runs0] at h; split <;> split <;> omega

theorem service1 (j t : Nat) :
    run.schedule.service ⟨1, j⟩ t = if t ≤ startOf j then 0 else if startOf j + 2 ≤ t then 2 else t - startOf j := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : run.runs t = some ⟨1, j⟩
    · rw [ite_eq_left h]; rw [runs1] at h; (repeat' split) <;> omega
    · rw [ite_eq_right h]; rw [runs1] at h; (repeat' split) <;> omega

theorem level (i : Fin 2) : (core.task i).level = i.val := by
  rcases fin2 i with rfl | rfl <;> rfl

theorem pending0 (k t : Nat) : run.pending ⟨0, k⟩ t ↔ t = 8 * k := by
  unfold CoreRun.pending Schedule.completed_by
  rw [service0]
  simp only [CoreRun.schedule, run]
  by_cases h : 8 * k < t <;> simp [h] <;> omega

theorem pending1 (j t : Nat) : run.pending ⟨1, j⟩ t ↔ 4 * j ≤ t ∧ t < startOf j + 2 := by
  unfold CoreRun.pending Schedule.completed_by
  rw [service1]
  simp only [CoreRun.schedule, run]
  have : 4 * j ≤ startOf j ∧ startOf j ≤ 4 * j + 1 := by unfold startOf; split <;> omega
  by_cases h₁ : t ≤ startOf j <;> by_cases h₂ : startOf j + 2 ≤ t <;> simp [h₁, h₂] <;> omega

theorem started0 (k t : Nat) : run.started ⟨0, k⟩ t ↔ 8 * k < t := by
  unfold CoreRun.started
  rw [service0]
  split <;> simp_all

theorem started1 (j t : Nat) : run.started ⟨1, j⟩ t ↔ startOf j < t := by
  unfold CoreRun.started
  rw [service1]
  (repeat' split) <;> simp_all <;> omega

theorem held_eq (j : Job 2) (t : Nat) : held core run j t = (core.task j.task).threshold := by
  unfold held
  simp [run]

theorem obeys : Obeys core run where
  curve_work := curve_work_none fun m => by first | rfl | (rcases fin2 m with rfl | rfl <;> rfl)
  releases i := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      rcases fin2 i with rfl | rfl <;> simp [run, core, facts] <;> omega
  in_order i k := by rcases fin2 i with rfl | rfl <;> simp [run] <;> omega
  cost_le j := by
    rcases j with ⟨i, k⟩
    rcases fin2 i with rfl | rfl <;> simp [run, core, facts]
  only_pending := by
    rintro ⟨i, k⟩ t h
    rcases fin2 i with rfl | rfl
    · rw [runs0] at h; rw [pending0]; omega
    · rw [runs1] at h; rw [pending1]
      have : 4 * k ≤ startOf k := by unfold startOf; split <;> omega
      omega
  never_idle := by
    rintro ⟨i, k⟩ t hp
    rcases fin2 i with rfl | rfl
    · rw [pending0] at hp
      rw [show t = 8 * k from hp, (runs0 k (8 * k)).mpr rfl]
      simp
    · rw [pending1] at hp
      by_cases hs : startOf k ≤ t
      · rw [(runs1 k t).mpr ⟨hs, hp.2⟩]; simp
      · -- before it starts, the overload job runs
        have : t % 8 = 0 := by
          unfold startOf at hs
          by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] at hs hp <;> omega
        simp only [run, this, ↓reduceIte]
        simp
  start := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ t h hns hp
    rw [level, level]
    rcases fin2 i with rfl | rfl
    · simp
    · rcases fin2 i' with rfl | rfl
      · rw [runs1] at h
        rw [started1] at hns
        rw [pending0] at hp
        unfold startOf at h hns
        by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] at h hns <;> omega
      · simp
  preempt := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ t h hs hp
    rw [held_eq]
    rcases fin2 i with rfl | rfl
    · rw [runs0] at h; rw [started0] at hs; omega
    · rcases fin2 i' with rfl | rfl
      · rw [runs1] at h; rw [started1] at hs; rw [pending0] at hp
        unfold startOf at h hs
        by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] at h hs <;> omega
      · simp [core, facts]
  hold := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ t h hne hs hp
    rcases fin2 i with rfl | rfl
    · rw [started0] at hs; rw [pending0] at hp; omega
    · rw [started1] at hs
      rw [pending1] at hp
      rcases fin2 i' with rfl | rfl
      · rw [runs0] at h
        unfold startOf at hs hp
        by_cases hk : k % 2 = 0 <;> simp only [hk, ↓reduceIte] at hs hp <;> omega
      · rw [runs1] at h
        have : k' = k := by
          unfold startOf at h hs hp
          by_cases hk : k % 2 = 0 <;> by_cases hk' : k' % 2 = 0 <;>
            simp only [hk, hk', ↓reduceIte] at h hs hp <;> omega
        exact absurd (by rw [this]) hne
  frozen := frozen_unelevated (fun _ _ => rfl)
  sections := sections_unelevated (fun _ _ => rfl)

theorem in_rank_order (l : Nat) : InRankOrder core run l := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ t h hns hp hl hl' hah
  dsimp only at hl hl'
  rw [level] at hl hl'
  have hi : i = i' := Fin.ext (by omega)
  subst hi
  unfold ahead at hah
  dsimp only at hah
  rcases fin2 i with rfl | rfl
  · rw [runs0] at h
    rw [pending0] at hp
    omega
  · rw [runs1] at h
    rw [started1] at hns
    rw [pending1] at hp
    unfold startOf at h hns hp
    by_cases hk : k % 2 = 0 <;> by_cases hk' : k' % 2 = 0 <;>
      simp only [hk, hk', ↓reduceIte] at h hns hp <;> omega

theorem runs : Runs facts core run where
  rules _ _ _ _ := obeys
  in_order l _ := in_rank_order l
  in_passes l _ ho := by
    have h₁ : noneOn facts.task facts.bursts l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₂ : noneOn facts.task facts.waits l = true := decide_eq_true fun _ _ => Or.inl rfl
    have h₃ : sharedSlotOn facts l = false :=
      decide_eq_false fun ⟨_, _, hne, _, _, hs⟩ => hne (Fin.ext hs)
    simp [orderly, calm, h₁, h₂, h₃] at ho

theorem periodic : Periodic run 1 (core.task 1).period := fun k => by
  simp [run, core, facts]; omega

/-- **The certified bound holds of the run**: at most 6 misses in any 10
claim jobs, at most 2 in any 3. -/
theorem bound : (∀ w, countWin (missO core run 1 2) w 10 ≤ 6) ∧
    ∀ w, countWin (missO core run 1 2) w 3 ≤ 2 := by
  obtain ⟨c, hc, _, hall⟩ := twca_check_sound certified
  rw [core_eq] at hc
  cases Option.some.inj hc
  exact hall run (runs.cut _) (fun _ => periodic) (fun _ _ _ _ hom => by simp [block] at hom)

/-- **And it does miss**: claim job 0 ends at 3, past its deadline 2, and job
1 meets it. -/
example : missO core run 1 2 0 = true ∧ missO core run 1 2 1 = false := by
  constructor
  · simp only [missO, decide_eq_true_eq]
    unfold Schedule.completed_by
    rw [service1]
    simp [run, startOf, CoreRun.schedule]
  · simp only [missO, decide_eq_false_iff_not, Classical.not_not]
    unfold Schedule.completed_by
    rw [service1]
    simp [run, startOf, CoreRun.schedule]

end RlmProofs.Twca.CheckExample
