import RlmProofs.Rta.PoolSporadic

/-!
# A pool run that comes from its tasks

Two callbacks of cost 1, period 10, each with a hand-off of 1, run on CPUs 0
and 1. A load at the pool's priority or above, pinned to CPU 1, of cost 1,
period 10 and response bound 1, runs at 0. Callback 0's job runs on CPU 0 in
`[0, 2)`; callback 1's job waits for the load, then runs on CPU 1 in `[1, 3)`.

The run keeps `Premises` and `Sporadic`, so the premises are not vacuous.
The check answers `true` at 5 (demand 4, interference 1, no wake-ups) and
`false` at 4, and `poolCheck_sound` bounds both jobs by 5.
-/

namespace RlmProofs.Rta.Pool.SporadicExample

open RlmProofs.Rta RlmProofs.Rta.Pool

def run : PoolRun 2 where
  cpus := [0, 1]
  slot c t :=
    if c = 0 ∧ t < 2 then .pool 0
    else if c = 1 ∧ t = 0 then .above
    else if c = 1 ∧ 1 ≤ t ∧ t < 3 then .pool 1
    else .other
  release _ := 0
  cost _ := 2
  blocked _ := false

def jf : JobFact := { cost := 1, period := 10, jitter := 0 }
def af : AboveFact := { cpu := 1, cost := 1, period := 10, jitter := 0 }

def facts : PoolFacts := { wake := 0, handoff := 1, jobs := [jf, jf], above := [af], equal := [] }

/-- The check answers `true` at 5. -/
theorem check_five : poolCheck facts 5 = true := by decide

/-- And `false` at 4: the serialised core's bound is 5. -/
theorem check_four : poolCheck facts 4 = false := by decide

theorem slot_above {c t : Nat} (h : run.slot c t = .above) : c = 1 ∧ t = 0 := by
  simp only [run] at h
  by_cases h1 : c = 0 ∧ t < 2
  · simp only [h1] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c = 1 ∧ t = 0
    · exact h2
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : c = 1 ∧ 1 ≤ t ∧ t < 3
      · simp only [h3] at h; cases h
      · simp only [h3] at h; cases h

theorem execAt0 (t : Nat) : execAt run 0 t = if t < 2 then 1 else 0 := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · have : ¬ t + 3 < 2 := by omega
    simp only [this, ↓reduceIte]
    simp [execAt, run, show ¬ t + 1 + 1 + 1 < 3 by omega, show ¬ t + 1 + 1 + 1 < 2 by omega]

theorem execAt1 (t : Nat) : execAt run 1 t = if 1 ≤ t ∧ t < 3 then 1 else 0 := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · have : ¬ (1 ≤ t + 3 ∧ t + 3 < 3) := by omega
    simp only [this, ↓reduceIte]
    simp [execAt, run, show ¬ t + 1 + 1 + 1 < 3 by omega, show ¬ t + 1 + 1 + 1 < 2 by omega]

theorem exec0 (t : Nat) : exec run 0 t = min t 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show exec run 0 t + execAt run 0 t = min (t + 1) 2
    rw [ih, execAt0]
    split <;> omega

theorem exec1 (t : Nat) : exec run 1 t = min (t - 1) 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show exec run 1 t + execAt run 1 t = min (t + 1 - 1) 2
    rw [ih, execAt1]
    split <;> omega

theorem exec_le (j : Fin 2) (t : Nat) : exec run j t ≤ 2 := by
  rcases j with ⟨_ | _ | k, hk⟩
  · exact Nat.le_trans (Nat.le_of_eq (exec0 t)) (Nat.min_le_right _ _)
  · exact Nat.le_trans (Nat.le_of_eq (exec1 t)) (Nat.min_le_right _ _)
  · omega

theorem runs_early (t : Nat) (ht : t < 3) : runsPool run t = true := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · omega

theorem premises : Premises run where
  only_released _ _ _ _ := Nat.zero_le _
  cost_le j t := exec_le j t
  work_conserving t := by
    rintro ⟨j, hj⟩
    have hj : exec run j t < 2 := by
      simp only [pending, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.2
    left
    apply runs_early
    match j, hj with
    | 0, hj => rw [exec0] at hj; omega
    | 1, hj => rw [exec1] at hj; omega

theorem jobs_get (q : Fin facts.jobs.length) : facts.jobs[q] = jf := by
  rcases q with ⟨_ | _ | k, hk⟩
  · rfl
  · rfl
  · simp [facts] at hk; omega

theorem above_get (q : Fin facts.above.length) : facts.above[q] = af := by
  rcases q with ⟨_ | k, hk⟩
  · rfl
  · simp [facts] at hk

theorem releases10 : Releases 10 0 (fun k => 10 * k) (fun k => 10 * k) :=
  ⟨fun k => by omega, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

def a0 : Fin facts.above.length := ⟨0, by decide⟩

theorem eq_a0 (q : Fin facts.above.length) : q = a0 :=
  Fin.ext (by have := q.isLt; simp [facts] at this; simp [a0]; omega)

/-- The load's one job: a cost of 1 for job 0, none for the others. -/
def acost (_ : Fin facts.above.length) (k : Nat) : Nat := if k = 0 then 1 else 0

def own : Owner facts.above.length facts.equal.length := .above a0 0

theorem own_eq {q : Fin facts.above.length} {k : Nat} (h : own = .above q k) : q = a0 ∧ k = 0 := by
  unfold own at h
  cases h
  exact ⟨rfl, rfl⟩

/-- The load's job 0 holds the slot at 0 and nothing else. -/
theorem held_once (q : Fin facts.above.length) (k : Nat) (M : Nat) :
    countTo (fun t => decide (run.slot facts.above[q].cpu t = .above ∧ own = .above q k)) M ≤ 1 :=
  countTo_le_span (m := 1) (fun t t' ht ht' => by
    have := (slot_above (of_decide_eq_true ht).1).2
    have := (slot_above (of_decide_eq_true ht').1).2
    omega) M

def sporadic : Sporadic run facts where
  task j := j.cast rfl
  arrive := arrive_of_releases (fun j => j.cast rfl) (fun _ => 0)
    (fun i j h _ => Fin.ext (congrArg Fin.val h)) (fun _ k => 10 * k) (fun _ k => 10 * k)
    (fun q => by rw [jobs_get]; exact releases10) (fun q => by rw [jobs_get]; decide) (fun _ => rfl)
  cost_le j := by rw [jobs_get]; exact Nat.le_refl _
  cpus_nodup := by decide
  owner _ _ := own
  aRelease _ k := 10 * k
  aArrive q u L M := by rw [above_get]; exact aArrive_of_releases releases10 (by decide) u L M
  aCost := acost
  aCost_le q k := by
    rw [above_get]
    unfold acost
    split <;> decide
  above_cpu c _ t q k h _ := by
    rw [above_get]
    exact (slot_above h).1.symm
  above_released c _ t q k h ho := by
    obtain ⟨_, hk⟩ := own_eq ho
    subst hk
    show 10 * 0 ≤ t
    omega
  above_cost q k M := by
    by_cases hk : k = 0
    · subst hk
      exact held_once q _ M
    · exact Nat.le_trans (countTo_le_span (m := 0) (fun t _ ht _ => by
        have := (of_decide_eq_true ht).2
        exact absurd (own_eq this).2 hk) M) (Nat.zero_le _)
  above_first q k t _ _ hlt := by
    have hq := eq_a0 q
    subst hq
    by_cases hk : k = 0
    · subst hk
      have ht : t = 0 := by
        apply Classical.byContradiction
        intro ht
        have h1 : countTo (fun u => decide (run.slot facts.above[a0].cpu u = .above ∧
            own = .above a0 0)) 1 ≤ countTo (fun u => decide (run.slot facts.above[a0].cpu u =
            .above ∧ own = .above a0 0)) t := sumTo_mono _ (by omega)
        have h2 : countTo (fun u => decide (run.slot facts.above[a0].cpu u = .above ∧
            own = .above a0 0)) 1 = 1 := by
          show 0 + (decide (run.slot facts.above[a0].cpu 0 = .above ∧ own = .above a0 0)).toNat = 1
          rw [above_get]
          rfl
        have h3 : acost a0 0 = 1 := rfl
        have : countTo (fun u => decide (run.slot facts.above[a0].cpu u = .above ∧
            own = .above a0 0)) t < acost a0 0 := hlt
        omega
      subst ht
      decide
    · have : acost a0 k = 0 := by simp [acost, hk]
      have hlt : _ < acost a0 k := hlt
      omega
  eNominal _ _ := 0
  eRelease _ _ := 0
  eReleases q := q.elim0
  equal_cpu _ _ _ q _ _ _ := q.elim0
  equal_live _ _ _ q _ _ _ := q.elim0
  equal_cost q _ _ := q.elim0

theorem wakes (a L : Nat) :
    cnt run.blocked a L ≤ (3 * (releasedIn run a L).length + 1) * facts.wake := by
  rw [cnt_none L fun _ _ => rfl]
  exact Nat.zero_le _

/-- The premises hold of a real run, so `poolCheck_sound` is not vacuous: each
job of the pool is done within 5 of its release. -/
theorem sound (j : Fin 2) : Done run j (run.release j + 5) :=
  poolCheck_sound premises sporadic wakes check_five j

end RlmProofs.Rta.Pool.SporadicExample
