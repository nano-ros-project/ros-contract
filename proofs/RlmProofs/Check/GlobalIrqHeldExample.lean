import RlmProofs.Check.GlobalIrqHeld
import RlmProofs.Check.GlobalIrqExample

/-!
# The held charge by the CPUs visited: a check, and a run (#151, scope note v1.3)

The cluster of `GlobalIrqExample`: two tasks every 40 on two CPUs. With a
tick on each CPU (cost 1, every 10, each pinned to its CPU) and the shared
line, `answerIrq` charges a held job both ticks and the line, so claims of 5
are not shown. A claim that states `M = 0` (its job stays on one CPU) is
charged one tick and the line, and claims of 5 pass (`ticks_bounded`); `M = 1`
charges both ticks again, and they are not shown (`ticks_m1`). With no
`M` stated the check answers as `answerIrq` (`answerIrqHeld_none`).

The run of `GlobalIrqExample` holds task 0's job only on CPU 0, its home, so
it keeps the narrow rule (`obeys_home`), with the line's handler on CPU 0
inside its affinity; task 0's job is at home on one CPU, and the claims hold
(`task0_bound_home`).
-/

namespace RlmProofs.Check.GlobalIrqHeldExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalExample (fin2)
open RlmProofs.Check.GlobalIrqExample (facts tasks line srcs claims tick run obeys on0 on1 service0
  service1 rcost cost_eq)

/-- The ticks pinned to CPUs 0 and 1, the line on both. -/
def affT : Fin [tick, tick, line].length → List (Fin 2)
  | 0 => [0]
  | 1 => [1]
  | 2 => [0, 1]

theorem ticks_bounded :
    answerIrqHeld facts [tick, tick, line] affT (fun _ => some 0) (fun _ => some 5) = .answer .bounded := by
  decide

example : answerIrq facts [tick, tick, line] (fun _ => some 5) = .answer (.not_shown 0) := by decide

theorem ticks_m1 :
    answerIrqHeld facts [tick, tick, line] affT (fun _ => some 1) (fun _ => some 5) =
      .answer (.not_shown 0) := by
  decide

/-! ## The run -/

/-- The line on both CPUs. -/
def aff : Fin srcs.length → List (Fin facts.cpus) := fun _ => [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Task 0's jobs are at home on CPU 0, task 1's on CPU 1. -/
def home (j : Job 2) (_ : Nat) : Option (Fin facts.cpus) :=
  if j.task = 0 then some ⟨0, by decide⟩ else some ⟨1, by decide⟩

/-- **The run keeps the narrow rule**: task 0's job is held only on CPU 0. -/
theorem obeys_home : ObeysIrqBy facts.lag facts.task srcs run (run.heldOn home) :=
  { toBasic := obeys.toBasic, handler_free := obeys.handler_free, nonreentrant := obeys.nonreentrant,
    src_releases := obeys.src_releases, src_live := obeys.src_live, src_cost := obeys.src_cost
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
        simp [IRun.heldOn, home, run, h0]
        rfl
      · rw [service1, rcost, cost_eq] at hpend
        have hne : ¬ t = 40 * k := fun he => by rw [(on1 k t).mpr he] at hoff; cases hoff
        exfalso
        simp at hpend
        omega }

theorem aff_ok : AffOk run aff := fun t c s _ => by
  rcases fin2 c with rfl | rfl <;> simp only [aff] <;>
    first | exact List.mem_cons_self .. | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem claims_bounded_home :
    answerIrqHeld facts srcs aff (fun _ => some 0) claims = .answer .bounded := by decide

/-- **The claims hold of the run**, each job charged as at home on one CPU. -/
theorem task0_bound_home (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_irq_held_sound claims_bounded_home run obeys_home aff_ok
    (fun i M hM idx => by
      cases hM
      rcases fin2 i with rfl | rfl
      · exact ⟨[⟨0, by decide⟩], by decide, by decide, fun e _ c hc => by
          simp only [home] at hc; simp at hc; subst hc; simp⟩
      · exact ⟨[⟨1, by decide⟩], by decide, by decide, fun e _ c hc => by
          simp only [home] at hc; simp at hc; subst hc; simp⟩)
    (k := 0) rfl k

end RlmProofs.Check.GlobalIrqHeldExample
