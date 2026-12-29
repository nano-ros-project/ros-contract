import RlmProofs.Check.GlobalIrqMoves
import RlmProofs.Check.GlobalIrqHeldExample

/-!
# The migration bound derived: a check, and a run (#151, scope note v1.4, B2)

One task (cost 2, every 100) on eight CPUs, each with its own tick (cost 1,
every 10, pinned). `answerIrq` charges a held job all eight ticks, and a claim
of 7 overruns. With moves following events, the task's window holds at most
`evAll = 3` events, so its job is at home on at most 4 CPUs and is charged
four ticks: the claim of 7 is `bounded` (`derived_bounded`).

The run of `GlobalIrqExample`, every job at home on one CPU throughout, has no
moves, so its moves follow events; with both tasks claimed the derived bound
applies and the claims hold (`task0_bound_derived`).
-/

namespace RlmProofs.Check.GlobalIrqMovesExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalIrqExample (facts srcs claims tick run)
open RlmProofs.Check.GlobalIrqHeldExample (aff home obeys_home aff_ok)

def task1 : Fin 1 → GTask := fun _ => ⟨0, 2, 100, 0⟩

def facts8 : GFacts 1 := { cpus := 8, task := task1 }

def ticks8 : List IrqSrc := List.replicate 8 tick

/-- Tick `s` pinned to CPU `s`. -/
def aff8 : Fin ticks8.length → List (Fin facts8.cpus) :=
  fun s => [⟨s.val, by have := s.isLt; simp [ticks8] at this; simp [facts8]; omega⟩]

example : answerIrq facts8 ticks8 (fun _ => some 7) = .irq_exceeds 0 := by decide

theorem derived_bounded :
    answerIrqMoves facts8 ticks8 aff8 (fun _ => none) true (fun _ => some 7) = .answer .bounded := by decide

/-- Without the derivation, the same as `answerIrqHeld`, and no `M` stated. -/
example : answerIrqMoves facts8 ticks8 aff8 (fun _ => none) false (fun _ => some 7) = .irq_exceeds 0 := by
  decide

/-! ## The run -/

theorem claims_bounded_derived :
    answerIrqMoves facts srcs aff (fun _ => none) true claims = .answer .bounded := by decide

/-- **The claims hold of the run**, each job's CPUs bounded by the events. -/
theorem task0_bound_derived (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_irq_moves_sound claims_bounded_derived run obeys_home aff_ok
    (fun _ _ hM => by cases hM)
    (fun _ i idx => ⟨id, fun t _ _ hc => by simp [chg, home] at hc, fun t _ _ _ _ _ hc => by simp [chg, home] at hc⟩)
    (k := 0) rfl k

end RlmProofs.Check.GlobalIrqMovesExample
