import RlmProofs.Check.GlobalNp
import RlmProofs.Check.GlobalIrqHeldExample

/-!
# Format 15: a check, and a run (#151, scope note v1.5)

Two tasks on two CPUs (costs 2 and 1, every 100), one tick (cost 1, every 10)
pinned to CPU 0. Task 0 is blocked by sections of task 1 of at most `B_0`.
With no sections a claim of 3 is `bounded` (`no_sections_bounded`); a section
of 1 overruns it (`section_overruns`). At a claim of 6 the default anchors
(each held instant an anchor) overrun it, and with `hold_resumes_on_event` it is
`bounded` (`holds_anchor_overruns`, `resume_on_event_bounded`); at 7 both are.

`GlobalIrqExample`'s run has no sections, so it keeps the rule with sections,
and its claims hold through `answer_np_sound` (`task0_bound_np`).
-/

namespace RlmProofs.Check.GlobalNpExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalIrqExample (facts srcs claims tick run)
open RlmProofs.Check.GlobalIrqHeldExample (aff home obeys_home aff_ok)

def tasks : Fin 2 → GTask := fun k => if k.val = 0 then ⟨0, 2, 100, 0⟩ else ⟨1, 1, 100, 0⟩

def facts2 : GFacts 2 := { cpus := 2, task := tasks }

def ticks : List IrqSrc := [tick]

def aff0 : Fin ticks.length → List (Fin facts2.cpus) := fun _ => [⟨0, by decide⟩]

/-- Task 0's blocking `b`; task 0 claims `R`, task 1 claims 50. -/
def check (holds : Bool) (b R : Nat) : IrqAnswer 2 :=
  answerNp facts2 ticks aff0 (fun _ => none) false holds (fun k => if k.val = 0 then b else 0)
    (fun k => if k.val = 0 then some R else some 50)

theorem no_sections_bounded : check true 0 3 = .answer .bounded := by decide

theorem section_overruns : check true 1 3 = .irq_exceeds 0 := by decide

theorem holds_anchor_overruns : check true 1 6 = .irq_exceeds 0 := by decide

theorem resume_on_event_bounded : check false 1 6 = .answer .bounded := by decide

example : check true 1 7 = .answer .bounded := by decide

/-! ## The run -/

theorem claims_bounded_np :
    answerNp facts srcs aff (fun _ => none) false true (fun _ => 0) claims = .answer .bounded := by decide

/-- **The claims hold of the run with sections counted.** -/
theorem task0_bound_np (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_np_sound claims_bounded_np run (obeys_home.noSections _ _) aff_ok
    (fun _ _ hM => by cases hM) (fun hd => by cases hd) (k := 0) rfl k

end RlmProofs.Check.GlobalNpExample
