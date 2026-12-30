import RlmProofs.Check.GlobalPi
import RlmProofs.Check.GlobalLockExample

/-!
# Format 17: a check, and a run (#151, scope note v1.7, P2)

`GlobalNpExample`'s two tasks on two CPUs with a tick on CPU 0 (dispatch lag 0),
sharing one priority-inheritance mutex: each job asks for it once.
- With no lock, a claim of 3 for task 0 is `bounded`.
- With one unit of service per hold, task 0 waits behind task 1's hold at most
  once (`DB = 1`). Task 1's lock has no user above task 0, so it never inherits
  above it (`Ilp' = 0`), and no task is above task 0 (`dsr = 0`). So 3 overruns
  and 4 is `bounded` (`pi_overruns`, `pi_bounded`), where format 16's boosted
  FIFO lock with the same hold needs 5 (`GlobalLockExample.lock_bounded`).
- Two units of service need 5.
- `DB` charges one lower hold per request and needs no claim of the lower task,
  so task 0's claim stands with task 1 unclaimed (`lower_needs_no_claim`). Under
  format 16 the boost charge needed that claim (`GlobalLockExample.lower_unclaimed`).

`GlobalIrqExample`'s run takes no lock and has no section, so it keeps the rule
with inheritance, and its claims hold through `answer_pi_sound` (`task0_bound_pi`).
-/

namespace RlmProofs.Check.GlobalPiExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalIrqExample (facts srcs claims run)
open RlmProofs.Check.GlobalIrqHeldExample (aff home obeys_home aff_ok)
open RlmProofs.Check.GlobalNpExample (facts2 ticks aff0)

/-- `nl` locks (0 or 1), each task asking once and served `C` in each hold;
task 0 claims `R`, task 1 claims `c1`. -/
def check (nl C R : Nat) (c1 : Option Nat) : IrqAnswer 2 :=
  answerPi facts2 ticks aff0 (fun _ => none) false (fun _ => 0) nl (fun _ _ => 1) (fun _ _ => C)
    (fun k => if k.val = 0 then some R else c1)

theorem no_lock_bounded : check 0 1 3 (some 50) = .answer .bounded := by decide

theorem pi_overruns : check 1 1 3 (some 50) = .irq_exceeds 0 := by decide

theorem pi_bounded : check 1 1 4 (some 50) = .answer .bounded := by decide

example : check 1 2 4 (some 50) = .irq_exceeds 0 := by decide

example : check 1 2 5 (some 50) = .answer .bounded := by decide

theorem lower_needs_no_claim : check 1 1 4 none = .answer .bounded := by decide

/-! ## The run -/

theorem claims_bounded_pi :
    answerPi facts srcs aff (fun _ => none) false (fun _ => 0) 0 (fun _ _ => 0) (fun _ _ => 0) claims =
      .answer .bounded := by decide

/-- **The claims hold of the run with inheritance counted.** -/
theorem task0_bound_pi (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_pi_sound claims_bounded_pi run (obeys_home.noPi _ _ _) (PiRules.none _ _ _ _ _) aff_ok
    (fun _ _ hM => by cases hM) (fun hd => by cases hd) (k := 0) rfl k

end RlmProofs.Check.GlobalPiExample
