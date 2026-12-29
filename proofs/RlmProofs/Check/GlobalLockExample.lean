import RlmProofs.Check.GlobalLock
import RlmProofs.Check.GlobalNpExample

/-!
# Format 16: a check, and a run (#151, scope note v1.6, P1)

`GlobalNpExample`'s two tasks on two CPUs with a tick on CPU 0, sharing one FIFO
suspension lock: each job asks for it once. With no lock, a claim of 3 for task
0 is `bounded`. With a hold of 1 it waits behind task 1 once (`S = 1`) and may be
blocked by task 1's boosted hold (`P = η_1(R_0 + R_1 − 1)`): 3 overruns and 5 is
`bounded` (`lock_overruns`, `lock_bounded`). A hold of 2 needs 7. If task 1,
which takes the lock, has no claim, task 0's claim is refused, naming it
(`lower_unclaimed`).

`GlobalIrqExample`'s run takes no lock and has no section, so it keeps the rule
with locks, and its claims hold through `answer_lock_sound` (`task0_bound_lock`).
-/

namespace RlmProofs.Check.GlobalLockExample

open RlmProofs.Rta RlmProofs.Rta.Global RlmProofs.Check.Global
open RlmProofs.Check.GlobalIrqExample (facts srcs claims run)
open RlmProofs.Check.GlobalIrqHeldExample (aff home obeys_home aff_ok)
open RlmProofs.Check.GlobalNpExample (facts2 ticks aff0)

/-- `nl` locks (0 or 1), each task asking once with hold `L`; task 0 claims
`R`, task 1 claims `c1`. -/
def check (nl L R : Nat) (c1 : Option Nat) : IrqAnswer 2 :=
  answerLock facts2 ticks aff0 (fun _ => none) false (fun _ => 0) nl (fun _ _ => 1) (fun _ => L)
    (fun k => if k.val = 0 then some R else c1)

theorem no_lock_bounded : check 0 1 3 (some 50) = .answer .bounded := by decide

theorem lock_overruns : check 1 1 3 (some 50) = .irq_exceeds 0 := by decide

theorem lock_bounded : check 1 1 5 (some 50) = .answer .bounded := by decide

example : check 1 2 6 (some 5) = .irq_exceeds 0 := by decide

example : check 1 2 7 (some 5) = .answer .bounded := by decide

theorem lower_unclaimed : check 1 1 5 none = .answer (.unclaimed 1 0) := by decide

/-! ## The run -/

theorem claims_bounded_lock :
    answerLock facts srcs aff (fun _ => none) false (fun _ => 0) 0 (fun _ _ => 0) (fun _ => 0) claims =
      .answer .bounded := by decide

/-- **The claims hold of the run with locks counted.** -/
theorem task0_bound_lock (k : Nat) : run.cost ⟨0, k⟩ ≤ run.service ⟨0, k⟩ (run.release 0 k + 3) :=
  answer_lock_sound claims_bounded_lock run (obeys_home.noLocks _ _) (LockRules.none _ _ _ _) aff_ok
    (fun _ _ hM => by cases hM) (fun hd => by cases hd) (k := 0) rfl k

end RlmProofs.Check.GlobalLockExample
