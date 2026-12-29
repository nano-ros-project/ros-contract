import RlmProofs.Check.SystemJoint

/-!
# A timer and the subscription it feeds, on one level of one core (rlm #206)

Task 0 is a timer (period 10, cost 1, releases stated); task 1 is the
subscription it feeds, at the same level and a later rank, with jitter 3. One
stream links them: best case 1, delivery in `[0, 1]`. The timer's bound reads
the subscription's releases, because they share a level, so the rounds of
format 6 never let the stream hold (`not_held`); assumed to hold, both claims
are bounded and the hop passes, so the joint check passes (`joint_ok`).
-/

namespace RlmProofs.Check.SystemJointExample

open RlmProofs.Rta RlmProofs.Check

def tasks : Fin 2 → Task
  | 0 => ⟨0, 0, 0, 1, 10, 0, none⟩
  | 1 => ⟨0, 1, 0, 1, 10, 3, none⟩

def facts : CoreFacts 2 where
  task := tasks
  budgeted := fun _ => some false
  suspends := fun _ => some false
  waits := fun _ => some false
  bursts := fun _ => some false
  locks := some false
  tail := some false
  slot := some fun i => i.val

def case0 : Case5 where
  n := 2
  f := facts
  tc := none
  tl := none
  all := false
  toCallback := false
  origin := .actual
  claims := #[(0, 2, ⟨1, 2, [1], [2]⟩), (1, 3, ⟨0, 2, [1], [2]⟩)]
  stated := fun m => m == 0

def streams : Array StreamFacts := #[⟨(0, 1), (0, 0), 1, 0, 1⟩]

/-- Format 6's rounds never let the stream hold. -/
theorem not_held : holds (views #[case0]) streams 0 = false := by decide +kernel

/-- The joint check passes. -/
theorem joint_ok : jointOk (views #[case0]) streams = true := by decide +kernel

/-- And the stream is well formed. -/
theorem streams_ok : streamsOk #[case0] streams = true := by decide +kernel

end RlmProofs.Check.SystemJointExample
