import RlmProofs.Check.Retry

/-!
# A retrying client whose arrivals meet the premise (P4e, #35 piece D)

A client with period 10 calls a server with timeout 3 and one retry after a
backoff of 2 (`attempts = 2`, `r = 1`), its retry dispatch lagging by at most 1:
`s = 3 + 2 + 1 = 6`. The first attempt arrives up to 2 after the call's nominal
release (`J = 2`).

Call 0's first attempt arrives at 2 and times out at the client, yet reaches
the server; its retry arrives at 8. Both are jobs (`duplicates`). Call 1's
first attempt is answered, so its retry is never sent: a job of cost 0 at the
nominal 10. Every later call behaves like call 1.

* `arrivals`: the premise holds of this run.
* The attempt tasks' charge in a window of 8 is 3 jobs' worth, below the
  retrying client's curve of 4 (`charge`, `curve`): the per-attempt jitter is
  tighter than the curve's.
* A call that succeeds at its retry ends by `6 + 3 = 9` after the first send,
  within the failure branch's charge `2·3 + 1·(2 + 1) = 9` (`within`).
* A first attempt bounded by 2 from its nominal release, with a reply
  transport of 1, is never timed out for slowness: `2 + 1 ≤ 3` (`in_time`).
-/

namespace RlmProofs.Check.RetryExample

open RlmProofs.Rta RlmProofs.Check

def nominal (k : Nat) : Nat := 10 * k

/-- Attempt `j` of call `k`. -/
def arrive (j k : Nat) : Nat :=
  if k = 0 then (if j = 0 then 2 else 8) else nominal k

theorem arrivals : RetryArrivals 10 2 6 1 nominal arrive where
  apart k := by simp only [nominal]; omega
  not_early j k _ := by
    unfold arrive nominal
    split
    · subst_vars; split <;> omega
    · omega
  late_by j k hj := by
    unfold arrive nominal
    split
    · subst_vars; split <;> omega
    · omega

/-- Both attempts of call 0 reached the server: two jobs. -/
theorem duplicates : arrive 0 0 ≠ arrive 1 0 := by decide

theorem attempt_releases : Releases 10 (2 + 1 * 6) nominal (arrive 1) :=
  arrivals.attempt (Nat.le_refl 1)

theorem charge : sumUpTo 1 (fun j => eta 10 (2 + j * 6) 8) = 3 := by decide

theorem curve : (1 + 1) * eta 10 (2 + 1 * 6) 8 = 4 := by decide

theorem within : 1 * (3 + 2 + 1) + 3 ≤ (1 + 1) * 3 + 1 * (2 + 1) :=
  retry_success_within_charge 3 2 1 1 1 (Nat.le_refl 1)

/-- Call 1's first attempt arrives at its nominal 10, is done by 12 and its
reply is in by 13, before the client's timer at `10 + 3`. -/
theorem in_time : (13 : Nat) ≤ 10 + 3 :=
  first_attempt_in_time (nominal := 10) (done := 12) (R₀ := 2) (L := 1)
    (by decide) (by decide) (by decide) (by decide)

end RlmProofs.Check.RetryExample
