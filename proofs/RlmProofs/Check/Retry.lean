import RlmProofs.Check.CoreSound

/-!
# A service call with timeout and retry (P4e, #35 piece D)

A client calls a server with `cli.<endpoint>.timeout` `τ` and
`on_timeout.retry {attempts, backoff}` `b`: it sends the request up to
`attempts` times in all, the next one once the timeout has passed and then
the backoff. So there are `r + 1` attempts, `r = attempts - 1`.

**The server callback is stated as `r + 1` tasks, one per attempt**, on the
server's level with equal ranks (so the executor may serve them in any order,
FIFO included, `Check/EqualRanks.lean`), each with the callback's cost, the
client's period `T`, and jitter `J + j · s` for attempt `j`. No new format:
format 5 checks these tasks as it checks any.

**Arrivals, not sends.** A server releases a job when the request ARRIVES.
`J` is the spread of the first attempt's arrival after the call's nominal
release, transport latency and its variation included, and the same spread
holds of every attempt. `s` bounds the gap between two consecutive sends:
`τ + b` when the client sends each retry the moment its timer expires, and
`τ + b + d` when its retry dispatch can lag by `d` (the client callback's own
response or timer latency). Then attempt `j` of call `k` arrives in
`[nominal k, nominal k + J + j · s]` (`RetryArrivals`), so each attempt task
keeps its period and jitter (`RetryArrivals.attempt`). An attempt sent earlier
than that is harmless; a later one breaks the premise.

**Duplicates are charged.** An attempt that timed out at the client but
reached the server still runs, and so does its retry: both are jobs. Only an
attempt the client never sent, because an earlier one was answered, is a job
of cost 0 released at its nominal, which keeps every premise. A retry is
sound only on an idempotent server; that is a premise of the contract
(`call-retry-not-idempotent`), not of this file.

* `retry_demand`: the attempt tasks charge another task at most
  `Σ_j η(T, J + j·s, Δ)·C ≤ (r + 1)·η(T, J + r·s, Δ)·C` in a window, the
  arrival curve of a retrying client.
* `retry_response`: when format 5 bounds each attempt task `j` by `R j` from
  its nominal release, every attempt of call `k` is done by `nominal k + M`,
  for any `M` at least each `R j`: the server's `max_response` under retry,
  measured from the call's nominal release.
* `retry_success_within_charge`: by the definition of the timeout, a call
  that succeeds at attempt `j ≤ r` ends by `j · s + τ` after the first send,
  within the failure branch's charge `attempts · τ + (attempts - 1) · (b + d)`.
  With `d = 0` that charge is the contract's
  `timeout × attempts + backoff × (attempts − 1)` (`route_charge_no_lag`); with
  `d > 0` the route charge must carry `d` per retry.
* `first_attempt_in_time`: with `R₀ + L ≤ τ` (`R₀` the first attempt's bound
  from the nominal release, `L` a stated bound on the reply's transport), a
  first attempt the server answered is never timed out for slowness, so a
  retry happens only on loss.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

/-- **The server's arrivals from one retrying client**: calls at nominal
releases at least `T` apart; attempt `j ≤ r` of call `k` arrives at
`arrive j k`, no earlier than the call's nominal release and at most
`J + j * s` after it. -/
structure RetryArrivals (T J s r : Nat) (nominal : Nat → Nat) (arrive : Nat → Nat → Nat) : Prop where
  apart : ∀ k, nominal k + T ≤ nominal (k + 1)
  not_early : ∀ j k, j ≤ r → nominal k ≤ arrive j k
  late_by : ∀ j k, j ≤ r → arrive j k ≤ nominal k + (J + j * s)

/-- **Each attempt task keeps its period and jitter**: attempt `j`'s arrivals
are releases with period `T` and jitter `J + j * s`. This is rule 6 of the
attempt task, which a run of the split core must meet. -/
theorem RetryArrivals.attempt {T J s r : Nat} {nominal : Nat → Nat} {arrive : Nat → Nat → Nat}
    (h : RetryArrivals T J s r nominal arrive) {j : Nat} (hj : j ≤ r) :
    Releases T (J + j * s) nominal (arrive j) where
  apart := h.apart
  not_early k := h.not_early j k hj
  late_by k := h.late_by j k hj

/-- **An attempt the client never sent** is a job released at its nominal:
it keeps the premise, whatever the spacing. -/
theorem RetryArrivals.unsent {T J s r : Nat} {nominal : Nat → Nat} {arrive : Nat → Nat → Nat}
    (h : RetryArrivals T J s r nominal arrive) {j₀ : Nat} (S : Nat → Bool) :
    RetryArrivals T J s r nominal
      (fun j k => if j = j₀ ∧ S k = false then nominal k else arrive j k) where
  apart := h.apart
  not_early j k hj := by
    split
    · exact Nat.le_refl _
    · exact h.not_early j k hj
  late_by j k hj := by
    split
    · exact Nat.le_add_right _ _
    · exact h.late_by j k hj

/-- More jitter, no fewer jobs. -/
theorem eta_jitter_mono (T Δ : Nat) {J J' : Nat} (h : J ≤ J') : eta T J Δ ≤ eta T J' Δ :=
  Nat.div_le_div_right (by omega)

/-- `Σ_{j ≤ r} g j`. -/
def sumUpTo (r : Nat) (g : Nat → Nat) : Nat := ((List.range (r + 1)).map g).sum

theorem sumUpTo_le {r : Nat} {g : Nat → Nat} {B : Nat} (h : ∀ j, j ≤ r → g j ≤ B) :
    sumUpTo r g ≤ (r + 1) * B := by
  unfold sumUpTo
  induction r with
  | zero => simpa using h 0 (Nat.le_refl _)
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have h₁ := ih fun j hj => h j (Nat.le_succ_of_le hj)
    have h₂ := h (r + 1) (Nat.le_refl _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.add_mul (r + 1) 1 B, Nat.one_mul]
    omega

/-- **What the attempt tasks charge another task in a window of length `Δ`**
(format 5's `demand` of each, `C` the callback's cost): at most `r + 1` times
the last attempt's, the arrival curve `(r + 1) · η(T, J + r·s, Δ) · C`. -/
theorem retry_demand (T J s r C Δ : Nat) :
    sumUpTo r (fun j => eta T (J + j * s) Δ * C) ≤ (r + 1) * (eta T (J + r * s) Δ * C) :=
  sumUpTo_le fun _ hj =>
    Nat.mul_le_mul_right C (eta_jitter_mono T Δ (Nat.add_le_add_left (Nat.mul_le_mul_right s hj) J))

/-- **The server's `max_response` under retry.** The attempt tasks `att j`
(`j ≤ r`) of facts `f`, each bounded by format 5 from its nominal release with
`R j`, on a run whose attempt tasks share the call's nominal releases: every
attempt of call `k` is done by `nominal k + M`, for any `M` at least each
`R j`. The run must keep the rules at the attempts' level (`RunsCut`), which
reads each attempt task's releases (`RetryArrivals.attempt`). -/
theorem retry_response {n r : Nat} {f : CoreFacts n} (att : Fin (r + 1) → Fin n)
    {w : Fin (r + 1) → Found} {R : Fin (r + 1) → Nat} {M : Nat}
    (ha : ∀ j, answer f (att j) (w j) .nominal (R j) = .bounded) (hM : ∀ j, R j ≤ M) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ (run : CoreRun n) (nominal : Nat → Nat),
      (∀ j, RunsCut f c run (c.task (att j)).level) → (∀ j k, run.nominal (att j) k = nominal k) →
      ∀ j k, run.schedule.completed_by ⟨att j, k⟩ (nominal k + M) := by
  obtain ⟨c, hc, hct, -⟩ := answer_sound_core (ha 0)
  refine ⟨c, hc, hct, fun run nominal hrun hnom j k => ?_⟩
  obtain ⟨c', hc', -, hsound⟩ := answer_sound_core (ha j)
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
  have h := hsound run (hrun j) k
  simp only [Origin.of, hnom j k] at h
  exact completed_mono (Nat.add_le_add_left (hM j) _) h

/-- **The success branch is within the failure branch's charge**, by the
definition of the timeout: a reply to attempt `j` is accepted only before
`send_j + τ`, and `send_j` is at most `j · s` after the first send, so a call
that succeeds at attempt `j ≤ r` ends by `j · s + τ` after the first send.
That is within the failure branch's charge
`attempts · τ + (attempts − 1) · (b + d)`, `s = τ + b + d`. No server bound is
needed. -/
theorem retry_success_within_charge (τ b d r j : Nat) (hj : j ≤ r) :
    j * (τ + b + d) + τ ≤ (r + 1) * τ + r * (b + d) := by
  have h := Nat.mul_le_mul_right (τ + b + d) hj
  have e₁ : r * (τ + b + d) = r * τ + r * b + r * d := by rw [Nat.mul_add, Nat.mul_add]
  have e₂ : r * (b + d) = r * b + r * d := Nat.mul_add r b d
  have e₃ : (r + 1) * τ = r * τ + τ := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Retries only on loss**: a first attempt the server answered is never
timed out for slowness when `R₀ + L ≤ τ`, `R₀` format 5's bound of the first
attempt task from the call's nominal release and `L` a stated bound on the
reply's way back. The server is done by `nominal + R₀` (`retry_response`), the
reply reaches the client by `done + L`, and the client sent no earlier than the
nominal release, so the reply is in before `send₀ + τ`. -/
theorem first_attempt_in_time {nominal send₀ done reply R₀ L τ : Nat}
    (hdone : done ≤ nominal + R₀) (hreply : reply ≤ done + L) (hsend : nominal ≤ send₀)
    (h : R₀ + L ≤ τ) : reply ≤ send₀ + τ := by
  omega

/-- **With no dispatch lag the charge is the contract's**,
`timeout × attempts + backoff × (attempts − 1)`, attempts `= r + 1`. -/
theorem route_charge_no_lag (τ b r : Nat) :
    (r + 1) * τ + r * (b + 0) = τ * (r + 1) + b * r := by
  simp only [Nat.add_zero]
  rw [Nat.mul_comm (r + 1) τ, Nat.mul_comm r b]

end RlmProofs.Check
