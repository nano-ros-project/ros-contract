import RlmProofs.Keys.Miss
import RlmProofs.Monitor.MissWindow

/-!
# The miss-window monitor against `Keys.Miss`

`MissWindow.lean` states the monitor over a sequence of judged jobs. Here
the jobs are a path's activations: job `a` is activation `a`, and its
`misses` agrees with `Keys.ActMissed` (`JobsOf`). With the judged
activations exactly `0, …, n - 1`, `Keys.Miss` is `WindowHolds` over the
jobs' misses (`miss_iff_windowHolds`), so the monitor's two theorems carry
over:

* `miss_report_sound`: a window the monitor's flags break means
  `¬ Keys.Miss`, for any start no earlier than the release;
* `miss_silence_proves`: with every start exact, no report means
  `Keys.Miss`.
-/

namespace RlmProofs.Monitor

open RlmProofs RlmProofs.Keys

/-- **The jobs are the path's activations**: activations `0, …, n - 1` are
the judged ones, and job `a`'s `misses` against `L` is `ActMissed`. -/
structure JobsOf (σ : Trace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L h : Nat)
    (jobs : Nat → Job) (n : Nat) : Prop where
  judged : ∀ a, ActJudged σ N P L h a ↔ a < n
  agree : ∀ a, a < n → (ActMissed σ N P outs L h a ↔ (jobs a).misses L = true)

theorem countIn_eq_countWin (p : Nat → Bool) (w K : Nat) : countIn p w K = countWin p w K := rfl

/-- **`Keys.Miss` is the window over the jobs' misses.** -/
theorem miss_iff_windowHolds {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {L h : Nat} {jobs : Nat → Job} {n mx K c : Nat} (J : JobsOf σ N P outs L h jobs n) :
    Miss σ N P outs L mx K c h ↔ WindowHolds (fun a => (jobs a).misses L) mx K c n := by
  classical
  have hwin : ∀ w k, 0 < k → ((∀ j, j < k → ActJudged σ N P L h (w + j)) ↔ w + k ≤ n) := by
    intro w k hk
    constructor
    · intro H
      have := (J.judged _).mp (H (k - 1) (by omega))
      omega
    · intro H j hj
      exact (J.judged _).mpr (by omega)
  have hcount : ∀ w, w + K ≤ n →
      countWin (fun a => decide (ActMissed σ N P outs L h a)) w K =
        countIn (fun a => (jobs a).misses L) w K := by
    intro w hw
    rw [countIn_eq_countWin]
    apply countWin_congr
    intro j hj
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact J.agree _ (by omega)
  constructor
  · rintro ⟨H₁, H₂⟩
    refine ⟨fun w _ hwK => ?_, fun w _ hwc => ?_⟩
    · rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [countIn]
      · rw [← hcount w hwK]
        exact H₁ w ((hwin w K hK).mpr hwK)
    · obtain ⟨j, hj, hm⟩ := H₂ w ((hwin w (c + 1) (Nat.succ_pos _)).mpr hwc)
      refine ⟨j, hj, ?_⟩
      show (jobs (w + j)).misses L = false
      cases hx : (jobs (w + j)).misses L
      · rfl
      · exact absurd ((J.agree _ (by omega)).mpr hx) hm
  · rintro ⟨H₁, H₂⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [countWin]
      · have hwK := (hwin w K hK).mp hw
        rw [hcount w hwK]
        exact H₁ w (by omega) hwK
    · have hwc := (hwin w (c + 1) (Nat.succ_pos _)).mp hw
      obtain ⟨j, hj, hm⟩ := H₂ w (by omega) hwc
      change (jobs (w + j)).misses L = false at hm
      refine ⟨j, hj, fun hx => ?_⟩
      rw [(J.agree _ (by omega)).mp hx] at hm
      exact absurd hm (by decide)

/-- **A reported window is a broken `miss`**, for any start no earlier than
the release. -/
theorem miss_report_sound {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {L h : Nat} {jobs : Nat → Job} {n mx K c : Nat} (J : JobsOf σ N P outs L h jobs n)
    (hstart : ∀ k, (jobs k).release ≤ (jobs k).start)
    (hr : ¬ WindowHolds (fun k => (jobs k).flagged L) mx K c n) :
    ¬ Miss σ N P outs L mx K c h := by
  rw [miss_iff_windowHolds J]
  exact report_sound hstart hr

/-- **Silence proves `miss` when every judged start is exact.** -/
theorem miss_silence_proves {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {L h : Nat} {jobs : Nat → Job} {n mx K c : Nat} (J : JobsOf σ N P outs L h jobs n)
    (hexact : ∀ k, k < n → (jobs k).start = (jobs k).release)
    (hs : WindowHolds (fun k => (jobs k).flagged L) mx K c n) :
    Miss σ N P outs L mx K c h := by
  rw [miss_iff_windowHolds J]
  exact silence_proves_window hexact hs

namespace Example

/-- Activations 0 to 3 of path `"p"`, released every 10; each publishes on
`"o"` 3 after its release except activation 2, which publishes 8 after. -/
def missRun : FTrace where
  events := [⟨.release "n" "p" 0, 0⟩, ⟨.emit "n" "p" 0 "o" 1, 3⟩,
    ⟨.release "n" "p" 1, 10⟩, ⟨.emit "n" "p" 1 "o" 2, 13⟩,
    ⟨.release "n" "p" 2, 20⟩, ⟨.emit "n" "p" 2 "o" 3, 28⟩,
    ⟨.release "n" "p" 3, 30⟩, ⟨.emit "n" "p" 3 "o" 4, 33⟩]
  horizon := 40

/-- **The key decides**: with a deadline of 5, one miss in any 2 and no two
in a row holds; no miss in any 3 does not. -/
theorem missRun_miss :
    Miss missRun.toTrace "n" "p" ["o"] 5 1 2 1 40 ∧ ¬ Miss missRun.toTrace "n" "p" ["o"] 5 0 3 0 40 := by
  rw [← missB_iff, ← missB_iff]
  decide

end Example

end RlmProofs.Monitor
