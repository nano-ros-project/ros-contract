import RlmProofs.Twca.FixedPriority
import RlmProofs.Monitor.MissKey

/-!
# TWCA against `Keys.Miss` (stage 3 of #35)

A deadline miss model `dmm` bounds the misses among any `K` consecutive jobs.
When the jobs are a path's activations, and a job misses exactly when its
activation misses (`ActMissed`), `miss { max = mx, in = K,
max_consecutive = c }` holds as soon as `dmm K ≤ mx` and `dmm (c + 1) ≤ c`
(`miss_of_dmm`). `miss_of_dmm_fp` takes `dmm` from `Twca.dmm_fp`.

The agreement between a job of the core and an activation of the path is a
premise, as `Monitor.JobsOf`'s is: the link from `CoreRun` to `Trace` is
not made here.
-/

namespace RlmProofs.Twca

open RlmProofs RlmProofs.Keys RlmProofs.Rta

/-- If fewer than `K` of `K` consecutive jobs are marked, one is not. -/
theorem exists_unmarked {p : Nat → Bool} {w : Nat} :
    ∀ K, countWin p w K < K → ∃ j, j < K ∧ p (w + j) = false
  | 0, h => absurd h (Nat.lt_irrefl _)
  | K + 1, h => by
    rw [countWin_succ] at h
    cases hp : p (w + K)
    · exact ⟨K, by omega, hp⟩
    · simp only [hp, ↓reduceIte] at h
      obtain ⟨j, hj, hpj⟩ := exists_unmarked (p := p) (w := w) K (by omega)
      exact ⟨j, by omega, hpj⟩

/-- **`miss` from a deadline miss model.** Activations `0, …, n₀ - 1` are
the judged ones, and activation `a` misses exactly when job `a` does. If
`dmm` bounds the misses of any `K` consecutive jobs, `dmm K ≤ mx` and
`dmm (c + 1) ≤ c` give `Keys.Miss`. -/
theorem miss_of_dmm {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName}
    {L h : Nat} {missJ : Nat → Bool} {n₀ : Nat} {dmm : Nat → Nat} {mx K c : Nat}
    (hjudged : ∀ a, ActJudged σ N P L h a ↔ a < n₀)
    (hagree : ∀ a, a < n₀ → (ActMissed σ N P outs L h a ↔ missJ a = true))
    (hdmm : ∀ w K', countWin missJ w K' ≤ dmm K') (hmx : dmm K ≤ mx) (hc : dmm (c + 1) ≤ c) :
    Miss σ N P outs L mx K c h := by
  classical
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have heq : countWin (fun a => decide (ActMissed σ N P outs L h a)) w K = countWin missJ w K :=
      countWin_congr fun j hj => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact hagree _ ((hjudged _).mp (hw j hj))
    rw [heq]
    exact Nat.le_trans (hdmm w K) hmx
  · obtain ⟨j, hj, hf⟩ := exists_unmarked (p := missJ) (w := w) (c + 1)
      (Nat.lt_of_le_of_lt (Nat.le_trans (hdmm w (c + 1)) hc) (Nat.lt_succ_self c))
    refine ⟨j, hj, fun hm => ?_⟩
    rw [(hagree _ ((hjudged _).mp (hw j hj))).mp hm] at hf
    exact absurd hf (by decide)

/-- **TWCA on a fixed-priority level gives `miss`.** With the jobs of task
`i` as the path's activations (a job misses `D` exactly when its activation
misses), `Keys.Miss` holds when `dmm_fp`'s bound for `K` is at most `mx` and
for `c + 1` at most `c`. -/
theorem miss_of_fp {n : Nat} {cr : Core n} {r : CoreRun n} {i : Fin n}
    (hO : ObeysCut cr r (cr.task i).level) (ho : InRankOrder cr r (cr.task i).level)
    {over : Fin n → Bool} {D Lmax : Nat} (hE : WindowsEnd cr r i Lmax)
    (hover : ∀ m, over m = true → (cr.task m).level ≤ (cr.task i).level) {Ω : Nat → Nat → Nat}
    (hΩ : ∀ w K j, 0 < K → j < n →
      sumUp (fun v => comb cr r over i Lmax v j) (win cr r i w)
        (win cr r i (w + K - 1) + 1 - win cr r i w) ≤ Ω j K)
    {y : Nat → Nat} {s : Nat} (hD : DualCert (UnschedO cr over i D) n y s)
    {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName} {L h n₀ mx K c : Nat}
    (hjudged : ∀ a, ActJudged σ N P L h a ↔ a < n₀)
    (hagree : ∀ a, a < n₀ → (ActMissed σ N P outs L h a ↔ missO cr r i D a = true))
    (hmx : eta (cr.task i).period (cr.task i).jitter Lmax * (sumUp (fun j => y j * Ω j K) 0 n / s) ≤ mx)
    (hc : eta (cr.task i).period (cr.task i).jitter Lmax * (sumUp (fun j => y j * Ω j (c + 1)) 0 n / s) ≤ c) :
    Miss σ N P outs L mx K c h :=
  miss_of_dmm (dmm := fun K' => eta (cr.task i).period (cr.task i).jitter Lmax *
      (sumUp (fun j => y j * Ω j K') 0 n / s))
    hjudged hagree (fun w K' => dmm_fp hO ho hE hover hΩ hD w K') hmx hc

namespace Example

/-- `Monitor.MissKey`'s run: four activations, the third late. Jobs that miss
exactly there agree with it, and miss at most once in any window. -/
theorem missRun_judged (a : Nat) :
    ActJudged Monitor.Example.missRun.toTrace "n" "p" 5 40 a ↔ a < 4 := by
  rw [← actJudgedB_iff]
  simp only [actJudgedB, releases, Monitor.Example.missRun, List.filterMap]
  by_cases h0 : a = 0 <;> by_cases h1 : a = 1 <;> by_cases h2 : a = 2 <;> by_cases h3 : a = 3 <;>
    simp_all <;> omega

theorem missRun_agree (a : Nat) (ha : a < 4) :
    ActMissed Monitor.Example.missRun.toTrace "n" "p" ["o"] 5 40 a ↔ (a == 2) = true := by
  rw [← actMissedB_iff]
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **Not vacuous**: `miss_of_dmm` gives `miss { max = 1, in = 2,
max_consecutive = 1 }` on the run from a miss model of one per window. -/
example : Miss Monitor.Example.missRun.toTrace "n" "p" ["o"] 5 1 2 1 40 :=
  miss_of_dmm (missJ := fun a => a == 2) (dmm := fun _ => 1) missRun_judged missRun_agree
    (fun w K => by
      have := Twca.Example.countWin_eq 2 w K
      rw [this]; split <;> omega)
    (Nat.le_refl _) (Nat.le_refl _)

end Example

end RlmProofs.Twca
