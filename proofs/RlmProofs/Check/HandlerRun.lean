import RlmProofs.Check.CoreSound
import RlmProofs.Rta.Supply.AsTask

/-!
# A bounded answer holds on the real handler run (#32)

Facts whose most urgent task is a handler (the tick or an `interrupts[]` row,
stated as `rta-check-format.md` says) are answered by today's checks. When the
facts' core is the executor's core extended with that handler
(`f.core? = some (extend c₀ x ℓ)`: the handler task takes no lock, and the
facts' sections and protocol are the executor's), a `bounded` answer holds of
every run of the executor that is idle exactly while the handler runs, the
handler running at once and without a break (`Rta.Supply.Handler`).

The executor's rules (`ObeysCutExcept`) and its rank order on each orderly
level are asked of the executor's own run and carried over by the bridge
(`extend_obeysCut`, `extend_in_rank_order`). A level that works in passes, or
whose callbacks may burst, keeps its premise on the extended run: nothing here
carries a `Passes` or `RankOrderUnlessBurst` over.
-/

namespace RlmProofs.Check

open RlmProofs.Rta RlmProofs.Rta.Supply

variable {n : Nat}

theorem of_extend_cast {r : CoreRun n} {x : Handler} (o : Origin) (m : Fin n) (k : Nat) :
    o.of (extendRun r x) m.castSucc k = o.of r m k := by
  cases o <;> simp [Origin.of, extendRun]

/-- **`answer`'s `bounded` on the real run**: every job of the executor's task
`m` is done within `R` of the release the claim counts from. -/
theorem handler_run_bounded {f : CoreFacts (n + 1)} {c₀ : Core n} {x : Handler} {ℓ : Nat}
    {m : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f m.castSucc w o R = .bounded) (hcore : f.core? = some (extend c₀ x ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task m).level x.At)
    (hidle : ∀ t, x.At t → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (extend c₀ x ℓ) (extendRun r x) l T (fun _ _ => False) f.slotFn)) :
    ∀ k, r.schedule.completed_by ⟨m, k⟩ (o.of r m k + R) := by
  obtain ⟨c, hc, _, hall⟩ := answer_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hlev : ((extend c₀ x ℓ).task m.castSucc).level = (c₀.task m).level := by simp
  have hrun : RunsCut f (extend c₀ x ℓ) (extendRun r x) ((extend c₀ x ℓ).task m.castSucc).level :=
    ⟨fun _ _ _ _ => by rw [hlev]; exact extend_obeysCut hrules hidle hbelow,
      fun l hl => extend_in_rank_order hidle hbelow (hord l hl), hpass⟩
  intro k
  have := hall (extendRun r x) hrun k
  rw [of_extend_cast] at this
  have hs := service_emb hidle ⟨m, k⟩ (o.of r m k + R)
  show r.cost ⟨m, k⟩ ≤ r.schedule.service ⟨m, k⟩ _
  have e : (⟨m.castSucc, k⟩ : Job (n + 1)) = emb ⟨m, k⟩ := rfl
  unfold Schedule.completed_by at this
  rw [e] at this
  simp only [CoreRun.schedule, extendRun_cost_emb] at this
  rw [← hs]
  exact this

/-- **`answerAllOwnTailRel`'s `bounded` on the handler run**, the check
nano-ros's encoder uses: every callback of the executor's task `m` ends within
`R m` of its release, in the extended run, for every split of its jobs into
callback and tail. The burst and pass premises are asked of the extended run. -/
theorem handler_run_bounded_all {f : CoreFacts (n + 1)} {rel : Fin (n + 1) → Bool}
    {tc : Option (Fin (n + 1) → Nat)} {tl : Option (TailLock (n + 1))} {w : Fin (n + 1) → Found}
    {o : Origin} {R : Fin (n + 1) → Nat} {c₀ : Core n} {x : Handler} {ℓ : Nat} {m : Fin n}
    (ha : answerAllOwnTailRel f rel tc tl w o R m.castSucc = .bounded)
    (hcore : (effectiveTask f tc).core? = some (extend c₀ x ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task m).level x.At)
    (hidle : ∀ t, x.At t → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly (effectiveTask f tc) l = true → InRankOrder c₀ r l)
    (hbursts : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = true →
      RankOrderUnlessBurst (extend c₀ x ℓ) (extendRun r x) (maybeBursts (effectiveTask f tc)) l)
    (hburstPasses : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = false →
      calm (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (extend c₀ x ℓ) (extendRun r x) l T
        (BurstAt (extendRun r x) (maybeBursts (effectiveTask f tc))) (effectiveTask f tc).slotFn))
    (hpass : ∀ l, noneOn (effectiveTask f tc).task (effectiveTask f tc).bursts l = true →
      orderly (effectiveTask f tc) l = false →
      ∀ T, Nonempty (Passes (extend c₀ x ℓ) (extendRun r x) l T (fun _ _ => False)
        (effectiveTask f tc).slotFn))
    (S : TailSplit f (tc.getD fun _ => 0) (extendRun r x)) :
    ∀ k, S.callbackDone ⟨m.castSucc, k⟩ (o.of r m k + R m.castSucc) := by
  obtain ⟨_, c, hc, _, hall⟩ := answerAllOwnTailRel_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hlev : ((extend c₀ x ℓ).task m.castSucc).level = (c₀.task m).level := by simp
  have hrun : RunsCut (effectiveTask f tc) (extend c₀ x ℓ) (extendRun r x)
      ((extend c₀ x ℓ).task m.castSucc).level :=
    ⟨fun _ _ _ _ => by rw [hlev]; exact extend_obeysCut hrules hidle hbelow,
      fun l hl => extend_in_rank_order hidle hbelow (hord l hl), hpass⟩
  intro k
  have := hall (extendRun r x) { toRunsCut := hrun, in_bursts := hbursts, in_burst_passes := hburstPasses } S k
  rwa [of_extend_cast] at this

end RlmProofs.Check
