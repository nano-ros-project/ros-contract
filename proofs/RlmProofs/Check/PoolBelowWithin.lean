import RlmProofs.Check.PoolBelow
import RlmProofs.Rta.PoolBelowWithin

/-!
# A bounded answer below a pool, charged callback by callback (ros-contract #208)

`pool_below_bounded_curve`: `pool_below_bounded` for facts whose top task is
charged by any curve that bounds the pool's hold of the CPU, and
`pool_below_bounded_within` for `carryWithin`, the charge format 14 takes for
a callback of burst 1 (`withinOk`).
-/

namespace RlmProofs.Check

open RlmProofs.Rta RlmProofs.Rta.Supply RlmProofs.Rta.Pool

variable {n m : Nat}

/-- `withTop`'s core, for any curve. -/
theorem withTop_belowCoreBy (f : CoreFacts n) {c₀ : Core n} (hc : f.core? = some c₀)
    (rp : PoolRun m) (I : Curve) (p ℓ : Nat) :
    (f.withTop ℓ I).core? = some (belowCoreBy c₀ rp I p ℓ) :=
  withTop_core f hc _ ℓ I

/-- **`answer`'s `bounded` below a pool, for any curve that bounds the pool's
hold of `p`.** -/
theorem pool_below_bounded_curve {f : CoreFacts (n + 1)} {rp : PoolRun m} {p : Nat} {I : Curve}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c₀ : Core n} {ℓ : Nat} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f i.castSucc w o R = .bounded)
    (hcore : f.core? = some (belowCoreBy c₀ rp I p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p)) l T
        (fun _ _ => False) f.slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  obtain ⟨c, hc, _, hall⟩ := answer_sound_core ha
  rw [hcore] at hc
  cases Option.some.inj hc
  have hidle' : ∀ t, (onCpu rp p).At t → r.runs t = none :=
    fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)
  have hlev : ((belowCoreBy c₀ rp I p ℓ).task i.castSucc).level = (c₀.task i).level := by
    simp [belowCoreBy]
  have hrun : RunsCut f (belowCoreBy c₀ rp I p ℓ) (extendRun r (onCpu rp p))
      ((belowCoreBy c₀ rp I p ℓ).task i.castSucc).level :=
    ⟨fun _ _ _ _ => by rw [hlev]; exact pool_below_curve hI hrules hidle hbelow,
      fun l hl => extend_in_rank_order hidle' hbelow (hord l hl), hpass⟩
  intro k
  have := hall (extendRun r (onCpu rp p)) hrun k
  rw [of_extend_cast] at this
  have hs := service_emb hidle' ⟨i, k⟩ (o.of r i k + R)
  show r.cost ⟨i, k⟩ ≤ r.schedule.service ⟨i, k⟩ _
  have e : (⟨i.castSucc, k⟩ : Job (n + 1)) = emb ⟨i, k⟩ := rfl
  unfold Schedule.completed_by at this
  rw [e] at this
  simp only [CoreRun.schedule, extendRun_cost_emb] at this
  rw [← hs]
  exact this

/-- **`answer`'s `bounded` below a pool charged callback by callback**: the
facts' top task charged by `carryWithin`, from a format 11 answer at `Rp`, each
callback that `withinOk` charges by `within` keeping its period and jitter. -/
theorem pool_below_bounded_within {f : CoreFacts (n + 1)} {rp : PoolRun m} {fp : PoolFacts}
    (hP : Premises rp) (s : Sporadic rp fp)
    (hwake : ∀ a L, cnt rp.blocked a L ≤ (3 * (releasedIn rp a L).length + 1) * fp.wake)
    {Rp : Nat} (hcheck : poolCheck fp Rp = true) (hok : fp.ok = true) {p : Nat} (hp : p ∈ rp.cpus)
    (crs : ∀ q, withinOk fp Rp q = true → CallbackReleases rp s q)
    {c₀ : Core n} {ℓ : Nat} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f i.castSucc w o R = .bounded)
    (hcore : f.core? = some (belowCoreBy c₀ rp (withinCurve fp hok Rp p) p ℓ))
    (r : CoreRun n) (hrules : ObeysCutExcept c₀ r (c₀.task i).level fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none) (hbelow : ∀ j t, ℓ < held c₀ r j t)
    (hord : ∀ l, orderly f l = true → InRankOrder c₀ r l)
    (hpass : ∀ l, noneOn f.task f.bursts l = true → orderly f l = false →
      ∀ T, Nonempty (Passes (belowCoreBy c₀ rp (withinCurve fp hok Rp p) p ℓ)
        (extendRun r (onCpu rp p)) l T (fun _ _ => False) f.slotFn)) :
    ∀ k, r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) :=
  pool_below_bounded_curve (fun a L => pool_carry_within_check hP s hwake hcheck hp crs a L)
    ha hcore r hrules hidle hbelow hord hpass

end RlmProofs.Check
