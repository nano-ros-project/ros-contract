import RlmProofs.Rta.PoolCarryWithin
import RlmProofs.Rta.PoolBelow

/-!
# A core below a pool, charged callback by callback (ros-contract #208)

`pool_below_curve`: the bridge of `PoolBelow.lean` for any curve that bounds
what the pool and its loads above hold the CPU for. `pool_below_within_check`
takes the callback-by-callback charge `carryWithin` (`PoolCarryWithin.lean`).
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta RlmProofs.Rta.Supply

variable {n m : Nat}

/-- The core below the pool on `p`, its top task charged by the curve `I`. -/
def belowCoreBy (c : Core n) (rp : PoolRun m) (I : Curve) (p ℓ : Nat) : Core (n + 1) :=
  (extend c (onCpu rp p) ℓ).withCurve (Fin.last n) I

theorem belowCore_eq (c : Core n) (rp : PoolRun m) (f : PoolFacts) (hok : f.ok = true) (R p ℓ : Nat) :
    belowCore c rp f hok R p ℓ = belowCoreBy c rp (carryCurve f hok R p) p ℓ := rfl

/-- **The bridge, for any curve that bounds the pool's hold of `p`.** -/
theorem pool_below_curve {rp : PoolRun m} {p : Nat} {I : Curve}
    (hI : ∀ a L, cnt (busyOn rp p) a L ≤ I.bound L)
    {c : Core n} {r : CoreRun n} {U ℓ : Nat}
    (hr : ObeysCutExcept c r U fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCut (belowCoreBy c rp I p ℓ) (extendRun r (onCpu rp p)) U := by
  have hext : ObeysCut (extend c (onCpu rp p) ℓ) (extendRun r (onCpu rp p)) U :=
    extend_obeysCut (hr.congr fun t => (Handler.ofSet_at _ t).symm)
      (fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)) hbelow
  exact hext.withCurve fun _ a Δ N => Nat.le_trans (windowWork_ofSet r _ a Δ N) (hI a Δ)

/-- The curve that charges a pool's work on CPU `p` callback by callback. -/
def withinCurve (f : PoolFacts) (hok : f.ok = true) (R p : Nat) : Curve where
  bound := carryWithin f R p
  mono h := carryWithin_mono hok R p h

/-- **A core below a pool keeps every rule, the pool charged callback by
callback**, from a format 11 answer at `R`. -/
theorem pool_below_within_check {rp : PoolRun m} {f : PoolFacts} (h : Premises rp) (s : Sporadic rp f)
    (hwake : ∀ a L, cnt rp.blocked a L ≤ (3 * (releasedIn rp a L).length + 1) * f.wake)
    {R : Nat} (hcheck : poolCheck f R = true) (hok : f.ok = true) {p : Nat} (hp : p ∈ rp.cpus)
    (crs : ∀ q, withinOk f R q = true → CallbackReleases rp s q)
    {c : Core n} {r : CoreRun n} {U ℓ : Nat}
    (hr : ObeysCutExcept c r U fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCut (belowCoreBy c rp (withinCurve f hok R p) p ℓ) (extendRun r (onCpu rp p)) U :=
  pool_below_curve (fun a L => pool_carry_within_check h s hwake hcheck hp crs a L) hr hidle hbelow

end RlmProofs.Rta.Pool
