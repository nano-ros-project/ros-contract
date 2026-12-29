import RlmProofs.Rta.PoolCarry
import RlmProofs.Rta.Supply.WithCurve

/-!
# A core below a pool, on one of the pool's CPUs (ros-contract #208)

An executor's core runs on CPU `p` of a pool's set, below the pool: it has
the CPU only at the instants the pool and the loads above it leave free
(`busyOn rp p`). Seen from the core, those instants are a source above every
level of the core that holds the CPU at once and without a break, one instant
at a time (`Handler.ofSet`). It is the core's top task, charged not by a
cost and a period but by the curve `carryCharge f R p`: by `pool_carry_cpu`,
the pool and its loads above hold `p` for at most that many instants of any
window, once every job of the pool is done within `R` of its release.

`pool_below`: a run of the core that keeps the executor's rules where the
CPU is its own, and is idle where it is not, is, extended with that top
task, a run that keeps every rule (`ObeysCut`). So the core's own checks
cover it unchanged, with the pool charged as the curve.

What it assumes of the executor: it does not run on `p` while the pool or a
load above holds it (`hidle`), and every level it holds is below the top
task's `ℓ` (`hbelow`) — the pool preempts it at once, including inside a
critical section. A core whose sections are not preemptible by the pool is
not covered.
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta RlmProofs.Rta.Supply

variable {n m : Nat}

/-- The curve that charges a pool's work on CPU `p`, answered at `R`. -/
def carryCurve (f : PoolFacts) (hok : f.ok = true) (R p : Nat) : Curve where
  bound := carryCharge f R p
  mono h := carryCharge_mono hok R p h

/-- The pool, on CPU `p`, as a source above the core. -/
def onCpu (rp : PoolRun m) (p : Nat) : Handler := Handler.ofSet (busyOn rp p)

/-- The core below the pool: `c` with the pool on `p` as its top task, at
level `ℓ`, charged by the curve. -/
def belowCore (c : Core n) (rp : PoolRun m) (f : PoolFacts) (hok : f.ok = true) (R p ℓ : Nat) :
    Core (n + 1) :=
  (extend c (onCpu rp p) ℓ).withCurve (Fin.last n) (carryCurve f hok R p)

/-- **A core below a pool keeps every rule, with the pool as a curve**: a run
`r` of the core on CPU `p` that keeps the executor's rules except where the
pool or a load above holds `p`, and is idle there, is, extended, a run of
`belowCore` that keeps every rule — when every job of the pool is done within
`R` of its release. -/
theorem pool_below {rp : PoolRun m} {f : PoolFacts} (h : Premises rp) (s : Sporadic rp f)
    (hok : f.ok = true) (hok' : ∀ q : Fin f.equal.length, f.equal[q].ok = true) {R : Nat}
    (hR : ∀ j, Done rp j (rp.release j + R)) {p : Nat} (hp : p ∈ rp.cpus)
    {c : Core n} {r : CoreRun n} {U ℓ : Nat}
    (hr : ObeysCutExcept c r U fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCut (belowCore c rp f hok R p ℓ) (extendRun r (onCpu rp p)) U := by
  have hext : ObeysCut (extend c (onCpu rp p) ℓ) (extendRun r (onCpu rp p)) U :=
    extend_obeysCut (hr.congr fun t => (Handler.ofSet_at _ t).symm)
      (fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)) hbelow
  exact hext.withCurve fun _ a Δ N =>
    Nat.le_trans (windowWork_ofSet r _ a Δ N) (pool_carry_cpu h s hok' hR hp a Δ)

/-- **The same with the format 11 check**: the pool answered `bounded` at `R`
by `poolCheck`. -/
theorem pool_below_check {rp : PoolRun m} {f : PoolFacts} (h : Premises rp) (s : Sporadic rp f)
    (hwake : ∀ a L, cnt rp.blocked a L ≤ (3 * (releasedIn rp a L).length + 1) * f.wake)
    {R : Nat} (hcheck : poolCheck f R = true) (hok : f.ok = true) {p : Nat} (hp : p ∈ rp.cpus)
    {c : Core n} {r : CoreRun n} {U ℓ : Nat}
    (hr : ObeysCutExcept c r U fun t => busyOn rp p t = true)
    (hidle : ∀ t, busyOn rp p t = true → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCut (belowCore c rp f hok R p ℓ) (extendRun r (onCpu rp p)) U := by
  have hext : ObeysCut (extend c (onCpu rp p) ℓ) (extendRun r (onCpu rp p)) U :=
    extend_obeysCut (hr.congr fun t => (Handler.ofSet_at _ t).symm)
      (fun t ht => hidle t ((Handler.ofSet_at _ t).mp ht)) hbelow
  exact hext.withCurve fun _ a Δ N =>
    Nat.le_trans (windowWork_ofSet r _ a Δ N) (pool_carry_check h s hwake hcheck hp a Δ)

end RlmProofs.Rta.Pool
