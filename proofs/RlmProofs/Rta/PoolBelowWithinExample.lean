import RlmProofs.Rta.PoolBelowWithin
import RlmProofs.Rta.PoolBelowExample

/-!
# A core below a pool charged callback by callback, not vacuous

The core and run of `PoolBelowExample`, below the pool of
`PoolSporadicExample`, whose two callbacks (cost 1, hand-off 1, period 10,
burst 1, one job each, released at 0) keep a `Releases 10 0` sequence. Both
are charged by `within`, and the bridge applies (`below_obeys_within`). The
charge is tighter than the demand form: 4 instants of a window of length 7
against 8 (`within_tighter`).
-/

namespace RlmProofs.Rta.Pool.BelowWithinExample

open RlmProofs.Rta RlmProofs.Rta.Supply RlmProofs.Rta.Pool
open RlmProofs.Rta.Pool.SporadicExample (run facts premises sporadic wakes check_five jobs_get releases10)
open RlmProofs.Rta.Pool.BelowExample (core exec_obeys facts_ok busy0)

/-- Each callback's one job is job 0 of a `Releases 10 0` sequence. -/
def releasesOf (q : Fin facts.jobs.length) : CallbackReleases run sporadic q where
  index _ := 0
  nominal k := 10 * k
  release k := 10 * k
  releases := by rw [jobs_get]; exact releases10
  inj i j hi hj _ := by
    have : sporadic.task i = sporadic.task j := hi.trans hj.symm
    exact Fin.ext (congrArg Fin.val this)
  release_eq _ _ := rfl

theorem within_tighter : carryWithin facts 5 0 7 < carryCharge facts 5 0 7 := by decide

/-- **The bridge applies, the pool charged callback by callback.** -/
theorem below_obeys_within :
    ObeysCut (belowCoreBy core run (withinCurve facts facts_ok 5 0) 0 0) (extendRun BelowExample.exec (onCpu run 0)) 1 :=
  pool_below_within_check premises sporadic wakes check_five facts_ok (by decide)
    (fun q _ => releasesOf q) exec_obeys
    (fun t ht => by
      have := (busy0 t).mp ht
      simp only [BelowExample.exec]
      split
      · omega
      · rfl)
    fun j t => by simp [held, BelowExample.exec, core]

end RlmProofs.Rta.Pool.BelowWithinExample
