import RlmProofs.Link.RouteChain
import RlmProofs.Link.SystemTraceExample

/-!
# The route check on the two-core example (rlm #30)

`SystemTraceExample`'s system: core 0's task takes `in` from outside and
publishes on a stream whose consumer is core 1's task, which publishes
`out2`. Each claim is `R = 1` and the stream's `dmax` is 1, so the route's
total is 3. The check certifies it against `B = 3`, says it exceeds `B = 2`,
and names what is wrong with a route stated against the stream's direction
or across a stream that does not exist. Then `route_check_sound` gives the
bound on the example's run.
-/

namespace RlmProofs.Link.RouteCheckExample

open RlmProofs RlmProofs.Keys RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Link
open RlmProofs.Link.SystemExample

example : routeCheck cs ss (0, 0) [0] 3 = .certified 3 := by decide +kernel
example : routeCheck cs ss (0, 0) [0] 2 = .exceeds 3 := by decide +kernel
example : routeCheck cs ss (1, 0) [0] 3 = .unknown (.notFrom 0 (1, 0)) := by decide +kernel
example : routeCheck cs ss (0, 0) [5] 3 = .unknown (.noStream 5) := by decide +kernel
example : routeCheck cs ss (0, 0) [] 3 = .certified 1 := by decide +kernel

/-- **Sound on the example's run**: the change taken at 0 shows at `out2` by 3. -/
example : ∃ l : Leg, ∃ a m' t', (σS cs ss sysRun names dlv).Has (.emit l.node l.path a "out2" m') t' ∧
    Reflects (σS cs ss sysRun names dlv) (· = 0) m' ∧ 0 ≤ t' ∧ t' ≤ 3 := by
  refine route_check_sound keeps delivers (ls := [0]) (B := 3) (tot := 3) (by decide +kernel)
    (fun s hs' => ⟨w0, by simp at hs'; subst hs'; rfl⟩) rfl ?_ (· = 0) take0 ⟨0, rfl, .refl⟩
  simp [routeLast, ss, stream, names]

end RlmProofs.Link.RouteCheckExample

/-! ## Chains through a node outside the system (format 10) -/

namespace RlmProofs.Link.RouteChainExample

open RlmProofs.Link RlmProofs.Link.SystemExample

/-- Core 0's task alone, then an external leg of 5, then core 1's task alone:
`1 + 5 + 1 = 7`. -/
def seg0 : Seg := ⟨(0, 0), [], "in", "out"⟩
def seg1 : Seg := ⟨(1, 0), [], "x", "out2"⟩

example : chainCheck cs ss seg0 [(5, seg1)] 7 = .certified 7 := by decide +kernel
example : chainCheck cs ss seg0 [(5, seg1)] 6 = .exceeds 7 := by decide +kernel
/-- A segment at fault is named by its index. -/
example : chainCheck cs ss seg0 [(5, { seg1 with ls := [4] })] 7 = .unknown 1 (.noStream 4) := by
  decide +kernel
/-- One segment and no legs is format 7's route. -/
example : chainCheck cs ss { seg0 with ls := [0] } [] 3 = .certified 3 := by decide +kernel

end RlmProofs.Link.RouteChainExample
