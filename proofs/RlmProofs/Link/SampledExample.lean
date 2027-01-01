import RlmProofs.Link.SampledCheck
import RlmProofs.Link.SystemTraceExample

/-!
# A route with a sampled hop, on the two-core example (#225 (A), format 19)

`SystemTraceExample`'s system: core 0's task (period 2, `R = 1`, releases
stated) publishes on stream 0 to core 1's task, released by it.
- **Cache stream 0** runs back from core 1's task into a cache read by core 0's
  task, with best 0 and delay 1.
- Core 0's task is the reader: a timer with tick gap `Tmax = 2`, the clock not
  drifting.
- Arrivals are in order: `J_p + R_p + dmax = 0 + 1 + 1 ≤ P_p + best + dmin = 2 + 0 + 1`.

The route `(0, 0) → stream 0 → (1, 0) → cache 0 → (0, 0)` is charged
`1 + 1` (the first task and its stream), then `1 + 1 + 2 + 0` (the cache hop:
the producer's `R`, `dmax`, `Tmax`, the reader's `J`), then `1` (the reader's
`R`): 7.

The check certifies 7, says 6 is exceeded, and names:
- a cache that does not exist;
- a cache stated from the wrong task;
- a reader with no tick gap;
- a cache whose arrivals are not shown in order (`dmax` 3: `0 + 1 + 3 > 3`).

A route with no cache hop answers as a format 7 route does.

**Curve hops** (ros-contract #237). Curve hop 0 runs from core 1's task back
to core 0's, whose releases are stated, with `dmax` 2. The route
`(0, 0) → stream 0 → (1, 0) → curve 0 → (0, 0)` is charged `1 + 1`, then
`1 + 2` (the producer's `R` and the hop's `dmax`, no wait term), then `1`: 6.
The check names a curve hop into a task whose releases are not stated (curve
hop 1, into core 1's task), a curve hop stated from the wrong task, one that
does not exist, and a cache hop after a curve hop.
-/

namespace RlmProofs.Link.SampledExample

open RlmProofs RlmProofs.Check RlmProofs.Link RlmProofs.Link.SystemExample

def cacheS : StreamFacts := ⟨(0, 0), (1, 0), 0, 1, 1⟩
def cc : Array StreamFacts := #[cacheS]
def tmax : STask → Option Nat := fun g => if g = (0, 0) then some 2 else none

theorem sampled_certified : sampledCheck cs ss cc #[] tmax (0, 0) [.rel 0, .cache 0] 7 = .certified 7 := by
  decide +kernel
theorem sampled_exceeds : sampledCheck cs ss cc #[] tmax (0, 0) [.rel 0, .cache 0] 6 = .exceeds 7 := by
  decide +kernel
example : sampledCheck cs ss cc #[] tmax (0, 0) [.rel 0, .cache 3] 7 = .unknown (.noCache 3) := by
  decide +kernel
example : sampledCheck cs ss cc #[] tmax (0, 0) [.cache 0] 7 = .unknown (.cacheNotFrom 0 (0, 0)) := by
  decide +kernel
theorem sampled_not_timer :
    sampledCheck cs ss cc #[] (fun _ => none) (0, 0) [.rel 0, .cache 0] 7 = .unknown (.notTimer (0, 0)) := by
  decide +kernel
theorem sampled_out_of_order :
    sampledCheck cs ss #[{ cacheS with dmax := 3 }] #[] tmax (0, 0) [.rel 0, .cache 0] 9 =
      .unknown (.outOfOrder 0) := by
  decide +kernel
/-- No cache hop: the format 7 route's total. -/
example : sampledCheck cs ss cc #[] tmax (0, 0) [.rel 0] 3 = .certified 3 := by decide +kernel
/-- With format 18's entry: stream 0 into the relay, then the cache back:
`1 + (1 + 1 + 2 + 0 + 1) = 6`. -/
theorem sampled_entry_certified :
    sampledEntryCheck cs ss cc #[] tmax 0 (1, 0) [.cache 0] 6 = .certified 6 := by decide +kernel

def kc : Array CurveFacts := #[⟨(0, 0), (1, 0), 2⟩, ⟨(1, 0), (0, 0), 2⟩]

theorem curve_certified : sampledCheck cs ss cc kc tmax (0, 0) [.rel 0, .curve 0] 6 = .certified 6 := by
  decide +kernel
theorem curve_exceeds : sampledCheck cs ss cc kc tmax (0, 0) [.rel 0, .curve 0] 5 = .exceeds 6 := by
  decide +kernel
theorem curve_not_stated :
    sampledCheck cs ss cc kc tmax (0, 0) [.curve 1] 9 = .unknown (.notStated (1, 0)) := by
  decide +kernel
example : sampledCheck cs ss cc kc tmax (0, 0) [.curve 0] 9 = .unknown (.curveNotFrom 0 (0, 0)) := by
  decide +kernel
example : sampledCheck cs ss cc kc tmax (0, 0) [.curve 5] 9 = .unknown (.noCurve 5) := by
  decide +kernel
theorem curve_then_cache :
    sampledCheck cs ss cc kc tmax (0, 0) [.rel 0, .curve 0, .rel 0, .cache 0] 99 =
      .unknown (.cacheAfterCurve 0) := by
  decide +kernel

end RlmProofs.Link.SampledExample
