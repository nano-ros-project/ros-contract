import RlmProofs.Link.Silence
import RlmProofs.Link.SampledExample

/-!
# A route that starts at a silence, on the two-core example (#225 (B), format 20)

`SystemTraceExample`'s system. Stream 0 (from core 0's task to core 1's task,
`dmax` 1) falls silent. Core 1's task records it (`R = 1`, so `κ = 1`), and
core 0's task, a timer with tick gap 2 and no jitter, is the watchdog, with
timeout 5 and no allowance.

On a clock that does not drift, the detection charge is
`1 + 1 + (5 + 0 + 0) + (2 + 0) = 9`. The watchdog's own `R` is 1, so the route
that ends at the watchdog totals 10: certified at 10, exceeded at 9.

On a clock of drift 1/100 and granularity 1, the clock error is
`⌈(5 + 1)·1/99⌉ + 1 = 2`, so the total is 12. Walking on through stream 0 to
core 1 adds `1 + 1`.

The faults are named:
- a stream that does not exist;
- a watchdog with no tick gap;
- a clock whose drift is not below one.
-/

namespace RlmProofs.Link.SilenceExample

open RlmProofs RlmProofs.Check RlmProofs.Link RlmProofs.Link.SystemExample RlmProofs.Link.SampledExample

theorem silence_certified :
    silenceCheck cs ss cc #[] tmax 0 (0, 0) 5 0 0 1 0 [] 10 = .certified 10 := by decide +kernel
theorem silence_exceeds :
    silenceCheck cs ss cc #[] tmax 0 (0, 0) 5 0 0 1 0 [] 9 = .exceeds 10 := by decide +kernel
theorem silence_drift :
    silenceCheck cs ss cc #[] tmax 0 (0, 0) 5 0 1 100 1 [] 12 = .certified 12 := by decide +kernel
theorem silence_walks_on :
    silenceCheck cs ss cc #[] tmax 0 (0, 0) 5 0 0 1 0 [.rel 0] 12 = .certified 12 := by decide +kernel
example : silenceCheck cs ss cc #[] tmax 3 (0, 0) 5 0 0 1 0 [] 10 = .unknownSilence (.noStream 3) := by
  decide +kernel
theorem silence_not_timer :
    silenceCheck cs ss cc #[] tmax 0 (1, 0) 5 0 0 1 0 [] 10 = .unknownSilence (.notTimer (1, 0)) := by
  decide +kernel
example : silenceCheck cs ss cc #[] tmax 0 (0, 0) 5 0 1 1 0 [] 10 = .unknownSilence .badClock := by
  decide +kernel

end RlmProofs.Link.SilenceExample
