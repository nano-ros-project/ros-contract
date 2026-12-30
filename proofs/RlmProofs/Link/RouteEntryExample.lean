import RlmProofs.Link.RouteEntry
import RlmProofs.Link.RouteCheckExample

/-!
# A route with an entry, on the two-core example (#223, format 18)

`SystemTraceExample`'s system: core 0's task (the `talker`) publishes on
stream 0, whose consumer is core 1's task (the `relay`), which publishes
`out2`. As a format 7 route, the relay alone is bounded from an outside take,
and it has none: it is released by its stream only. With stream 0 as its
**entry**, the route is bounded from the talker's publication. The total is the
stream's `dmax` 1 plus the relay's `R` 1, so 2.

The check certifies 2, says it exceeds 1, and names an entry that does not
exist, an entry that is not into the first task, and a fault in the route
behind the entry. A chain with an entry adds the entry's `dmax` to the chain's
total. Then `route_entry_sound` gives the bound on the example's run: the
talker's first publication, at 1, shows on `out2` by 3.
-/

namespace RlmProofs.Link.RouteEntryExample

open RlmProofs RlmProofs.Keys RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Link
open RlmProofs.Link.SystemExample RlmProofs.Link.RouteChainExample

theorem entry_certified : routeEntryCheck cs ss 0 (1, 0) [] 2 = .certified 2 := by decide +kernel
theorem entry_exceeds : routeEntryCheck cs ss 0 (1, 0) [] 1 = .exceeds 2 := by decide +kernel
example : routeEntryCheck cs ss 5 (1, 0) [] 2 = .unknown (.noStream 5) := by decide +kernel
/-- Stream 0 is into the relay, not the talker. -/
theorem entry_not_into : routeEntryCheck cs ss 0 (0, 0) [] 2 = .unknown (.notInto 0 (0, 0)) := by
  decide +kernel
example : routeEntryCheck cs ss 0 (1, 0) [4] 2 = .unknown (.route (.noStream 4)) := by decide +kernel

/-- A chain: the relay's segment, an external leg of 5, the relay's segment
again; with the entry, `1 + (1 + 5 + 1) = 8`. -/
theorem chain_entry_certified : chainEntryCheck cs ss 0 seg1 [(5, seg1)] 8 = .certified 8 := by
  decide +kernel
example : chainEntryCheck cs ss 0 seg1 [(5, seg1)] 7 = .exceeds 8 := by decide +kernel
example : chainEntryCheck cs ss 0 seg0 [(5, seg1)] 8 = .unknownEntry (.notInto 0 (0, 0)) := by
  decide +kernel

/-- The talker's first publication on stream 0, at 1. -/
theorem emit0 : (σS cs ss sysRun names dlv).Has (.emit (names.node stream.producer)
    (names.path stream.producer) 0 (names.sout 0) (names.msg (0, 0) 0 "out")) 1 := by
  have h : Dlv ss dlv 0 stream w0 := ⟨rfl, rfl⟩
  have he := emitT_stream delivers h 0
  refine sys_has_emit.mpr ⟨(0, 0), valid_iff.mpr (Or.inl rfl), rfl, rfl, by simp [names], rfl, ?_,
    Or.inl ⟨(0, stream, w0, 0), h, rfl, rfl, rfl⟩⟩
  exact he.symm

/-- **Sound on the example's run**: the talker's publication at 1 shows on
`out2` by `1 + 2`. -/
theorem relay_bound_entry : ∃ a m' t', (σS cs ss sysRun names dlv).Has (.emit "relay" "cb" a "out2" m') t' ∧
    Reflects (σS cs ss sysRun names dlv) (· = names.msg (0, 0) 0 "out") m' ∧ 1 ≤ t' ∧ t' ≤ 3 :=
  route_entry_sound keeps delivers entry_certified (st := stream) rfl ⟨w0, rfl⟩
    (fun _ hs => by cases hs) (fin := "out2") (by simp [routeLast, names]) _ emit0 ⟨_, rfl, .refl⟩

end RlmProofs.Link.RouteEntryExample
