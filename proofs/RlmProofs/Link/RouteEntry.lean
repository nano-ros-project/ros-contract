import RlmProofs.Link.RouteChain

/-!
# A route that starts at a publication inside the system (#223, format 18)

A format 7 route, and the first segment of a format 10 chain, is bounded from
its first task's **take of an outside input** (`route_check_sound`,
`chain_check_sound`). A producer's chain usually starts earlier: a node inside
the system publishes the message the first task takes. That first link is a
stream of the system, with a delivery bound of its own, and it was outside the
checked total.

Format 18 names that stream as the route's (or the chain's) **entry**: a stream
`e` whose consumer is the first task. The check adds the stream's `dmax` to
the total and asks what a stream of the route is asked: it exists and holds
(`routeEntryCheck`, `chainEntryCheck`; a fault in the entry is reported as
`EntryWhy`, one in the route behind it as `route`).

**Soundness** (`route_entry_sound`, `chain_entry_sound`): on a run that keeps
the system and delivers its streams as stated, with the entry stream and every
stream of the route delivered, a message the entry stream's producer emits on
the stream's output at `t`, reflecting the change, shows in the stated output
of the route's last task by `t + B`. The take is the stream's
(`stream_delivered`: at most `dmax` after the emit), and from it the route is
bounded as from an outside input, the first task being triggered by its stream
instead (`consumer_triggered`).

As for every stream of a route, the entry stream's delivery in the run is a
premise. With it come `Delivers`' conditions, losslessness included, which the
checker prints as assumed for the entry stream too. A route with an entry has
no outside input: a stream's consumer is released by its stream only
(`Delivers.consumer_no_ext`).

The format number is new, not an optional key of format 7 or 10: a binary that
ignored the key would certify the shorter total against the same bound.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- Why a route with an entry has no answer. -/
inductive EntryWhy where
  /-- No stream has the entry's index. -/
  | noStream (e : Nat)
  /-- The entry stream's consumer is not the route's first task. -/
  | notInto (e : Nat) (g : STask)
  /-- The entry stream does not hold. -/
  | notHeld (e : Nat)
  /-- The route behind the entry has no answer. -/
  | route (why : RouteWhy)
deriving Repr, DecidableEq

/-- A route-with-entry's answer. -/
inductive EntryAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknown (why : EntryWhy)
deriving Repr, DecidableEq

/-- The entry stream `e` into `g`: its `dmax`, or why it is not one. -/
def entryDmax (cs : Array Case5) (ss : Array StreamFacts) (e : Nat) (g : STask) : Except EntryWhy Nat :=
  match ss[e]? with
  | none => .error (.noStream e)
  | some st =>
    if st.consumer ≠ g then .error (.notInto e g)
    else if holds (views cs) ss e = false then .error (.notHeld e)
    else .ok st.dmax

/-- **The route check with an entry**: the entry's `dmax` plus the route's total. -/
def routeEntryCheck (cs : Array Case5) (ss : Array StreamFacts) (e : Nat) (g : STask) (ls : List Nat)
    (B : Nat) : EntryAnswer :=
  match entryDmax cs ss e g with
  | .error w => .unknown w
  | .ok d =>
    match routeSteps cs ss g ls with
    | .error w => .unknown (.route w)
    | .ok (_, _, tot) => if d + tot ≤ B then .certified (d + tot) else .exceeds (d + tot)

variable {cs : Array Case5} {ss : Array StreamFacts} {N : Names} {D : Nat → Option Delivery}

theorem entryDmax_ok {e : Nat} {g : STask} {d : Nat} (h : entryDmax cs ss e g = .ok d) :
    ∃ st, ss[e]? = some st ∧ st.consumer = g ∧ st.dmax = d := by
  unfold entryDmax at h
  split at h
  · cases h
  · next st hst =>
    split at h
    · cases h
    · next hc =>
      split at h
      · cases h
      · exact ⟨st, hst, by simpa using hc, by simpa using h⟩

/-- **From the entry's emit to the first task's take**: an emit of the entry
stream's producer on its output, reflecting the change, is taken by the first
task within `dmax`, and the first task is triggered by that input. -/
theorem entry_take {run : SystemRun cs} (hd : Delivers cs ss run N D) {e : Nat} {st : StreamFacts}
    {w : Delivery} (hdl : Dlv ss D e st w) (New : MsgId → Prop) {a : Nat} {m : MsgId} {t : Nat}
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) a (N.sout e) m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ i t', (σS cs ss run N D).Has (.take (N.node st.consumer) (N.sin e) i m) t' ∧ t ≤ t' ∧
      t' ≤ t + st.dmax := by
  let l : Leg := ⟨N.node st.producer, N.path st.producer, .input [], N.sout e, [], N.sout e, 0⟩
  let l' : Leg := ⟨N.node st.consumer, N.path st.consumer, .input [N.sin e], N.sin e, [], N.sin e, 0⟩
  exact stream_delivered hd hdl New l l' rfl rfl rfl rfl rfl a m t emit new

/-- **A route from its first task's take on input `ep`**, the task triggered by
that input: `system_route_bound` for any input, with the last task named. -/
theorem route_from_input {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {g : STask} {ls : List Nat} {R tot : Nat} {steps : List Step}
    (hw : routeSteps cs ss g ls = .ok (R, steps, tot)) (hD : ∀ s ∈ ls, ∃ w, D s = some w)
    {ep fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss g ls))
    (hin : InputTriggered (σS cs ss run N D) (N.node g) (N.path g) [ep]) (New : MsgId → Prop)
    {i : Nat} {m : MsgId} {t : Nat} (take : (σS cs ss run N D).Has (.take (N.node g) ep i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss g ls)) (N.path (routeLast ss g ls))
        a fin m') t' ∧ Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + tot := by
  have hlast := routeSteps_last ls g R steps tot hw
  obtain ⟨hr, hcost⟩ := routeSteps_ok N D ls g R steps tot ep fin hw hD (by rw [hlast]; exact hfin)
  have hholds := route_holds hk hd New steps g ep R fin hr hin
  have hfirst : (chainOf N ss g ep R steps fin).1.node = N.node g ∧
      (chainOf N ss g ep R steps fin).1.ep = ep := by
    cases steps <;> simp [chainOf, legOf]
  obtain ⟨a, m', t', he, hm', h₁, h₂⟩ :=
    route_output hholds (by rw [hfirst.1, hfirst.2]; exact take) new
  have hout := route_check_sound.lastLeg_out N ss steps g ep R fin
  obtain ⟨hn, hp⟩ := lastLeg_node_path N ss steps g ep R fin
  rw [hout, hn, hp, hlast] at he
  exact ⟨a, m', t', he, hm', h₁, by rw [← hcost]; exact h₂⟩

/-- **From the entry's emit through the route**: the emit at `t` shows on the
last task's output by `t + dmax + tot`. -/
theorem entry_route {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {e : Nat} {st : StreamFacts} {w : Delivery} (hdl : Dlv ss D e st w)
    {ls : List Nat} {R tot : Nat} {steps : List Step}
    (hw : routeSteps cs ss st.consumer ls = .ok (R, steps, tot)) (hD : ∀ s ∈ ls, ∃ w, D s = some w)
    {fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss st.consumer ls)) (New : MsgId → Prop)
    {a : Nat} {m : MsgId} {t : Nat}
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) a (N.sout e) m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a' m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss st.consumer ls))
        (N.path (routeLast ss st.consumer ls)) a' fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + (st.dmax + tot) := by
  obtain ⟨i, u, htk, h₁, h₂⟩ := entry_take hd hdl New emit new
  obtain ⟨a', m', t', he, hm', h₃, h₄⟩ :=
    route_from_input hk hd hw hD hfin (consumer_triggered hd hdl) New htk new
  refine ⟨a', m', t', he, hm', Nat.le_trans h₁ h₃, Nat.le_trans h₄ ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right h₂ tot

/-- **A certified route with an entry is sound.** On a run that keeps the
system and delivers its streams as stated, with the entry stream `e` and every
stream of the route delivered, a message reflecting the change that the entry
stream's producer emits on the stream's output at `t` shows in the output `fin`
of the route's last task by `t + B`. -/
theorem route_entry_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {e : Nat} {g : STask} {ls : List Nat} {B tot : Nat}
    (hc : routeEntryCheck cs ss e g ls B = .certified tot)
    {st : StreamFacts} (hst : ss[e]? = some st) (hDe : ∃ w, D e = some w)
    (hD : ∀ s ∈ ls, ∃ w, D s = some w) {fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss g ls))
    (New : MsgId → Prop) {a : Nat} {m : MsgId} {t : Nat}
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) a (N.sout e) m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a' m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss g ls)) (N.path (routeLast ss g ls))
        a' fin m') t' ∧ Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B := by
  unfold routeEntryCheck at hc
  split at hc
  · cases hc
  · next d hdm =>
    obtain ⟨st', hst', hcons, rfl⟩ := entryDmax_ok hdm
    have hss : st = st' := Option.some.inj (hst.symm.trans hst')
    subst hss
    subst hcons
    split at hc
    · cases hc
    · next R steps tot' hw =>
      split at hc
      · next hle =>
        obtain ⟨w, hw'⟩ := hDe
        obtain ⟨a', m', t', he, hm', h₁, h₂⟩ :=
          entry_route hk hd ⟨hst, hw'⟩ hw hD hfin New emit new
        exact ⟨a', m', t', he, hm', h₁, Nat.le_trans h₂ (Nat.add_le_add_left hle t)⟩
      · cases hc

/-! ## A chain with an entry (format 10 with `entry`) -/

/-- A chain-with-entry's answer: a fault in the entry, or in a segment as
`chainCheck` names it. -/
inductive ChainEntryAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknownEntry (why : EntryWhy)
  | unknown (seg : Nat) (why : RouteWhy)
deriving Repr, DecidableEq

/-- **The chain check with an entry** into the first segment's first task: the
entry's `dmax` plus the chain's total. -/
def chainEntryCheck (cs : Array Case5) (ss : Array StreamFacts) (e : Nat) (s : Seg)
    (rest : List (Nat × Seg)) (B : Nat) : ChainEntryAnswer :=
  match entryDmax cs ss e s.g with
  | .error w => .unknownEntry w
  | .ok d =>
    match chainTot cs ss s rest 0 with
    | .error (k, w) => .unknown k w
    | .ok tot => if d + tot ≤ B then .certified (d + tot) else .exceeds (d + tot)

/-- What the realizer states of a chain with an entry: `ChainNames`, except
that the first segment has no outside input (its first task is the entry
stream's consumer), so its `X` is not read. -/
def ChainEntryNames (σ : Trace) (New : MsgId → Prop) (N : Names) (D : Nat → Option Delivery)
    (ss : Array StreamFacts) : Seg → List (Nat × Seg) → Prop
  | s, [] => s.fin ∈ N.outs (routeLast ss s.g s.ls) ∧ ∀ x ∈ s.ls, ∃ w, D x = some w
  | s, (D', s') :: r => (s.fin ∈ N.outs (routeLast ss s.g s.ls) ∧ ∀ x ∈ s.ls, ∃ w, D x = some w) ∧
      ExtHop σ New (N.node (routeLast ss s.g s.ls)) (N.path (routeLast ss s.g s.ls)) s.fin
        (N.node s'.g) s'.X D' ∧
      ChainNames σ New N D ss s' r

theorem segTot_ok {s : Seg} {tot : Nat} (h : segTot cs ss s = .ok tot) :
    ∃ R steps, routeSteps cs ss s.g s.ls = .ok (R, steps, tot) := by
  unfold segTot at h
  split at h
  · next R steps tot' hw =>
    obtain rfl : tot' = tot := by simpa using h
    exact ⟨R, steps, hw⟩
  · cases h

/-- **A certified chain with an entry is sound.** On a run that keeps the
system and delivers its streams as stated, with the entry stream delivered and
the chain's names and external legs as stated (`ChainEntryNames`), a message
reflecting the change that the entry stream's producer emits on the stream's
output at `t` shows in the last segment's output by `t + B`. -/
theorem chain_entry_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {e : Nat} {s : Seg} {rest : List (Nat × Seg)} {B tot : Nat}
    (hc : chainEntryCheck cs ss e s rest B = .certified tot)
    {st : StreamFacts} (hst : ss[e]? = some st) (hDe : ∃ w, D e = some w)
    (New : MsgId → Prop) (hn : ChainEntryNames (σS cs ss run N D) New N D ss s rest)
    {a : Nat} {m : MsgId} {t : Nat}
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) a (N.sout e) m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a' m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss (chainLast s rest).g
        (chainLast s rest).ls)) (N.path (routeLast ss (chainLast s rest).g (chainLast s rest).ls))
        a' (chainLast s rest).fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B := by
  obtain ⟨w, hw⟩ := hDe
  unfold chainEntryCheck at hc
  split at hc
  · cases hc
  · next d hdm =>
    obtain ⟨st', hst', hcons, rfl⟩ := entryDmax_ok hdm
    have hss : st = st' := Option.some.inj (hst.symm.trans hst')
    subst hss
    have hdl : Dlv ss D e st w := ⟨hst, hw⟩
    split at hc
    · cases hc
    · next tot' ht =>
      split at hc
      · next hle =>
        obtain rfl : st.dmax + tot' = tot := by simpa using hc
        cases rest with
        | nil =>
          simp only [chainTot] at ht
          split at ht
          · next t₀ hs =>
            obtain rfl : t₀ = tot' := by simpa using ht
            obtain ⟨R, steps, hrs⟩ := segTot_ok hs
            simp only [ChainEntryNames] at hn
            obtain ⟨hfin, hD⟩ := hn
            rw [← hcons] at hrs hfin
            obtain ⟨a', m', t', he, hm', h₁, h₂⟩ := entry_route hk hd hdl hrs hD hfin New emit new
            rw [hcons] at he
            exact ⟨a', m', t', he, hm', h₁, Nat.le_trans h₂ (Nat.add_le_add_left hle t)⟩
          · cases ht
        | cons p r =>
          obtain ⟨D', s'⟩ := p
          simp only [chainTot] at ht
          split at ht
          · cases ht
          · next t₀ hs =>
            split at ht
            · cases ht
            · next t₁ hr =>
              obtain rfl : t₀ + D' + t₁ = tot' := by simpa using ht
              simp only [ChainEntryNames] at hn
              obtain ⟨⟨hfin, hD⟩, hext, hrest⟩ := hn
              obtain ⟨R, steps, hrs⟩ := segTot_ok hs
              rw [← hcons] at hrs hfin
              obtain ⟨a₁, m₁, u₁, he, hm₁, h₁, h₂⟩ := entry_route hk hd hdl hrs hD hfin New emit new
              rw [hcons] at he
              obtain ⟨i₂, m₂, u₂, htk, hm₂, h₃, h₄⟩ := hext a₁ m₁ u₁ he hm₁
              obtain ⟨a', m', t', he', hm', h₅, h₆⟩ :=
                chain_sound hk hd New r s' 1 t₁ hr hrest htk hm₂
              have e2 : u₁ ≤ t + (st.dmax + t₀) := h₂
              have e4 : u₂ ≤ u₁ + D' := h₄
              have e6 : t' ≤ u₂ + t₁ := h₆
              refine ⟨a', m', t', by simpa only [chainLast] using he', hm',
                Nat.le_trans h₁ (Nat.le_trans h₃ h₅), Nat.le_trans e6 ?_⟩
              have : u₂ + t₁ ≤ t + (st.dmax + (t₀ + D' + t₁)) :=
                calc u₂ + t₁ ≤ (u₁ + D') + t₁ := Nat.add_le_add_right e4 t₁
                  _ ≤ (t + (st.dmax + t₀) + D') + t₁ :=
                    Nat.add_le_add_right (Nat.add_le_add_right e2 D') t₁
                  _ = t + (st.dmax + (t₀ + D' + t₁)) := by
                    simp only [Nat.add_assoc]
              exact Nat.le_trans this (Nat.add_le_add_left hle t)
      · cases hc

end RlmProofs.Link
