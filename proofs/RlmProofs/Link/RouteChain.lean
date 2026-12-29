import RlmProofs.Link.RouteCheck

/-!
# Routes through nodes outside the system (rlm #30, format 10)

A format 7 route stays inside one system: every hop is a stream between two
tasks with cases. A real chain often passes through a node with no case of
its own (not real-time, or on a CPU outside the system). This file joins
**segments**, each a format 7 route, by **external legs**: a stated bound
`D` from the last task of one segment publishing on its output to the first
task of the next taking from outside. What happens in between (transport in,
the uncased node, transport out) is not modelled; the bound is assumed, and
`rta-check` prints it as assumed.

* `chainTot` walks the segments with `routeSteps` and sums each segment's
  total and each external bound; `chainCheck` answers `certified`,
  `exceeds`, or `unknown` naming the segment and the fault.
* `chain_check_sound`: on a run that keeps the system and delivers its
  streams as stated, with each external leg holding (`ExtHop`), a change the
  first segment's first task takes from outside at `t` shows in the last
  segment's output by `t + B`.

`ExtHop` asks that the message the next segment takes reflects the change
(`Reflects`): on the system trace an outside message is opaque, so that is
exactly what stating the leg asserts.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- A segment: a format 7 route, with the names a realizer states for it
(its first task's outside input `X`, its last task's output `fin`). The check
reads `g` and `ls` only. -/
structure Seg where
  g : STask
  ls : List Nat
  X : EndpointName
  fin : EndpointName

/-- **An external leg holds**: every emit of `(Nn, P)` on `E` of a message
reflecting the change is followed within `D` by a take at `(Nn', X)` of a
message reflecting it. -/
def ExtHop (σ : Trace) (New : MsgId → Prop) (Nn : NodeName) (P : PathName) (E : EndpointName)
    (Nn' : NodeName) (X : EndpointName) (D : Nat) : Prop :=
  ∀ a m t, σ.Has (.emit Nn P a E m) t → Reflects σ New m →
    ∃ i m' t', σ.Has (.take Nn' X i m') t' ∧ Reflects σ New m' ∧ t ≤ t' ∧ t' ≤ t + D

variable {cs : Array Case5} {ss : Array StreamFacts} {N : Names} {D : Nat → Option Delivery}

/-- A segment's total, or why it has none. -/
def segTot (cs : Array Case5) (ss : Array StreamFacts) (s : Seg) : Except RouteWhy Nat :=
  match routeSteps cs ss s.g s.ls with
  | .ok (_, _, tot) => .ok tot
  | .error w => .error w

/-- **Walk a chain**: its total, or the index of the first segment at fault
and why. `k` is the index of `s`. -/
def chainTot (cs : Array Case5) (ss : Array StreamFacts) : Seg → List (Nat × Seg) → Nat →
    Except (Nat × RouteWhy) Nat
  | s, [], k =>
    match segTot cs ss s with
    | .ok t => .ok t
    | .error w => .error (k, w)
  | s, (D', s') :: r, k =>
    match segTot cs ss s with
    | .error w => .error (k, w)
    | .ok t =>
      match chainTot cs ss s' r (k + 1) with
      | .error e => .error e
      | .ok t' => .ok (t + D' + t')

/-- A chain's answer. -/
inductive ChainAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknown (seg : Nat) (why : RouteWhy)
deriving Repr, DecidableEq

/-- **The chain check.** -/
def chainCheck (cs : Array Case5) (ss : Array StreamFacts) (s : Seg) (rest : List (Nat × Seg))
    (B : Nat) : ChainAnswer :=
  match chainTot cs ss s rest 0 with
  | .error (k, w) => .unknown k w
  | .ok tot => if tot ≤ B then .certified tot else .exceeds tot

/-- The chain's last segment. -/
def chainLast : Seg → List (Nat × Seg) → Seg
  | s, [] => s
  | _, (_, s') :: r => chainLast s' r

/-- What the realizer states of each segment and leg, on the run. -/
def ChainNames (σ : Trace) (New : MsgId → Prop) (N : Names) (D : Nat → Option Delivery)
    (ss : Array StreamFacts) : Seg → List (Nat × Seg) → Prop
  | s, [] => N.ext s.g = some s.X ∧ s.fin ∈ N.outs (routeLast ss s.g s.ls) ∧
      ∀ x ∈ s.ls, ∃ w, D x = some w
  | s, (D', s') :: r => (N.ext s.g = some s.X ∧ s.fin ∈ N.outs (routeLast ss s.g s.ls) ∧
      ∀ x ∈ s.ls, ∃ w, D x = some w) ∧
      ExtHop σ New (N.node (routeLast ss s.g s.ls)) (N.path (routeLast ss s.g s.ls)) s.fin
        (N.node s'.g) s'.X D' ∧
      ChainNames σ New N D ss s' r

/-- The last leg of a route is its last task's. -/
theorem lastLeg_node_path (N : Names) (ss : Array StreamFacts) :
    ∀ (steps : List Step) (g : STask) (ep : EndpointName) (R : Nat) (fin : EndpointName),
      (lastLeg (chainOf N ss g ep R steps fin).1 (chainOf N ss g ep R steps fin).2).node =
          N.node (lastTask g steps) ∧
        (lastLeg (chainOf N ss g ep R steps fin).1 (chainOf N ss g ep R steps fin).2).path =
          N.path (lastTask g steps)
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | x :: rest, _, _, _, fin => by
    simp only [chainOf, lastLeg, lastTask]
    exact lastLeg_node_path N ss rest x.task (N.sin x.s) x.R fin

/-- **One segment**, with its last task named: a change its first task takes
at `t` shows on its output `fin` by `t +` its total. -/
theorem segment_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {s : Seg} {tot : Nat} (ht : segTot cs ss s = .ok tot)
    (hX : N.ext s.g = some s.X) (hfin : s.fin ∈ N.outs (routeLast ss s.g s.ls))
    (hD : ∀ x ∈ s.ls, ∃ w, D x = some w)
    (New : MsgId → Prop) {i : Nat} {m : MsgId} {t : Nat}
    (take : (σS cs ss run N D).Has (.take (N.node s.g) s.X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss s.g s.ls))
        (N.path (routeLast ss s.g s.ls)) a s.fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + tot := by
  unfold segTot at ht
  split at ht
  · next R steps tot' hw =>
    obtain rfl : tot' = tot := by simpa using ht
    have hlast := routeSteps_last s.ls s.g R steps tot' hw
    obtain ⟨hr, hcost⟩ := routeSteps_ok N D s.ls s.g R steps tot' s.X s.fin hw hD
      (by rw [hlast]; exact hfin)
    obtain ⟨a, m', t', he, hm', h₁, h₂⟩ := system_route_bound hk hd hr hX New take new
    have hout := route_check_sound.lastLeg_out N ss steps s.g s.X R s.fin
    obtain ⟨hn, hp⟩ := lastLeg_node_path N ss steps s.g s.X R s.fin
    rw [hout, hn, hp, hlast] at he
    exact ⟨a, m', t', he, hm', h₁, by rw [← hcost]; exact h₂⟩
  · cases ht

/-- **A walked chain is sound.** -/
theorem chain_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (New : MsgId → Prop) :
    ∀ (rest : List (Nat × Seg)) (s : Seg) (k tot : Nat), chainTot cs ss s rest k = .ok tot →
      ChainNames (σS cs ss run N D) New N D ss s rest →
      ∀ {i : Nat} {m : MsgId} {t : Nat}, (σS cs ss run N D).Has (.take (N.node s.g) s.X i m) t →
        Reflects (σS cs ss run N D) New m →
        ∃ a m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss (chainLast s rest).g
            (chainLast s rest).ls)) (N.path (routeLast ss (chainLast s rest).g (chainLast s rest).ls))
            a (chainLast s rest).fin m') t' ∧
          Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + tot
  | [], s, k, tot, ht, hn, i, m, t, take, new => by
    simp only [chainTot] at ht
    split at ht
    · next t₀ hs =>
      obtain rfl : t₀ = tot := by simpa using ht
      exact segment_sound hk hd hs hn.1 hn.2.1 hn.2.2 New take new
    · cases ht
  | (D', s') :: r, s, k, tot, ht, hn, i, m, t, take, new => by
    simp only [chainTot] at ht
    split at ht
    · cases ht
    · next t₀ hs =>
      split at ht
      · cases ht
      · next t₁ hr =>
        obtain rfl : t₀ + D' + t₁ = tot := by simpa using ht
        obtain ⟨⟨hX, hfin, hD⟩, hext, hrest⟩ := hn
        obtain ⟨a, m₁, u₁, he, hm₁, h₁, h₂⟩ := segment_sound hk hd hs hX hfin hD New take new
        obtain ⟨i₂, m₂, u₂, htk, hm₂, h₃, h₄⟩ := hext a m₁ u₁ he hm₁
        obtain ⟨a', m', t', he', hm', h₅, h₆⟩ := chain_sound hk hd New r s' (k + 1) t₁ hr hrest htk hm₂
        have e1 : (t : Nat) ≤ u₁ := h₁
        have e2 : (u₁ : Nat) ≤ t + t₀ := h₂
        have e3 : (u₁ : Nat) ≤ u₂ := h₃
        have e4 : (u₂ : Nat) ≤ u₁ + D' := h₄
        have e5 : (u₂ : Nat) ≤ t' := h₅
        have e6 : (t' : Nat) ≤ u₂ + t₁ := h₆
        refine ⟨a', m', t', he', hm', Nat.le_trans e1 (Nat.le_trans e3 e5), ?_⟩
        refine Nat.le_trans e6 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans e4
          (Nat.add_le_add_right e2 D')) t₁) (Nat.le_of_eq ?_))
        simp only [Nat.add_assoc]

/-- **A certified chain is sound**: a change the first segment's first task
takes from outside at `t` shows in the last segment's output by `t + B`. -/
theorem chain_check_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {s : Seg} {rest : List (Nat × Seg)} {B tot : Nat} (hc : chainCheck cs ss s rest B = .certified tot)
    (New : MsgId → Prop) (hn : ChainNames (σS cs ss run N D) New N D ss s rest)
    {i : Nat} {m : MsgId} {t : Nat}
    (take : (σS cs ss run N D).Has (.take (N.node s.g) s.X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ a m' t', (σS cs ss run N D).Has (.emit (N.node (routeLast ss (chainLast s rest).g
        (chainLast s rest).ls)) (N.path (routeLast ss (chainLast s rest).g (chainLast s rest).ls))
        a (chainLast s rest).fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B := by
  unfold chainCheck at hc
  split at hc
  · cases hc
  · next tot' ht =>
    split at hc
    · next hle =>
      obtain ⟨a, m', t', he, hm', h₁, h₂⟩ := chain_sound hk hd New rest s 0 tot' ht hn take new
      exact ⟨a, m', t', he, hm', h₁, Nat.le_trans h₂ (Nat.add_le_add_left hle t)⟩
    · cases hc

end RlmProofs.Link
