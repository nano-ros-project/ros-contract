import RlmProofs.Link.SystemTrace

/-!
# Checking a route of a format 6 system (rlm #30)

`system_route_bound` bounds a route once `RouteOk` holds; this file is the
check a certificate's route is answered with, and its soundness.

A route is stated by its first task (a case and a task index) and the
streams it crosses, in order. `routeSteps` walks it: each task must be
answered `bounded` by the system check (`boundT`), each stream must exist,
hold (`holds`), and run from the task before it; the next task is the
stream's consumer. The total is the sum of the tasks' `R` and the streams'
`dmax`. `routeCheck` answers

* `certified total` when the walk succeeds and `total ≤ B`;
* `exceeds total` when it succeeds and `total > B`;
* `unknown why` when it fails, naming the task or stream at fault.

**Soundness** (`route_check_sound`): on a run that keeps the system and
delivers its streams as stated (`Keeps`, `Delivers`), where each stream of
the route was delivered, a change the first task takes from outside at `t`
shows in the stated output of the last task by `t + B`.

What the checker cannot see, and the soundness theorem takes as premises: the
run itself, each stream's delivery in it (with `Delivers`' no-loss and
one-emission conditions), and the endpoint names (the first task's outside
input, the last task's output). The checker prints the lossless premise as
assumed, per stream of the route.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- Why a route has no answer. -/
inductive RouteWhy where
  /-- The task's claim is not answered `bounded`. -/
  | notBounded (g : STask)
  /-- No stream has this index. -/
  | noStream (s : Nat)
  /-- The stream's producer is not the task before it on the route. -/
  | notFrom (s : Nat) (g : STask)
  /-- The stream does not hold. -/
  | notHeld (s : Nat)
deriving Repr, DecidableEq

/-- A route's answer. -/
inductive RouteAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknown (why : RouteWhy)
deriving Repr, DecidableEq

/-- **Walk a route**: from task `g` across the streams `ls`, the first task's
`R`, the steps `RouteOk` reads, and the route's total. -/
def routeSteps (cs : Array Case5) (ss : Array StreamFacts) :
    STask → List Nat → Except RouteWhy (Nat × List Step × Nat)
  | g, [] =>
    match boundT cs ss g with
    | some R => .ok (R, [], R)
    | none => .error (.notBounded g)
  | g, s :: rest =>
    match boundT cs ss g with
    | none => .error (.notBounded g)
    | some R =>
      match ss[s]? with
      | none => .error (.noStream s)
      | some st =>
        if st.producer ≠ g then .error (.notFrom s g)
        else if holds (views cs) ss s = false then .error (.notHeld s)
        else
          match routeSteps cs ss st.consumer rest with
          | .error w => .error w
          | .ok (R', steps, tot) => .ok (R, ⟨s, st.consumer, R'⟩ :: steps, R + st.dmax + tot)

/-- **The route check.** -/
def routeCheck (cs : Array Case5) (ss : Array StreamFacts) (g : STask) (ls : List Nat) (B : Nat) :
    RouteAnswer :=
  match routeSteps cs ss g ls with
  | .error w => .unknown w
  | .ok (_, _, tot) => if tot ≤ B then .certified tot else .exceeds tot

/-- The last task of a route. -/
def lastTask : STask → List Step → STask
  | g, [] => g
  | _, x :: rest => lastTask x.task rest

/-- The last task of a stated route: the consumer of its last stream. -/
def routeLast (ss : Array StreamFacts) : STask → List Nat → STask
  | g, [] => g
  | g, s :: rest =>
    match ss[s]? with
    | some st => routeLast ss st.consumer rest
    | none => g

variable {cs : Array Case5} {ss : Array StreamFacts} {N : Names} {D : Nat → Option Delivery}

/-- A walk that succeeds ends at the stated route's last task. -/
theorem routeSteps_last : ∀ (ls : List Nat) (g : STask) (R : Nat) (steps : List Step) (tot : Nat),
    routeSteps cs ss g ls = .ok (R, steps, tot) → lastTask g steps = routeLast ss g ls
  | [], g, R, steps, tot, h => by
    simp only [routeSteps] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      rfl
    · cases h
  | s :: rest, g, R, steps, tot, h => by
    simp only [routeSteps] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next st hst =>
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · next R' steps' tot' hr =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              simp only [lastTask, routeLast, hst]
              exact routeSteps_last rest st.consumer R' steps' tot' hr

/-- A walk that succeeds is a route, and its total is the route's cost. -/
theorem routeSteps_ok (N : Names) (D : Nat → Option Delivery) :
    ∀ (ls : List Nat) (g : STask) (R : Nat) (steps : List Step) (tot : Nat) (ep fin : EndpointName),
      routeSteps cs ss g ls = .ok (R, steps, tot) →
      (∀ s ∈ ls, ∃ w, D s = some w) →
      fin ∈ N.outs (lastTask g steps) →
      RouteOk cs ss N D g R steps fin ∧
        routeCost (chainOf N ss g ep R steps fin).1 (chainOf N ss g ep R steps fin).2 = tot
  | [], g, R, steps, tot, ep, fin, h, _, hfin => by
    simp only [routeSteps] at h
    split at h
    · next R₀ hb =>
      obtain ⟨rfl, rfl, rfl⟩ : R₀ = R ∧ [] = steps ∧ R₀ = tot := by
        simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega
      exact ⟨⟨hb, hfin⟩, by simp [chainOf, routeCost, legOf, Leg.cost]⟩
    · cases h
  | s :: rest, g, R, steps, tot, ep, fin, h, hD, hfin => by
    simp only [routeSteps] at h
    split at h
    · cases h
    · next R₀ hb =>
      split at h
      · cases h
      · next st hst =>
        split at h
        · cases h
        · next hp =>
          split at h
          · cases h
          · split at h
            · cases h
            · next R' steps' tot' hr =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw⟩ := hD s (List.mem_cons_self ..)
              have ih := routeSteps_ok N D rest st.consumer R' steps' tot' (N.sin s) fin hr
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs')) (by simpa [lastTask] using hfin)
              refine ⟨⟨hb, ⟨st, w, ⟨hst, hw⟩, hp', rfl⟩, ih.1⟩, ?_⟩
              simp only [chainOf, routeCost, legOf, Leg.cost, hst, Option.map_some, Option.getD_some]
              rw [ih.2]

/-- **A certified route is sound.** On a run that keeps the system and
delivers its streams as stated, with every stream of the route delivered, a
change the route's first task takes from outside at `t` shows in the output
`fin` of its last task (`routeLast`) by `t + B`. -/
theorem route_check_sound {run : SystemRun cs} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {g : STask} {ls : List Nat} {B tot : Nat} (hc : routeCheck cs ss g ls B = .certified tot)
    (hD : ∀ s ∈ ls, ∃ w, D s = some w) {X : EndpointName} (hX : N.ext g = some X)
    {fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss g ls))
    (New : MsgId → Prop) {i : Nat} {m : MsgId} {t : Nat}
    (take : (σS cs ss run N D).Has (.take (N.node g) X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ l : Leg, ∃ a m' t', (σS cs ss run N D).Has (.emit l.node l.path a fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B := by
  unfold routeCheck at hc
  split at hc
  · cases hc
  · next R steps tot' hw =>
    split at hc
    · next hle =>
      obtain ⟨hr, hcost⟩ := routeSteps_ok N D ls g R steps tot' X fin hw hD (by rw [routeSteps_last ls g R steps tot' hw]; exact hfin)
      obtain ⟨a, m', t', he, hm', h₁, h₂⟩ := system_route_bound hk hd hr hX New take new
      have hout : (lastLeg (chainOf N ss g X R steps fin).1 (chainOf N ss g X R steps fin).2).out =
          fin := lastLeg_out N ss steps g X R fin
      rw [hout] at he
      exact ⟨_, a, m', t', he, hm', h₁, Nat.le_trans h₂ (by rw [hcost]; omega)⟩
    · cases hc
where
  lastLeg_out (N : Names) (ss : Array StreamFacts) :
      ∀ (steps : List Step) (g : STask) (ep : EndpointName) (R : Nat) (fin : EndpointName),
        (lastLeg (chainOf N ss g ep R steps fin).1 (chainOf N ss g ep R steps fin).2).out = fin
    | [], _, _, _, _ => rfl
    | x :: rest, _, _, _, fin => by
      simp only [chainOf, lastLeg]
      exact lastLeg_out N ss rest x.task (N.sin x.s) x.R fin

end RlmProofs.Link
