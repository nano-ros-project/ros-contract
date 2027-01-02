import RlmProofs.Link.Silence

/-!
# A silence counted from the last good arrival (#252)

`Silence.lean` counts a silence from the last good **publication** `t₀` and
charges the stream's `dmax` for the link. A receiver that records arrivals
can instead start the count at the **last good arrival**: the arrival is
the start, and no link term is charged. This is the same theorem with the
recorder in the producer's place and `dmax` 0, so it is a short lemma here,
not a new route:

* `silenceRun_of_arrival`: the arrival-origin facts give `SilenceRun` for
  any stream facts. Every arrival is at or before `t₀`, so it is its own
  publication (`e := x`), and the watchdog has started by `t₀`;
* `silence_route_sound_arrival` (**S1**): with the stream stated with
  `dmax = 0` (what `silence.origin: "arrival"` decodes to), a certified
  silence route ends by `t₀ + Bnd`, with `t₀` the last good arrival. The
  answer names that arrival as its start. It is not counted from a fault;
* `silence_route_sound_within_D` (**S2**): with the stated fact `D` (every
  good frame arrives before the fault `t_f` or at most `D` after it), the
  same route ends by `t_f + (D + Bnd)`. Every arrival is at or before
  `t_f + D`, so `t_f + D` serves as `t₀`: **S2 is S1 plus `D`**.

Neither statement is an FTTI: that needs the route's end to be a reaction
and to come at or after the fault, which is a separate theorem.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Monitor

/-- **The arrival-origin facts give a silent run.** If every arrival is at or
before `t₀` and the watchdog has started by then, the silence facts hold for
any stream facts `st`, each arrival being its own publication. -/
theorem silenceRun_of_arrival {cs : Array Case5} {run : SystemRun cs} {wd : STask}
    {st : StreamFacts} {κ B A ρ den gr t₀ : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock}
    {arr : Nat → Prop} (drift : k.Drift ρ den gr)
    (genuine : ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ)
    (before : ∀ x, arr x → start ≤ x) (last : ∀ x, arr x → x ≤ t₀) (started : start ≤ t₀) :
    SilenceRun cs run wd st κ B A ρ den gr t₀ credit start k arr where
  drift := drift
  genuine := genuine
  before := before
  silent x hx := ⟨x, last x hx, Nat.le_add_right _ _⟩
  started := Nat.le_trans started (Nat.le_add_right _ _)

/-- **S1: a certified silence route counted from the last good arrival.** The
silent stream is stated with `dmax = 0`, every arrival is at or before `t₀`
(the last good arrival), and the watchdog has started by then. Then the
conclusion of `silence_route_sound` holds by `t₀ + Bnd`. -/
theorem silence_route_sound_arrival {cs : Array Case5} {ss cc : Array StreamFacts}
    {run : SystemRun cs} {N : Names} {CN : CNames} {D Dc : Nat → Option Delivery}
    {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
    {Dk : Nat → Option CurveDelivery}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t₀ : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (drift : k.Drift ρ den gr)
    (genuine : ∀ κ, (∃ st, ss[s]? = some st ∧ boundT cs ss st.consumer = some κ) →
      ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ)
    (before : ∀ x, arr x → start ≤ x) (last : ∀ x, arr x → x ≤ t₀) (started : start ≤ t₀)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀) :
    ∃ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) ∧
      ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m') t' ∧
        Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) m' ∧
        t' ≤ t₀ + Bnd :=
  silence_route_sound hk hd hc hkd hck hD hC hK
    (fun st κ hst hκ => silenceRun_of_arrival drift (genuine κ ⟨st, hst, hκ⟩) before last started)
    hfin hSend hR

/-- **S2: the same route, counted from the fault, with `D` stated.** Every good
frame arrives before the fault `t_f` or at most `D` after it, so every
arrival is at or before `t_f + D`; the watchdog has started by then. The
route ends by `t_f + (D + Bnd)`: S1's bound plus `D`. -/
theorem silence_route_sound_within_D {cs : Array Case5} {ss cc : Array StreamFacts}
    {run : SystemRun cs} {N : Names} {CN : CNames} {D Dc : Nat → Option Delivery}
    {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
    {Dk : Nat → Option CurveDelivery}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t_f Dlate : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (drift : k.Drift ρ den gr)
    (genuine : ∀ κ, (∃ st, ss[s]? = some st ∧ boundT cs ss st.consumer = some κ) →
      ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ)
    (before : ∀ x, arr x → start ≤ x)
    (within : ∀ x, arr x → x < t_f ∨ x ≤ t_f + Dlate) (started : start ≤ t_f + Dlate)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀) :
    ∃ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) ∧
      ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m') t' ∧
        Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) m' ∧
        t' ≤ t_f + (Dlate + Bnd) := by
  have last : ∀ x, arr x → x ≤ t_f + Dlate := fun x hx => by
    rcases within x hx with h | h <;> omega
  obtain ⟨a₀, hrep, a, m', t', he, hm, ht⟩ := silence_route_sound_arrival hk hd hc hkd hck hD hC hK
    drift genuine before last started hfin hSend hR
  exact ⟨a₀, hrep, a, m', t', he, hm, by rw [← Nat.add_assoc]; exact ht⟩

end RlmProofs.Link
