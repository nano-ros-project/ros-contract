import RlmProofs.Link.SampledTrace
import RlmProofs.Link.RouteEntry

/-!
# The check for routes with sampled hops, and its soundness (#225 (A), format 19)

`sampledCheck` answers a route from an outside input, and `sampledEntryCheck`
one from an entry stream (format 18's entry, a releasing stream). Both walk the
hops with `walkS` and compare the total with the bound.

**What the change is.** With an outside input, the change is the input of index
`k0` at the first task and every later one: `New` is those messages,
`extMsg g k` for `k ≥ k0`. With an entry, it is the entry producer's job `p0`
and every later one. Freshness is carried on job indices (`FreshR`), so no
message identity is assumed unique.

**Soundness** (`sampled_route_sound`, `sampled_entry_sound`): on a run that
- keeps the system,
- delivers its releasing streams as stated (`Delivers`),
- delivers its cache streams as stated (`CacheDelivers`: lossless, in order,
  each reader within its tick gap),
- reads a cache by the tie premise (built into `cacheEv`),
- delivers its curve hops as stated (`CurveDelivers`: each message the
  producer's senders emit on the hop releases its own job of the consumer,
  within `dmax`; the consumer's stated releases count those jobs, as `Keeps`
  asks),
- has each curve hop's producer send on the change (`ChangeSends`: its first
  job that reads the change sends; for a silence route that starts at a curve
  hop, the watchdog's first reporting job sends),

the last task emits on `fin`, by `t + B`, a message that reflects the change.
Here `t` is the release of the input's job `k0`, or the entry producer's emit
of job `p0`.

Unlike the format 7 bound, this one is not bounded below by `t`. The emitting
job is fresh, but a lineage carries no clock.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-- **The job that sends** (ros-contract #237): the first job of `g` that reads
the change sends on the curve hop. A producer that sends on one job in many
(a fault publisher) meets it when it publishes on the first job that sees the
change. Assumed, never checked: the route echoes it (`sends_on_change`). It is
not asked of every job. -/
def ChangeSends (σ : Trace) (New : MsgId → Prop) (N : Names) (cs : Array Case5) (run : SystemRun cs)
    (g : STask) (sends : Nat → Prop) : Prop :=
  ∀ a, ReadsChange σ New N cs run g a → (∀ a', a' < a → ¬ ReadsChange σ New N cs run g a') → sends a

/-- A task's releases come in order. -/
theorem relT_mono (hk : Keeps cs ss run) {g : STask} (hg : Valid cs g) : Mono (relT cs run g) := by
  obtain ⟨h, hm⟩ := hg
  exact mono_of_succ fun k => by rw [relT_eq h hm, relT_eq h hm]; exact hk.in_order _ h _ k

/-- **A curve hop from a sending job, on the trace**: the producer's job `a`,
released by `τ`, sends on hop `k`, and every emission of it reflects the
change. The consumer's job `τ a` is released by `τ + R + dmax` and reads the
change. -/
theorem curve_step (hk : Keeps cs ss run) (hkd : CurveDelivers cs kc run Dk) {New : MsgId → Prop}
    {g : STask} {R τ a k : Nat} {st : CurveFacts} {w : CurveDelivery}
    (hb : boundT cs ss g = some R) (hst : kc[k]? = some st) (hw : Dk k = some w)
    (hp : st.producer = g) (ha : relT cs run g a ≤ τ) (hs : w.sends a)
    (hrefl : ∀ E m t, (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a E m) t →
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m) :
    relT cs run st.consumer (w.τ a) ≤ τ + R + st.dmax ∧
      ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer (w.τ a) := by
  have hF := curveFlat hkd hst hw
  obtain ⟨_, hdone⟩ := bound_done hk hb
  have he := hF.emits a _ hs (by rw [hp]; exact hdone a)
  have hrel := hF.released a hs
  have hdm := hF.dmax a hs
  have hemit : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a
      (KN.csout k) (N.msg st.producer a (KN.csout k))) (w.e a) := by
    rw [← hp]
    exact Or.inr (Or.inr ⟨k, st, w, hst, hw, hs, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨by omega, _, _, _,
    Or.inr (Or.inr ⟨rfl, k, st, w, a, hst, hw, hs, rfl, rfl, rfl, rfl, rfl, rfl⟩), hrefl _ _ _ hemit⟩

/-- **After a curve hop the walk carries one job, on the trace**: a job of the
first task released by `τ` that read the change, on a walk with no cache hop
whose curve hops send on the change (`ChangeSends`), gives a job of the last
task released and done by `τ` plus the route's total, every emission of which
reflects the change. At a curve hop the job carried on is the producer's first
that read the change, released no later. -/
theorem walkS_point_reflects (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) (New : MsgId → Prop) :
    ∀ (hops : List Hop) (g : STask) (tot τ a : Nat),
      walkS cs ss cc kc tmax g hops = .ok tot → hops.any Hop.isCache = false →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w) →
      (∀ k, Hop.curve k ∈ hops → ∀ st w, kc[k]? = some st → Dk k = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.producer w.sends) →
      relT cs run g a ≤ τ → ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g a →
      ∃ a', relT cs run (lastS ss cc kc g hops) a' ≤ τ + tot ∧
        DoneT cs run (lastS ss cc kc g hops) a' (τ + tot) ∧
        ∀ E m t, (σC cs cc ss run N CN D Dc kc KN Dk).Has
          (.emit (N.node (lastS ss cc kc g hops)) (N.path (lastS ss cc kc g hops)) a' E m) t →
          Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m
  | [], g, tot, τ, a, hw, _, _, _, _, ha, ⟨_, _, _, hr, hm⟩ => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨hg, hdone⟩ := bound_done hk hb
      exact ⟨a, by simp only [lastS]; omega, doneT_mono (Nat.add_le_add_right ha R) (hdone a),
        reflects_of_read hd hc hkd hg hr hm⟩
    · cases hw
  | .rel s :: rest, g, tot, τ, a, hw, hnc, hD, hK, hS, ha, ⟨_, _, _, hr, hm⟩ => by
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next tot' hr' =>
              obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              have hdl : Dlv ss D s st w := ⟨hst, hw'⟩
              have hL := linkFlat hd hdl
              obtain ⟨hg, hdone⟩ := bound_done hk hb
              have hrefl := reflects_of_read hd hc hkd hg hr hm
              obtain ⟨j, hj⟩ := hd.lossless s st w hdl a
              have he := hL.emits j _ (by rw [hj, hp']; exact hdone a)
              have hrel := hL.released j
              have hdm := hL.dmax j
              have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node st.consumer)
                  (N.path st.consumer) j (N.sin s) 0 (N.msg st.producer (w.σ j) (N.sout s)))
                  (relT cs run st.consumer j) :=
                σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inl ⟨s, st, w, hdl, rfl, rfl, rfl, rfl, rfl⟩⟩)
              have hemit : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a
                  (N.sout s) (N.msg st.producer (w.σ j) (N.sout s))) (w.e j) := by
                rw [← hp', ← hj]
                exact σC_of_σS (sys_has_emit.mpr ⟨st.producer, hL.vp, rfl, rfl,
                  hd.sout_mem s st w hdl, rfl, (emitT_stream hd hdl j).symm,
                  Or.inl ⟨(s, st, w, j), hdl, rfl, rfl, rfl⟩⟩)
              obtain ⟨a', h1, h2, h3⟩ := walkS_point_reflects hk hd hc hkd New rest st.consumer tot'
                (τ + R + st.dmax) j hr' (by simpa [Hop.isCache] using hnc)
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                (fun k hk' => hS k (List.mem_cons_of_mem _ hk')) (by omega)
                ⟨_, _, _, hread, hrefl _ _ _ hemit⟩
              simp only [lastS, hst]
              exact ⟨a', by omega, doneT_mono (by omega) h2, h3⟩
  | .cache _ :: _, _, _, _, _, _, hnc, _, _, _, _, _ => by simp [Hop.isCache] at hnc
  | .curve k :: rest, g, tot, τ, a, hw, _, hD, hK, hS, ha, hrc => by
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next hnc =>
              split at hw
              · cases hw
              · next tot' hr' =>
                obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
                have hp' : st.producer = g := by simpa using hp
                obtain ⟨w, hw'⟩ := hK k (List.mem_cons_self ..)
                obtain ⟨hg, _⟩ := bound_done hk hb
                -- the producer's first job that read the change, which sends
                obtain ⟨a₁, hrc₁, hmin⟩ := exists_least ⟨a, hrc⟩
                have hle : a₁ ≤ a := hmin a hrc
                have ha₁ : relT cs run g a₁ ≤ τ := Nat.le_trans (relT_mono hk hg _ _ hle) ha
                have hsend := hS k (List.mem_cons_self ..) st w hst hw'
                rw [hp'] at hsend
                have hs : w.sends a₁ := hsend a₁ hrc₁ fun a' hlt hr' => by
                  have := hmin a' hr'
                  omega
                obtain ⟨_, _, _, hr, hm⟩ := hrc₁
                obtain ⟨hrel, hrc'⟩ := curve_step hk hkd hb hst hw' hp' ha₁ hs
                  (reflects_of_read hd hc hkd hg hr hm)
                obtain ⟨a', h1, h2, h3⟩ := walkS_point_reflects hk hd hc hkd New rest st.consumer tot'
                  (τ + R + st.dmax) (w.τ a₁) hr' (by simpa using hnc)
                  (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                  (fun k' hk' => hK k' (List.mem_cons_of_mem _ hk'))
                  (fun k' hk' => hS k' (List.mem_cons_of_mem _ hk')) hrel hrc'
                simp only [lastS, hst]
                exact ⟨a', by omega, doneT_mono (by omega) h2, h3⟩

/-- **A walked route keeps freshness on the trace**: a fresh first task by `τ`
gives a fresh job of the last task, released by `τ + total`, done by then,
every emission of which reflects the change.

At the route's first curve hop the walk needs a sending job. If the first task
read the change, `ChangeSends` gives it; a task a hop reaches always has
(`FreshRC`). A first task that did not (a watchdog, whose report is the
change) must be shown to send when the route starts at a curve hop. -/
theorem walkS_reflects (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) (New : MsgId → Prop) :
    ∀ (hops : List Hop) (g : STask) (tot k0 τ : Nat) (lin : Nat → Nat),
      walkS cs ss cc kc tmax g hops = .ok tot →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w) →
      (∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w) →
      (∀ k, Hop.curve k ∈ hops → ∀ st w, kc[k]? = some st → Dk k = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.producer w.sends) →
      FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ →
      ((∀ a, k0 ≤ lin a → ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g a) ∨
        ∀ k rest st w, hops = .curve k :: rest → kc[k]? = some st → Dk k = some w →
          ∃ a, k0 ≤ lin a ∧ relT cs run g a ≤ τ ∧ w.sends a) →
      ∃ a, relT cs run (lastS ss cc kc g hops) a ≤ τ + tot ∧
        DoneT cs run (lastS ss cc kc g hops) a (τ + tot) ∧
        ∀ E m t, (σC cs cc ss run N CN D Dc kc KN Dk).Has
          (.emit (N.node (lastS ss cc kc g hops)) (N.path (lastS ss cc kc g hops)) a E m) t →
          Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m
  | [], g, tot, k0, τ, lin, hw, _, _, _, _, ⟨_, ⟨_, a, ha, hk0⟩, hrefl⟩, _ => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨_, hdone⟩ := bound_done hk hb
      exact ⟨a, by simp only [lastS]; omega, doneT_mono (Nat.add_le_add_right ha R) (hdone a),
        hrefl a hk0⟩
    · cases hw
  | .rel s :: rest, g, tot, k0, τ, lin, hw, hD, hC, hK, hS, hf, _ => by
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next tot' hr =>
              obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              obtain ⟨hf', hrc⟩ := freshR_release hk hd hc hkd hb ⟨hst, hw'⟩ (by simpa using hp) hf
              obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc hkd New rest st.consumer tot' k0 _ _ hr
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun c hc' => hC c (List.mem_cons_of_mem _ hc'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                (fun k hk' => hS k (List.mem_cons_of_mem _ hk')) hf' (Or.inl hrc)
              simp only [lastS, hst]
              exact ⟨a, by omega, doneT_mono (by omega) h2, h3⟩
  | .cache c :: rest, g, tot, k0, τ, lin, hw, hD, hC, hK, hS, hf, _ => by
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · next Tm hTm =>
            split at hw
            · cases hw
            · next hr0 =>
              split at hw
              · cases hw
              · next hord0 =>
                split at hw
                · cases hw
                · next tot' hr =>
                  obtain rfl : R + st.dmax + Tm + vJit cs st.consumer + tot' = tot := by simpa using hw
                  obtain ⟨w, hw'⟩ := hC c (List.mem_cons_self ..)
                  obtain ⟨lin', hf', hrc⟩ := freshR_cache hk hd hc hkd hb hst (by simpa using hp) hTm
                    hr0 hord0 hw' hf
                  obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc hkd New rest st.consumer tot' k0 _ _ hr
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc'))
                    (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                    (fun k hk' => hS k (List.mem_cons_of_mem _ hk')) hf' (Or.inl hrc)
                  simp only [lastS, hst]
                  exact ⟨a, by omega, doneT_mono (by omega) h2, h3⟩
  | .curve k :: rest, g, tot, k0, τ, lin, hw, hD, _, hK, hS, ⟨_, ⟨_, a, ha, hk0⟩, hrefl⟩, hstart => by
    have hw₀ := hw
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next hnc =>
              split at hw
              · cases hw
              · next tot' hr' =>
                rcases hstart with hrc | hsend
                · -- the first task read the change: the point walk from its fresh job
                  exact walkS_point_reflects hk hd hc hkd New (.curve k :: rest) g tot τ a hw₀
                    (by simpa [Hop.isCache] using hnc) hD hK hS ha (hrc a hk0)
                · -- a fresh job of the first task that sends
                  obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
                  have hp' : st.producer = g := by simpa using hp
                  obtain ⟨w, hw'⟩ := hK k (List.mem_cons_self ..)
                  obtain ⟨a₁, hk1, ha₁, hs⟩ := hsend k rest st w rfl hst hw'
                  obtain ⟨hrel, hrc'⟩ := curve_step hk hkd hb hst hw' hp' ha₁ hs (hrefl a₁ hk1)
                  obtain ⟨a', h1, h2, h3⟩ := walkS_point_reflects hk hd hc hkd New rest st.consumer
                    tot' (τ + R + st.dmax) (w.τ a₁) hr' (by simpa using hnc)
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun k' hk' => hK k' (List.mem_cons_of_mem _ hk'))
                    (fun k' hk' => hS k' (List.mem_cons_of_mem _ hk')) hrel hrc'
                  simp only [lastS, hst]
                  exact ⟨a', by omega, doneT_mono (by omega) h2, h3⟩

/-- **A done job emits on each of its outputs**, no later than it is done. -/
theorem emit_fin (hd : Delivers cs ss run N D) {g : STask} (hg : Valid cs g) {a T : Nat}
    (hrel : relT cs run g a ≤ T) (hdone : DoneT cs run g a T) {fin : EndpointName}
    (hfin : fin ∈ N.outs g) :
    ∃ m t, (σS cs ss run N D).Has (.emit (N.node g) (N.path g) a fin m) t ∧ t ≤ T := by
  by_cases hx : ∃ x, AsStream ss N D g a fin x
  · obtain ⟨⟨s, st, w, j⟩, hdl, hprod, hout, hσ⟩ := hx
    simp only at hdl hprod hout hσ
    have he : emitT cs ss run N D g a fin = w.e j := by
      rw [← hprod, ← hout, ← hσ]; exact emitT_stream hd hdl j
    refine ⟨_, _, sys_has_emit.mpr ⟨g, hg, rfl, rfl, hfin, rfl, rfl,
      Or.inl ⟨(s, st, w, j), hdl, hprod, hout, hσ⟩⟩, ?_⟩
    rw [he]
    exact (linkFlat hd hdl).emits j T (by rw [hprod, hσ]; exact hdone)
  · obtain ⟨_, h₂⟩ := emitT_done (E := fin) hx hrel hdone
    exact ⟨_, _, sys_has_emit.mpr ⟨g, hg, rfl, rfl, hfin, rfl, rfl, Or.inr ⟨T, hrel, hdone⟩⟩, h₂⟩

/-! ## The checks -/

/-- A route-with-sampled-hops' answer. -/
inductive SampledAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknown (why : SampledWhy)
deriving Repr, DecidableEq

/-- **The check of a route with sampled hops**, from an outside input. -/
def sampledCheck (cs : Array Case5) (ss cc : Array StreamFacts) (kc : Array CurveFacts)
    (tmax : STask → Option Nat)
    (g : STask) (hops : List Hop) (B : Nat) : SampledAnswer :=
  match walkS cs ss cc kc tmax g hops with
  | .error w => .unknown w
  | .ok tot => if tot ≤ B then .certified tot else .exceeds tot

/-- A route-with-sampled-hops-and-entry's answer. -/
inductive SampledEntryAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknownEntry (why : EntryWhy)
  | unknown (why : SampledWhy)
deriving Repr, DecidableEq

/-- **The check of a route with sampled hops and an entry**: the entry's
`dmax` plus the walk's total. -/
def sampledEntryCheck (cs : Array Case5) (ss cc : Array StreamFacts) (kc : Array CurveFacts)
    (tmax : STask → Option Nat)
    (e : Nat) (g : STask) (hops : List Hop) (B : Nat) : SampledEntryAnswer :=
  match entryDmax cs ss e g with
  | .error w => .unknownEntry w
  | .ok d =>
    match walkS cs ss cc kc tmax g hops with
    | .error w => .unknown w
    | .ok tot => if d + tot ≤ B then .certified (d + tot) else .exceeds (d + tot)

/-- The end of the route: a fresh job's emission on `fin`, by `τ + tot`. -/
theorem route_end_reflects (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {New : MsgId → Prop}
    {g : STask} {hops : List Hop}
    {tot k0 τ : Nat} {lin : Nat → Nat} (hw : walkS cs ss cc kc tmax g hops = .ok tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    (hS : ∀ k, Hop.curve k ∈ hops → ∀ st w, kc[k]? = some st → Dk k = some w →
      ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.producer w.sends)
    (hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ)
    (hstart : (∀ a, k0 ≤ lin a → ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g a) ∨
      ∀ k rest st w, hops = .curve k :: rest → kc[k]? = some st → Dk k = some w →
        ∃ a, k0 ≤ lin a ∧ relT cs run g a ≤ τ ∧ w.sends a)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc g hops)) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g hops))
        (N.path (lastS ss cc kc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m' ∧ t' ≤ τ + tot := by
  obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc hkd New hops g tot k0 τ lin hw hD hC hK hS hf hstart
  have hv := h2
  obtain ⟨hvh, hvm, _⟩ := hv
  obtain ⟨m', t', he, ht⟩ := emit_fin hd ⟨hvh, hvm⟩ h1 h2 hfin
  exact ⟨a, m', t', σC_of_σS he, h3 _ _ _ (σC_of_σS he), ht⟩

/-- **A certified route with sampled hops is sound**, from an outside input. On
a run that keeps the system and delivers its releasing and cache streams as
stated, the change entering as the first task's outside input of index `k0`
(released at `relT g k0`) and every later one shows on the last task's output
`fin` by `relT g k0 + B`. -/
theorem sampled_route_sound (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {g : STask} {hops : List Hop}
    {B tot : Nat}
    (hck : sampledCheck cs ss cc kc tmax g hops B = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {X : EndpointName} (hX : N.ext g = some X) (k0 : Nat)
    (hS : ∀ k, Hop.curve k ∈ hops → ∀ st w, kc[k]? = some st → Dk k = some w →
      ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k)
        N cs run st.producer w.sends)
    {fin : EndpointName}
    (hfin : fin ∈ N.outs (lastS ss cc kc g hops)) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g hops))
        (N.path (lastS ss cc kc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k) m' ∧
      t' ≤ relT cs run g k0 + B := by
  unfold sampledCheck at hck
  split at hck
  · cases hck
  · next tot' hw =>
    split at hck
    · next hle =>
      obtain ⟨R, hb⟩ := walkS_bound hw
      have hg := (bound_done hk hb).1
      have hrc : ∀ a, k0 + 1 ≤ a + 1 → ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k)
        N cs run g a := by
        intro a ha
        have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node g) (N.path g) a X 0 (N.extMsg g a))
            (relT cs run g a) :=
          σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inr ⟨g, X, hg, hX, rfl, rfl, rfl, rfl, rfl⟩⟩)
        exact ⟨_, _, _, hread, ⟨_, ⟨a, by omega, rfl⟩, .refl⟩⟩
      have hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k) N cs run g
          (· + 1) (k0 + 1) (relT cs run g k0) := by
        refine ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right h 1, k0, Nat.le_refl _,
          Nat.le_refl _⟩, fun a ha => ?_⟩
        obtain ⟨_, _, _, hr, hm⟩ := hrc a ha
        exact reflects_of_read hd hc hkd hg hr hm
      obtain ⟨a, m', t', he, hm', ht⟩ := route_end_reflects hk hd hc hkd hw hD hC hK hS hf
        (Or.inl hrc) hfin
      exact ⟨a, m', t', he, hm', Nat.le_trans ht (Nat.add_le_add_left hle _)⟩
    · cases hck

/-- **A certified route with sampled hops and an entry is sound.** On a run
that keeps the system and delivers its streams as stated, the entry delivered
too, a change published by the entry producer's job `p0` at `t` (and every
later job's) shows on the last task's output `fin` by `t + B`. -/
theorem sampled_entry_sound (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {e : Nat} {g : STask} {hops : List Hop} {B tot : Nat}
    (hck : sampledEntryCheck cs ss cc kc tmax e g hops B = .certified tot)
    {st : StreamFacts} (hst : ss[e]? = some st) (hDe : ∃ w, D e = some w)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc g hops)) {p0 : Nat} {m : MsgId} {t : Nat}
    (hS : ∀ k, Hop.curve k ∈ hops → ∀ st' w, kc[k]? = some st' → Dk k = some w →
      ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, p0 ≤ k ∧ m = N.msg st.producer k (N.sout e)) N cs run st'.producer w.sends)
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) p0 (N.sout e) m) t) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g hops))
        (N.path (lastS ss cc kc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk)
        (fun m => ∃ k, p0 ≤ k ∧ m = N.msg st.producer k (N.sout e)) m' ∧ t' ≤ t + B := by
  obtain ⟨w, hw⟩ := hDe
  have hdl : Dlv ss D e st w := ⟨hst, hw⟩
  have hL := linkFlat hd hdl
  unfold sampledEntryCheck at hck
  split at hck
  · cases hck
  · next d hdm =>
    obtain ⟨st', hst', hcons, rfl⟩ := entryDmax_ok hdm
    have hss : st = st' := Option.some.inj (hst.symm.trans hst')
    subst hss
    subst hcons
    split at hck
    · cases hck
    · next tot' hwk =>
      split at hck
      · next hle =>
        -- the emit's instant is the stream's
        obtain ⟨g', hg', hn, hp, _, _, rfl, _⟩ := sys_has_emit.mp emit
        obtain rfl := hd.inj _ _ hL.vp hg' hn hp
        obtain ⟨j0, hj0⟩ := hd.lossless e st w hdl p0
        have ht : emitT cs ss run N D st.producer p0 (N.sout e) = w.e j0 := by
          rw [← hj0]; exact emitT_stream hd hdl j0
        have hrc : ∀ a, p0 + 1 ≤ w.σ a + 1 →
            ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, p0 ≤ k ∧ m = N.msg st.producer k (N.sout e))
              N cs run st.consumer a := by
          intro a ha
          have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node st.consumer) (N.path st.consumer) a
              (N.sin e) 0 (N.msg st.producer (w.σ a) (N.sout e))) (relT cs run st.consumer a) :=
            σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inl ⟨e, st, w, hdl, rfl, rfl, rfl, rfl, rfl⟩⟩)
          exact ⟨_, _, _, hread, ⟨_, ⟨w.σ a, by omega, rfl⟩, .refl⟩⟩
        have hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ k, p0 ≤ k ∧ m = N.msg st.producer k (N.sout e))
          N cs run st.consumer
            (fun j => w.σ j + 1) (p0 + 1) (emitT cs ss run N D st.producer p0 (N.sout e) + st.dmax) := by
          refine ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right (mono_of_strict hL.mono _ _ h) 1,
            j0, ?_, by show p0 + 1 ≤ w.σ j0 + 1; omega⟩, fun a ha => ?_⟩
          · rw [ht, hL.released j0]; exact Nat.add_le_add_left (hL.dmax j0) _
          · obtain ⟨_, _, _, hr, hm⟩ := hrc a ha
            exact reflects_of_read hd hc hkd hL.vc hr hm
        obtain ⟨a, m', t', he, hm', ht'⟩ := route_end_reflects hk hd hc hkd hwk hD hC hK hS hf
          (Or.inl hrc) hfin
        refine ⟨a, m', t', he, hm', Nat.le_trans ht' ?_⟩
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hle _
      · cases hck

end RlmProofs.Link
