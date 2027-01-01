import RlmProofs.Link.Sampled

/-!
# A route with sampled hops, on the system run (#225 (A), format 19)

A route alternates tasks and hops. A hop is either one of the system's
releasing streams (`ss`, as in format 7) or a **cache stream** (`cc`): a stream
into a cache read by a timer task. Cache streams are kept apart from `ss`, so
the system check (format 6/13) never treats the reader as released by them;
the reader's releases are its own, stated proved.

A **curve hop** (`kc`, ros-contract #237) runs into a callback whose releases
are its own too, stated proved, but which each message releases: a
subscription with several publishers and a stated arrival envelope. It is kept
apart from `ss` for the same reason.

`walkS` walks the route:
- each task is answered `bounded`;
- a releasing hop is checked as `routeSteps` checks it;
- a cache hop needs:
  - the stream exists, runs from the task before it, and its consumer is a
    timer task: its releases stated proved, its maximum tick gap `Tmax`
    stated (`tmax`), its period positive;
  - arrivals in emission order, from the case facts:
    `J_p + R_p + dmax ≤ P_p + best + dmin`, with `P_p > 0`
    (`arrivals_in_order`).
- a curve hop needs the hop to exist and run from the task before it, its
  consumer's releases stated proved, and no cache hop after it on the route
  (`cacheAfterCurve`): the consumer's later jobs may be released by other
  publishers and not carry the change, so a reader sampling its latest output
  could miss it.

A releasing hop is charged `R + dmax`, a cache hop `R + dmax + Tmax + J_r`, a
curve hop `R + dmax` (no wait term: the consumer's envelope is a premise about
its arrivals, not a shaper), and the last task its `R`.

`walkS_fresh` is the index-level soundness. If the first task has a fresh job
released by `τ` (`FreshBy`), the last task has a fresh job done by `τ + total`.
The run premises for cache streams are `CacheDelivers`: each one's delivery as
a `Link` without `released` (the reader is not released by it), lossless, and
the reader's tick gap. A run with no cache streams owes nothing new. Those for
curve hops are `CurveDelivers` (`Takes`): every message the producer emits on
the hop releases its own job of the consumer, `dmax` after at most. After a
curve hop the walk carries one job, not a lineage (`walkS_point_done`).
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check

/-- A hop of a route: a releasing stream of `ss`, a cache stream of `cc`, or a
curve hop of `kc` (ros-contract #237). -/
inductive Hop where
  | rel (s : Nat)
  | cache (c : Nat)
  | curve (k : Nat)
deriving Repr, DecidableEq

/-- The hop is a cache hop. -/
def Hop.isCache : Hop → Bool
  | .cache _ => true
  | _ => false

/-- Why a route with sampled hops has no answer. -/
inductive SampledWhy where
  | notBounded (g : STask)
  | noStream (s : Nat)
  | notFrom (s : Nat) (g : STask)
  | notHeld (s : Nat)
  | noCache (c : Nat)
  | cacheNotFrom (c : Nat) (g : STask)
  /-- The cache's reader does not state proved releases, a tick gap and a
  positive period. -/
  | notTimer (g : STask)
  /-- The cache's arrivals are not shown in emission order. -/
  | outOfOrder (c : Nat)
  /-- No curve hop has this index. -/
  | noCurve (k : Nat)
  /-- The curve hop's producer is not the task before it on the route. -/
  | curveNotFrom (k : Nat) (g : STask)
  /-- The curve hop's consumer does not state proved releases. -/
  | notStated (g : STask)
  /-- A cache hop comes after a curve hop. A curve consumer's later jobs may be
  released by other publishers and not carry the change, so a reader sampling
  its latest output may miss it. -/
  | cacheAfterCurve (k : Nat)
deriving Repr, DecidableEq

/-- A task's view: its period, jitter, and whether its releases are stated. -/
def vPer (cs : Array Case5) (g : STask) : Nat := (((views cs)[g.1]?).map (·.period g.2)).getD 0
def vJit (cs : Array Case5) (g : STask) : Nat := (((views cs)[g.1]?).map (·.jitter g.2)).getD 0
def vStated (cs : Array Case5) (g : STask) : Bool := (((views cs)[g.1]?).map (·.stated g.2)).getD false

/-- **Walk a route with sampled hops**: its total, or why it has none. -/
def walkS (cs : Array Case5) (ss cc : Array StreamFacts) (kc : Array CurveFacts)
    (tmax : STask → Option Nat) :
    STask → List Hop → Except SampledWhy Nat
  | g, [] =>
    match boundT cs ss g with
    | some R => .ok R
    | none => .error (.notBounded g)
  | g, .rel s :: rest =>
    match boundT cs ss g with
    | none => .error (.notBounded g)
    | some R =>
      match ss[s]? with
      | none => .error (.noStream s)
      | some st =>
        if st.producer ≠ g then .error (.notFrom s g)
        else if holds (views cs) ss s = false then .error (.notHeld s)
        else
          match walkS cs ss cc kc tmax st.consumer rest with
          | .error w => .error w
          | .ok tot => .ok (R + st.dmax + tot)
  | g, .cache c :: rest =>
    match boundT cs ss g with
    | none => .error (.notBounded g)
    | some R =>
      match cc[c]? with
      | none => .error (.noCache c)
      | some st =>
        if st.producer ≠ g then .error (.cacheNotFrom c g)
        else
          match tmax st.consumer with
          | none => .error (.notTimer st.consumer)
          | some Tm =>
            if vStated cs st.consumer = false ∨ vPer cs st.consumer = 0 then
              .error (.notTimer st.consumer)
            else if vPer cs g = 0 ∨ ¬ (vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin) then
              .error (.outOfOrder c)
            else
              match walkS cs ss cc kc tmax st.consumer rest with
              | .error w => .error w
              | .ok tot => .ok (R + st.dmax + Tm + vJit cs st.consumer + tot)
  | g, .curve k :: rest =>
    match boundT cs ss g with
    | none => .error (.notBounded g)
    | some R =>
      match kc[k]? with
      | none => .error (.noCurve k)
      | some st =>
        if st.producer ≠ g then .error (.curveNotFrom k g)
        else if vStated cs st.consumer = false then .error (.notStated st.consumer)
        else if rest.any Hop.isCache then .error (.cacheAfterCurve k)
        else
          match walkS cs ss cc kc tmax st.consumer rest with
          | .error w => .error w
          | .ok tot => .ok (R + st.dmax + tot)

/-- The last task of a stated route. -/
def lastS (ss cc : Array StreamFacts) (kc : Array CurveFacts) : STask → List Hop → STask
  | g, [] => g
  | g, .rel s :: rest =>
    match ss[s]? with
    | some st => lastS ss cc kc st.consumer rest
    | none => g
  | g, .cache c :: rest =>
    match cc[c]? with
    | some st => lastS ss cc kc st.consumer rest
    | none => g
  | g, .curve k :: rest =>
    match kc[k]? with
    | some st => lastS ss cc kc st.consumer rest
    | none => g

/-! ## The run premises of a cache stream -/

/-- What the run did with a cache stream: a `Link` without `released`, since
the reader is not released by it, and lossless. -/
structure CacheFlat (cs : Array Case5) (run : SystemRun cs) (st : StreamFacts) (w : Delivery) : Prop where
  vp : Valid cs st.producer
  vc : Valid cs st.consumer
  mono : ∀ j, w.σ j < w.σ (j + 1)
  best : ∀ j, relT cs run st.producer (w.σ j) + st.best ≤ w.e j
  emits : ∀ j t, DoneT cs run st.producer (w.σ j) t → w.e j ≤ t
  dmin : ∀ j, st.dmin ≤ w.d j
  dmax : ∀ j, w.d j ≤ st.dmax
  lossless : ∀ k, ∃ j, w.σ j = k

/-- A timer task's ticks are at most `Tm` apart, the first at most `Tm` from
the start (the realizer premise `timer.max_gap`). -/
def TickGap (cs : Array Case5) (run : SystemRun cs) (g : STask) (Tm : Nat) : Prop :=
  ∀ (h : g.1 < cs.size) (hm : g.2 < (cs[g.1]'h).n),
    (run g.1 h).nominal ⟨g.2, hm⟩ 0 ≤ Tm ∧
      ∀ k, (run g.1 h).nominal ⟨g.2, hm⟩ (k + 1) ≤ (run g.1 h).nominal ⟨g.2, hm⟩ k + Tm

/-- **The cache streams' premises**: each delivered cache stream is delivered
as stated, and each reader with a stated tick gap keeps it. -/
structure CacheDelivers (cs : Array Case5) (cc : Array StreamFacts) (run : SystemRun cs)
    (Dc : Nat → Option Delivery) (tmax : STask → Option Nat) : Prop where
  flat : ∀ c st w, cc[c]? = some st → Dc c = some w → CacheFlat cs run st w
  gap : ∀ g Tm, tmax g = some Tm → TickGap cs run g Tm

/-! ## The run premises of a curve hop -/

/-- What the run did with a curve hop: producer job `k`'s message, emitted at
`e k`, released consumer job `τ k` after `d k`. -/
structure CurveDelivery where
  τ : Nat → Nat
  e : Nat → Nat
  d : Nat → Nat

/-- `Takes`, on the flat view. -/
structure CurveFlat (cs : Array Case5) (run : SystemRun cs) (st : CurveFacts) (w : CurveDelivery) :
    Prop where
  vp : Valid cs st.producer
  vc : Valid cs st.consumer
  early : ∀ k, relT cs run st.producer k ≤ w.e k
  emits : ∀ k t, DoneT cs run st.producer k t → w.e k ≤ t
  dmax : ∀ k, w.d k ≤ st.dmax
  released : ∀ k, relT cs run st.consumer (w.τ k) = w.e k + w.d k
  inj : ∀ k k', w.τ k = w.τ k' → k = k'

/-- **The curve hops' premise**: each delivered curve hop takes its producer's
messages (`Takes`). -/
def CurveDelivers (cs : Array Case5) (kc : Array CurveFacts) (run : SystemRun cs)
    (Dk : Nat → Option CurveDelivery) : Prop :=
  ∀ k st w, kc[k]? = some st → Dk k = some w →
    ∃ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      Takes st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc) ⟨_, hcm⟩
        w.τ w.e w.d

theorem curveFlat {cs : Array Case5} {kc : Array CurveFacts} {run : SystemRun cs}
    {Dk : Nat → Option CurveDelivery} (h : CurveDelivers cs kc run Dk) {k : Nat} {st : CurveFacts}
    {w : CurveDelivery} (hst : kc[k]? = some st) (hw : Dk k = some w) : CurveFlat cs run st w := by
  obtain ⟨hp, hc, hpm, hcm, T⟩ := h k st w hst hw
  refine ⟨⟨hp, hpm⟩, ⟨hc, hcm⟩, fun k => ?_, fun k t ht => ?_, T.dmax, fun k => ?_, T.inj⟩
  · rw [relT_eq hp hpm]; exact T.early k
  · obtain ⟨_, _, hdn⟩ := ht
    exact T.emits k t hdn
  · rw [relT_eq hc hcm]; exact T.released k

/-- **The curve hop, on the run**: the producer's job `a`, done by
`relT p a + R_p`, releases the consumer's job `τ a` by `relT p a + R_p + dmax`,
and that job is done `R_c` later. No wait term: the consumer's curve is a
premise about its arrivals, not a shaper, so the message releases its job when
it arrives. -/
theorem curve_hop {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {st : CurveFacts} {w : CurveDelivery} (hF : CurveFlat cs run st w)
    {Rp Rc : Nat} (hbp : boundT cs ss st.producer = some Rp)
    (hbc : boundT cs ss st.consumer = some Rc) (a : Nat) :
    relT cs run st.consumer (w.τ a) ≤ relT cs run st.producer a + Rp + st.dmax ∧
      DoneT cs run st.consumer (w.τ a) (relT cs run st.producer a + Rp + st.dmax + Rc) := by
  obtain ⟨_, hdp⟩ := bound_done hk hbp
  obtain ⟨_, hdc⟩ := bound_done hk hbc
  have he := hF.emits a _ (hdp a)
  have hr := hF.released a
  have hd := hF.dmax a
  have hrel : relT cs run st.consumer (w.τ a) ≤ relT cs run st.producer a + Rp + st.dmax := by omega
  exact ⟨hrel, doneT_mono (Nat.add_le_add_right hrel Rc) (hdc (w.τ a))⟩

/-! ## Facts of a bounded task -/

/-- A bounded task's releases are kept. -/
theorem bound_kept {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {g : STask} {R : Nat} (hb : boundT cs ss g = some R) :
    ∃ (h : g.1 < cs.size) (hm : g.2 < (cs[g.1]'h).n), (cs[g.1]'h).Kept (run g.1 h) ⟨g.2, hm⟩ := by
  unfold boundT at hb
  split at hb
  · next h =>
    obtain ⟨hm, hrel, -⟩ := Case5.done_of_bound hb
    exact ⟨h, hm, kept_of_rel hk (established_meets hk _ (Nat.le_refl _)) h _ (hrel _ (Nat.le_refl _))⟩
  · exact absurd hb (by simp)

theorem vPer_eq {cs : Array Case5} {g : STask} (h : g.1 < cs.size) (hm : g.2 < (cs[g.1]'h).n) :
    vPer cs g = ((cs[g.1]'h).f.task ⟨g.2, hm⟩).period := by
  simp [vPer, views, h, Case5.view_period hm]

theorem vJit_eq {cs : Array Case5} {g : STask} (h : g.1 < cs.size) (hm : g.2 < (cs[g.1]'h).n) :
    vJit cs g = ((cs[g.1]'h).f.task ⟨g.2, hm⟩).jitter := by
  simp [vJit, views, h, Case5.view_jitter hm]

theorem vStated_eq {cs : Array Case5} {g : STask} (h : g.1 < cs.size) :
    vStated cs g = (cs[g.1]'h).stated g.2 := by
  simp [vStated, views, h, Case5.view]

/-- A task's kept releases, in the flat names. -/
theorem kept_flat {cs : Array Case5} {run : SystemRun cs} {g : STask} {h : g.1 < cs.size}
    {hm : g.2 < (cs[g.1]'h).n} (hK : (cs[g.1]'h).Kept (run g.1 h) ⟨g.2, hm⟩) :
    (∀ k, (run g.1 h).nominal ⟨g.2, hm⟩ k + vPer cs g ≤ (run g.1 h).nominal ⟨g.2, hm⟩ (k + 1)) ∧
      (∀ k, (run g.1 h).nominal ⟨g.2, hm⟩ k ≤ relT cs run g k) ∧
      (∀ k, relT cs run g k ≤ (run g.1 h).nominal ⟨g.2, hm⟩ k + vJit cs g) := by
  rw [vPer_eq h hm, vJit_eq h hm]
  refine ⟨hK.apart, fun k => ?_, fun k => ?_⟩
  · rw [relT_eq h hm]; exact hK.not_early k
  · rw [relT_eq h hm]; exact hK.late_by k

/-- A walk that succeeds has its first task answered `bounded`. -/
theorem walkS_bound {cs : Array Case5} {ss cc : Array StreamFacts} {kc : Array CurveFacts}
    {tmax : STask → Option Nat} {g : STask} {hops : List Hop} {tot : Nat}
    (h : walkS cs ss cc kc tmax g hops = .ok tot) :
    ∃ R, boundT cs ss g = some R := by
  cases hops with
  | nil =>
    simp only [walkS] at h
    split at h
    · next R hb => exact ⟨R, hb⟩
    · cases h
  | cons x rest =>
    cases x <;>
    · simp only [walkS] at h
      split at h
      · cases h
      · next R hb => exact ⟨R, hb⟩

/-! ## Soundness on job indices -/

variable {cs : Array Case5} {ss cc : Array StreamFacts} {kc : Array CurveFacts} {run : SystemRun cs}
  {N : Names} {D Dc : Nat → Option Delivery} {Dk : Nat → Option CurveDelivery}
  {tmax : STask → Option Nat}

/-- **One cache hop, on the run**: the facts `walkS` checks and the cache's run
premises give `fresh_cache`'s, so the reader's `cacheLin` is fresh by
`τ + R + dmax + Tmax + J_r`; and the arrivals are in order. -/
theorem fresh_cache_hop (hk : Keeps cs ss run) (hc : CacheDelivers cs cc run Dc tmax)
    {g : STask} {R c Tm k0 τ : Nat} {st : StreamFacts} {w : Delivery} {lin : Nat → Nat}
    (hb : boundT cs ss g = some R) (hst : cc[c]? = some st) (hp' : st.producer = g)
    (hTm : tmax st.consumer = some Tm)
    (hr0 : ¬(vStated cs st.consumer = false ∨ vPer cs st.consumer = 0))
    (hord0 : ¬(vPer cs g = 0 ∨ ¬vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin))
    (hw' : Dc c = some w) (hf : FreshBy (relT cs run g) lin k0 τ) :
    ∃ hgrow : ∀ j, j ≤ w.e j + w.d j, Mono (fun j => w.e j + w.d j) ∧
      FreshBy (relT cs run st.consumer)
        (cacheLin lin w.σ (fun j => w.e j + w.d j) hgrow (relT cs run st.consumer)) k0
        (τ + R + st.dmax + Tm + vJit cs st.consumer) := by
  have hF := hc.flat c st w hst hw'
  have hFbest := hF.best
  have hFemits := hF.emits
  rw [hp'] at hFbest hFemits
  obtain ⟨_, hdone⟩ := bound_done hk hb
  obtain ⟨hgp, hgm, hKp⟩ := bound_kept hk hb
  obtain ⟨hap, hearp, hlatp⟩ := kept_flat hKp
  have hPp : 0 < vPer cs g := by
    rcases Nat.eq_zero_or_pos (vPer cs g) with h0 | h0
    · exact absurd (Or.inl h0) hord0
    · exact h0
  have hcond : vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin :=
    Classical.byContradiction fun hn => hord0 (Or.inr hn)
  have hgrow := arrivals_grow (d := w.d) hPp hap hearp hF.mono hFbest
  have hordA := arrivals_in_order (d := w.d) (Donep := DoneT cs run g) hap hearp hlatp
    hF.mono hFbest hdone hFemits hF.dmin hF.dmax hcond
  have hstated : vStated cs st.consumer = true ∧ 0 < vPer cs st.consumer := by
    constructor
    · cases h' : vStated cs st.consumer
      · exact absurd (Or.inl h') hr0
      · rfl
    · rcases Nat.eq_zero_or_pos (vPer cs st.consumer) with h0 | h0
      · exact absurd (Or.inr h0) hr0
      · exact h0
  obtain ⟨hrc, hrm⟩ := hF.vc
  have hKr : (cs[st.consumer.1]'hrc).Kept (run _ hrc) ⟨_, hrm⟩ :=
    hk.stated _ hrc ⟨_, hrm⟩ (by rw [← vStated_eq hrc]; exact hstated.1)
  obtain ⟨hapr, hearr, hlatr⟩ := kept_flat hKr
  obtain ⟨hg0, hgap⟩ := hc.gap _ Tm hTm hrc hrm
  have hin : Mono (relT cs run st.consumer) := mono_of_succ fun k => by
    rw [relT_eq hrc hrm, relT_eq hrc hrm]; exact hk.in_order _ hrc _ k
  exact ⟨hgrow, hordA, fresh_cache (Donep := DoneT cs run g) (d := w.d) hf hdone hFemits hF.dmax
    hF.lossless hF.mono hgrow hordA hg0 hgap (nominal_unbounded hstated.2 hapr) hearr hlatr hin⟩

/-- **After a curve hop the walk carries one job**: a job of the first task
released by `τ`, on a walk with no cache hop, gives a job of the last task
released and done by `τ` plus the route's total. -/
theorem walkS_point_done (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hkd : CurveDelivers cs kc run Dk) :
    ∀ (hops : List Hop) (g : STask) (tot τ a : Nat),
      walkS cs ss cc kc tmax g hops = .ok tot → hops.any Hop.isCache = false →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w) →
      relT cs run g a ≤ τ →
      ∃ a', relT cs run (lastS ss cc kc g hops) a' ≤ τ + tot ∧
        DoneT cs run (lastS ss cc kc g hops) a' (τ + tot)
  | [], g, tot, τ, a, hw, _, _, _, ha => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨_, hdone⟩ := bound_done hk hb
      exact ⟨a, by simp only [lastS]; omega, doneT_mono (Nat.add_le_add_right ha R) (hdone a)⟩
    · cases hw
  | .rel s :: rest, g, tot, τ, a, hw, hnc, hD, hK, ha => by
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
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              have hdl : Dlv ss D s st w := ⟨hst, hw'⟩
              have hL := linkFlat hd hdl
              obtain ⟨_, hdone⟩ := bound_done hk hb
              obtain ⟨j, hj⟩ := hd.lossless s st w hdl a
              have he := hL.emits j _ (by rw [hj, hp']; exact hdone a)
              have hrel := hL.released j
              have hdm := hL.dmax j
              obtain ⟨a', h1, h2⟩ := walkS_point_done hk hd hkd rest st.consumer tot' (τ + R + st.dmax) j
                hr (by simpa [Hop.isCache] using hnc)
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk')) (by omega)
              simp only [lastS, hst]
              exact ⟨a', by omega, doneT_mono (by omega) h2⟩
  | .cache _ :: _, _, _, _, _, _, hnc, _, _, _ => by simp [Hop.isCache] at hnc
  | .curve k :: rest, g, tot, τ, a, hw, _, hD, hK, ha => by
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
              · next tot' hr =>
                obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
                have hp' : st.producer = g := by simpa using hp
                obtain ⟨w, hw'⟩ := hK k (List.mem_cons_self ..)
                have hF := curveFlat hkd hst hw'
                obtain ⟨_, hdone⟩ := bound_done hk hb
                have he := hF.emits a _ (by rw [hp']; exact hdone a)
                have hrel := hF.released a
                have hdm := hF.dmax a
                obtain ⟨a', h1, h2⟩ := walkS_point_done hk hd hkd rest st.consumer tot' (τ + R + st.dmax)
                  (w.τ a) hr (by simpa using hnc)
                  (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                  (fun k' hk' => hK k' (List.mem_cons_of_mem _ hk')) (by omega)
                simp only [lastS, hst]
                exact ⟨a', by omega, doneT_mono (by omega) h2⟩

/-- **A walked route keeps freshness**: a fresh job of the first task released
by `τ` gives a fresh job of the last task done by `τ` plus the route's total. -/
theorem walkS_fresh (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) :
    ∀ (hops : List Hop) (g : STask) (tot k0 τ : Nat) (lin : Nat → Nat),
      walkS cs ss cc kc tmax g hops = .ok tot →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w) →
      (∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w) →
      FreshBy (relT cs run g) lin k0 τ →
      ∃ (lin' : Nat → Nat) (a : Nat), k0 ≤ lin' a ∧ DoneT cs run (lastS ss cc kc g hops) a (τ + tot)
  | [], g, tot, k0, τ, lin, hw, _, _, _, ⟨_, a, ha, hk0⟩ => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨_, hdone⟩ := bound_done hk hb
      exact ⟨lin, a, hk0, doneT_mono (Nat.add_le_add_right ha R) (hdone a)⟩
    · cases hw
  | .rel s :: rest, g, tot, k0, τ, lin, hw, hD, hC, hK, hf => by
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
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              have hdl : Dlv ss D s st w := ⟨hst, hw'⟩
              have hL := linkFlat hd hdl
              obtain ⟨_, hdone⟩ := bound_done hk hb
              have hf' := fresh_release (relc := relT cs run st.consumer) (Donep := DoneT cs run g)
                (d := w.d) hf hdone (by rw [← hp']; exact hL.emits) hL.dmax hL.released
                (hd.lossless s st w hdl) hL.mono
              obtain ⟨lin', a, h1, h2⟩ := walkS_fresh hk hd hc hkd rest st.consumer tot' k0 _ _ hr
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun c hc' => hC c (List.mem_cons_of_mem _ hc'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk')) hf'
              refine ⟨lin', a, h1, ?_⟩
              simp only [lastS, hst]
              exact doneT_mono (by omega) h2
  | .cache c :: rest, g, tot, k0, τ, lin, hw, hD, hC, hK, hf => by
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
                  have hp' : st.producer = g := by simpa using hp
                  obtain ⟨w, hw'⟩ := hC c (List.mem_cons_self ..)
                  obtain ⟨hgrow, _, hf'⟩ := fresh_cache_hop hk hc hb hst hp' hTm hr0 hord0 hw' hf
                  obtain ⟨lin', a, h1, h2⟩ := walkS_fresh hk hd hc hkd rest st.consumer tot' k0 _ _ hr
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc'))
                    (fun k hk' => hK k (List.mem_cons_of_mem _ hk')) hf'
                  refine ⟨lin', a, h1, ?_⟩
                  simp only [lastS, hst]
                  exact doneT_mono (by omega) h2
  | .curve k :: rest, g, tot, k0, τ, lin, hw, hD, _, hK, ⟨_, a, ha, _⟩ => by
    obtain ⟨a', _, h2⟩ := walkS_point_done hk hd hkd (.curve k :: rest) g tot τ a hw
      (by
        simp only [walkS] at hw
        split at hw
        · cases hw
        · split at hw
          · cases hw
          · split at hw
            · cases hw
            · split at hw
              · cases hw
              · split at hw
                · cases hw
                · next hnc => simpa [Hop.isCache] using hnc) hD hK ha
    exact ⟨fun _ => k0, a', Nat.le_refl _, h2⟩

end RlmProofs.Link
