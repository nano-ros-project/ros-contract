import RlmProofs.Link.SampledRoute

/-!
# The system trace with caches (#225 (A), format 19)

`sysTrace` has no cache. `sysTraceC` adds a cache stream's events to it and
changes nothing else (`sysTraceC_noCache`): with no cache streams it is
`sysTrace`, so no existing statement moves.

A cache stream `c` (`cc[c]`, delivered as `Dc c`) adds three kinds of event:
- the producer's job `σ j` **emits** on the cache's output `csout c` at `e j`;
- the reader **takes** it into the cache at its arrival, `e j + d j`, which
  releases nothing;
- reader job `a` **reads** the latest arrival at or before its release, at its
  release. "At or before" is the **tie premise**: a value arriving at the
  instant of a release is read by it, i.e. the executor delivers into the cache
  before the timer's callback reads it in the same tick (`assumed.tie`).

`CNames` names the cache endpoints.

A curve hop `k` (`kc[k]`, delivered as `Dk k`, named by `KN`, ros-contract
#237) adds its own events (`curveEv`): the producer's job `k'` emits on
`csout k` at `e k'`, the consumer takes the message at its arrival, and the
job it releases, `τ k'`, reads it at its release. With no cache streams and no
curve hops `sysTraceC` is `sysTrace`.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- The endpoints of the cache streams: the producer's publisher, the
reader's cache. -/
structure CNames where
  csout : Nat → EndpointName
  csin : Nat → EndpointName

section Trace

variable (cs : Array Case5) (cc : Array StreamFacts) (run : SystemRun cs) (N : Names) (CN : CNames)
  (Dc : Nat → Option Delivery)

/-- **A cache stream's events.** -/
def cacheEv : Trace := fun te =>
  match te.ev with
  | .emit Nn P k E m => ∃ c st w j, cc[c]? = some st ∧ Dc c = some w ∧ Nn = N.node st.producer ∧
      P = N.path st.producer ∧ E = CN.csout c ∧ k = w.σ j ∧ m = N.msg st.producer (w.σ j) E ∧
      te.t = w.e j
  | .take Nn E i m => i = 0 ∧ ∃ c st w j, cc[c]? = some st ∧ Dc c = some w ∧
      Nn = N.node st.consumer ∧ E = CN.csin c ∧
      m = N.msg st.producer (w.σ j) (CN.csout c) ∧ te.t = w.e j + w.d j
  | .read Nn P a E i m => i = 0 ∧ ∃ c st w j, cc[c]? = some st ∧ Dc c = some w ∧
      Nn = N.node st.consumer ∧ P = N.path st.consumer ∧ E = CN.csin c ∧
      m = N.msg st.producer (w.σ j) (CN.csout c) ∧ te.t = relT cs run st.consumer a ∧
      w.e j + w.d j ≤ relT cs run st.consumer a ∧
      ∀ j', w.e j' + w.d j' ≤ relT cs run st.consumer a → j' ≤ j
  | _ => False

variable (ss : Array StreamFacts) (D : Nat → Option Delivery)
  (kc : Array CurveFacts) (KN : CNames) (Dk : Nat → Option CurveDelivery)

/-- **A curve hop's events** (ros-contract #237), named by `KN`:
- the producer's job `k`, if it sends (`sends k`), **emits** on the hop's
  output `csout k'` at `e k`;
- the consumer **takes** it at its arrival, `e k + d k`;
- the consumer's job `τ k`, released at that arrival, **reads** it at its
  release.

A producer job that does not send emits nothing here, and the consumer's other
jobs, released by other publishers, read nothing here. -/
def curveEv : Trace := fun te =>
  match te.ev with
  | .emit Nn P k E m => ∃ c st w, kc[c]? = some st ∧ Dk c = some w ∧ w.sends k ∧
      Nn = N.node st.producer ∧ P = N.path st.producer ∧ E = KN.csout c ∧
      m = N.msg st.producer k E ∧ te.t = w.e k
  | .take Nn E i m => i = 0 ∧ ∃ c st w k, kc[c]? = some st ∧ Dk c = some w ∧ w.sends k ∧
      Nn = N.node st.consumer ∧ E = KN.csin c ∧ m = N.msg st.producer k (KN.csout c) ∧
      te.t = w.e k + w.d k
  | .read Nn P a E i m => i = 0 ∧ ∃ c st w k, kc[c]? = some st ∧ Dk c = some w ∧ w.sends k ∧
      Nn = N.node st.consumer ∧ P = N.path st.consumer ∧ E = KN.csin c ∧ a = w.τ k ∧
      m = N.msg st.producer k (KN.csout c) ∧ te.t = relT cs run st.consumer a
  | _ => False

/-- **The system's trace with its caches and curve hops.** -/
def sysTraceC : Trace := fun te =>
  sysTrace cs ss run N D te ∨ cacheEv cs cc run N CN Dc te ∨ curveEv cs run N kc KN Dk te

/-- **No cache streams and no curve hops, no change.** -/
theorem sysTraceC_noCache (h : ∀ c : Nat, cc[c]? = none) (hk : ∀ k : Nat, kc[k]? = none) :
    sysTraceC cs cc run N CN Dc ss D kc KN Dk = sysTrace cs ss run N D := by
  funext te
  apply propext
  constructor
  · rintro (h' | h' | h')
    · exact h'
    · unfold cacheEv at h'
      split at h'
      · obtain ⟨c, _, _, _, hc, _⟩ := h'; rw [h c] at hc; cases hc
      · obtain ⟨_, c, _, _, _, hc, _⟩ := h'; rw [h c] at hc; cases hc
      · obtain ⟨_, c, _, _, _, hc, _⟩ := h'; rw [h c] at hc; cases hc
      · exact h'.elim
    · unfold curveEv at h'
      split at h'
      · obtain ⟨c, _, _, hc, _⟩ := h'; rw [hk c] at hc; cases hc
      · obtain ⟨_, c, _, _, _, hc, _⟩ := h'; rw [hk c] at hc; cases hc
      · obtain ⟨_, c, _, _, _, hc, _⟩ := h'; rw [hk c] at hc; cases hc
      · exact h'.elim
  · exact Or.inl

end Trace

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

abbrev σC (cs : Array Case5) (cc ss : Array StreamFacts) (run : SystemRun cs) (N : Names) (CN : CNames)
    (D Dc : Nat → Option Delivery) (kc : Array CurveFacts) (KN : CNames)
    (Dk : Nat → Option CurveDelivery) : Trace := sysTraceC cs cc run N CN Dc ss D kc KN Dk

theorem σC_of_σS {e : Event} {t : Nat} (h : (σS cs ss run N D).Has e t) :
    (σC cs cc ss run N CN D Dc kc KN Dk).Has e t := Or.inl h

/-- **An emission is no earlier than its job's release.** -/
theorem emit_after_release (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {g : STask} (hg : Valid cs g) {a : Nat} {E : EndpointName} {m : MsgId} {t : Nat}
    (he : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a E m) t) :
    relT cs run g a ≤ t := by
  rcases he with he | he | he
  · obtain ⟨g', hg', hn, hp, _, _, rfl, hor⟩ := sys_has_emit.mp he
    obtain rfl := hd.inj _ _ hg hg' hn hp
    rcases hor with ⟨⟨s, st, w, j⟩, hdl, hprod, hout, hσ⟩ | ⟨T, hT, hdone⟩
    · simp only at hdl hprod hout hσ
      have he' := emitT_stream hd hdl j
      rw [hprod, hout, hσ] at he'
      rw [he']
      have := (linkFlat hd hdl).best j
      rw [hprod, hσ] at this
      omega
    · by_cases hx : ∃ x, AsStream ss N D g a E x
      · obtain ⟨⟨s, st, w, j⟩, hdl, hprod, hout, hσ⟩ := hx
        simp only at hdl hprod hout hσ
        have he' := emitT_stream hd hdl j
        rw [hprod, hout, hσ] at he'
        rw [he']
        have := (linkFlat hd hdl).best j
        rw [hprod, hσ] at this
        omega
      · exact (emitT_done hx hT hdone).1
  · obtain ⟨c, st, w, j, hst, hw, hn, hp, _, rfl, _, rfl⟩ := he
    have hF := hc.flat c st w hst hw
    obtain rfl := hd.inj _ _ hg hF.vp hn hp
    have := hF.best j
    omega
  · obtain ⟨c, st, w, hst, hw, hs, hn, hp, _, _, rfl⟩ := he
    have hF := curveFlat hkd hst hw
    obtain rfl := hd.inj _ _ hg hF.vp hn hp
    exact hF.early a hs

/-! ## Freshness on the trace -/

/-- **A task's freshness, on the trace**: `FreshBy`, a positive `k0` (so a
lineage of `0`, a reader that read nothing, is never fresh), and every
emission of a fresh job reflects the change. -/
def FreshR (σ : Trace) (New : MsgId → Prop) (N : Names) (cs : Array Case5) (run : SystemRun cs)
    (g : STask) (lin : Nat → Nat) (k0 τ : Nat) : Prop :=
  0 < k0 ∧ FreshBy (relT cs run g) lin k0 τ ∧
    ∀ a, k0 ≤ lin a → ∀ E m t, σ.Has (.emit (N.node g) (N.path g) a E m) t → Reflects σ New m

/-- **Job `a` of `g` read the change**: at its release it read a message that
reflects it. -/
def ReadsChange (σ : Trace) (New : MsgId → Prop) (N : Names) (cs : Array Case5) (run : SystemRun cs)
    (g : STask) (a : Nat) : Prop :=
  ∃ E i m, σ.Has (.read (N.node g) (N.path g) a E i m) (relT cs run g a) ∧ Reflects σ New m

/-- `FreshR`, and every fresh job read the change. A route's first task may be
fresh without reading it (a watchdog's report is the change itself); every
task a hop reaches reads it. -/
def FreshRC (σ : Trace) (New : MsgId → Prop) (N : Names) (cs : Array Case5) (run : SystemRun cs)
    (g : STask) (lin : Nat → Nat) (k0 τ : Nat) : Prop :=
  FreshR σ New N cs run g lin k0 τ ∧ ∀ a, k0 ≤ lin a → ReadsChange σ New N cs run g a

/-- A job that read, at its release, a message that reflects the change emits
only messages that reflect it. -/
theorem reflects_of_read (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {New : MsgId → Prop} {g : STask} (hg : Valid cs g) {a i : Nat} {E : EndpointName} {m : MsgId}
    (hr : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node g) (N.path g) a E i m) (relT cs run g a))
    (hm : Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m) :
    ∀ E' m' t, (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a E' m') t →
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m' :=
  fun _ _ _ he => hm.madeFrom ⟨_, _, _, _, _, _, _, _, hr, he, emit_after_release hd hc hkd hg he⟩

/-- **A releasing stream keeps freshness on the trace.** -/
theorem freshR_release (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {New : MsgId → Prop} {g : STask} {R s : Nat}
    {st : StreamFacts} {w : Delivery} {lin : Nat → Nat} {k0 τ : Nat}
    (hb : boundT cs ss g = some R) (hdl : Dlv ss D s st w) (hp : st.producer = g)
    (hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ) :
    FreshRC (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer (lin ∘ w.σ) k0
      (τ + R + st.dmax) := by
  obtain ⟨hk0, hfb, hrefl⟩ := hf
  have hL := linkFlat hd hdl
  obtain ⟨_, hdone⟩ := bound_done hk hb
  have hrc : ∀ a, k0 ≤ (lin ∘ w.σ) a →
      ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer a := by
    intro a ha
    have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node st.consumer)
        (N.path st.consumer) a (N.sin s) 0 (N.msg st.producer (w.σ a) (N.sout s)))
        (relT cs run st.consumer a) :=
      σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inl ⟨s, st, w, hdl, rfl, rfl, rfl, rfl, rfl⟩⟩)
    have hemit : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) (w.σ a)
        (N.sout s) (N.msg st.producer (w.σ a) (N.sout s))) (w.e a) := by
      rw [← hp]
      exact σC_of_σS (sys_has_emit.mpr ⟨st.producer, hL.vp, rfl, rfl, hd.sout_mem s st w hdl, rfl,
        (emitT_stream hd hdl a).symm, Or.inl ⟨(s, st, w, a), hdl, rfl, rfl, rfl⟩⟩)
    exact ⟨_, _, _, hread, hrefl _ ha _ _ _ hemit⟩
  refine ⟨⟨hk0, fresh_release (relc := relT cs run st.consumer) (Donep := DoneT cs run g) (d := w.d)
    hfb hdone (by rw [← hp]; exact hL.emits) hL.dmax hL.released (hd.lossless s st w hdl) hL.mono,
    fun a ha => ?_⟩, hrc⟩
  obtain ⟨_, _, _, hr, hm⟩ := hrc a ha
  exact reflects_of_read hd hc hkd hL.vc hr hm

/-- **A cache keeps freshness on the trace.** -/
theorem freshR_cache (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {New : MsgId → Prop} {g : STask} {R c Tm : Nat}
    {st : StreamFacts} {w : Delivery} {lin : Nat → Nat} {k0 τ : Nat}
    (hb : boundT cs ss g = some R) (hst : cc[c]? = some st) (hp : st.producer = g)
    (hTm : tmax st.consumer = some Tm)
    (hr0 : ¬(vStated cs st.consumer = false ∨ vPer cs st.consumer = 0))
    (hord0 : ¬(vPer cs g = 0 ∨ ¬vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin))
    (hw : Dc c = some w) (hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ) :
    ∃ lin', FreshRC (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer lin' k0
      (τ + R + st.dmax + Tm + vJit cs st.consumer) := by
  obtain ⟨hk0, hfb, hrefl⟩ := hf
  obtain ⟨hgrow, hord, hfb'⟩ := fresh_cache_hop hk hc hb hst hp hTm hr0 hord0 hw hfb
  have hF := hc.flat c st w hst hw
  have hrc : ∀ a, k0 ≤ cacheLin lin w.σ (fun j => w.e j + w.d j) hgrow (relT cs run st.consumer) a →
      ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer a := by
    intro a ha
    unfold cacheLin at ha
    split at ha
    · next harr =>
      let jl := latest (fun j => w.e j + w.d j) hgrow (relT cs run st.consumer a)
      have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node st.consumer) (N.path st.consumer) a
          (CN.csin c) 0 (N.msg st.producer (w.σ jl) (CN.csout c))) (relT cs run st.consumer a) :=
        Or.inr (Or.inl ⟨rfl, c, st, w, jl, hst, hw, rfl, rfl, rfl, rfl, rfl, harr,
          fun _ hj' => le_latest hgrow hord hj'⟩)
      have hemit : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) (w.σ jl) (CN.csout c)
          (N.msg st.producer (w.σ jl) (CN.csout c))) (w.e jl) := by
        rw [← hp]
        exact Or.inr (Or.inl ⟨c, st, w, jl, hst, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact ⟨_, _, _, hread, hrefl _ ha _ _ _ hemit⟩
    · omega
  refine ⟨_, ⟨hk0, hfb', fun a ha => ?_⟩, hrc⟩
  obtain ⟨_, _, _, hr, hm⟩ := hrc a ha
  exact reflects_of_read hd hc hkd hF.vc hr hm

end RlmProofs.Link
