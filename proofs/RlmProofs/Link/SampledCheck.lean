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

the last task emits on `fin`, by `t + B`, a message that reflects the change.
Here `t` is the release of the input's job `k0`, or the entry producer's emit
of job `p0`.

Unlike the format 7 bound, this one is not bounded below by `t`. The emitting
job is fresh, but a lineage carries no clock.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat}

/-- **A walked route keeps freshness on the trace**: a fresh first task by `τ`
gives a fresh job of the last task, released by `τ + total`, done by then,
every emission of which reflects the change. -/
theorem walkS_reflects (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (New : MsgId → Prop) :
    ∀ (hops : List Hop) (g : STask) (tot k0 τ : Nat) (lin : Nat → Nat),
      walkS cs ss cc tmax g hops = .ok tot →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w) →
      FreshR (σC cs cc ss run N CN D Dc) New N cs run g lin k0 τ →
      ∃ a, relT cs run (lastS ss cc g hops) a ≤ τ + tot ∧
        DoneT cs run (lastS ss cc g hops) a (τ + tot) ∧
        ∀ E m t, (σC cs cc ss run N CN D Dc).Has
          (.emit (N.node (lastS ss cc g hops)) (N.path (lastS ss cc g hops)) a E m) t →
          Reflects (σC cs cc ss run N CN D Dc) New m
  | [], g, tot, k0, τ, lin, hw, _, _, ⟨_, ⟨_, a, ha, hk0⟩, hrefl⟩ => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨_, hdone⟩ := bound_done hk hb
      exact ⟨a, by simp only [lastS]; omega, doneT_mono (Nat.add_le_add_right ha R) (hdone a),
        hrefl a hk0⟩
    · cases hw
  | .rel s :: rest, g, tot, k0, τ, lin, hw, hD, hC, hf => by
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
              have hf' := freshR_release hk hd hc hb ⟨hst, hw'⟩ (by simpa using hp) hf
              obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc New rest st.consumer tot' k0 _ _ hr
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun c hc' => hC c (List.mem_cons_of_mem _ hc')) hf'
              simp only [lastS, hst]
              exact ⟨a, by omega, doneT_mono (by omega) h2, h3⟩
  | .cache c :: rest, g, tot, k0, τ, lin, hw, hD, hC, hf => by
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
                  obtain ⟨lin', hf'⟩ := freshR_cache hk hd hc hb hst (by simpa using hp) hTm hr0 hord0 hw' hf
                  obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc New rest st.consumer tot' k0 _ _ hr
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')) hf'
                  simp only [lastS, hst]
                  exact ⟨a, by omega, doneT_mono (by omega) h2, h3⟩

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
def sampledCheck (cs : Array Case5) (ss cc : Array StreamFacts) (tmax : STask → Option Nat)
    (g : STask) (hops : List Hop) (B : Nat) : SampledAnswer :=
  match walkS cs ss cc tmax g hops with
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
def sampledEntryCheck (cs : Array Case5) (ss cc : Array StreamFacts) (tmax : STask → Option Nat)
    (e : Nat) (g : STask) (hops : List Hop) (B : Nat) : SampledEntryAnswer :=
  match entryDmax cs ss e g with
  | .error w => .unknownEntry w
  | .ok d =>
    match walkS cs ss cc tmax g hops with
    | .error w => .unknown w
    | .ok tot => if d + tot ≤ B then .certified (d + tot) else .exceeds (d + tot)

/-- The end of the route: a fresh job's emission on `fin`, by `τ + tot`. -/
theorem route_end_reflects (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) {New : MsgId → Prop} {g : STask} {hops : List Hop}
    {tot k0 τ : Nat} {lin : Nat → Nat} (hw : walkS cs ss cc tmax g hops = .ok tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hf : FreshR (σC cs cc ss run N CN D Dc) New N cs run g lin k0 τ)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc g hops)) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc).Has (.emit (N.node (lastS ss cc g hops))
        (N.path (lastS ss cc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc) New m' ∧ t' ≤ τ + tot := by
  obtain ⟨a, h1, h2, h3⟩ := walkS_reflects hk hd hc New hops g tot k0 τ lin hw hD hC hf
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
    (hc : CacheDelivers cs cc run Dc tmax) {g : STask} {hops : List Hop} {B tot : Nat}
    (hck : sampledCheck cs ss cc tmax g hops B = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    {X : EndpointName} (hX : N.ext g = some X) (k0 : Nat) {fin : EndpointName}
    (hfin : fin ∈ N.outs (lastS ss cc g hops)) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc).Has (.emit (N.node (lastS ss cc g hops))
        (N.path (lastS ss cc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k) m' ∧
      t' ≤ relT cs run g k0 + B := by
  unfold sampledCheck at hck
  split at hck
  · cases hck
  · next tot' hw =>
    split at hck
    · next hle =>
      obtain ⟨R, hb⟩ := walkS_bound hw
      have hg := (bound_done hk hb).1
      have hf : FreshR (σC cs cc ss run N CN D Dc) (fun m => ∃ k, k0 ≤ k ∧ m = N.extMsg g k) N cs run g
          (· + 1) (k0 + 1) (relT cs run g k0) := by
        refine ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right h 1, k0, Nat.le_refl _,
          Nat.le_refl _⟩, fun a ha => ?_⟩
        have hread : (σC cs cc ss run N CN D Dc).Has (.read (N.node g) (N.path g) a X 0 (N.extMsg g a))
            (relT cs run g a) :=
          σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inr ⟨g, X, hg, hX, rfl, rfl, rfl, rfl, rfl⟩⟩)
        have ha' : k0 + 1 ≤ a + 1 := ha
        exact reflects_of_read hd hc hg hread ⟨_, ⟨a, by omega, rfl⟩, .refl⟩
      obtain ⟨a, m', t', he, hm', ht⟩ := route_end_reflects hk hd hc hw hD hC hf hfin
      exact ⟨a, m', t', he, hm', Nat.le_trans ht (Nat.add_le_add_left hle _)⟩
    · cases hck

/-- **A certified route with sampled hops and an entry is sound.** On a run
that keeps the system and delivers its streams as stated, the entry delivered
too, a change published by the entry producer's job `p0` at `t` (and every
later job's) shows on the last task's output `fin` by `t + B`. -/
theorem sampled_entry_sound (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) {e : Nat} {g : STask} {hops : List Hop} {B tot : Nat}
    (hck : sampledEntryCheck cs ss cc tmax e g hops B = .certified tot)
    {st : StreamFacts} (hst : ss[e]? = some st) (hDe : ∃ w, D e = some w)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc g hops)) {p0 : Nat} {m : MsgId} {t : Nat}
    (emit : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) p0 (N.sout e) m) t) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc).Has (.emit (N.node (lastS ss cc g hops))
        (N.path (lastS ss cc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc)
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
        have hf : FreshR (σC cs cc ss run N CN D Dc)
            (fun m => ∃ k, p0 ≤ k ∧ m = N.msg st.producer k (N.sout e)) N cs run st.consumer
            (fun j => w.σ j + 1) (p0 + 1) (emitT cs ss run N D st.producer p0 (N.sout e) + st.dmax) := by
          refine ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right (mono_of_strict hL.mono _ _ h) 1,
            j0, ?_, by show p0 + 1 ≤ w.σ j0 + 1; omega⟩, fun a ha => ?_⟩
          · rw [ht, hL.released j0]; exact Nat.add_le_add_left (hL.dmax j0) _
          · have hread : (σC cs cc ss run N CN D Dc).Has (.read (N.node st.consumer) (N.path st.consumer) a
                (N.sin e) 0 (N.msg st.producer (w.σ a) (N.sout e))) (relT cs run st.consumer a) :=
              σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inl ⟨e, st, w, hdl, rfl, rfl, rfl, rfl, rfl⟩⟩)
            have ha' : p0 + 1 ≤ w.σ a + 1 := ha
            exact reflects_of_read hd hc hL.vc hread ⟨_, ⟨w.σ a, by omega, rfl⟩, .refl⟩
        obtain ⟨a, m', t', he, hm', ht'⟩ := route_end_reflects hk hd hc hwk hD hC hf hfin
        refine ⟨a, m', t', he, hm', Nat.le_trans ht' ?_⟩
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hle _
      · cases hck

end RlmProofs.Link
