import RlmProofs.Link.Causality

/-!
# Data age along a certified route (#251)

A certified route with sampled hops bounds **reaction**: the first emission on
`fin` that reflects a take by the route's first task comes within `B` of the
take (`sampled_route_sound`). This file bounds **data age**: every emission on
`fin`, once the route has run for `B` after the first take, reflects a take
made no earlier than `B + G` before the emission, where `G` is the longest gap
between two consecutive takes.

**Provenance.** Each value carries the set of the first task's takes it came
from (`Reflects`, through `Carries`). Through a stream the consumer takes the
message its job reads, through a cache the latest write completed before the
read, and a job's output carries every input it read. An emission's age is
its instant minus the **newest** take in its provenance.

**Two premises**, as the ruling states them:
* **Monotonicity** is proved, not assumed. It is the job lineage of
  `FreshR`: on a stream the consumer's job `j` reads producer job `σ j`, with
  `σ` increasing; on a cache a later reader job reads a later write
  (`cacheLin`, monotone). So a later job of the last task reflects a take at
  least as new. `walkS_lineage` carries one lineage for every take at once.
* **Input liveness** is stated: consecutive takes are at most `G` apart
  (`hgap`). The first task reads the outside input at each release, so its
  takes are its releases.

**The step.** An emission of the last task's job `a'` at `t'` has
lineage `k = lin a'`. It reflects take `k − 1`. The fresh job for take `k`
is a later job (its lineage exceeds `k`), released by `take k + pre`, so `a'`
was released no later, and it emits by its release plus `R_L`. So
`t' ≤ take k + tot ≤ take (k − 1) + G + tot`.

**Start-up.** The bound holds for `t' > take 0 + B`. At or before that
instant the last task may emit a value that reflects no take, and its age is
undefined, not bounded.

**Scope.** Stream and cache hops. A route with a curve hop is not covered:
a curve consumer's jobs that other publishers release read nothing on the
route, so its lineage is not monotone without a further premise. A cache's
single writer is by construction here, since a cache stream has one producer.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-! ## One cache hop's order, with no freshness premise -/

/-- The facts `walkS` checks at a cache hop give arrivals that grow and come
in order, and a reader whose releases are in order. -/
theorem cache_hop_order (hk : Keeps cs ss run) (hc : CacheDelivers cs cc run Dc tmax)
    {g : STask} {R c : Nat} {st : StreamFacts} {w : Delivery}
    (hb : boundT cs ss g = some R) (hst : cc[c]? = some st) (hp' : st.producer = g)
    (hord0 : ¬(vPer cs g = 0 ∨ ¬vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin))
    (hw' : Dc c = some w) :
    ∃ _hgrow : ∀ j, j ≤ w.e j + w.d j, Mono (fun j => w.e j + w.d j) ∧
      Mono (relT cs run st.consumer) := by
  have hF := hc.flat c st w hst hw'
  have hFbest := hF.best
  have hFemits := hF.emits
  rw [hp'] at hFbest hFemits
  obtain ⟨_, hdone⟩ := bound_done hk hb
  obtain ⟨_, _, hKp⟩ := bound_kept hk hb
  obtain ⟨hap, hearp, hlatp⟩ := kept_flat hKp
  have hPp : 0 < vPer cs g := by
    rcases Nat.eq_zero_or_pos (vPer cs g) with h0 | h0
    · exact absurd (Or.inl h0) hord0
    · exact h0
  have hcond : vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin :=
    Classical.byContradiction fun hn => hord0 (Or.inr hn)
  exact ⟨arrivals_grow (d := w.d) hPp hap hearp hF.mono hFbest,
    arrivals_in_order (d := w.d) (Donep := DoneT cs run g) hap hearp hlatp
      hF.mono hFbest hdone hFemits hF.dmin hF.dmax hcond, relT_mono hk hF.vc⟩

/-- **A cache keeps freshness on the trace, with the reader's lineage named**:
`freshR_cache` with its witness stated, so that one lineage serves every
change. -/
theorem freshR_cache_at (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {New : MsgId → Prop}
    {g : STask} {R c Tm : Nat} {st : StreamFacts} {w : Delivery} {lin : Nat → Nat} {k0 τ : Nat}
    (hb : boundT cs ss g = some R) (hst : cc[c]? = some st) (hp : st.producer = g)
    (hTm : tmax st.consumer = some Tm)
    (hr0 : ¬(vStated cs st.consumer = false ∨ vPer cs st.consumer = 0))
    (hord0 : ¬(vPer cs g = 0 ∨ ¬vJit cs g + R + st.dmax ≤ vPer cs g + st.best + st.dmin))
    (hw : Dc c = some w) (hgrow : ∀ j, j ≤ w.e j + w.d j) (hord : Mono fun j => w.e j + w.d j)
    (hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ) :
    FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run st.consumer
      (cacheLin lin w.σ (fun j => w.e j + w.d j) hgrow (relT cs run st.consumer)) k0
      (τ + R + st.dmax + Tm + vJit cs st.consumer) := by
  obtain ⟨hk0, hfb, hrefl⟩ := hf
  obtain ⟨_, _, hfb'⟩ := fresh_cache_hop hk hc hb hst hp hTm hr0 hord0 hw hfb
  have hF := hc.flat c st w hst hw
  refine ⟨hk0, hfb', fun a ha => ?_⟩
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
    exact reflects_of_read hd hc hkd hF.vc hread (hrefl _ ha _ _ _ hemit)
  · omega

/-! ## One lineage for every change -/

/-- **A walked route keeps one lineage for every change.** On a walk of stream
and cache hops, the last task has a monotone lineage `linL`, the route's total
splits as `pre + R_L` (`R_L` the last task's bound), and for every change a
fresh first task by `τ` gives a fresh last task by `τ + pre`, with the same
`linL`. -/
theorem walkS_lineage (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) :
    ∀ (hops : List Hop) (g : STask) (tot : Nat) (lin : Nat → Nat),
      walkS cs ss cc kc tmax g hops = .ok tot →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w) →
      (∀ k, Hop.curve k ∉ hops) → Mono lin →
      ∃ (linL : Nat → Nat) (pre RL : Nat), tot = pre + RL ∧
        boundT cs ss (lastS ss cc kc g hops) = some RL ∧ Mono linL ∧
        ∀ (New : MsgId → Prop) (k0 τ : Nat),
          FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run g lin k0 τ →
          FreshR (σC cs cc ss run N CN D Dc kc KN Dk) New N cs run (lastS ss cc kc g hops) linL k0 (τ + pre)
  | [], g, tot, lin, hw, _, _, _, hmono => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      exact ⟨lin, 0, R, by omega, by simpa only [lastS] using hb, hmono,
        fun _ _ _ hf => by simpa only [lastS, Nat.add_zero] using hf⟩
    · cases hw
  | .rel s :: rest, g, tot, lin, hw, hD, hC, hK, hmono => by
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
              obtain ⟨linL, pre', RL, htot, hbL, hmL, hF⟩ := walkS_lineage hk hd hc hkd rest st.consumer
                tot' (lin ∘ w.σ) hr (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun c hc' => hC c (List.mem_cons_of_mem _ hc'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                (hmono.comp (mono_of_strict (linkFlat hd hdl).mono))
              refine ⟨linL, R + st.dmax + pre', RL, by omega, by simpa only [lastS, hst] using hbL, hmL,
                fun New k0 τ hf => ?_⟩
              have := hF New k0 (τ + R + st.dmax) (freshR_release hk hd hc hkd hb hdl hp' hf).1
              simp only [lastS, hst]
              simpa only [Nat.add_assoc] using this
  | .cache c :: rest, g, tot, lin, hw, hD, hC, hK, hmono => by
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
                  obtain ⟨hgrow, hord, hin⟩ := cache_hop_order hk hc hb hst hp' hord0 hw'
                  have hF := hc.flat c st w hst hw'
                  obtain ⟨linL, pre', RL, htot, hbL, hmL, hFr⟩ := walkS_lineage hk hd hc hkd rest
                    st.consumer tot'
                    (cacheLin lin w.σ (fun j => w.e j + w.d j) hgrow (relT cs run st.consumer)) hr
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc'))
                    (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                    (cacheLin_mono hgrow hord hmono (mono_of_strict hF.mono) hin)
                  refine ⟨linL, R + st.dmax + Tm + vJit cs st.consumer + pre', RL, by omega,
                    by simpa only [lastS, hst] using hbL, hmL, fun New k0 τ hf => ?_⟩
                  have := hFr New k0 _ (freshR_cache_at hk hd hc hkd hb hst hp' hTm hr0 hord0 hw'
                    hgrow hord hf)
                  simp only [lastS, hst]
                  simpa only [Nat.add_assoc] using this
  | .curve k :: _, _, _, _, _, _, _, hK, _ => absurd (List.mem_cons_self ..) (hK k)

/-! ## An emission is no later than its job is done -/

/-- **A job's every emission is no later than any instant it is done by.** -/
theorem emit_by_done (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {g : STask} (hg : Valid cs g) {a : Nat} {E : EndpointName} {m : MsgId} {t T : Nat}
    (he : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a E m) t)
    (hrel : relT cs run g a ≤ T) (hdone : DoneT cs run g a T) : t ≤ T := by
  rcases he with he | he | he
  · obtain ⟨g', hg', hn, hp, _, _, rfl, _⟩ := sys_has_emit.mp he
    obtain rfl := hd.inj _ _ hg hg' hn hp
    by_cases hx : ∃ x, AsStream ss N D g a E x
    · obtain ⟨⟨s, st, w, j⟩, hdl, hprod, hout, hσ⟩ := hx
      simp only at hdl hprod hout hσ
      have he' := emitT_stream hd hdl j
      rw [hprod, hout, hσ] at he'
      rw [he']
      exact (linkFlat hd hdl).emits j T (by rw [hprod, hσ]; exact hdone)
    · exact (emitT_done hx hrel hdone).2
  · obtain ⟨c, st, w, j, hst, hw, hn, hp, _, rfl, _, rfl⟩ := he
    have hF := hc.flat c st w hst hw
    obtain rfl := hd.inj _ _ hg hF.vp hn hp
    exact hF.emits j T hdone
  · obtain ⟨c, st, w, hst, hw, hs, hn, hp, _, _, rfl⟩ := he
    have hF := curveFlat hkd hst hw
    obtain rfl := hd.inj _ _ hg hF.vp hn hp
    exact hF.emits a T hs hdone

/-! ## The age bound -/

/-- **Data age along a certified route.** A route from the outside input of
task `g` over stream and cache hops is certified with bound `B`; the first
task's consecutive takes are at most `G` apart. Then every emission on `fin`
by the last task at `t'`, after the first take plus `B`, reflects a take `k`
made no earlier than `t' − (B + G)`. -/
theorem route_age_sound (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) {g : STask}
    {hops : List Hop} {B tot G : Nat}
    (hck : sampledCheck cs ss cc kc tmax g hops B = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hnc : ∀ k, Hop.curve k ∉ hops)
    {X : EndpointName} (hX : N.ext g = some X)
    (hgap : ∀ k, relT cs run g (k + 1) ≤ relT cs run g k + G)
    {fin : EndpointName} {a' : Nat} {m' : MsgId} {t' : Nat}
    (he : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g hops))
        (N.path (lastS ss cc kc g hops)) a' fin m') t')
    (hstart : relT cs run g 0 + B < t') :
    ∃ k, (σC cs cc ss run N CN D Dc kc KN Dk).Carries (N.extMsg g k) m' ∧
      t' ≤ relT cs run g k + (B + G) := by
  unfold sampledCheck at hck
  split at hck
  · cases hck
  · next tot' hw =>
    split at hck
    · next hle =>
      obtain rfl : tot = tot' := by simpa using hck.symm
      obtain ⟨R, hb⟩ := walkS_bound hw
      have hg := (bound_done hk hb).1
      obtain ⟨linL, pre, RL, htot, hbL, hmL, hF⟩ :=
        walkS_lineage hk hd hc hkd hops g tot (· + 1) hw hD hC hnc (fun _ _ h => Nat.add_le_add_right h 1)
      obtain ⟨hvL, hdoneL⟩ := bound_done hk hbL
      -- the first task is fresh for take `k` from its job `k`
      let New := fun k (m : MsgId) => ∃ k', k ≤ k' ∧ m = N.extMsg g k'
      have hfirst : ∀ k, FreshR (σC cs cc ss run N CN D Dc kc KN Dk) (New k) N cs run g (· + 1) (k + 1)
          (relT cs run g k) := by
        intro k
        refine ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right h 1, k, Nat.le_refl _,
          Nat.le_refl _⟩, fun a ha => ?_⟩
        have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node g) (N.path g) a X 0
            (N.extMsg g a)) (relT cs run g a) :=
          σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inr ⟨g, X, hg, hX, rfl, rfl, rfl, rfl, rfl⟩⟩)
        exact reflects_of_read hd hc hkd hg hread ⟨_, ⟨a, by simp only at ha; omega, rfl⟩, .refl⟩
      have hlast := fun k => hF (New k) (k + 1) (relT cs run g k) (hfirst k)
      -- the emitting job is no later than the fresh job of the take its lineage names
      have hbefore : ∀ k, linL a' < k + 1 → t' ≤ relT cs run g k + tot := by
        intro k hlt
        obtain ⟨_, ⟨_, ak, hak, hkl⟩, _⟩ := hlast k
        have hle' : a' ≤ ak := Nat.le_of_not_lt fun h => by
          have := hmL _ _ (Nat.le_of_lt h)
          omega
        have h1 := relT_mono hk hvL _ _ hle'
        have h2 := emit_by_done hd hc hkd hvL he (Nat.le_add_right _ _) (hdoneL a')
        omega
      -- the lineage names at least one take, after start-up
      have hpos : 1 ≤ linL a' := Nat.le_of_not_lt fun h0 => by
        have := hbefore 0 (by omega)
        omega
      obtain ⟨_, _, hrefl⟩ := hlast (linL a' - 1)
      obtain ⟨m₀, ⟨k, hk', rfl⟩, hcar⟩ := hrefl a' (by omega) _ _ _ he
      refine ⟨k, hcar, ?_⟩
      have h1 := hbefore (linL a') (by omega)
      have h2 := hgap (linL a' - 1)
      have h3 := relT_mono hk hg _ _ hk'
      rw [Nat.sub_add_cancel hpos] at h2
      omega
    · cases hck

end RlmProofs.Link
