import RlmProofs.Link.Sampled

/-!
# A route with sampled hops, on the system run (#225 (A), format 19)

A route alternates tasks and hops. A hop is either one of the system's
releasing streams (`ss`, as in format 7) or a **cache stream** (`cc`): a stream
into a cache read by a timer task. Cache streams are kept apart from `ss`, so
the system check (format 6/13) never treats the reader as released by them;
the reader's releases are its own, stated proved.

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

A releasing hop is charged `R + dmax`, a cache hop `R + dmax + Tmax + J_r`,
and the last task its `R`.

`walkS_fresh` is the index-level soundness. If the first task has a fresh job
released by `τ` (`FreshBy`), the last task has a fresh job done by `τ + total`.
The run premises for cache streams are `CacheDelivers`: each one's delivery as
a `Link` without `released` (the reader is not released by it), lossless, and
the reader's tick gap. A run with no cache streams owes nothing new.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check

/-- A hop of a route: a releasing stream of `ss` or a cache stream of `cc`. -/
inductive Hop where
  | rel (s : Nat)
  | cache (c : Nat)
deriving Repr, DecidableEq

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
deriving Repr, DecidableEq

/-- A task's view: its period, jitter, and whether its releases are stated. -/
def vPer (cs : Array Case5) (g : STask) : Nat := (((views cs)[g.1]?).map (·.period g.2)).getD 0
def vJit (cs : Array Case5) (g : STask) : Nat := (((views cs)[g.1]?).map (·.jitter g.2)).getD 0
def vStated (cs : Array Case5) (g : STask) : Bool := (((views cs)[g.1]?).map (·.stated g.2)).getD false

/-- **Walk a route with sampled hops**: its total, or why it has none. -/
def walkS (cs : Array Case5) (ss cc : Array StreamFacts) (tmax : STask → Option Nat) :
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
          match walkS cs ss cc tmax st.consumer rest with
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
              match walkS cs ss cc tmax st.consumer rest with
              | .error w => .error w
              | .ok tot => .ok (R + st.dmax + Tm + vJit cs st.consumer + tot)

/-- The last task of a stated route. -/
def lastS (ss cc : Array StreamFacts) : STask → List Hop → STask
  | g, [] => g
  | g, .rel s :: rest =>
    match ss[s]? with
    | some st => lastS ss cc st.consumer rest
    | none => g
  | g, .cache c :: rest =>
    match cc[c]? with
    | some st => lastS ss cc st.consumer rest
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
theorem walkS_bound {cs : Array Case5} {ss cc : Array StreamFacts} {tmax : STask → Option Nat}
    {g : STask} {hops : List Hop} {tot : Nat} (h : walkS cs ss cc tmax g hops = .ok tot) :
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

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat}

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

/-- **A walked route keeps freshness**: a fresh job of the first task released
by `τ` gives a fresh job of the last task done by `τ` plus the route's total. -/
theorem walkS_fresh (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) :
    ∀ (hops : List Hop) (g : STask) (tot k0 τ : Nat) (lin : Nat → Nat),
      walkS cs ss cc tmax g hops = .ok tot →
      (∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) →
      (∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w) →
      FreshBy (relT cs run g) lin k0 τ →
      ∃ (lin' : Nat → Nat) (a : Nat), k0 ≤ lin' a ∧ DoneT cs run (lastS ss cc g hops) a (τ + tot)
  | [], g, tot, k0, τ, lin, hw, _, _, ⟨_, a, ha, hk0⟩ => by
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨_, hdone⟩ := bound_done hk hb
      exact ⟨lin, a, hk0, doneT_mono (Nat.add_le_add_right ha R) (hdone a)⟩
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
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              have hdl : Dlv ss D s st w := ⟨hst, hw'⟩
              have hL := linkFlat hd hdl
              obtain ⟨_, hdone⟩ := bound_done hk hb
              have hf' := fresh_release (relc := relT cs run st.consumer) (Donep := DoneT cs run g)
                (d := w.d) hf hdone (by rw [← hp']; exact hL.emits) hL.dmax hL.released
                (hd.lossless s st w hdl) hL.mono
              obtain ⟨lin', a, h1, h2⟩ := walkS_fresh hk hd hc rest st.consumer tot' k0 _ _ hr
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun c hc' => hC c (List.mem_cons_of_mem _ hc')) hf'
              refine ⟨lin', a, h1, ?_⟩
              simp only [lastS, hst]
              exact doneT_mono (by omega) h2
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
                  have hp' : st.producer = g := by simpa using hp
                  obtain ⟨w, hw'⟩ := hC c (List.mem_cons_self ..)
                  obtain ⟨hgrow, _, hf'⟩ := fresh_cache_hop hk hc hb hst hp' hTm hr0 hord0 hw' hf
                  obtain ⟨lin', a, h1, h2⟩ := walkS_fresh hk hd hc rest st.consumer tot' k0 _ _ hr
                    (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                    (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')) hf'
                  refine ⟨lin', a, h1, ?_⟩
                  simp only [lastS, hst]
                  exact doneT_mono (by omega) h2

end RlmProofs.Link
