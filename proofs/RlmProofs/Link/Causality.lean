import RlmProofs.Link.SampledCheck

/-!
# Causality on the system trace (#252, reused by #251)

`Reflects` says which message a value came from, and nothing about when. This
file adds the time: **a message that reflects a change is never emitted
before the change was**.

On the system trace with caches and curve hops (`σC`):
* every emission is of the job its event names, and no earlier than that
  job's release (`emit_job`, with `emit_after_release`);
* every read is at its job's release, and either reads an outside message or
  has an emission of the same message no later than the read
  (`read_emitted`). All three delivered read paths have one: a stream's
  consumer reads at `e + d` the message emitted at `e`; a cache's reader
  reads, at or after its arrival `e + d`, the message emitted at `e`; a curve
  hop's consumer job `τ k` is released at `e k + d k` and reads the message
  emitted at `e k`.

From these and `MsgIds`, `carries_not_before` follows: if every emission of
`m₀` is at or after `T`, so is every emission of any message that carries
`m₀`. `reflects_not_before` states it for a change `New`.

**`MsgIds`**, a naming premise, says that a message id names one job's
publication and is never an outside message's id. Without it `Reflects` says
nothing either: two publications sharing an id would make a message reflect a
change it never saw.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- **Message ids name publications.** An id names one job's publication (its
task and job), and no outside message has the id of a publication. -/
structure MsgIds (N : Names) : Prop where
  /-- One publication per id. -/
  inj : ∀ g g' k k' E E', N.msg g k E = N.msg g' k' E' → g = g' ∧ k = k'
  /-- No outside message has a publication's id. -/
  ext : ∀ g g' k k' E, N.msg g k E ≠ N.extMsg g' k'

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-- **An emission is of the job its event names.** -/
theorem emit_job (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {Nn : NodeName} {P : PathName} {a : Nat} {E : EndpointName} {m : MsgId} {t : Nat}
    (he : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit Nn P a E m) t) :
    ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ m = N.msg g a E := by
  rcases he with he | he | he
  · obtain ⟨g, hg, hn, hp, _, hm, _⟩ := sys_has_emit.mp he
    exact ⟨g, hg, hn, hp, hm⟩
  · obtain ⟨c, st, w, j, hst, hw, hn, hp, _, rfl, hm, _⟩ := he
    exact ⟨st.producer, (hc.flat c st w hst hw).vp, hn, hp, hm⟩
  · obtain ⟨c, st, w, hst, hw, _, hn, hp, _, hm, _⟩ := he
    exact ⟨st.producer, (curveFlat hkd hst hw).vp, hn, hp, hm⟩

/-- **Every emission is no earlier than its job's release**, for any event. -/
theorem emit_not_before_release (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {Nn : NodeName} {P : PathName} {a : Nat} {E : EndpointName} {m : MsgId} {t : Nat}
    (he : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit Nn P a E m) t) :
    ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ m = N.msg g a E ∧ relT cs run g a ≤ t := by
  obtain ⟨g, hg, rfl, rfl, hm⟩ := emit_job hc hkd he
  exact ⟨g, hg, rfl, rfl, hm, emit_after_release hd hc hkd hg he⟩

/-- **Every read is at its job's release, and reads an outside message or a
message emitted no later.** -/
theorem read_emitted (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {Nn : NodeName} {P : PathName} {a : Nat} {E : EndpointName} {i : Nat} {m : MsgId} {t : Nat}
    (hr : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read Nn P a E i m) t) :
    ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ t = relT cs run g a ∧
      (m = N.extMsg g a ∨ ∃ Nn' P' a' E' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has
        (.emit Nn' P' a' E' m) t' ∧ t' ≤ t) := by
  rcases hr with hr | hr | hr
  · obtain ⟨_, hor⟩ := sys_has_read.mp hr
    rcases hor with ⟨s, st, w, hdl, hn, hp, _, hm, ht⟩ | ⟨g, X, hg, _, hn, hp, _, hm, ht⟩
    · have hL := linkFlat hd hdl
      refine ⟨st.consumer, hL.vc, hn, hp, ht, .inr ⟨_, _, _, _, w.e a, σC_of_σS (sys_has_emit.mpr
        ⟨st.producer, hL.vp, rfl, rfl, hd.sout_mem s st w hdl, hm, (emitT_stream hd hdl a).symm,
          .inl ⟨(s, st, w, a), hdl, rfl, rfl, rfl⟩⟩), ?_⟩⟩
      have h₁ := hL.released a
      have h₂ : t = relT cs run st.consumer a := ht
      (try unfold RlmProofs.Time at *) <;> omega
    · exact ⟨g, hg, hn, hp, ht, .inl hm⟩
  · obtain ⟨_, c, st, w, j, hst, hw, hn, hp, _, hm, ht, harr, _⟩ := hr
    have hF := hc.flat c st w hst hw
    refine ⟨st.consumer, hF.vc, hn, hp, ht, .inr ⟨N.node st.producer, N.path st.producer, w.σ j,
      CN.csout c, w.e j, Or.inr (Or.inl ⟨c, st, w, j, hst, hw, rfl, rfl, rfl, rfl, hm, rfl⟩), ?_⟩⟩
    have h₂ : t = relT cs run st.consumer a := ht
    have h₃ : w.e j + w.d j ≤ relT cs run st.consumer a := harr
    (try unfold RlmProofs.Time at *) <;> omega
  · obtain ⟨_, c, st, w, k, hst, hw, hs, hn, hp, _, ha, hm, ht⟩ := hr
    have hF := curveFlat hkd hst hw
    refine ⟨st.consumer, hF.vc, hn, hp, ht, .inr ⟨N.node st.producer, N.path st.producer, k,
      KN.csout c, w.e k, Or.inr (Or.inr ⟨c, st, w, hst, hw, hs, rfl, rfl, rfl, hm, rfl⟩), ?_⟩⟩
    have h₁ := hF.released k hs
    have h₂ : t = relT cs run st.consumer a := ht
    rw [ha] at h₂
    (try unfold RlmProofs.Time at *) <;> omega

/-- Every emission of `m` is at or after `T`. -/
def EmittedFrom (σ : Trace) (T : Nat) (m : MsgId) : Prop :=
  ∀ Nn P a E t, σ.Has (.emit Nn P a E m) t → T ≤ t

/-- `m` is emitted at some instant. -/
def IsEmitted (σ : Trace) (m : MsgId) : Prop :=
  ∃ Nn P a E t, σ.Has (.emit Nn P a E m) t

/-- **A message that carries `m₀` is never emitted before `m₀` was.** If `m₀` is
emitted, and only at or after `T`, then so is every message that carries it. -/
theorem carries_not_before (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk) (hN : MsgIds N) {T : Nat} {m₀ m : MsgId}
    (h₀ : IsEmitted (σC cs cc ss run N CN D Dc kc KN Dk) m₀)
    (hT : EmittedFrom (σC cs cc ss run N CN D Dc kc KN Dk) T m₀)
    (hcar : (σC cs cc ss run N CN D Dc kc KN Dk).Carries m₀ m) :
    IsEmitted (σC cs cc ss run N CN D Dc kc KN Dk) m ∧
      EmittedFrom (σC cs cc ss run N CN D Dc kc KN Dk) T m := by
  induction hcar with
  | refl => exact ⟨h₀, hT⟩
  | step _ hmf ih =>
    obtain ⟨⟨Nn₁, P₁, a₁, E₁, t₁, he₁⟩, hT₁⟩ := ih
    obtain ⟨Nr, Pr, a, Er, i, E', t, t', hr, he, _⟩ := hmf
    refine ⟨⟨_, _, _, _, _, he⟩, fun Nn₂ P₂ a₂ E₂ t₂ he₂ => ?_⟩
    -- the read is at its job's release, and of a message emitted no later
    obtain ⟨g, hg, hn, hp, ht, hor⟩ := read_emitted hd hc hkd hr
    obtain ⟨t'', hle, hT''⟩ : ∃ t'', t'' ≤ t ∧ T ≤ t'' := by
      rcases hor with hext | ⟨_, _, _, _, t'', he'', hle⟩
      · obtain ⟨g₁, _, _, _, hm₁⟩ := emit_job hc hkd he₁
        exact absurd (hm₁.symm.trans hext) (hN.ext _ _ _ _ _)
      · exact ⟨t'', hle, hT₁ _ _ _ _ _ he''⟩
    -- the job that read emitted the message, and every emission of it is
    -- that job's, so no earlier than its release
    obtain ⟨g', hg', hn', hp', hm'⟩ := emit_job hc hkd he
    obtain rfl := hd.inj g g' hg hg' (hn.symm.trans hn') (hp.symm.trans hp')
    obtain ⟨g₂, _, _, _, hm₂, hrel⟩ := emit_not_before_release hd hc hkd he₂
    obtain ⟨rfl, rfl⟩ := hN.inj _ _ _ _ _ _ (hm₂.symm.trans hm')
    exact Nat.le_trans hT'' (Nat.le_trans hle (by rw [ht]; exact hrel))

/-- **A message that reflects a change is never emitted before the change
was.** If every message of the change `New` is emitted, and only at or after
`T`, then every emission of a message that reflects it is at or after `T`. -/
theorem reflects_not_before (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk) (hN : MsgIds N) {T : Nat} {New : MsgId → Prop}
    (hNew : ∀ m₀, New m₀ → IsEmitted (σC cs cc ss run N CN D Dc kc KN Dk) m₀ ∧
      EmittedFrom (σC cs cc ss run N CN D Dc kc KN Dk) T m₀)
    {m : MsgId} (hm : Reflects (σC cs cc ss run N CN D Dc kc KN Dk) New m) :
    EmittedFrom (σC cs cc ss run N CN D Dc kc KN Dk) T m := by
  obtain ⟨m₀, h₀, hcar⟩ := hm
  obtain ⟨he, hT⟩ := hNew m₀ h₀
  exact (carries_not_before hd hc hkd hN he hT hcar).2

/-- **A task's emissions from job `a₀` on are at or after `a₀`'s release**:
the change `New` of a route that starts at `g`'s job `a₀` meets
`reflects_not_before`'s premise with `T = relT g a₀`. -/
theorem emissions_from_job (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk) (hN : MsgIds N)
    {g : STask} (hg : Valid cs g) {a₀ : Nat} {m₀ : MsgId}
    (h₀ : ∃ a E t, a₀ ≤ a ∧ (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a E m₀) t) :
    IsEmitted (σC cs cc ss run N CN D Dc kc KN Dk) m₀ ∧
      EmittedFrom (σC cs cc ss run N CN D Dc kc KN Dk) (relT cs run g a₀) m₀ := by
  obtain ⟨a, E, t, ha, he⟩ := h₀
  refine ⟨⟨_, _, _, _, _, he⟩, fun Nn P a' E' t' he' => ?_⟩
  obtain ⟨g₁, hg₁, hn₁, hp₁, hm₁⟩ := emit_job hc hkd he
  obtain rfl := hd.inj g g₁ hg hg₁ hn₁ hp₁
  obtain ⟨g₂, _, _, _, hm₂, hrel⟩ := emit_not_before_release hd hc hkd he'
  obtain ⟨rfl, rfl⟩ := hN.inj _ _ _ _ _ _ (hm₂.symm.trans hm₁)
  exact Nat.le_trans (relT_mono hk hg _ _ ha) hrel

end RlmProofs.Link
