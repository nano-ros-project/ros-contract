import RlmProofs.Check.SystemRuns
import RlmProofs.Compose.Certified

/-!
# A system's trace, and a chain across its cores (rlm #30)

A format 6 system (`Check/System.lean`) answers each core's claims under the
releases its streams give; `system_sound` says what a `bounded` means on a run
of the system. The chain checks of `Check/Chain.lean` bound a route of node
paths on a trace (`Compose/Certified.lean`). This file joins them.

**The system trace** (`sysTrace`): the cores' events on one time line. Each
task of each core is a node path (`Names`).
* `release`: each job at its release.
* `emit`: a job's publish on each of its outputs. On the output of a stream
  delivered in the run it is at the stream's emission instant (`Link`'s
  `e`); elsewhere at the first instant from the release at which the job is
  done.
* `take` and `read`: a stream's consumer job takes and reads the producer's
  message at its own release, `e + d`. A task released from outside the
  system takes an outside message at each release.

**The bound** (`system_route_bound`): a route alternates tasks whose claims
are `bounded` under the system's releases and streams between them. Every
task of the route after the first is its stream's consumer; the first reads
from outside. Then a change taken at the route's start at `t` shows in an
output of its last task by `t +` the sum of the claims' `R` and the streams'
`dmax`; `system_route_certified` gives it from a passing `seriesCheck`.

**Stated, never checked** (named in the result, as the system check prints
them): each delivered stream's `best`, `dmin` and `dmax` (`Link`), that it
loses no message (`lossless`: every producer job's message is some consumer
job's trigger), and that two streams from one publisher name one emission
for one message (`onePublish`). A stream may hold for releases without being
lossless; it then gives no chain bound through it.

**Not here** (v1 refuses them): joins (`sync:` paths), caches and timer legs,
`earliestCheck`, cycles between cores.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- A task of the system: its case and its index there. -/
abbrev STask := Nat × Nat

section Flat

variable (cs : Array Case5) (run : SystemRun cs)

/-- The task exists. -/
def Valid (g : STask) : Prop := ∃ h : g.1 < cs.size, g.2 < (cs[g.1]'h).n

/-- Job `k`'s release. -/
def relT (g : STask) (k : Nat) : Nat :=
  if h : g.1 < cs.size then
    if hm : g.2 < (cs[g.1]'h).n then (run g.1 h).release ⟨g.2, hm⟩ k else 0
  else 0

/-- Job `k` has done by `t` what the case's claims end at. -/
def DoneT (g : STask) (k t : Nat) : Prop :=
  ∃ (h : g.1 < cs.size) (hm : g.2 < (cs[g.1]'h).n), (cs[g.1]'h).Done (run g.1 h) ⟨g.2, hm⟩ k t

/-- The claim on task `g` the system answers `bounded`, with its `R`. -/
def boundT (ss : Array StreamFacts) (g : STask) : Option Nat :=
  if h : g.1 < cs.size then (cs[g.1]'h).bound (systemRel (views cs) ss g.1) g.2 else none

end Flat

theorem relT_eq {cs : Array Case5} {run : SystemRun cs} {g : STask} (h : g.1 < cs.size)
    (hm : g.2 < (cs[g.1]'h).n) (k : Nat) : relT cs run g k = (run g.1 h).release ⟨g.2, hm⟩ k := by
  simp [relT, h, hm]

theorem done_mono {k : Case5} {r : CoreRun k.n} {p : Fin k.n} {j a b : Nat} (hab : a ≤ b)
    (h : k.Done r p j a) : k.Done r p j b := by
  unfold Case5.Done at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte]
    exact fun S => Nat.le_trans (h S) (service_mono r _ hab)
  · next hc =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact completed_mono hab h

theorem doneT_mono {cs : Array Case5} {run : SystemRun cs} {g : STask} {k a b : Nat} (hab : a ≤ b)
    (h : DoneT cs run g k a) : DoneT cs run g k b := by
  obtain ⟨h₁, h₂, hd⟩ := h
  exact ⟨h₁, h₂, done_mono hab hd⟩

/-- **A bounded claim, with its task's releases kept**: what `system_sound`
proves, and the premise it rests on for the task itself. -/
theorem bound_done {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {g : STask} {R : Nat} (hb : boundT cs ss g = some R) :
    Valid cs g ∧ ∀ j, DoneT cs run g j (relT cs run g j + R) := by
  unfold boundT at hb
  split at hb
  · next h =>
    obtain ⟨hm, hrel, hdone⟩ := Case5.done_of_bound hb
    have hkept := fun i hi => kept_of_rel hk (established_meets hk _ (Nat.le_refl _)) h i (hrel i hi)
    have hk' := hkept ⟨g.2, hm⟩ (Nat.le_refl _)
    refine ⟨⟨h, hm⟩, fun j => ⟨h, hm, done_mono ?_ (hdone _ (hk.rules g.1 h) hkept j)⟩⟩
    rw [relT_eq h hm]
    cases ho : (cs[g.1]'h).origin with
    | nominal => simp only [Origin.of]; have := hk'.not_early j; omega
    | actual => exact Nat.le_refl _
  · exact absurd hb (by simp)

/-- A least instant with a property, when there is one. -/
theorem exists_least {P : Nat → Prop} (h : ∃ t, P t) : ∃ t, P t ∧ ∀ u, P u → t ≤ u := by
  apply Classical.byContradiction
  intro hno
  have : ∀ k, ∀ u ≤ k, ¬ P u := by
    intro k
    induction k with
    | zero => exact fun u hu hp => hno ⟨u, hp, fun v _ => by omega⟩
    | succ k ih =>
      intro u hu hp
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact ih u (by omega) hp
      · exact hno ⟨k + 1, hp, fun v hv => Nat.not_lt.mp fun hlt => ih v (by omega) hv⟩
  obtain ⟨t, ht⟩ := h
  exact this t t (Nat.le_refl _) ht

/-! ## Names, deliveries, and the trace -/

/-- Each task as a node path, and each stream's two endpoints. -/
structure Names where
  node : STask → NodeName
  path : STask → PathName
  outs : STask → List EndpointName
  /-- The endpoint a task released from outside the system takes from. -/
  ext : STask → Option EndpointName
  /-- Stream `s`'s publisher at its producer, and subscriber at its consumer. -/
  sout : Nat → EndpointName
  sin : Nat → EndpointName
  msg : STask → Nat → EndpointName → MsgId
  extMsg : STask → Nat → MsgId

/-- What the run did with a stream: consumer job `j` took the message
producer job `σ j` emitted at `e j`, after `d j`. -/
structure Delivery where
  σ : Nat → Nat
  e : Nat → Nat
  d : Nat → Nat

section Trace

variable (cs : Array Case5) (ss : Array StreamFacts) (run : SystemRun cs) (N : Names)
  (D : Nat → Option Delivery)

/-- Stream `s` was delivered in the run as `w`. -/
def Dlv (s : Nat) (st : StreamFacts) (w : Delivery) : Prop := ss[s]? = some st ∧ D s = some w

/-- Job `k` of `g` publishes on `E` as producer job `w.σ j` of a delivered
stream `s`. -/
def AsStream (g : STask) (k : Nat) (E : EndpointName) (x : Nat × StreamFacts × Delivery × Nat) : Prop :=
  Dlv ss D x.1 x.2.1 x.2.2.1 ∧ x.2.1.producer = g ∧ N.sout x.1 = E ∧ x.2.2.1.σ x.2.2.2 = k

open Classical in
/-- When job `k` of `g` publishes on `E`. -/
noncomputable def emitT (g : STask) (k : Nat) (E : EndpointName) : Nat :=
  if h : ∃ x, AsStream ss N D g k E x then (Classical.choose h).2.2.1.e (Classical.choose h).2.2.2
  else if h' : ∃ t, relT cs run g k ≤ t ∧ DoneT cs run g k t then
    Classical.choose (exists_least h')
  else 0

/-- **The system's trace.** -/
def sysTrace : Trace := fun te =>
  match te.ev with
  | .release Nn P k => ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ te.t = relT cs run g k
  | .emit Nn P k E m => ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ E ∈ N.outs g ∧
      m = N.msg g k E ∧ te.t = emitT cs ss run N D g k E ∧
      ((∃ x, AsStream ss N D g k E x) ∨ ∃ t, relT cs run g k ≤ t ∧ DoneT cs run g k t)
  | .take Nn E i m => i = 0 ∧
      ((∃ s st w j, Dlv ss D s st w ∧ Nn = N.node st.consumer ∧ E = N.sin s ∧
          m = N.msg st.producer (w.σ j) (N.sout s) ∧ te.t = relT cs run st.consumer j) ∨
        ∃ g X k, Valid cs g ∧ N.ext g = some X ∧ Nn = N.node g ∧ E = X ∧ m = N.extMsg g k ∧
          te.t = relT cs run g k)
  | .read Nn P a E i m => i = 0 ∧
      ((∃ s st w, Dlv ss D s st w ∧ Nn = N.node st.consumer ∧ P = N.path st.consumer ∧
          E = N.sin s ∧ m = N.msg st.producer (w.σ a) (N.sout s) ∧
          te.t = relT cs run st.consumer a) ∨
        ∃ g X, Valid cs g ∧ N.ext g = some X ∧ Nn = N.node g ∧ P = N.path g ∧ E = X ∧
          m = N.extMsg g a ∧ te.t = relT cs run g a)
  | _ => False

/-- **What the run and the names must meet.** -/
structure Delivers : Prop where
  /-- A delivered stream holds and links its two tasks in the run. -/
  link : ∀ s st w, Dlv ss D s st w → holds (views cs) ss s = true ∧
    ∃ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      Link st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc) ⟨_, hcm⟩
        w.σ w.e w.d
  /-- **No loss**: every producer job's message is some consumer job's trigger. -/
  lossless : ∀ s st w, Dlv ss D s st w → ∀ k, ∃ j, w.σ j = k
  /-- Two streams from one publisher name one emission for one message. -/
  onePublish : ∀ s st w s' st' w' j j', Dlv ss D s st w → Dlv ss D s' st' w' → s ≠ s' →
    st.producer = st'.producer → N.sout s = N.sout s' → w.σ j = w'.σ j' → w.e j = w'.e j'
  /-- Node paths name tasks one to one. -/
  inj : ∀ g g', Valid cs g → Valid cs g' → N.node g = N.node g' → N.path g = N.path g' → g = g'
  sout_mem : ∀ s st w, Dlv ss D s st w → N.sout s ∈ N.outs st.producer
  /-- A task is the consumer of one delivered stream at most. -/
  one_stream : ∀ s st w s' st' w', Dlv ss D s st w → Dlv ss D s' st' w' →
    st.consumer = st'.consumer → s = s'
  /-- Each node's inputs are told apart: a stream's subscriber, a task's
  outside input. -/
  sin_unique : ∀ s st w s' st' w', Dlv ss D s st w → Dlv ss D s' st' w' →
    N.node st.consumer = N.node st'.consumer → N.sin s = N.sin s' → s = s'
  sin_ext : ∀ s st w g X, Dlv ss D s st w → Valid cs g → N.ext g = some X →
    N.node st.consumer = N.node g → N.sin s ≠ X
  ext_unique : ∀ g g' X, Valid cs g → Valid cs g' → N.ext g = some X → N.ext g' = some X →
    N.node g = N.node g' → g = g'
  /-- A stream's consumer is released by the stream only. -/
  consumer_no_ext : ∀ s st w, Dlv ss D s st w → N.ext st.consumer = none

end Trace

/-! ## What a delivered stream gives, on the flat view -/

section Facts

variable {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs} {N : Names}
  {D : Nat → Option Delivery}

structure LinkFlat (cs : Array Case5) (run : SystemRun cs) (st : StreamFacts) (w : Delivery) : Prop where
  vp : Valid cs st.producer
  vc : Valid cs st.consumer
  released : ∀ j, relT cs run st.consumer j = w.e j + w.d j
  best : ∀ j, relT cs run st.producer (w.σ j) + st.best ≤ w.e j
  emits : ∀ j t, DoneT cs run st.producer (w.σ j) t → w.e j ≤ t
  dmin : ∀ j, st.dmin ≤ w.d j
  dmax : ∀ j, w.d j ≤ st.dmax
  mono : ∀ j, w.σ j < w.σ (j + 1)

theorem linkFlat (hd : Delivers cs ss run N D) {s : Nat} {st : StreamFacts} {w : Delivery}
    (h : Dlv ss D s st w) : LinkFlat cs run st w := by
  obtain ⟨_, hp, hc, hpm, hcm, L⟩ := hd.link s st w h
  refine ⟨⟨hp, hpm⟩, ⟨hc, hcm⟩, fun j => ?_, fun j => ?_, fun j t ht => ?_, L.dmin, L.dmax, L.mono⟩
  · rw [relT_eq hc hcm]; exact L.released j
  · rw [relT_eq hp hpm]; exact L.best j
  · obtain ⟨h₁, h₂, hdn⟩ := ht
    exact L.emits j t hdn

theorem strict_inj {f : Nat → Nat} (hf : ∀ j, f j < f (j + 1)) {a b : Nat} (h : f a = f b) : a = b := by
  have lt : ∀ a b, a < b → f a < f b := by
    intro a b hab
    induction hab with
    | refl => exact hf a
    | step _ ih => exact Nat.lt_trans ih (hf _)
  rcases Nat.lt_trichotomy a b with hl | he | hl
  · exact absurd h (Nat.ne_of_lt (lt a b hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (lt b a hl))

/-- On a delivered stream's publisher the emission is the stream's. -/
theorem emitT_stream (hd : Delivers cs ss run N D) {s : Nat} {st : StreamFacts} {w : Delivery}
    (h : Dlv ss D s st w) (j : Nat) :
    emitT cs ss run N D st.producer (w.σ j) (N.sout s) = w.e j := by
  have hex : ∃ x, AsStream ss N D st.producer (w.σ j) (N.sout s) x := ⟨(s, st, w, j), h, rfl, rfl, rfl⟩
  unfold emitT
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hx, hp, ho, hσ⟩ := Classical.choose_spec hex
  generalize Classical.choose hex = x at hx hp ho hσ ⊢
  obtain ⟨s', st', w', j'⟩ := x
  simp only at hx hp ho hσ ⊢
  by_cases hs : s' = s
  · subst hs
    have hst : st' = st := Option.some.inj (hx.1.symm.trans h.1)
    have hw : w' = w := Option.some.inj (hx.2.symm.trans h.2)
    subst hst hw
    rw [strict_inj (linkFlat hd h).mono hσ]
  · exact hd.onePublish s' st' w' s st w j' j hx h hs hp ho hσ

open Classical in
/-- Elsewhere it is the first instant from the release at which the job is
done. -/
theorem emitT_done (hno : ¬ ∃ x, AsStream ss N D g k E x) {T : Nat}
    (hT : relT cs run g k ≤ T) (hdone : DoneT cs run g k T) :
    relT cs run g k ≤ emitT cs ss run N D g k E ∧ emitT cs ss run N D g k E ≤ T := by
  have hex : ∃ t, relT cs run g k ≤ t ∧ DoneT cs run g k t := ⟨T, hT, hdone⟩
  unfold emitT
  rw [dite_eq_right_of_eq_false (eq_false hno), dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨⟨h₁, _⟩, h₂⟩ := Classical.choose_spec (exists_least hex)
  exact ⟨h₁, h₂ T ⟨hT, hdone⟩⟩

/-! ## The events, read back -/

variable (cs ss run N D) in
abbrev σS : Trace := sysTrace cs ss run N D

theorem sys_has_release {Nn : NodeName} {P : PathName} {k t : Nat} :
    (σS cs ss run N D).Has (.release Nn P k) t ↔
      ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ t = relT cs run g k := Iff.rfl

theorem sys_has_emit {Nn : NodeName} {P : PathName} {k : Nat} {E : EndpointName} {m : MsgId} {t : Nat} :
    (σS cs ss run N D).Has (.emit Nn P k E m) t ↔
      ∃ g, Valid cs g ∧ Nn = N.node g ∧ P = N.path g ∧ E ∈ N.outs g ∧
        m = N.msg g k E ∧ t = emitT cs ss run N D g k E ∧
        ((∃ x, AsStream ss N D g k E x) ∨ ∃ t, relT cs run g k ≤ t ∧ DoneT cs run g k t) := Iff.rfl

theorem sys_has_take {Nn : NodeName} {E : EndpointName} {i : Nat} {m : MsgId} {t : Nat} :
    (σS cs ss run N D).Has (.take Nn E i m) t ↔ i = 0 ∧
      ((∃ s st w j, Dlv ss D s st w ∧ Nn = N.node st.consumer ∧ E = N.sin s ∧
          m = N.msg st.producer (w.σ j) (N.sout s) ∧ t = relT cs run st.consumer j) ∨
        ∃ g X k, Valid cs g ∧ N.ext g = some X ∧ Nn = N.node g ∧ E = X ∧ m = N.extMsg g k ∧
          t = relT cs run g k) := Iff.rfl

theorem sys_has_read {Nn : NodeName} {P : PathName} {a : Nat} {E : EndpointName} {i : Nat} {m : MsgId}
    {t : Nat} :
    (σS cs ss run N D).Has (.read Nn P a E i m) t ↔ i = 0 ∧
      ((∃ s st w, Dlv ss D s st w ∧ Nn = N.node st.consumer ∧ P = N.path st.consumer ∧
          E = N.sin s ∧ m = N.msg st.producer (w.σ a) (N.sout s) ∧
          t = relT cs run st.consumer a) ∨
        ∃ g X, Valid cs g ∧ N.ext g = some X ∧ Nn = N.node g ∧ P = N.path g ∧ E = X ∧
          m = N.extMsg g a ∧ t = relT cs run g a) := Iff.rfl

theorem dlv_unique {s : Nat} {st st' : StreamFacts} {w w' : Delivery} (h : Dlv ss D s st w)
    (h' : Dlv ss D s st' w') : st' = st ∧ w' = w :=
  ⟨Option.some.inj (h'.1.symm.trans h.1), Option.some.inj (h'.2.symm.trans h.2)⟩

/-- **A stream's consumer is triggered by its stream.** -/
theorem consumer_triggered (hd : Delivers cs ss run N D) {s : Nat} {st : StreamFacts} {w : Delivery}
    (h : Dlv ss D s st w) :
    InputTriggered (σS cs ss run N D) (N.node st.consumer) (N.path st.consumer) [N.sin s] := by
  have hL := linkFlat hd h
  -- every read of the consumer is its stream's
  have hread : ∀ a E i m t, (σS cs ss run N D).Has (.read (N.node st.consumer) (N.path st.consumer) a E i m) t →
      i = 0 ∧ E = N.sin s ∧ m = N.msg st.producer (w.σ a) (N.sout s) := by
    intro a E i m t hr
    obtain ⟨rfl, ⟨s', st', w', hd', hn, hp, rfl, rfl, _⟩ | ⟨g, X, hg, hX, hn, hp, _⟩⟩ := sys_has_read.mp hr
    · have hc := hd.inj _ _ hL.vc (linkFlat hd hd').vc hn hp
      obtain rfl := hd.one_stream s st w s' st' w' h hd' hc
      obtain ⟨rfl, rfl⟩ := dlv_unique h hd'
      exact ⟨rfl, rfl, rfl⟩
    · have hc := hd.inj _ _ hL.vc hg hn hp
      rw [← hc, hd.consumer_no_ext s st w h] at hX
      exact absurd hX (by simp)
  refine ⟨fun E hE i m t ht => ?_, fun a t hr => ?_, fun a E₁ _ E₂ _ i₁ i₂ m₁ m₂ t₁ t₂ h₁ h₂ => ?_⟩
  · rw [List.mem_singleton] at hE
    subst hE
    obtain ⟨rfl, ⟨s', st', w', j, hd', hn, he, rfl, rfl⟩ | ⟨g, X, k, hg, hX, hn, rfl, _⟩⟩ := sys_has_take.mp ht
    · have hs := hd.sin_unique s st w s' st' w' h hd' hn he
      subst s'
      obtain ⟨hst, hw⟩ := dlv_unique h hd'
      subst st' w'
      exact ⟨j, sys_has_release.mpr ⟨_, hL.vc, rfl, rfl, rfl⟩,
        sys_has_read.mpr ⟨rfl, Or.inl ⟨s, st, w, h, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    · exact absurd rfl (hd.sin_ext s st w g _ h hg hX hn)
  · obtain ⟨g, hg, hn, hp, rfl⟩ := sys_has_release.mp hr
    obtain rfl := hd.inj _ _ hL.vc hg hn hp
    exact ⟨N.sin s, List.mem_singleton_self _, 0, _,
      sys_has_take.mpr ⟨rfl, Or.inl ⟨s, st, w, a, h, rfl, rfl, rfl, rfl⟩⟩,
      sys_has_read.mpr ⟨rfl, Or.inl ⟨s, st, w, h, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨r₁, e₁, m₁'⟩ := hread a E₁ i₁ m₁ t₁ h₁
    obtain ⟨r₂, e₂, m₂'⟩ := hread a E₂ i₂ m₂ t₂ h₂
    exact ⟨e₁.trans e₂.symm, r₁.trans r₂.symm, m₁'.trans m₂'.symm⟩

/-- **A task released from outside is triggered by its outside input.** -/
theorem ext_triggered (hd : Delivers cs ss run N D) {g : STask} {X : EndpointName} (hg : Valid cs g)
    (hX : N.ext g = some X) :
    InputTriggered (σS cs ss run N D) (N.node g) (N.path g) [X] := by
  have hread : ∀ a E i m t, (σS cs ss run N D).Has (.read (N.node g) (N.path g) a E i m) t →
      i = 0 ∧ E = X ∧ m = N.extMsg g a := by
    intro a E i m t hr
    obtain ⟨rfl, ⟨s', st', w', hd', hn, hp, _⟩ | ⟨g', X', hg', hX', hn, hp, rfl, rfl, _⟩⟩ := sys_has_read.mp hr
    · have hc := hd.inj _ _ hg (linkFlat hd hd').vc hn hp
      rw [hc, hd.consumer_no_ext s' st' w' hd'] at hX
      exact absurd hX (by simp)
    · obtain rfl := hd.inj _ _ hg hg' hn hp
      rw [hX] at hX'
      exact ⟨rfl, (Option.some.inj hX').symm, rfl⟩
  refine ⟨fun E hE i m t ht => ?_, fun a t hr => ?_, fun a E₁ _ E₂ _ i₁ i₂ m₁ m₂ t₁ t₂ h₁ h₂ => ?_⟩
  · rw [List.mem_singleton] at hE
    subst hE
    obtain ⟨rfl, ⟨s', st', w', j, hd', hn, he, _⟩ | ⟨g', X', k, hg', hX', hn, he, rfl, rfl⟩⟩ := sys_has_take.mp ht
    · exact absurd he.symm (hd.sin_ext s' st' w' g _ hd' hg hX hn.symm)
    · obtain rfl := hd.ext_unique g g' _ hg hg' hX (he ▸ hX') hn
      exact ⟨k, sys_has_release.mpr ⟨_, hg, rfl, rfl, rfl⟩,
        sys_has_read.mpr ⟨rfl, Or.inr ⟨g, _, hg, hX, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨g', hg', hn, hp, rfl⟩ := sys_has_release.mp hr
    obtain rfl := hd.inj _ _ hg hg' hn hp
    exact ⟨X, List.mem_singleton_self _, 0, _,
      sys_has_take.mpr ⟨rfl, Or.inr ⟨g, X, a, hg, hX, rfl, rfl, rfl, rfl⟩⟩,
      sys_has_read.mpr ⟨rfl, Or.inr ⟨g, X, hg, hX, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨r₁, e₁, m₁'⟩ := hread a E₁ i₁ m₁ t₁ h₁
    obtain ⟨r₂, e₂, m₂'⟩ := hread a E₂ i₂ m₂ t₂ h₂
    exact ⟨e₁.trans e₂.symm, r₁.trans r₂.symm, m₁'.trans m₂'.symm⟩

/-- **A task's bound is its path latency on the system trace.** -/
theorem path_latency (hd : Delivers cs ss run N D) {g : STask} (hg : Valid cs g) {R : Nat}
    (hdone : ∀ j, DoneT cs run g j (relT cs run g j + R)) (h : Nat) :
    PathLatency (σS cs ss run N D) (N.node g) (N.path g) (N.outs g) R h := by
  intro a r hr _ E hE
  obtain ⟨g', hg', hn, hp, rfl⟩ := sys_has_release.mp hr
  obtain rfl := hd.inj _ _ hg hg' hn hp
  by_cases hx : ∃ x, AsStream ss N D g a E x
  · obtain ⟨⟨s, st, w, j⟩, hdl, hprod, hout, hσ⟩ := hx
    simp only at hdl hprod hout hσ
    have hL := linkFlat hd hdl
    have he : emitT cs ss run N D g a E = w.e j := by
      rw [← hprod, ← hout, ← hσ]
      exact emitT_stream hd hdl j
    refine ⟨N.msg g a E, w.e j,
      sys_has_emit.mpr ⟨g, hg, rfl, rfl, hE, rfl, he.symm, Or.inl ⟨(s, st, w, j), hdl, hprod, hout, hσ⟩⟩, ?_, ?_⟩
    · have := hL.best j
      rw [hprod, hσ] at this
      exact Nat.le_trans (Nat.le_add_right _ _) this
    · have := hL.emits j _ (by rw [hprod, hσ]; exact hdone a)
      exact this
  · obtain ⟨h₁, h₂⟩ := emitT_done (E := E) hx (Nat.le_add_right _ R) (hdone a)
    exact ⟨N.msg g a E, _, sys_has_emit.mpr ⟨g, hg, rfl, rfl, hE, rfl, rfl, Or.inr ⟨_, Nat.le_add_right _ R, hdone a⟩⟩,
      h₁, h₂⟩

/-- **A delivered stream delivers within `dmax`.** -/
theorem stream_delivered (hd : Delivers cs ss run N D) {s : Nat} {st : StreamFacts} {w : Delivery}
    (h : Dlv ss D s st w) (New : MsgId → Prop) (l l' : Leg) (hl : l.node = N.node st.producer)
    (hp : l.path = N.path st.producer) (ho : l.out = N.sout s) (hl' : l'.node = N.node st.consumer)
    (he : l'.ep = N.sin s) :
    Delivered (σS cs ss run N D) New l l' st.dmax := by
  have hL := linkFlat hd h
  intro a m t hemit _
  rw [hl, hp, ho] at hemit
  obtain ⟨g, hg, hn, hpp, _, rfl, rfl, _⟩ := sys_has_emit.mp hemit
  obtain rfl := hd.inj _ _ hL.vp hg hn hpp
  obtain ⟨j, rfl⟩ := hd.lossless s st w h a
  rw [emitT_stream hd h j]
  refine ⟨0, relT cs run st.consumer j, ?_, ?_, ?_⟩
  · rw [hl', he]
    exact sys_has_take.mpr ⟨rfl, Or.inl ⟨s, st, w, j, h, rfl, rfl, rfl, rfl⟩⟩
  · rw [hL.released j]; exact Nat.le_add_right _ _
  · rw [hL.released j]; exact Nat.add_le_add_left (hL.dmax j) _

end Facts

/-! ## Routes -/

/-- A task as a leg of a route, triggered by its input `ep`, its claim `R`
as its latency. -/
def legOf (N : Names) (g : STask) (ep : EndpointName) (R : Nat) (out : EndpointName) : Leg :=
  ⟨N.node g, N.path g, .input [ep], ep, N.outs g, out, R⟩

/-- One step of a route: the stream into the next task, the task, its `R`. -/
structure Step where
  s : Nat
  task : STask
  R : Nat

/-- The route as `Compose` reads it: a leg per task, a hop per stream, each
hop's bound its stream's `dmax`. -/
def chainOf (N : Names) (ss : Array StreamFacts) (g : STask) (ep : EndpointName) (R : Nat) :
    List Step → EndpointName → Leg × List (Nat × Leg)
  | [], fin => (legOf N g ep R fin, [])
  | x :: rest, fin =>
    let c := chainOf N ss x.task (N.sin x.s) x.R rest fin
    (legOf N g ep R (N.sout x.s), ((ss[x.s]?.map (·.dmax)).getD 0, c.1) :: c.2)

/-- **A route of the system**: each task's claim is `bounded` with its `R`,
each step's stream is delivered from the task before it to its task, and the
last task publishes on `fin`. -/
def RouteOk (cs : Array Case5) (ss : Array StreamFacts) (N : Names) (D : Nat → Option Delivery)
    (g : STask) (R : Nat) : List Step → EndpointName → Prop
  | [], fin => boundT cs ss g = some R ∧ fin ∈ N.outs g
  | x :: rest, fin => boundT cs ss g = some R ∧
      (∃ st w, Dlv ss D x.s st w ∧ st.producer = g ∧ st.consumer = x.task) ∧
      RouteOk cs ss N D x.task x.R rest fin

theorem route_holds {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs} {N : Names}
    {D : Nat → Option Delivery} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (New : MsgId → Prop) :
    ∀ (steps : List Step) (g : STask) (ep : EndpointName) (R : Nat) (fin : EndpointName),
      RouteOk cs ss N D g R steps fin →
      InputTriggered (σS cs ss run N D) (N.node g) (N.path g) [ep] →
      RouteHolds (σS cs ss run N D) New (chainOf N ss g ep R steps fin).1 (chainOf N ss g ep R steps fin).2
  | [], g, ep, R, fin, ⟨hb, hfin⟩, hin => by
    obtain ⟨hg, hdone⟩ := bound_done hk hb
    exact ⟨hfin, path_latency hd hg hdone, List.mem_singleton_self _, hin⟩
  | x :: rest, g, ep, R, fin, ⟨hb, ⟨st, w, hdl, hprod, hcons⟩, hrest⟩, hin => by
    obtain ⟨hg, hdone⟩ := bound_done hk hb
    have hdmax : (ss[x.s]?.map (·.dmax)).getD 0 = st.dmax := by rw [hdl.1]; rfl
    have hin' : InputTriggered (σS cs ss run N D) (N.node x.task) (N.path x.task) [N.sin x.s] := by
      rw [← hcons]; exact consumer_triggered hd hdl
    refine ⟨⟨hprod ▸ hd.sout_mem x.s st w hdl, path_latency hd hg hdone, List.mem_singleton_self _, hin⟩,
      ?_, route_holds hk hd New rest x.task (N.sin x.s) x.R fin hrest hin'⟩
    simp only [chainOf]
    rw [hdmax]
    refine stream_delivered hd hdl New _ _ (by simp [legOf, hprod]) (by simp [legOf, hprod]) rfl ?_ ?_
    · cases rest <;> simp [chainOf, legOf, hcons]
    · cases rest <;> simp [chainOf, legOf]

/-- **The cross-core chain bound.** On a run that keeps a format 6 system and
delivers its streams as stated, a change the route's first task takes from
outside at `t` shows in an output of its last task by `t +` the sum of the
claims' `R` and the streams' `dmax`. -/
theorem system_route_bound {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    {N : Names} {D : Nat → Option Delivery} (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    {g : STask} {X : EndpointName} {R : Nat} {steps : List Step} {fin : EndpointName}
    (hr : RouteOk cs ss N D g R steps fin) (hX : N.ext g = some X) (New : MsgId → Prop)
    {i : Nat} {m : MsgId} {t : Nat} (take : (σS cs ss run N D).Has (.take (N.node g) X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    let c := chainOf N ss g X R steps fin
    ∃ a m' t', (σS cs ss run N D).Has (.emit (lastLeg c.1 c.2).node (lastLeg c.1 c.2).path a
        (lastLeg c.1 c.2).out m') t' ∧ Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧
      t' ≤ t + routeCost c.1 c.2 := by
  intro c
  have hg : Valid cs g := by
    cases steps with
    | nil => exact (bound_done hk hr.1).1
    | cons _ _ => exact (bound_done hk hr.1).1
  have hholds := route_holds hk hd New steps g X R fin hr (ext_triggered hd hg hX)
  have hfirst : c.1.node = N.node g ∧ c.1.ep = X := by
    cases steps <;> simp [c, chainOf, legOf]
  obtain ⟨h₁, h₂⟩ := hfirst
  exact route_output hholds (by rw [h₁, h₂]; exact take) new

/-- **The same from a passing `seriesCheck`**: its steps are the route's
claims and streams, and it accepts `B`. -/
theorem system_route_certified {ι : Type} {cs : Array Case5} {ss : Array StreamFacts}
    {run : SystemRun cs} {N : Names} {D : Nat → Option Delivery} (hk : Keeps cs ss run)
    (hd : Delivers cs ss run N D) {g : STask} {X : EndpointName} {R : Nat} {steps : List Step}
    {fin : EndpointName} (hr : RouteOk cs ss N D g R steps fin) (hX : N.ext g = some X)
    {stated : ι → Option Nat} {is : List ι} {B : Nat}
    (labels : Labels stated is (chainOf N ss g X R steps fin).1 (chainOf N ss g X R steps fin).2)
    (check : seriesCheck stated B is = true) (New : MsgId → Prop)
    {i : Nat} {m : MsgId} {t : Nat} (take : (σS cs ss run N D).Has (.take (N.node g) X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    let c := chainOf N ss g X R steps fin
    ∃ a m' t', (σS cs ss run N D).Has (.emit (lastLeg c.1 c.2).node (lastLeg c.1 c.2).path a
        (lastLeg c.1 c.2).out m') t' ∧ Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B := by
  intro c
  obtain ⟨s, hs, hle⟩ := seriesCheck_iff.mp check
  rw [total_of_labels labels] at hs
  obtain rfl := Option.some.inj hs
  obtain ⟨a, m', t', he, hm', h₁, h₂⟩ := system_route_bound hk hd hr hX New take new
  exact ⟨a, m', t', he, hm', h₁, Nat.le_trans h₂ (Nat.add_le_add_left hle t)⟩

end RlmProofs.Link
