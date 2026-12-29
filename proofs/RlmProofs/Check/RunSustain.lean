import RlmProofs.Check.ChainMonotone
import RlmProofs.Link.RouteCheck
import RlmProofs.Link.SystemTraceExample

/-!
# Sustainability at the level of runs (P18, #173 item 3)

`Check/ChainMonotone.lean` shows the checks monotone in what is stated. This
file asks the run-level question: does a run whose jobs are shorter, or whose
hops are faster, still meet the bound?

A run's actual costs enter `Check.SystemRuns.Keeps` only as upper bounds
(`ObeysCut.cost_le`), so every bound proved from `Keeps` already covers runs
whose jobs take any time up to their cost, **provided the premises do not
need long jobs**. Two do:

* **`Link.best`**: a stream's emission comes at least `best` after the
  producer job's release. A stated `best > 0` is a best-case response, a fact
  that depends on the jobs running long; a shorter job breaks it
  (`Example.shorter_job_breaks_best`). The checker states it as assumed
  (`"assumed": {"best": b}`, only where `b > 0`), so this is a caveat on that
  fact, not an unsoundness of the check. With `best = 0`, or with emissions
  fixed by logical execution time (`EmitsLET`), `Link.best` follows from what
  no cost can change (`Link.ofRest_best_zero`, `Link.ofRest_let`), and the
  route bound holds for every run whatever its jobs' actual costs
  (`route_check_sound_cost_free`).
* **Order at a cache** (`Check.Example.faster_hop_keeps_old`): a cache that
  keeps the latest publish stamp keeps the change in every faster run
  (`stamp_cache_sustainable`), and one that keeps the last arrival does when
  the faster run keeps order (`last_arrival_sustainable`). Stamps are on one
  clock: one publisher, or several reading one clock. Stamps from several
  clocks are out of scope.
-/

namespace RlmProofs.Check

open Example

/-! ## Caches, in `faster_hop_keeps_old`'s model -/

/-- The arrived message with the greatest `key` by `t`; of two with one key,
the later in the list. `cacheAt` is this with the arrival as the key. -/
def bestBy (key : Msg → Nat) (ms : List Msg) (t : Nat) : Option Msg :=
  ms.foldl (fun acc m => if m.arr ≤ t ∧ acc.all (fun a => key a ≤ key m) then some m else acc) none

theorem cacheAt_eq (ms : List Msg) (t : Nat) : cacheAt ms t = bestBy (·.arr) ms t := rfl

/-- What `bestBy` has kept of the messages seen so far. -/
def KeptSoFar (key : Msg → Nat) (t : Nat) (S : List Msg) (acc : Option Msg) : Prop :=
  (acc = none ∧ ∀ x ∈ S, ¬ x.arr ≤ t) ∨
    ∃ m, acc = some m ∧ m ∈ S ∧ m.arr ≤ t ∧ ∀ x ∈ S, x.arr ≤ t → key x ≤ key m

theorem bestBy_kept (key : Msg → Nat) (t : Nat) :
    ∀ (ms S : List Msg) (acc : Option Msg), KeptSoFar key t S acc →
      KeptSoFar key t (S ++ ms)
        (ms.foldl (fun acc m => if m.arr ≤ t ∧ acc.all (fun a => key a ≤ key m) then some m else acc) acc)
  | [], S, acc, h => by simpa using h
  | x :: ms, S, acc, h => by
    simp only [List.foldl_cons]
    have := bestBy_kept key t ms (S ++ [x])
    rw [List.append_assoc, List.singleton_append] at this
    apply this
    split
    · next hx =>
      refine Or.inr ⟨x, rfl, List.mem_append_right _ (List.mem_singleton_self x), hx.1, fun y hy hyt => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · rcases h with ⟨rfl, hn⟩ | ⟨m, rfl, _, _, hm⟩
        · exact absurd hyt (hn y hy)
        · have := hx.2
          simp only [Option.all_some, decide_eq_true_eq] at this
          exact Nat.le_trans (hm y hy hyt) this
      · rw [List.mem_singleton.mp hy]
        exact Nat.le_refl _
    · next hx =>
      rcases h with ⟨rfl, hn⟩ | ⟨m, rfl, hmS, hmt, hm⟩
      · refine Or.inl ⟨rfl, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hn y hy
        · rw [List.mem_singleton.mp hy]
          intro hxt
          exact hx ⟨hxt, rfl⟩
      · refine Or.inr ⟨m, rfl, List.mem_append_left _ hmS, hmt, fun y hy hyt => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hm y hy hyt
        · rw [List.mem_singleton.mp hy] at hyt ⊢
          simp only [Option.all_some, decide_eq_true_eq] at hx
          omega

/-- **What the cache holds**: nothing when nothing has arrived, else an
arrived message whose key is the greatest of those arrived. -/
theorem bestBy_spec (key : Msg → Nat) (ms : List Msg) (t : Nat) :
    (bestBy key ms t = none ∧ ∀ x ∈ ms, ¬ x.arr ≤ t) ∨
      ∃ m, bestBy key ms t = some m ∧ m ∈ ms ∧ m.arr ≤ t ∧ ∀ x ∈ ms, x.arr ≤ t → key x ≤ key m := by
  have := bestBy_kept key t ms [] none (Or.inl ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩)
  simpa [bestBy, KeptSoFar] using this

/-- No message is delivered before it is published. -/
def Causal (ms : List Msg) : Prop := ∀ m ∈ ms, m.pub ≤ m.arr

/-- The change happens at `T₀`: a message reflects it exactly when it is
published from `T₀` on. One clock stamps every message. -/
def SplitAt (T₀ : Nat) (ms : List Msg) : Prop := ∀ m ∈ ms, m.new = decide (T₀ ≤ m.pub)

/-- Order as `Compose/Order.lean`'s `InOrder` states it: what arrives no
earlier was published no earlier, so two arrivals at one instant were
published at one instant. -/
def InOrderLE (ms : List Msg) : Prop := ∀ x ∈ ms, ∀ y ∈ ms, x.arr ≤ y.arr → x.pub ≤ y.pub

/-- Each message of the slower run has its twin in the faster one: the same
stamp and value, delivered no slower. -/
theorem faster_twin {ms' ms : List Msg} (h : faster ms' ms = true) :
    ∀ m ∈ ms, ∃ m' ∈ ms', m'.pub = m.pub ∧ m'.new = m.new ∧ m'.arr - m'.pub ≤ m.arr - m.pub := by
  intro m hm
  simp only [faster, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < ms'.length := by omega
  have hz : (ms'[i], ms[i]) ∈ ms'.zip ms := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
  have := hall _ hz
  simp only [decide_eq_true_eq] at this
  exact ⟨ms'[i], List.getElem_mem hi', this.1.1, this.1.2, this.2⟩

/-- A message that has arrived in the slower run by `t` has a twin that has
arrived in the faster one. -/
theorem twin_arrived {ms' ms : List Msg} (h : faster ms' ms = true) (hc : Causal ms) (hc' : Causal ms')
    {m : Msg} (hm : m ∈ ms) {t : Nat} (ht : m.arr ≤ t) :
    ∃ m' ∈ ms', m'.pub = m.pub ∧ m'.new = m.new ∧ m'.arr ≤ t := by
  obtain ⟨m', hm', hp, hn, hd⟩ := faster_twin h m hm
  have := hc m hm
  have := hc' m' hm'
  exact ⟨m', hm', hp, hn, by omega⟩

/-- The cache that keeps the latest publish stamp. -/
def stampAt (ms : List Msg) (t : Nat) : Option Msg := bestBy (·.pub) ms t

/-- From `T` to `H`, the stamp cache holds a value that reflects the change. -/
def stampHoldsNewFrom (ms : List Msg) (T H : Nat) : Bool :=
  (List.range' T (H + 1 - T)).all fun t => (stampAt ms t).any (·.new)

/-- **A cache that keeps the latest stamp is sustainable**: whenever it holds
the change in a run, it holds it in every faster one. Order is kept by the
stamps, whatever the speeds. -/
theorem stamp_cache_sustainable {ms' ms : List Msg} {T₀ : Nat} (h : faster ms' ms = true)
    (hc : Causal ms) (hc' : Causal ms') (hs : SplitAt T₀ ms) (hs' : SplitAt T₀ ms') (t : Nat)
    (hold : (stampAt ms t).any (·.new) = true) : (stampAt ms' t).any (·.new) = true := by
  rcases bestBy_spec (·.pub) ms t with ⟨hn, _⟩ | ⟨m, hm, hmS, hmt, _⟩
  · simp [stampAt, hn] at hold
  · simp only [stampAt, hm, Option.any_some] at hold
    have hT : T₀ ≤ m.pub := by
      have := hs m hmS
      rw [hold] at this
      exact of_decide_eq_true this.symm
    obtain ⟨m', hm', hp, _, ht'⟩ := twin_arrived h hc hc' hmS hmt
    rcases bestBy_spec (·.pub) ms' t with ⟨_, hn'⟩ | ⟨b, hb, hbS, _, hbmax⟩
    · exact absurd ht' (hn' m' hm')
    · simp only [stampAt, hb, Option.any_some]
      have := hbmax m' hm' ht'
      rw [hs' b hbS]
      exact decide_eq_true (by omega)

theorem stamp_holds_sustainable {ms' ms : List Msg} {T₀ T H : Nat} (h : faster ms' ms = true)
    (hc : Causal ms) (hc' : Causal ms') (hs : SplitAt T₀ ms) (hs' : SplitAt T₀ ms')
    (hold : stampHoldsNewFrom ms T H = true) : stampHoldsNewFrom ms' T H = true :=
  List.all_eq_true.mpr fun t ht =>
    stamp_cache_sustainable h hc hc' hs hs' t (List.all_eq_true.mp hold t ht)

/-- **A cache that keeps the last arrival is sustainable when the faster run
keeps order**, the premise `faster_hop_keeps_old` shows is needed. -/
theorem last_arrival_sustainable {ms' ms : List Msg} {T₀ : Nat} (h : faster ms' ms = true)
    (hc : Causal ms) (hc' : Causal ms') (hs : SplitAt T₀ ms) (hs' : SplitAt T₀ ms')
    (ho : InOrderLE ms') (t : Nat)
    (hold : (cacheAt ms t).any (·.new) = true) : (cacheAt ms' t).any (·.new) = true := by
  rw [cacheAt_eq] at hold ⊢
  rcases bestBy_spec (·.arr) ms t with ⟨hn, _⟩ | ⟨m, hm, hmS, hmt, _⟩
  · simp [hn] at hold
  · simp only [hm, Option.any_some] at hold
    have hT : T₀ ≤ m.pub := by
      have := hs m hmS
      rw [hold] at this
      exact of_decide_eq_true this.symm
    obtain ⟨m', hm', hp, _, ht'⟩ := twin_arrived h hc hc' hmS hmt
    rcases bestBy_spec (·.arr) ms' t with ⟨_, hn'⟩ | ⟨b, hb, hbS, _, hbmax⟩
    · exact absurd ht' (hn' m' hm')
    · simp only [hb, Option.any_some]
      have := ho m' hm' b hbS (hbmax m' hm' ht')
      rw [hs' b hbS]
      exact decide_eq_true (by omega)

theorem last_arrival_holds_sustainable {ms' ms : List Msg} {T₀ T H : Nat} (h : faster ms' ms = true)
    (hc : Causal ms) (hc' : Causal ms') (hs : SplitAt T₀ ms) (hs' : SplitAt T₀ ms')
    (ho : InOrderLE ms') (hold : holdsNewFrom ms T H = true) : holdsNewFrom ms' T H = true :=
  List.all_eq_true.mpr fun t ht =>
    last_arrival_sustainable h hc hc' hs hs' ho t (List.all_eq_true.mp hold t ht)

namespace Example

/-- The runs of `faster_hop_keeps_old` meet every premise but the faster run's
order, which is the one it breaks; and the stamp cache holds the change from
2 in the faster run, where the last-arrival cache never does. -/
example : Causal slowRun ∧ Causal fastRun ∧ SplitAt 1 slowRun ∧ SplitAt 1 fastRun ∧
    ¬ InOrderLE fastRun ∧ stampHoldsNewFrom fastRun 2 20 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩ <;> simp [Causal, SplitAt, InOrderLE, slowRun, fastRun]

end Example

/-! ## A stated best case is a cost-dependent fact -/

namespace Example

/-- One core, fixed priority: what is left of the more urgent work and of
the one less urgent job at `t`. More urgent jobs `(release, cost)` run first;
the less urgent job, released at `lr` with cost `lc`, runs when they leave
the core. -/
def stateAt (hi : List (Nat × Nat)) (lr lc : Nat) : Nat → Nat × Nat
  | 0 => (0, lc)
  | t + 1 =>
    let (h, l) := stateAt hi lr lc t
    let h := h + ((hi.filter (·.1 = t)).map (·.2)).sum
    if 0 < h then (h - 1, l) else if lr ≤ t ∧ 0 < l then (h, l - 1) else (h, l)

/-- The less urgent job is done by `t`. -/
def loDoneBy (hi : List (Nat × Nat)) (lr lc t : Nat) : Bool := (stateAt hi lr lc t).2 = 0

/-- A producer on its own core, released every 6 from 0 and running at once:
its job `k` emits at its end. -/
def emissions (costs : List Nat) : List Nat := (List.range costs.length).zipWith (fun k c => 6 * k + c) costs

/-- The consumer, more urgent on the second core, is released by each
emission (no delay) and runs 3. -/
def consumerJobs (costs : List Nat) : List (Nat × Nat) := (emissions costs).map (·, 3)

/-- Every producer job takes its cost, 3; in `shorter`, its second job takes 1. -/
def stated : List Nat := [3, 3, 3]
def shorter : List Nat := [3, 1, 3]

/-- **A stated best case is a fact a shorter job breaks.** The producer is
stated with `best = 3`, its cost, so the consumer is released every 6 with
no jitter, and the less urgent job on the consumer's core, released at 3 with
cost 2, is bounded by 5: `2 + ⌈5/6⌉·3 = 5`. When every producer job takes
its cost, the emissions keep `best` and the job is done by 3 + 5. When one
producer job runs shorter, no job runs longer, but its emission comes 2 before
`best` allows; the consumer's releases come 4 apart, and the less urgent job
is not done until 3 + 8. The check is not unsound: `best` is stated, and
assumed (`"assumed": {"best": 3}`); the run broke it. -/
theorem shorter_job_breaks_best :
    -- no producer job runs longer
    (List.zip shorter stated).all (fun (a, b) => decide (a ≤ b)) = true ∧
    -- the emissions keep `best = 3` in the first run and break it in the second
    (List.range 3).all (fun k => decide (6 * k + 3 ≤ (emissions stated).getD k 0)) = true ∧
    (emissions shorter).getD 1 0 < 6 * 1 + 3 ∧
    -- the bound `R = 5` solves the less urgent job's equation with no jitter
    2 + (5 + 6 - 1) / 6 * 3 = 5 ∧
    loDoneBy (consumerJobs stated) 3 2 (3 + 5) = true ∧
    loDoneBy (consumerJobs shorter) 3 2 (3 + 7) = false ∧
    loDoneBy (consumerJobs shorter) 3 2 (3 + 8) = true := by
  decide

end Example

end RlmProofs.Check

/-! ## Trigger chains: the best case met by mechanism -/

namespace RlmProofs.Check

open RlmProofs.Rta

/-- **`Link` without `best`**: what a stream's run must meet that no job's
length can break. -/
structure LinkRest (st : StreamFacts) (kp : Case5) (rp : CoreRun kp.n) (p : Fin kp.n) (kc : Case5)
    (rc : CoreRun kc.n) (c : Fin kc.n) (σ e d : Nat → Nat) : Prop where
  mono : ∀ j, σ j < σ (j + 1)
  emits : ∀ j t, kp.Done rp p (σ j) t → e j ≤ t
  dmin : ∀ j, st.dmin ≤ d j
  dmax : ∀ j, d j ≤ st.dmax
  released : ∀ j, rc.release c j = e j + d j
  nominal : ∀ j, rc.nominal c j = rp.nominal p (σ j) + st.best + st.dmin

/-- Emissions under logical execution time: each at its job's release plus a
fixed offset no less than `best`, however long the job ran. -/
def EmitsLET (st : StreamFacts) {n : Nat} (rp : CoreRun n) (p : Fin n) (σ e : Nat → Nat) : Prop :=
  ∃ off, st.best ≤ off ∧ ∀ j, e j = rp.release p (σ j) + off

/-- **`best` met by mechanism**: stated 0, with each emission no earlier than
its job's release; or by logical execution time. Neither depends on how long
a job runs. -/
def BestMet (st : StreamFacts) {n : Nat} (rp : CoreRun n) (p : Fin n) (σ e : Nat → Nat) : Prop :=
  (st.best = 0 ∧ ∀ j, rp.release p (σ j) ≤ e j) ∨ EmitsLET st rp p σ e

theorem BestMet.best {st : StreamFacts} {n : Nat} {rp : CoreRun n} {p : Fin n} {σ e : Nat → Nat}
    (h : BestMet st rp p σ e) : ∀ j, rp.release p (σ j) + st.best ≤ e j := by
  intro j
  rcases h with ⟨h0, ha⟩ | ⟨off, hle, he⟩
  · rw [h0, Nat.add_zero]; exact ha j
  · rw [he j]; omega

theorem Link.rest {st : StreamFacts} {kp : Case5} {rp : CoreRun kp.n} {p : Fin kp.n} {kc : Case5}
    {rc : CoreRun kc.n} {c : Fin kc.n} {σ e d : Nat → Nat} (h : Link st kp rp p kc rc c σ e d) :
    LinkRest st kp rp p kc rc c σ e d :=
  ⟨h.mono, h.emits, h.dmin, h.dmax, h.released, h.nominal⟩

theorem Link.ofRest {st : StreamFacts} {kp : Case5} {rp : CoreRun kp.n} {p : Fin kp.n} {kc : Case5}
    {rc : CoreRun kc.n} {c : Fin kc.n} {σ e d : Nat → Nat} (h : LinkRest st kp rp p kc rc c σ e d)
    (hb : BestMet st rp p σ e) : Link st kp rp p kc rc c σ e d :=
  ⟨h.mono, hb.best, h.emits, h.dmin, h.dmax, h.released, h.nominal⟩

theorem Link.ofRest_best_zero {st : StreamFacts} {kp : Case5} {rp : CoreRun kp.n} {p : Fin kp.n}
    {kc : Case5} {rc : CoreRun kc.n} {c : Fin kc.n} {σ e d : Nat → Nat}
    (h : LinkRest st kp rp p kc rc c σ e d) (h0 : st.best = 0) (after : ∀ j, rp.release p (σ j) ≤ e j) :
    Link st kp rp p kc rc c σ e d :=
  Link.ofRest h (Or.inl ⟨h0, after⟩)

theorem Link.ofRest_let {st : StreamFacts} {kp : Case5} {rp : CoreRun kp.n} {p : Fin kp.n}
    {kc : Case5} {rc : CoreRun kc.n} {c : Fin kc.n} {σ e d : Nat → Nat}
    (h : LinkRest st kp rp p kc rc c σ e d) (hl : EmitsLET st rp p σ e) :
    Link st kp rp p kc rc c σ e d :=
  Link.ofRest h (Or.inr hl)

/-- **`Keeps` with each stream's best case met by mechanism.** Nothing here
bounds a job's length from below: the rules take costs as upper bounds
(`ObeysCut.cost_le`). -/
structure KeepsRest (cs : Array Case5) (ss : Array StreamFacts) (run : SystemRun cs) : Prop where
  rules : ∀ ci (h : ci < cs.size), (cs[ci]'h).Rules (run ci h)
  in_order : ∀ ci (h : ci < cs.size) i j, (run ci h).release i j ≤ (run ci h).release i (j + 1)
  stated : ∀ ci (h : ci < cs.size) (m : Fin (cs[ci]'h).n),
    (cs[ci]'h).stated m.val = true → (cs[ci]'h).Kept (run ci h) m
  streams : ∀ (s : Nat) (st : StreamFacts), holds (views cs) ss s = true → ss[s]? = some st →
    ∀ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      ∃ σ e d, LinkRest st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc)
        ⟨_, hcm⟩ σ e d ∧ BestMet st (run _ hp) ⟨_, hpm⟩ σ e

theorem KeepsRest.keeps {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (h : KeepsRest cs ss run) : Keeps cs ss run where
  rules := h.rules
  in_order := h.in_order
  stated := h.stated
  streams s st hs hst hp hc hpm hcm := by
    obtain ⟨σ, e, d, hl, hb⟩ := h.streams s st hs hst hp hc hpm hcm
    exact ⟨σ, e, d, Link.ofRest hl hb⟩

end RlmProofs.Check

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

section Rest

variable (cs : Array Case5) (ss : Array StreamFacts) (run : SystemRun cs) (N : Names)
  (D : Nat → Option Delivery)

/-- **`Delivers` with `LinkRest`** in place of `Link`: the same premises,
none of which bounds a job's length from below. -/
structure DeliversRest : Prop where
  link : ∀ s st w, Dlv ss D s st w → holds (views cs) ss s = true ∧
    ∃ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      LinkRest st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc) ⟨_, hcm⟩
        w.σ w.e w.d
  lossless : ∀ s st w, Dlv ss D s st w → ∀ k, ∃ j, w.σ j = k
  onePublish : ∀ s st w s' st' w' j j', Dlv ss D s st w → Dlv ss D s' st' w' → s ≠ s' →
    st.producer = st'.producer → N.sout s = N.sout s' → w.σ j = w'.σ j' → w.e j = w'.e j'
  inj : ∀ g g', Valid cs g → Valid cs g' → N.node g = N.node g' → N.path g = N.path g' → g = g'
  sout_mem : ∀ s st w, Dlv ss D s st w → N.sout s ∈ N.outs st.producer
  one_stream : ∀ s st w s' st' w', Dlv ss D s st w → Dlv ss D s' st' w' →
    st.consumer = st'.consumer → s = s'
  sin_unique : ∀ s st w s' st' w', Dlv ss D s st w → Dlv ss D s' st' w' →
    N.node st.consumer = N.node st'.consumer → N.sin s = N.sin s' → s = s'
  sin_ext : ∀ s st w g X, Dlv ss D s st w → Valid cs g → N.ext g = some X →
    N.node st.consumer = N.node g → N.sin s ≠ X
  ext_unique : ∀ g g' X, Valid cs g → Valid cs g' → N.ext g = some X → N.ext g' = some X →
    N.node g = N.node g' → g = g'
  consumer_no_ext : ∀ s st w, Dlv ss D s st w → N.ext st.consumer = none

/-- `BestMet` on the flat view, for a delivery. -/
def BestMetFlat (st : StreamFacts) (w : Delivery) : Prop :=
  (st.best = 0 ∧ ∀ j, relT cs run st.producer (w.σ j) ≤ w.e j) ∨
    ∃ off, st.best ≤ off ∧ ∀ j, w.e j = relT cs run st.producer (w.σ j) + off

end Rest

variable {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs} {N : Names}
  {D : Nat → Option Delivery}

theorem DeliversRest.delivers (hd : DeliversRest cs ss run N D)
    (hb : ∀ s st w, Dlv ss D s st w → BestMetFlat cs run st w) : Delivers cs ss run N D where
  link s st w h := by
    obtain ⟨hs, hp, hc, hpm, hcm, hl⟩ := hd.link s st w h
    refine ⟨hs, hp, hc, hpm, hcm, Link.ofRest hl ?_⟩
    rcases hb s st w h with ⟨h0, ha⟩ | ⟨off, hle, he⟩
    · exact Or.inl ⟨h0, fun j => by rw [← relT_eq hp hpm]; exact ha j⟩
    · exact Or.inr ⟨off, hle, fun j => by rw [← relT_eq hp hpm]; exact he j⟩
  lossless := hd.lossless
  onePublish := hd.onePublish
  inj := hd.inj
  sout_mem := hd.sout_mem
  one_stream := hd.one_stream
  sin_unique := hd.sin_unique
  sin_ext := hd.sin_ext
  ext_unique := hd.ext_unique
  consumer_no_ext := hd.consumer_no_ext

/-- `emitT_stream`, from `DeliversRest`: it asks no best case. -/
theorem emitT_stream_rest (hd : DeliversRest cs ss run N D) {s : Nat} {st : StreamFacts} {w : Delivery}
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
    obtain ⟨_, _, _, _, _, hl⟩ := hd.link s' st' w' h
    rw [strict_inj hl.mono hσ]
  · exact hd.onePublish s' st' w' s st w j' j hx h hs hp ho hσ

/-- In a trace, each emit comes no earlier than a release of its activation:
the emit half of `Trace.Causal`, without its publish events. -/
def EmitsAfterRelease (σ : Trace) : Prop :=
  ∀ Nn P a E m t, σ.Has (.emit Nn P a E m) t → ∃ r, r ≤ t ∧ σ.Has (.release Nn P a) r

/-- **On the system's trace, a stream's emission is no earlier than its job's
release** when the trace's emits follow their releases. -/
theorem stream_after_release (hd : DeliversRest cs ss run N D)
    (ht : EmitsAfterRelease (σS cs ss run N D)) {s : Nat} {st : StreamFacts} {w : Delivery}
    (h : Dlv ss D s st w) (j : Nat) : relT cs run st.producer (w.σ j) ≤ w.e j := by
  obtain ⟨_, hp, _, hpm, _, _⟩ := hd.link s st w h
  have hv : Valid cs st.producer := ⟨hp, hpm⟩
  have he : (σS cs ss run N D).Has (.emit (N.node st.producer) (N.path st.producer) (w.σ j) (N.sout s)
      (N.msg st.producer (w.σ j) (N.sout s))) (w.e j) :=
    sys_has_emit.mpr ⟨st.producer, hv, rfl, rfl, hd.sout_mem s st w h, rfl,
      (emitT_stream_rest hd h j).symm, Or.inl ⟨(s, st, w, j), h, rfl, rfl, rfl⟩⟩
  obtain ⟨r, hr, hrel⟩ := ht _ _ _ _ _ _ he
  obtain ⟨g', hv', hn, hpa, rfl⟩ := sys_has_release.mp hrel
  rw [hd.inj g' st.producer hv' hv hn.symm hpa.symm] at hr
  exact hr

/-- **`best = 0` is met by the trace alone**: every delivered stream stated
with no best case meets `BestMetFlat` when the trace's emits follow their
releases. -/
theorem bestMet_of_trace (hd : DeliversRest cs ss run N D) (ht : EmitsAfterRelease (σS cs ss run N D))
    (h0 : ∀ s st w, Dlv ss D s st w → st.best = 0) :
    ∀ s st w, Dlv ss D s st w → BestMetFlat cs run st w :=
  fun s st w h => Or.inl ⟨h0 s st w h, stream_after_release hd ht h⟩

/-- **A certified route, whatever the jobs' actual costs.** Every premise
here holds of a run whatever time each job takes up to its cost: the rules
bound costs from above, and each stream's best case is met by mechanism, not
by jobs running long. -/
theorem route_check_sound_cost_free {run : SystemRun cs} (hk : KeepsRest cs ss run)
    (hd : DeliversRest cs ss run N D) (hb : ∀ s st w, Dlv ss D s st w → BestMetFlat cs run st w)
    {g : STask} {ls : List Nat} {B tot : Nat} (hc : routeCheck cs ss g ls B = .certified tot)
    (hD : ∀ s ∈ ls, ∃ w, D s = some w) {X : EndpointName} (hX : N.ext g = some X)
    {fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss g ls))
    (New : MsgId → Prop) {i : Nat} {m : MsgId} {t : Nat}
    (take : (σS cs ss run N D).Has (.take (N.node g) X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ l : Leg, ∃ a m' t', (σS cs ss run N D).Has (.emit l.node l.path a fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B :=
  route_check_sound hk.keeps (hd.delivers hb) hc hD hX hfin New take new

/-- **With no best case stated**, the same from the trace's emits following
their releases. -/
theorem route_check_sound_best_zero {run : SystemRun cs} (hk : KeepsRest cs ss run)
    (hd : DeliversRest cs ss run N D) (ht : EmitsAfterRelease (σS cs ss run N D))
    (h0 : ∀ s st w, Dlv ss D s st w → st.best = 0)
    {g : STask} {ls : List Nat} {B tot : Nat} (hc : routeCheck cs ss g ls B = .certified tot)
    (hD : ∀ s ∈ ls, ∃ w, D s = some w) {X : EndpointName} (hX : N.ext g = some X)
    {fin : EndpointName} (hfin : fin ∈ N.outs (routeLast ss g ls))
    (New : MsgId → Prop) {i : Nat} {m : MsgId} {t : Nat}
    (take : (σS cs ss run N D).Has (.take (N.node g) X i m) t)
    (new : Reflects (σS cs ss run N D) New m) :
    ∃ l : Leg, ∃ a m' t', (σS cs ss run N D).Has (.emit l.node l.path a fin m') t' ∧
      Reflects (σS cs ss run N D) New m' ∧ t ≤ t' ∧ t' ≤ t + B :=
  route_check_sound_cost_free hk hd (bestMet_of_trace hd ht h0) hc hD hX hfin New take new

/-! ## Not vacuous: the two-core example, by logical execution time -/

namespace SystemExample

/-- `SystemExample`'s run emits each producer job's message 1 after its
release, its stated best case: logical execution time with offset 1. So it
meets every premise of `route_check_sound_cost_free`, and the route is
certified with `B = 3` whatever its jobs' actual costs. -/
theorem keepsRest : KeepsRest SystemExample.cs SystemExample.ss sysRun where
  rules := keeps.rules
  in_order := keeps.in_order
  stated := keeps.stated
  streams s st hs hst hp hc hpm hcm := by
    match s, hst with
    | 0, hst =>
      obtain rfl : st = stream := (Option.some.inj hst).symm
      exact ⟨_, _, _, (link0 hp hc hpm hcm).rest,
        Or.inr ⟨1, Nat.le_refl _, fun j => by show 2 * j + 1 = 2 * j + 0 + 1; rfl⟩⟩

theorem deliversRest : DeliversRest SystemExample.cs SystemExample.ss sysRun names dlv where
  link s st w h := by
    obtain ⟨hs, hp, hc, hpm, hcm, hl⟩ := delivers.link s st w h
    exact ⟨hs, hp, hc, hpm, hcm, hl.rest⟩
  lossless := delivers.lossless
  onePublish := delivers.onePublish
  inj := delivers.inj
  sout_mem := delivers.sout_mem
  one_stream := delivers.one_stream
  sin_unique := delivers.sin_unique
  sin_ext := delivers.sin_ext
  ext_unique := delivers.ext_unique
  consumer_no_ext := delivers.consumer_no_ext

theorem bestMet : ∀ s st w, Dlv SystemExample.ss dlv s st w → BestMetFlat SystemExample.cs sysRun st w := by
  intro s st w h
  obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
  refine Or.inr ⟨1, Nat.le_refl _, fun j => ?_⟩
  rw [relT_eq (by decide) (by decide)]
  show 2 * j + 1 = 2 * j + 0 + 1
  rfl

theorem certified : routeCheck SystemExample.cs SystemExample.ss (0, 0) [0] 3 = .certified 3 := by decide +kernel

example : ∃ l : Leg, ∃ a m' t', (σS SystemExample.cs SystemExample.ss sysRun names dlv).Has (.emit l.node l.path a "out2" m') t' ∧
    Reflects (σS SystemExample.cs SystemExample.ss sysRun names dlv) (· = 0) m' ∧ 0 ≤ t' ∧ t' ≤ 3 :=
  route_check_sound_cost_free keepsRest deliversRest bestMet certified
    (fun s hs => by simp at hs; subst hs; exact ⟨w0, rfl⟩) rfl (by decide) (· = 0) take0 ⟨0, rfl, .refl⟩

end SystemExample

end RlmProofs.Link
