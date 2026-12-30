import RlmProofs.Check.SystemRuns

/-!
# Streams that hold jointly (rlm #206)

`System.lean` builds the streams that hold from none, round by round, so a
stream whose producer's bound reads its own consumer's releases never holds:
a timer and the subscription it feeds on one level of one core, or two chains
crossing two cores both ways. Those numbers can still be consistent, and this
file proves that when they are, every such stream holds.

**The check** (`jointOk`): every stream of the system is assumed to hold; each
case is answered with the releases that gives (`jointRel`); then every
stream's hop must pass with its producer's bound, and that bound must be
positive. And the **stream graph** must be acyclic (`anchored`): each
stream's producer has releases stated, or is the consumer of a stream anchored
a round earlier. A message loop with no timer in it has nothing to anchor its
nominal releases and is refused.

**Why it is sound** (`joint_sound`). A consumer's release premise has three
parts. `apart` and `not_early` follow from its producer's along the link, no
bound needed, so they hold stream by stream in anchored order
(`part_of_anchored`). Only `late_by` needs a bound: the consumer's job is
released at most `dmax` after its producer's job is done. That is where the
cycle is, and it is broken by **time**, not by rounds (`late_by_all`): take
the first instant at which some consumer's job is late. The producer job that
releases it has its deadline at least `dmax` before that instant, by the hop.
Whether that job is done by its deadline depends only on the releases that
could be late before the deadline, all of which are on time. So it is done,
and the consumer's job is not late.

**What each case must give** (`HorizonSound`) is the case's soundness cut at a
horizon `H`: where the releases its claim reads are kept, with `late_by` asked
only of the jobs whose lateness could show before `H` (`ReleasesBy`), every
job whose bound is by `H` is done by it. It is stated here as a premise of the
theorem; the core's own proof of it is #206's first step.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

/-! ## Releases kept up to a horizon -/

/-! `ReleasesBy` and its lemmas live in `Rta/Arrivals.lean`, where the core's
cut at a horizon reads them (#206). -/

namespace Case5

/-- Task `i`'s releases kept up to `H`. -/
def KeptBy (k : Case5) (r : CoreRun k.n) (i : Fin k.n) (H : Nat) : Prop :=
  ReleasesBy (k.f.task i).period (k.f.task i).jitter (r.nominal i) (r.release i) H

/-- **A case's soundness cut at a horizon** (#206, first step), for the
executor rules `RulesH`: a claim answered `bounded` with the releases `rel`
reads only releases `rel` proves, and in a run that keeps the rules and keeps
those releases up to `H`, every job whose bound is by `H` is done by it. -/
def HorizonSound (k : Case5) (RulesH : CoreRun k.n → Prop) : Prop :=
  ∀ (rel : Nat → Bool) (m R : Nat), k.bound rel m = some R → ∃ hm : m < k.n,
    (∀ i : Fin k.n, (k.f.task i).level ≤ (k.f.task ⟨m, hm⟩).level → rel i.val = true) ∧
    ∀ r : CoreRun k.n, RulesH r → ∀ H,
      (∀ i : Fin k.n, (k.f.task i).level ≤ (k.f.task ⟨m, hm⟩).level → k.KeptBy r i H) →
      ∀ j, k.origin.of r ⟨m, hm⟩ j + R ≤ H → k.Done r ⟨m, hm⟩ j (k.origin.of r ⟨m, hm⟩ j + R)

/-- The executor's rules at cut `U` and horizon `H`, as the case's answers
read them (#206, first step). -/
def RunsAtBy (k : Case5) (c : Core k.n) (r : CoreRun k.n) (U H : Nat) : Prop :=
  if k.all then RunsAllCutBy (effectiveTask k.f k.tc) c r U H
  else RunsCutBy (effectiveTask k.f k.tc) c r U H

/-- **The executor keeps its rules wherever the releases its cut reads are
kept up to a horizon**: `Rules` with `Kept` cut at `H` (`KeptBy`). The rules
of the executor are whole-run; only the releases are read up to `H`. -/
def RulesBy (k : Case5) (r : CoreRun k.n) : Prop :=
  ∀ U H, (∀ i, (k.f.task i).level ≤ U → k.KeptBy r i H) →
    ∀ c : Core k.n, c.task = (effectiveTask k.f k.tc).task → k.RunsAtBy c r U H

/-- **Each case is sound at every horizon** (#206, first step): the cut that
`joint_sound` takes as a premise, for the rules `RulesBy`. -/
theorem done_of_bound_by (k : Case5) : k.HorizonSound k.RulesBy := by
  intro rel m R h
  obtain ⟨⟨⟨i, hi⟩, R', fw⟩, hx, hR, ha⟩ := bound_some h
  have him : i = m := by simpa using Array.find?_some hx
  subst him hR
  refine ⟨hi, ?_⟩
  have hx' : k.claims.find? (fun y => y.1.val == i) = some (⟨i, hi⟩, R', fw) := hx
  have hby := byTask_of (k := k) (x := (⟨i, hi⟩, R', fw)) hx'
  have hr : k.r ⟨i, hi⟩ = R' := by simp [r, hby]
  -- the rules at the claim's level, with the releases it reads kept up to `H`
  have runs (r : CoreRun k.n) (hrules : k.RulesBy r) (H : Nat)
      (hkept : ∀ i' : Fin k.n, (k.f.task i').level ≤ (k.f.task ⟨i, hi⟩).level → k.KeptBy r i' H)
      (c : Core k.n) (hc : c.task = (effectiveTask k.f k.tc).task) :
      k.RunsAtBy c r (c.task ⟨i, hi⟩).level H := by
    rw [hc, effective_level]
    exact hrules _ _ hkept c hc
  unfold bare at ha
  cases hall : k.all <;> cases hcb : k.toCallback <;> simp only [hall, hcb] at ha
  · -- `answer`, to the end of the tail
    obtain ⟨hrel, c, hc, hrun⟩ := answerTaskTailRel_sound_by (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules H hkept j hj => ?_⟩
    have hra := runs r hrules H hkept c hc
    simp only [RunsAtBy, hall] at hra
    have := hrun r H hra j hj
    simp only [Done, hcb]
    exact this
  · -- `answer`, to the end of the callback
    obtain ⟨hrel, c, hc, hrun⟩ := answerOwnTailRel_sound_by (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules H hkept j hj => ?_⟩
    have hra := runs r hrules H hkept c hc
    simp only [RunsAtBy, hall] at hra
    simp only [Done, hcb]
    exact fun S => hrun r H hra S j hj
  · -- `answerAll`, to the end of the tail
    obtain ⟨hrel, c, hc, hrun⟩ := answerAllTaskTailRel_sound_by (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules H hkept j hj => ?_⟩
    have hra := runs r hrules H hkept c hc
    simp only [RunsAtBy, hall] at hra
    have := hrun r H hra j (by rw [hr]; exact hj)
    simp only [Done, hcb]
    rw [hr] at this
    exact this
  · -- `answerAll`, to the end of the callback
    obtain ⟨hrel, c, hc, hrun⟩ := answerAllOwnTailRel_sound_by (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules H hkept j hj => ?_⟩
    have hra := runs r hrules H hkept c hc
    simp only [RunsAtBy, hall] at hra
    simp only [Done, hcb]
    intro S
    have := hrun r H hra S j (by rw [hr]; exact hj)
    rw [hr] at this
    exact this

end Case5

/-! ## The joint check -/

/-- Every stream. -/
def allStreams : Nat → Bool := fun _ => true

/-- The releases of case `ci` when every stream is assumed to hold. -/
def jointRel (cs : Array CaseView) (ss : Array StreamFacts) (ci : Nat) : Nat → Bool :=
  relOf cs ss allStreams ci

/-- Stream `s`'s hop passes with its producer's bound under the joint
releases, and that bound is positive. -/
def hopJoint (cs : Array CaseView) (ss : Array StreamFacts) (s : Nat) : Bool :=
  match ss[s]? with
  | none => false
  | some st =>
    match cs[st.producer.1]? with
    | none => false
    | some p =>
      match p.bound (jointRel cs ss st.producer.1) st.producer.2 with
      | none => false
      | some R => decide (0 < R) && hopHolds cs st R

/-- The streams anchored after `k` rounds: the producer's releases are stated,
or it is the consumer of a stream anchored a round earlier. -/
def anchored (cs : Array CaseView) (ss : Array StreamFacts) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => fun s =>
    match ss[s]? with
    | none => false
    | some st =>
      ((cs[st.producer.1]?).map (·.stated st.producer.2)).getD false ||
        (List.range ss.size).any fun s' =>
          anchored cs ss k s' && (ss[s']?).any (·.consumer == st.producer)

/-- **The joint check**: every stream's hop passes and every stream is
anchored. -/
def jointOk (cs : Array CaseView) (ss : Array StreamFacts) : Bool :=
  (List.range ss.size).all fun s => hopJoint cs ss s && anchored cs ss ss.size s

/-- One round of `anchored`. -/
def anchorStep (cs : Array CaseView) (ss : Array StreamFacts) (g : Nat → Bool) (s : Nat) : Bool :=
  match ss[s]? with
  | none => false
  | some st =>
    ((cs[st.producer.1]?).map (·.stated st.producer.2)).getD false ||
      (List.range ss.size).any fun s' => g s' && (ss[s']?).any (·.consumer == st.producer)

theorem anchored_eq_rounds (cs : Array CaseView) (ss : Array StreamFacts) :
    ∀ k, anchored cs ss k = rounds (anchorStep cs ss) k
  | 0 => rfl
  | k + 1 => by
    funext s
    rw [anchored, rounds, ← anchored_eq_rounds cs ss k]
    rfl

/-- **The joint check, each round computed once** (`tabulate`), as `rta-check`
runs it; `jointOkTab_eq` shows it answers as `jointOk`. -/
def jointOkTab (cs : Array CaseView) (ss : Array StreamFacts) : Bool :=
  let a := tabulate ss.size (anchorStep cs ss) ss.size
  (List.range ss.size).all fun s => hopJoint cs ss s && a.getD s false

theorem jointOkTab_eq (cs : Array CaseView) (ss : Array StreamFacts) :
    jointOkTab cs ss = jointOk cs ss := by
  have hout : ∀ f s, ss.size ≤ s → anchorStep cs ss f s = false := by
    intro f s h
    simp [anchorStep, Array.getElem?_eq_none h]
  simp only [jointOkTab, jointOk, tabulate_getD hout, anchored_eq_rounds]

/-! ## A run of the system -/

/-- **What a run keeps** for the joint check: each core's executor rules, the
releases in order, the stated releases, and the link of every stream. -/
structure JointKeeps (cs : Array Case5) (RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop)
    (ss : Array StreamFacts) (run : SystemRun cs) : Prop where
  rules : ∀ ci (h : ci < cs.size), RulesH ci h (run ci h)
  in_order : ∀ ci (h : ci < cs.size) i j, (run ci h).release i j ≤ (run ci h).release i (j + 1)
  stated : ∀ ci (h : ci < cs.size) (m : Fin (cs[ci]'h).n),
    (cs[ci]'h).stated m.val = true → (cs[ci]'h).Kept (run ci h) m
  streams : ∀ (s : Nat) (st : StreamFacts), ss[s]? = some st →
    ∀ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      ∃ σ e d, Link st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc)
        ⟨_, hcm⟩ σ e d

/-- The parts of a release premise that need no bound. -/
structure Part (T : Nat) (nom rel : Nat → Nat) : Prop where
  apart : ∀ k, nom k + T ≤ nom (k + 1)
  not_early : ∀ k, nom k ≤ rel k

theorem Part.nominal_le {T : Nat} {nom rel : Nat → Nat} (h : Part T nom rel) (k q : Nat) :
    nom k + q * T ≤ nom (k + q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := h.apart (k + q)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc k q 1]
    omega

/-- **One link carries the bound-free parts** from producer to consumer, at one
period. -/
theorem part_of_link {st : StreamFacts} {kp kc : Case5} {rp : CoreRun kp.n} {rc : CoreRun kc.n}
    {p : Fin kp.n} {c : Fin kc.n} {σ e d : Nat → Nat} {T : Nat}
    (hp : Part T (rp.nominal p) (rp.release p)) (hl : Link st kp rp p kc rc c σ e d) :
    Part T (rc.nominal c) (rc.release c) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [hl.nominal j, hl.nominal (j + 1)]
    have hσ := hl.mono j
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt hσ
    have h1 := hp.nominal_le (σ j) (q + 1)
    have : σ j + (q + 1) = σ (j + 1) := by omega
    rw [this] at h1
    have : T ≤ (q + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos q)
    omega
  · rw [hl.nominal j, hl.released j]
    have := hp.not_early (σ j)
    have := hl.best j
    have := hl.dmin j
    omega

theorem Case5.part_of_kept {k : Case5} {r : CoreRun k.n} {i : Fin k.n} (h : k.Kept r i) :
    Part (k.f.task i).period (r.nominal i) (r.release i) :=
  ⟨h.apart, h.not_early⟩

/-! ## Reading the views back -/

theorem views_getElem? {cs : Array Case5} {ci : Nat} (h : ci < cs.size) :
    (views cs)[ci]? = some (cs[ci]'h).view := by
  unfold views; rw [Array.getElem?_map, Array.getElem?_eq_getElem h]; rfl

theorem views_stated {cs : Array Case5} {ci m : Nat} (h : ci < cs.size)
    (hs : (((views cs)[ci]?).map (·.stated m)).getD false = true) : (cs[ci]'h).stated m = true := by
  rw [views_getElem? h] at hs
  exact hs

/-- A task the joint releases prove is stated or the consumer of a stream. -/
theorem jointRel_cases {cs : Array Case5} {ss : Array StreamFacts} {ci m : Nat} (h : ci < cs.size)
    (hr : jointRel (views cs) ss ci m = true) :
    (cs[ci]'h).stated m = true ∨ ∃ s st, s < ss.size ∧ ss[s]? = some st ∧ st.consumer = (ci, m) := by
  unfold jointRel relOf at hr
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range] at hr
  rcases hr with hs | ⟨s, hs, _, hcons⟩
  · exact Or.inl (views_stated h hs)
  · cases hst : ss[s]? with
    | none => simp [hst] at hcons
    | some st =>
      simp only [hst, Option.any_some, beq_iff_eq] at hcons
      exact Or.inr ⟨s, st, hs, hst, hcons⟩

/-! ## Tasks named by `(case, task)` -/

/-- Task `q.2` of case `q.1` exists and keeps the bound-free parts. -/
def TaskPart (cs : Array Case5) (run : SystemRun cs) (q : Nat × Nat) : Prop :=
  ∃ (h : q.1 < cs.size) (hm : q.2 < (cs[q.1]'h).n),
    Part ((cs[q.1]'h).f.task ⟨_, hm⟩).period ((run _ h).nominal ⟨_, hm⟩) ((run _ h).release ⟨_, hm⟩)

/-- Every stream's producer and consumer exist, and the two have one period. -/
def StreamsWellFormed (cs : Array Case5) (ss : Array StreamFacts) : Prop :=
  ∀ s st, s < ss.size → ss[s]? = some st →
    ∃ (hp : st.producer.1 < cs.size) (hpm : st.producer.2 < (cs[st.producer.1]'hp).n)
      (hc : st.consumer.1 < cs.size) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      ((cs[st.consumer.1]'hc).f.task ⟨_, hcm⟩).period = ((cs[st.producer.1]'hp).f.task ⟨_, hpm⟩).period

theorem getElem?_lt {α : Type} {a : Array α} {s : Nat} {x : α} (h : a[s]? = some x) : s < a.size := by
  cases Nat.lt_or_ge s a.size with
  | inl hl => exact hl
  | inr hg => simp [Array.getElem?_eq_none hg] at h

/-- **The check of `StreamsWellFormed`**: each stream's producer and consumer
exist and the two have one period. -/
def streamsOk (cs : Array Case5) (ss : Array StreamFacts) : Bool :=
  (List.range ss.size).all fun s =>
    match ss[s]? with
    | none => false
    | some st =>
      match cs[st.producer.1]?, cs[st.consumer.1]? with
      | some kp, some kc =>
        if hpm : st.producer.2 < kp.n then
          if hcm : st.consumer.2 < kc.n then
            (kc.f.task ⟨_, hcm⟩).period == (kp.f.task ⟨_, hpm⟩).period
          else false
        else false
      | _, _ => false

theorem streamsOk_sound {cs : Array Case5} {ss : Array StreamFacts} (h : streamsOk cs ss = true) :
    StreamsWellFormed cs ss := by
  intro s st hs hst
  unfold streamsOk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h s hs
  rw [hst] at h
  simp only at h
  have hp : st.producer.1 < cs.size := by
    cases Nat.lt_or_ge st.producer.1 cs.size with
    | inl hl => exact hl
    | inr hg => rw [Array.getElem?_eq_none hg] at h; simp at h
  have hc : st.consumer.1 < cs.size := by
    cases Nat.lt_or_ge st.consumer.1 cs.size with
    | inl hl => exact hl
    | inr hg =>
      rw [Array.getElem?_eq_none hg] at h
      cases cs[st.producer.1]? <;> simp at h
  rw [Array.getElem?_eq_getElem hp, Array.getElem?_eq_getElem hc] at h
  simp only at h
  split at h
  · next hpm =>
    split at h
    · next hcm =>
      exact ⟨hp, hpm, hc, hcm, by simpa using h⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The bound-free parts, in anchored order -/

/-- **Every anchored stream's consumer keeps the bound-free parts.** -/
theorem part_of_anchored {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    (hw : StreamsWellFormed cs ss) :
    ∀ k s st, anchored (views cs) ss k s = true → ss[s]? = some st → TaskPart cs run st.consumer := by
  intro k
  induction k with
  | zero => intro s st h; simp [anchored] at h
  | succ k ih =>
    intro s st h hst
    obtain ⟨hp, hpm, hc, hcm, hper⟩ := hw s st (getElem?_lt hst) hst
    obtain ⟨σ, e, d, hl⟩ := hk.streams s st hst hp hc hpm hcm
    refine ⟨hc, hcm, ?_⟩
    rw [hper]
    apply part_of_link _ hl
    simp only [anchored, hst, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      List.mem_range] at h
    rcases h with hstated | ⟨s', _, ha', hcons⟩
    · exact Case5.part_of_kept (hk.stated _ hp ⟨_, hpm⟩ (views_stated hp hstated))
    · cases hst' : ss[s']? with
      | none => simp [hst'] at hcons
      | some st' =>
        simp only [hst', Option.any_some, beq_iff_eq] at hcons
        have hq : TaskPart cs run st.producer := hcons ▸ ih s' st' ha' hst'
        obtain ⟨_, _, hpart⟩ := hq
        exact hpart

/-! ## `late_by`, by the first instant -/

/-- Task `q.2` of case `q.1` is late by none of the jobs whose lateness could
show before `v`. -/
def TaskLate (cs : Array Case5) (run : SystemRun cs) (q : Nat × Nat) (v : Nat) : Prop :=
  ∀ (h : q.1 < cs.size) (hm : q.2 < (cs[q.1]'h).n) (j : Nat),
    ((run _ h).release ⟨_, hm⟩ j < v ∨
      (run _ h).nominal ⟨_, hm⟩ j + ((cs[q.1]'h).f.task ⟨_, hm⟩).jitter < v) →
    (run _ h).release ⟨_, hm⟩ j ≤ (run _ h).nominal ⟨_, hm⟩ j + ((cs[q.1]'h).f.task ⟨_, hm⟩).jitter

/-- No stream's consumer is late by a job whose lateness could show before `v`. -/
def LateBefore (cs : Array Case5) (ss : Array StreamFacts) (run : SystemRun cs) (v : Nat) : Prop :=
  ∀ (s : Nat) (st : StreamFacts), ss[s]? = some st → TaskLate cs run st.consumer v

/-- Every stream is anchored. -/
theorem jointOk_anchored {cs : Array CaseView} {ss : Array StreamFacts} (h : jointOk cs ss = true)
    {s : Nat} (hs : s < ss.size) : anchored cs ss ss.size s = true := by
  unfold jointOk at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact (h s hs).2

theorem jointOk_hop {cs : Array CaseView} {ss : Array StreamFacts} (h : jointOk cs ss = true)
    {s : Nat} (hs : s < ss.size) : hopJoint cs ss s = true := by
  unfold jointOk at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact (h s hs).1

/-- **Up to `v`, every task the joint releases prove keeps its releases**:
stated, or a stream's consumer, anchored and late by nothing before `v`. -/
theorem keptBy_of {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    (hw : StreamsWellFormed cs ss) (hok : jointOk (views cs) ss = true) {v : Nat}
    (hl : LateBefore cs ss run v) {ci : Nat} (h : ci < cs.size) (i : Fin (cs[ci]'h).n)
    (hr : jointRel (views cs) ss ci i.val = true) : (cs[ci]'h).KeptBy (run ci h) i v := by
  rcases jointRel_cases h hr with hs | ⟨s, st, hs, hst, hcons⟩
  · exact (hk.stated ci h i hs).toBy v
  · have hpart := part_of_anchored hk hw _ s st (jointOk_anchored hok hs) hst
    have hlate := hl s st hst
    rw [hcons] at hpart hlate
    obtain ⟨_, _, hp⟩ := hpart
    exact ⟨hp.apart, hp.not_early, fun j hj => hlate h i.isLt j hj⟩

/-- **The step**: late by nothing before `v` is late by nothing before
`v + 1`. A consumer's job that would be late at `v` was released by a producer
job whose deadline, by the hop, is at least `dmax` before its latest allowed
release; up to then nothing is late, so the producer's case bounds that job,
and the message arrives in time. -/
theorem late_step {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    (hw : StreamsWellFormed cs ss) (hok : jointOk (views cs) ss = true)
    (hsound : ∀ ci (h : ci < cs.size), (cs[ci]'h).HorizonSound (RulesH ci h)) {v : Nat}
    (hl : LateBefore cs ss run v) : LateBefore cs ss run (v + 1) := by
  intro s st hst hc hcm j hj
  have hs := getElem?_lt hst
  obtain ⟨hp, hpm, hc', hcm', hper⟩ := hw s st hs hst
  obtain ⟨σ, e, d, hlink⟩ := hk.streams s st hst hp hc hpm hcm
  -- the hop the check passed
  have hhop := jointOk_hop hok hs
  unfold hopJoint at hhop
  rw [hst] at hhop
  simp only at hhop
  rw [views_getElem? hp] at hhop
  simp only at hhop
  split at hhop
  · exact absurd hhop (by simp)
  · next R hR =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhop
    obtain ⟨hRpos, hh⟩ := hhop
    unfold hopHolds at hh
    rw [views_getElem? hp, views_getElem? hc] at hh
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    rw [Case5.view_jitter hpm, Case5.view_jitter hcm] at hh
    obtain ⟨⟨_, hbd⟩, hjit⟩ := hh
    -- the producer's case, cut at the consumer job's latest allowed release
    obtain ⟨hm, hrel, hdone⟩ := hsound _ hp _ _ _ hR
    by_cases hon : (run _ hc).release ⟨_, hcm⟩ j ≤
        (run _ hc).nominal ⟨_, hcm⟩ j + ((cs[st.consumer.1]'hc).f.task ⟨_, hcm⟩).jitter
    · exact hon
    · exfalso
      have hH : (run _ hc).nominal ⟨_, hcm⟩ j + ((cs[st.consumer.1]'hc).f.task ⟨_, hcm⟩).jitter ≤ v := by
        omega
      have hkept : ∀ i : Fin (cs[st.producer.1]'hp).n,
          ((cs[st.producer.1]'hp).f.task i).level ≤ ((cs[st.producer.1]'hp).f.task ⟨_, hm⟩).level →
          (cs[st.producer.1]'hp).KeptBy (run _ hp) i
            ((run _ hc).nominal ⟨_, hcm⟩ j + ((cs[st.consumer.1]'hc).f.task ⟨_, hcm⟩).jitter) :=
        fun i hi => (keptBy_of hk hw hok hl hp i (hrel i hi)).mono hH
      have hnom := hlink.nominal j
      -- the producer's own job is on time: its latest release is before `H`
      have hpl : (run _ hp).release ⟨_, hpm⟩ (σ j) ≤
          (run _ hp).nominal ⟨_, hpm⟩ (σ j) + ((cs[st.producer.1]'hp).f.task ⟨_, hpm⟩).jitter :=
        (hkept ⟨_, hpm⟩ (Nat.le_refl _)).late_by (σ j) (Or.inr (by omega))
      have hD : (cs[st.producer.1]'hp).origin.of (run _ hp) ⟨_, hpm⟩ (σ j) + R + st.dmax ≤
          (run _ hc).nominal ⟨_, hcm⟩ j + ((cs[st.consumer.1]'hc).f.task ⟨_, hcm⟩).jitter := by
        cases ho : (cs[st.producer.1]'hp).origin <;> simp only [Origin.of] <;> omega
      have hd := hdone (run _ hp) (hk.rules _ hp) _ hkept (σ j) (by omega)
      have he := hlink.emits j _ hd
      have := hlink.released j
      have := hlink.dmax j
      omega

/-- **No consumer is ever late.** -/
theorem late_all {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    (hw : StreamsWellFormed cs ss) (hok : jointOk (views cs) ss = true)
    (hsound : ∀ ci (h : ci < cs.size), (cs[ci]'h).HorizonSound (RulesH ci h)) :
    ∀ v, LateBefore cs ss run v := by
  intro v
  induction v with
  | zero =>
    intro s st _ h hm j hj
    omega
  | succ v ih => exact late_step hk hw hok hsound ih

/-- **What the joint check's `bounded` means** (rlm #206): in every run that
keeps the system, a claim answered `bounded` with the joint releases holds:
every job of its task has done what releases downstream by `R` after the
release the claim counts from. -/
theorem joint_sound {cs : Array Case5} {RulesH : ∀ ci (h : ci < cs.size), CoreRun (cs[ci]'h).n → Prop}
    {ss : Array StreamFacts} {run : SystemRun cs} (hk : JointKeeps cs RulesH ss run)
    (hw : StreamsWellFormed cs ss) (hok : jointOk (views cs) ss = true)
    (hsound : ∀ ci (h : ci < cs.size), (cs[ci]'h).HorizonSound (RulesH ci h))
    {ci : Nat} (h : ci < cs.size) {m R : Nat}
    (hb : (cs[ci]'h).bound (jointRel (views cs) ss ci) m = some R) :
    ∃ hm : m < (cs[ci]'h).n, ∀ j,
      (cs[ci]'h).Done (run ci h) ⟨m, hm⟩ j ((cs[ci]'h).origin.of (run ci h) ⟨m, hm⟩ j + R) := by
  obtain ⟨hm, hrel, hdone⟩ := hsound ci h _ _ _ hb
  refine ⟨hm, fun j => hdone _ (hk.rules ci h) _ (fun i hi => ?_) j (Nat.le_refl _)⟩
  exact keptBy_of hk hw hok (late_all hk hw hok hsound _) h i (hrel i hi)

/-- **`joint_sound` with each case's own cut** (#206): every case is sound at
every horizon (`Case5.done_of_bound_by`), so for a run whose cores keep their
executor rules `RulesBy`, the joint check's `bounded` claims hold with no
premise left on the cases. -/
theorem joint_sound_rules {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : JointKeeps cs (fun ci h => (cs[ci]'h).RulesBy) ss run)
    (hw : StreamsWellFormed cs ss) (hok : jointOk (views cs) ss = true)
    {ci : Nat} (h : ci < cs.size) {m R : Nat}
    (hb : (cs[ci]'h).bound (jointRel (views cs) ss ci) m = some R) :
    ∃ hm : m < (cs[ci]'h).n, ∀ j,
      (cs[ci]'h).Done (run ci h) ⟨m, hm⟩ j ((cs[ci]'h).origin.of (run ci h) ⟨m, hm⟩ j + R) :=
  joint_sound hk hw hok (fun ci h => (cs[ci]'h).done_of_bound_by) h hb

end RlmProofs.Check
