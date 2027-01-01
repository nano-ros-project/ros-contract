import RlmProofs.Check.System

/-!
# What a system that passes gives its runs (rlm #165)

`System.lean` builds which streams hold. This file states what that means for
a run of the whole system, for the cases `rta-check` actually reads:

* `Case5`: a case as `rta-check` decodes it (format 5, the only format a
  system takes). `RtaCheck.lean` answers a system's claims with
  `Case5.answers` and builds each case's view with `Case5.view`, so the
  theorems here are about the checker's own definitions.
* `Case5.view_monotone`: the view meets `CaseView.Monotone`, the premise of
  `established_mono`.
* `system_meets`, **the composition**: in a run of the system that keeps the
  executor's rules (`Keeps`), every stream that holds gives its consumer
  releases that meet the arrival the consumer states, its period and its
  jitter.
* `system_sound`: every claim the system check answers `bounded` holds in
  such a run.

**What a run is assumed to keep** (`Keeps`), and nothing else:
* each core's executor keeps its rules wherever the releases of the tasks its
  cut reads are kept (`Case5.Rules`);
* each task's releases come in order;
* a task stated proved (a timer) keeps its period and jitter;
* each stream that holds is a link (a refused stream is assumed nothing): the
  consumer's job `j` is released by the message
  its producer's job `σ j` emits, no sooner than `best` after that job's
  release and no later than its end, delivered in `[dmin, dmax]`, and the
  consumer's nominal releases are its producer's moved by `best + dmin`.

`best`, `dmin` and `dmax` are stated, never checked, so the checker names them
as assumed in its answer (`docs/rta-check-format.md`).

**The argument** is an induction over the rounds of `established`: a stream
established in round `k + 1` has a producer bounded with the releases round
`k` established, which the induction gives in the run; `meets_of_bound` then
gives the consumer's releases. `Streams.FeedForward` and `meets_of_check`
order a route by hand; here the rounds order it.
-/

namespace RlmProofs.Check

open RlmProofs.Rta

/-- A case of a system, as `rta-check` decodes it. -/
structure Case5 where
  n : Nat
  f : CoreFacts n
  tc : Option (Fin n → Nat)
  tl : Option (TailLock n)
  /-- `check: "answerAll"`. -/
  all : Bool
  /-- `r_ends: "callback"`. -/
  toCallback : Bool
  origin : Origin
  /-- Each claim: its task, `R` and what the search found. -/
  claims : Array (Fin n × Nat × Found)
  /-- The task's releases are stated proved. -/
  stated : Nat → Bool

namespace Case5

/-- The claim about task `i`, for `answerAll`. -/
def byTask (k : Case5) (i : Fin k.n) : Option (Fin k.n × Nat × Found) :=
  k.claims.find? (·.1 == i)

def w (k : Case5) (i : Fin k.n) : Found := ((k.byTask i).map (·.2.2)).getD ⟨0, 0, [], []⟩

def r (k : Case5) (i : Fin k.n) : Nat := ((k.byTask i).map (·.2.1)).getD 0

/-- A claim's answer before the releases are read. -/
def bare (k : Case5) (x : Fin k.n × Nat × Found) : Answer :=
  if k.all then
    if k.toCallback then answerAllOwnTail k.f k.tc k.tl k.w k.origin k.r x.1
    else answerAllTaskTail k.f k.tc k.tl k.w k.origin k.r x.1
  else if k.toCallback then answerOwnTail k.f k.tc k.tl x.1 x.2.2 k.origin x.2.1
  else answerTaskTail k.f k.tc k.tl x.1 x.2.2 k.origin x.2.1

/-- **The answers** with the releases `rel` (task by task): format 5's
`answer*Rel`, claim by claim. -/
def answers (k : Case5) (rel : Nat → Bool) : Array (Nat × Answer) :=
  k.claims.map fun x => (x.1.val, withReleases k.f (fun i => rel i.val) x.1 (k.bare x))

/-- Each claim's task and `R`. -/
def claimed (k : Case5) : Array (Nat × Nat) := k.claims.map fun x => (x.1.val, x.2.1)

/-- The `R` of task `m`'s claim when it is answered `bounded`. Only that
claim is answered: a system asks this once per stream and round, and
answering every claim each time made the check slow. -/
def bound (k : Case5) (rel : Nat → Bool) (m : Nat) : Option Nat :=
  match k.claims.find? (fun x => x.1.val == m) with
  | none => none
  | some x =>
    match withReleases k.f (fun i => rel i.val) x.1 (k.bare x) with
    | .bounded => some x.2.1
    | _ => none

/-- What the system check reads of the case. -/
def view (k : Case5) : CaseView where
  period m := if h : m < k.n then (k.f.task ⟨m, h⟩).period else 0
  jitter m := if h : m < k.n then (k.f.task ⟨m, h⟩).jitter else 0
  stated := k.stated
  bound := k.bound

theorem bound_some {k : Case5} {rel : Nat → Bool} {m R : Nat} (h : k.bound rel m = some R) :
    ∃ x, k.claims.find? (fun x => x.1.val == m) = some x ∧ x.2.1 = R ∧
      withReleases k.f (fun i => rel i.val) x.1 (k.bare x) = .bounded := by
  unfold bound at h
  cases hx : k.claims.find? (fun x => x.1.val == m) with
  | none => simp [hx] at h
  | some x =>
    rw [hx] at h
    refine ⟨x, rfl, ?_⟩
    cases ha : withReleases k.f (fun i => rel i.val) x.1 (k.bare x) <;> simp [ha] at h
    exact ⟨h, rfl⟩

theorem bound_of {k : Case5} {rel : Nat → Bool} {m : Nat} {x : Fin k.n × Nat × Found}
    (hx : k.claims.find? (fun x => x.1.val == m) = some x)
    (ha : withReleases k.f (fun i => rel i.val) x.1 (k.bare x) = .bounded) :
    k.bound rel m = some x.2.1 := by
  unfold bound
  rw [hx]
  simp only [ha]

/-- More releases proved never take a `bounded` away. -/
theorem withReleases_mono {n : Nat} {f : CoreFacts n} {rel rel' : Fin n → Bool} {i : Fin n}
    {a : Answer} (hr : ∀ m, rel m = true → rel' m = true) (h : withReleases f rel i a = .bounded) :
    withReleases f rel' i a = .bounded := by
  obtain ⟨ha, hk⟩ := withReleases_bounded h
  unfold withReleases at h ⊢
  have hv : invalidFacts f = false := by
    cases hv : invalidFacts f
    · rfl
    · simp [hv] at h
  have hk' : releasesKept f rel' i = true := by
    unfold releasesKept
    exact decide_eq_true fun m hm => hr m (hk m hm)
  simp [hv, hk', ha]

/-- **The view `rta-check` builds is monotone**: more releases proved never
take a bound away. -/
theorem view_monotone (k : Case5) : k.view.Monotone := by
  intro rel rel' hr m R h
  obtain ⟨x, hx, hR, ha⟩ := bound_some (k := k) h
  have := bound_of hx (withReleases_mono (rel' := fun i => rel' i.val) (fun i => hr i.val) ha)
  rw [hR] at this
  exact this

/-! ## A run of the case -/

/-- The releases of task `i` keep its period and jitter. -/
def Kept (k : Case5) (r : CoreRun k.n) (i : Fin k.n) : Prop :=
  Releases (k.f.task i).period (k.f.task i).jitter (r.nominal i) (r.release i)

/-- The executor's rules at cut `U`, as the case's answers read them. -/
def RunsAt (k : Case5) (c : Core k.n) (r : CoreRun k.n) (U : Nat) : Prop :=
  if k.all then RunsAllCut (effectiveTask k.f k.tc) c r U else RunsCut (effectiveTask k.f k.tc) c r U

/-- **The executor keeps its rules wherever the releases its cut reads are
kept**: `Runs` with the release premise taken out, since that is what a
system proves for the tasks streams release. -/
def Rules (k : Case5) (r : CoreRun k.n) : Prop :=
  ∀ U, (∀ i, (k.f.task i).level ≤ U → k.Kept r i) →
    ∀ c : Core k.n, c.task = (effectiveTask k.f k.tc).task → k.RunsAt c r U

/-- Job `j` of task `p` has done what releases downstream by `t`: its
callback (`r_ends: "callback"`), else the whole job. -/
def Done (k : Case5) (r : CoreRun k.n) (p : Fin k.n) (j t : Nat) : Prop :=
  if k.toCallback then ∀ S : TailSplit k.f (k.tc.getD fun _ => 0) r, S.callbackDone ⟨p, j⟩ t
  else r.schedule.completed_by ⟨p, j⟩ t

theorem effective_level {n : Nat} (f : CoreFacts n) (tc : Option (Fin n → Nat)) (i : Fin n) :
    ((effectiveTask f tc).task i).level = (f.task i).level := by
  unfold effectiveTask
  split <;> rfl

theorem effective_period {n : Nat} (f : CoreFacts n) (tc : Option (Fin n → Nat)) (i : Fin n) :
    ((effectiveTask f tc).task i).period = (f.task i).period := by
  unfold effectiveTask
  split <;> rfl

theorem effective_jitter {n : Nat} (f : CoreFacts n) (tc : Option (Fin n → Nat)) (i : Fin n) :
    ((effectiveTask f tc).task i).jitter = (f.task i).jitter := by
  unfold effectiveTask
  split <;> rfl

theorem byTask_of {k : Case5} {x : Fin k.n × Nat × Found}
    (hx : k.claims.find? (fun y => y.1.val == x.1.val) = some x) : k.byTask x.1 = some x := by
  unfold byTask
  have : (fun (y : Fin k.n × Nat × Found) => y.1 == x.1) = fun y => y.1.val == x.1.val := by
    funext y
    cases h : y.1 == x.1 <;> cases h' : y.1.val == x.1.val <;> simp_all [Fin.ext_iff]
  rw [this, hx]

/-- **What `bounded` gives in a run**: every task the claim reads the
releases of is proved in `rel`, and in a run that keeps the rules and those
releases every job of the claim's task has done what releases downstream by
`R` after the release the claim counts from. -/
theorem done_of_bound {k : Case5} {rel : Nat → Bool} {m R : Nat} (h : k.bound rel m = some R) :
    ∃ hm : m < k.n,
      (∀ i : Fin k.n, (k.f.task i).level ≤ (k.f.task ⟨m, hm⟩).level → rel i.val = true) ∧
      ∀ r : CoreRun k.n, k.Rules r →
        (∀ i : Fin k.n, (k.f.task i).level ≤ (k.f.task ⟨m, hm⟩).level → k.Kept r i) →
        ∀ j, k.Done r ⟨m, hm⟩ j (k.origin.of r ⟨m, hm⟩ j + R) := by
  obtain ⟨⟨⟨i, hi⟩, R', fw⟩, hx, hR, ha⟩ := bound_some h
  have him : i = m := by simpa using Array.find?_some hx
  subst him hR
  refine ⟨hi, ?_⟩
  have hx' : k.claims.find? (fun y => y.1.val == i) = some (⟨i, hi⟩, R', fw) := hx
  have hby := byTask_of (k := k) (x := (⟨i, hi⟩, R', fw)) hx'
  have hr : k.r ⟨i, hi⟩ = R' := by simp [r, hby]
  -- the rules at the claim's level, with the releases it reads kept
  have runs (r : CoreRun k.n) (hrules : k.Rules r)
      (hkept : ∀ i' : Fin k.n, (k.f.task i').level ≤ (k.f.task ⟨i, hi⟩).level → k.Kept r i')
      (c : Core k.n) (hc : c.task = (effectiveTask k.f k.tc).task) :
      k.RunsAt c r (c.task ⟨i, hi⟩).level := by
    rw [hc, effective_level]
    exact hrules _ hkept c hc
  unfold bare at ha
  cases hall : k.all <;> cases hcb : k.toCallback <;> simp only [hall, hcb] at ha
  · -- `answer`, to the end of the tail
    obtain ⟨hrel, c, hc, hrun⟩ := answerTaskTailRel_sound (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules hkept j => ?_⟩
    have hra := runs r hrules hkept c hc
    simp only [RunsAt, hall] at hra
    have := hrun r hra j
    simp only [Done, hcb]
    exact this
  · -- `answer`, to the end of the callback
    obtain ⟨hrel, c, hc, hrun⟩ := answerOwnTailRel_sound (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules hkept j => ?_⟩
    have hra := runs r hrules hkept c hc
    simp only [RunsAt, hall] at hra
    simp only [Done, hcb]
    exact fun S => hrun r hra S j
  · -- `answerAll`, to the end of the tail
    obtain ⟨hrel, c, hc, hrun⟩ := answerAllTaskTailRel_sound (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules hkept j => ?_⟩
    have hra := runs r hrules hkept c hc
    simp only [RunsAt, hall] at hra
    have := hrun r hra j
    simp only [Done, hcb]
    rw [hr] at this
    exact this
  · -- `answerAll`, to the end of the callback
    obtain ⟨hrel, c, hc, hrun⟩ := answerAllOwnTailRel_sound (rel := fun i => rel i.val) ha
    refine ⟨fun i' h' => hrel i' h', fun r hrules hkept j => ?_⟩
    have hra := runs r hrules hkept c hc
    simp only [RunsAt, hall] at hra
    simp only [Done, hcb]
    intro S
    have := hrun r hra S j
    rw [hr] at this
    exact this

end Case5

/-! ## A run of the system -/

/-- A run of a system: a run of each case's core. -/
abbrev SystemRun (cs : Array Case5) := (ci : Nat) → (h : ci < cs.size) → CoreRun (cs[ci]'h).n

/-- **A stream in a run**: the consumer's job `j` is released by the message
the producer's job `σ j` emits, at `e j`, no sooner than `best` after that
job's release and not after it is done, delivered in `d j ∈ [dmin, dmax]`.
The consumer's nominal releases are the producer's moved by `best + dmin`
(`meets_downstream` names them so). -/
structure Link (st : StreamFacts) (kp : Case5) (rp : CoreRun kp.n) (p : Fin kp.n) (kc : Case5)
    (rc : CoreRun kc.n) (c : Fin kc.n) (σ e d : Nat → Nat) : Prop where
  mono : ∀ j, σ j < σ (j + 1)
  best : ∀ j, rp.release p (σ j) + st.best ≤ e j
  emits : ∀ j t, kp.Done rp p (σ j) t → e j ≤ t
  dmin : ∀ j, st.dmin ≤ d j
  dmax : ∀ j, d j ≤ st.dmax
  released : ∀ j, rc.release c j = e j + d j
  nominal : ∀ j, rc.nominal c j = rp.nominal p (σ j) + st.best + st.dmin

/-- **A curve hop** (ros-contract #237): the producer publishes to a consumer
whose releases are stated (`"proved"`), not carried by a stream. Only `dmax` is
charged, so the hop states nothing else. -/
structure CurveFacts where
  consumer : Nat × Nat
  producer : Nat × Nat
  dmax : Nat
deriving Repr, DecidableEq

/-- **A curve hop in a run**, the converse of `Link`: the producer's jobs
`sends` publish on the hop, and every message such a job `k` emits, at `e k`,
is delivered after `d k ≤ dmax` and releases a job of the consumer, `τ k`, at
that instant. Each message releases its own job (`inj`: none is coalesced),
and none is lost, since every sender has one. A job outside `sends` publishes
nothing on the hop: a producer that sends on one job in many is the usual
case, and it is why the premise is not stated for every job. The consumer may
have other jobs, released by other publishers: its stated releases are
assumed to count them all. -/
structure Takes (cf : CurveFacts) (kp : Case5) (rp : CoreRun kp.n) (p : Fin kp.n) (kc : Case5)
    (rc : CoreRun kc.n) (c : Fin kc.n) (sends : Nat → Prop) (τ e d : Nat → Nat) : Prop where
  early : ∀ k, sends k → rp.release p k ≤ e k
  emits : ∀ k t, sends k → kp.Done rp p k t → e k ≤ t
  dmax : ∀ k, sends k → d k ≤ cf.dmax
  released : ∀ k, sends k → rc.release c (τ k) = e k + d k
  inj : ∀ k k', sends k → sends k' → τ k = τ k' → k = k'

/-- The views `rta-check` reads of a system's cases. -/
def views (cs : Array Case5) : Array CaseView := cs.map (·.view)

/-- **What a run of the system keeps**: each core's rules, releases in order,
the stated releases, and the link of each stream that holds. A refused
stream is assumed nothing: its premises are not printed, so they are not
asked of the run. -/
structure Keeps (cs : Array Case5) (ss : Array StreamFacts) (run : SystemRun cs) : Prop where
  rules : ∀ ci (h : ci < cs.size), (cs[ci]'h).Rules (run ci h)
  in_order : ∀ ci (h : ci < cs.size) i j, (run ci h).release i j ≤ (run ci h).release i (j + 1)
  stated : ∀ ci (h : ci < cs.size) (m : Fin (cs[ci]'h).n),
    (cs[ci]'h).stated m.val = true → (cs[ci]'h).Kept (run ci h) m
  streams : ∀ (s : Nat) (st : StreamFacts), holds (views cs) ss s = true → ss[s]? = some st →
    ∀ (hp : st.producer.1 < cs.size) (hc : st.consumer.1 < cs.size)
      (hpm : st.producer.2 < (cs[st.producer.1]'hp).n) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
      ∃ σ e d, Link st (cs[st.producer.1]'hp) (run _ hp) ⟨_, hpm⟩ (cs[st.consumer.1]'hc) (run _ hc)
        ⟨_, hcm⟩ σ e d

/-- Every view the system check reads is monotone. -/
theorem views_monotone (cs : Array Case5) : ∀ c ∈ (views cs).toList, c.Monotone := by
  intro c hc
  simp only [views, Array.toList_map, List.mem_map] at hc
  obtain ⟨k, _, rfl⟩ := hc
  exact k.view_monotone

/-- A stream established by round `k` is established by every later round. -/
theorem established_le {cs : Array Case5} {ss : Array StreamFacts} {s k k' : Nat} (hk : k ≤ k')
    (h : established (views cs) ss k s = true) : established (views cs) ss k' s = true := by
  induction hk with
  | refl => exact h
  | step _ ih => exact established_mono (views_monotone cs) _ s ih

/-- Task `m` of case `ci` meets the arrival it states: its period, and its
jitter as the jitter and the closeness alike. -/
def TaskMeets (cs : Array Case5) (run : SystemRun cs) (ci : Nat) (h : ci < cs.size)
    (m : Fin (cs[ci]'h).n) : Prop :=
  Meets ((cs[ci]'h).f.task m).period ⟨((cs[ci]'h).f.task m).jitter, ((cs[ci]'h).f.task m).jitter⟩
    ((run ci h).nominal m) ((run ci h).release m)

theorem Case5.view_period {k : Case5} {m : Nat} (h : m < k.n) :
    k.view.period m = (k.f.task ⟨m, h⟩).period := by simp [Case5.view, h]

theorem Case5.view_jitter {k : Case5} {m : Nat} (h : m < k.n) :
    k.view.jitter m = (k.f.task ⟨m, h⟩).jitter := by simp [Case5.view, h]

/-- **One hop in the run**: a producer that meets its stated arrival and is
done within `R`, linked to its consumer by a stream whose hop the check
passed, gives the consumer releases that meet the consumer's stated arrival. -/
theorem hop_meets {st : StreamFacts} {kp kc : Case5} {rp : CoreRun kp.n} {rc : CoreRun kc.n}
    {p : Fin kp.n} {c : Fin kc.n} {σ e d : Nat → Nat} {R : Nat}
    (hA : Meets (kp.f.task p).period ⟨(kp.f.task p).jitter, (kp.f.task p).jitter⟩
      (rp.nominal p) (rp.release p))
    (hbound : ∀ j, kp.Done rp p j (kp.origin.of rp p j + R))
    (hl : Link st kp rp p kc rc c σ e d) (hfifo : ∀ j, rc.release c j ≤ rc.release c (j + 1))
    (hper : (kc.f.task c).period = (kp.f.task p).period)
    (hjit : (kp.f.task p).jitter + ((R + st.dmax) - (st.best + st.dmin)) ≤ (kc.f.task c).jitter) :
    Meets (kc.f.task c).period ⟨(kc.f.task c).jitter, (kc.f.task c).jitter⟩
      (rc.nominal c) (rc.release c) := by
  have hm := meets_of_bound (done := fun j t => kp.Done rp p j t) hA hbound hl.emits hl.mono
    hl.best hl.dmin hl.dmax hl.released hfifo
  have hnom : (fun j => rp.nominal p (σ j) + st.best + st.dmin) = rc.nominal c :=
    funext fun j => (hl.nominal j).symm
  rw [hnom] at hm
  rw [hper]
  apply hm.mono
  have : kp.origin.jitter (kp.f.task p).jitter ≤ (kp.f.task p).jitter := by
    cases kp.origin <;> simp [Origin.jitter]
  exact ⟨by simp only; omega, by simp only; omega⟩

theorem views_get {cs : Array Case5} {ci : Nat} {p : CaseView} (h : (views cs)[ci]? = some p) :
    ∃ hc : ci < cs.size, p = (cs[ci]'hc).view := by
  unfold views at h
  rw [Array.getElem?_map] at h
  cases hc : cs[ci]? with
  | none => simp [hc] at h
  | some k =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    have hlt : ci < cs.size := by
      cases Nat.lt_or_ge ci cs.size with
      | inl hl => exact hl
      | inr hg => simp [Array.getElem?_eq_none hg] at hc
    refine ⟨hlt, ?_⟩
    rw [Array.getElem?_eq_getElem hlt] at hc
    rw [← h, ← Option.some.inj hc]

/-- Kept releases in order meet the stated arrival. -/
theorem meets_of_kept {k : Case5} {r : CoreRun k.n} {i : Fin k.n} (hk : k.Kept r i)
    (ho : ∀ j, r.release i j ≤ r.release i (j + 1)) :
    Meets (k.f.task i).period ⟨(k.f.task i).jitter, (k.f.task i).jitter⟩ (r.nominal i) (r.release i) := by
  refine ⟨hk, ho, fun j => ?_⟩
  have h1 := hk.late_by j
  have h2 := hk.not_early (j + 1)
  have h3 := hk.apart j
  have h4 := ho j
  show r.release i j + ((k.f.task i).period - (k.f.task i).jitter) ≤ r.release i (j + 1)
  omega

/-- The releases round `k` gives a case are kept in the run, where every
stream established by round `k` gives its consumer its stated arrival. -/
theorem kept_of_rel {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {est : Nat → Bool}
    (hest : ∀ s st, est s = true → ss[s]? = some st →
      ∀ (hc : st.consumer.1 < cs.size) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
        TaskMeets cs run _ hc ⟨_, hcm⟩)
    {ci : Nat} (h : ci < cs.size) (m : Fin (cs[ci]'h).n)
    (hrel : relOf (views cs) ss est ci m.val = true) : (cs[ci]'h).Kept (run ci h) m := by
  unfold relOf at hrel
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range] at hrel
  rcases hrel with hs | ⟨s, _, hes, hcons⟩
  · apply hk.stated ci h m
    have : (views cs)[ci]? = some (cs[ci]'h).view := by
      unfold views; rw [Array.getElem?_map, Array.getElem?_eq_getElem h]; rfl
    rw [this] at hs
    exact hs
  · cases hst : ss[s]? with
    | none => simp [hst] at hcons
    | some st =>
      obtain ⟨⟨c1, c2⟩, prod, b, dn, dx⟩ := st
      simp [hst] at hcons
      obtain ⟨rfl, rfl⟩ := hcons
      exact (hest s _ hes hst h m.isLt).releases

/-- **Round by round**: every stream established after `k` rounds gives its
consumer releases that meet its stated arrival, in every run that keeps the
system. -/
theorem established_meets {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) :
    ∀ k, k ≤ ss.size + 1 → ∀ s st, established (views cs) ss k s = true → ss[s]? = some st →
      ∀ (hc : st.consumer.1 < cs.size) (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n),
        TaskMeets cs run _ hc ⟨_, hcm⟩ := by
  intro k
  induction k with
  | zero => intro _ s st h; simp [established] at h
  | succ k ih =>
    intro hle s st h hst hc hcm
    have ih := ih (by omega)
    obtain ⟨st', p, R, hst', hp, hR, hhop⟩ := established_stratified h
    rw [hst] at hst'
    cases Option.some.inj hst'
    obtain ⟨hpc, rfl⟩ := views_get hp
    -- the producer's claim, in the run
    obtain ⟨hpm, hrel, hdone⟩ := Case5.done_of_bound hR
    have hkept : ∀ i : Fin (cs[st.producer.1]'hpc).n,
        ((cs[st.producer.1]'hpc).f.task i).level ≤
          ((cs[st.producer.1]'hpc).f.task ⟨_, hpm⟩).level →
        (cs[st.producer.1]'hpc).Kept (run _ hpc) i :=
      fun i hi => kept_of_rel hk ih hpc i (hrel i hi)
    have hA := meets_of_kept (hkept ⟨_, hpm⟩ (Nat.le_refl _)) (hk.in_order _ hpc _)
    obtain ⟨σ, e, d, hl⟩ := hk.streams s st (established_le hle h) hst hpc hc hpm hcm
    -- the hop the check passed: one period, and the jitter within the consumer's
    unfold hopHolds at hhop
    have hpv : (views cs)[st.producer.1]? = some (cs[st.producer.1]'hpc).view := by
      unfold views; rw [Array.getElem?_map, Array.getElem?_eq_getElem hpc]; rfl
    have hcv : (views cs)[st.consumer.1]? = some (cs[st.consumer.1]'hc).view := by
      unfold views; rw [Array.getElem?_map, Array.getElem?_eq_getElem hc]; rfl
    rw [hpv, hcv] at hhop
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhop
    rw [Case5.view_period hpm, Case5.view_period hcm, Case5.view_jitter hpm,
      Case5.view_jitter hcm] at hhop
    obtain ⟨⟨hper, _⟩, hjit⟩ := hhop
    exact hop_meets hA (hdone _ (hk.rules _ hpc) hkept) hl (hk.in_order _ hc _) hper hjit

/-- **The composition** (rlm #165): in every run that keeps the system, the
consumer of every stream that holds has releases that meet the arrival it
states. -/
theorem system_meets {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {s : Nat} {st : StreamFacts} (h : holds (views cs) ss s = true)
    (hst : ss[s]? = some st) (hc : st.consumer.1 < cs.size)
    (hcm : st.consumer.2 < (cs[st.consumer.1]'hc).n) : TaskMeets cs run _ hc ⟨_, hcm⟩ :=
  established_meets hk _ (Nat.le_refl _) s st h hst hc hcm

/-- **What a system's `bounded` means**: a claim of case `ci` answered
`bounded` with the releases the system gives it (`systemRel`) holds in every
run that keeps the system: every job of its task has done what releases
downstream by `R` after the release the claim counts from. -/
theorem system_sound {cs : Array Case5} {ss : Array StreamFacts} {run : SystemRun cs}
    (hk : Keeps cs ss run) {ci : Nat} (h : ci < cs.size) {m R : Nat}
    (hb : (cs[ci]'h).bound (systemRel (views cs) ss ci) m = some R) :
    ∃ hm : m < (cs[ci]'h).n, ∀ j,
      (cs[ci]'h).Done (run ci h) ⟨m, hm⟩ j ((cs[ci]'h).origin.of (run ci h) ⟨m, hm⟩ j + R) := by
  obtain ⟨hm, hrel, hdone⟩ := Case5.done_of_bound hb
  exact ⟨hm, hdone _ (hk.rules ci h)
    fun i hi => kept_of_rel hk (established_meets hk _ (Nat.le_refl _)) h i (hrel i hi)⟩

end RlmProofs.Check
