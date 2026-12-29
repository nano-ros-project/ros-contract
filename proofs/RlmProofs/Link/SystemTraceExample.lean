import RlmProofs.Link.SystemTrace

/-!
# A chain across two cores, every premise met (rlm #30)

`system_route_certified` rests on `Keeps` and `Delivers`, a large premise
set. This is a run that meets all of it.

* Core 0: one task, released every 2 from 0, cost 1, which runs at once: job
  `k` runs `[2k, 2k + 1)`. It reads from outside (`in`) and publishes on
  `out`.
* Core 1: one task, released by the stream from core 0, cost 1: job `j` is
  released at `2j + 2` and runs `[2j + 2, 2j + 3)`. It publishes on `out2`.
* The stream: job `k`'s message leaves at `2k + 1`, its end, and arrives after
  1 (`best = 1`, `dmin = dmax = 1`).

The route `in → core 0 → stream → core 1 → out2` is certified with `B = 3`
by `seriesCheck`, decided: a change taken at `0` shows at `out2` by `3`. Core
1's first job ends at `3` in this run, so no smaller `B` holds of it.

Every premise is proved, none assumed: `keeps` (each core's rules, for any
core with the stated task, its releases, and the stream's `Link`),
`delivers` (no loss, one emission per publish, the names), `route`, and the
system's answers (`holds0`, `bound0`, `bound1`), decided by the kernel.
-/

namespace RlmProofs.Link.SystemExample

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency

/-- One task: level 0, cost 1, period 2, jitter 0, stated plainly. -/
def facts : CoreFacts 1 where
  task _ := ⟨0, 0, 0, 1, 2, 0, none⟩
  budgeted _ := some false
  suspends _ := some false
  waits _ := some false
  bursts _ := some false
  locks := some false
  tail := some false
  slot := none

/-- Released at 0 and done by 1: it runs at once. -/
def found : Found := ⟨0, 1, [0], [1]⟩

def case0 : Case5 where
  n := 1
  f := facts
  tc := none
  tl := none
  all := false
  toCallback := false
  origin := .actual
  claims := #[(0, 1, found)]
  stated _ := true

/-- The same task on core 1, released by the stream. -/
def case1 : Case5 := { case0 with stated := fun _ => false }

def cs : Array Case5 := #[case0, case1]

def stream : StreamFacts := ⟨(1, 0), (0, 0), 1, 1, 1⟩

def ss : Array StreamFacts := #[stream]

theorem holds0 : holds (views cs) ss 0 = true := by decide +kernel

theorem bound0 : boundT cs ss (0, 0) = some 1 := by decide +kernel

theorem bound1 : boundT cs ss (1, 0) = some 1 := by decide +kernel

/-! ## The runs -/

/-- Job `k` released at `2k + o` and run at once, for one instant. -/
def runOff (o : Nat) : CoreRun 1 where
  nominal _ k := 2 * k + o
  release _ k := 2 * k + o
  cost _ := 1
  runs t := if t % 2 = o % 2 ∧ o ≤ t then some ⟨0, (t - o) / 2⟩ else none

theorem job_eq (j : Job 1) : j = ⟨0, j.index⟩ := by
  cases j with
  | mk i k => obtain rfl : i = 0 := Subsingleton.elim _ _; rfl

theorem runs_iff (o : Nat) (k t : Nat) : (runOff o).runs t = some ⟨0, k⟩ ↔ t = 2 * k + o := by
  simp only [runOff]
  split
  · next h =>
    simp only [Option.some.injEq, Job.mk.injEq, true_and]
    omega
  · next h =>
    simp only [reduceCtorEq, false_iff]
    omega

theorem service_off (o k t : Nat) :
    (runOff o).schedule.service ⟨0, k⟩ t = if 2 * k + o < t then 1 else 0 := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : t = 2 * k + o
    · simp only [(runs_iff o k t).mpr h, ↓reduceIte]
      (repeat' split) <;> omega
    · have h' : ¬ (runOff o).runs t = some ⟨0, k⟩ := fun h' => h ((runs_iff o k t).mp h')
      simp only [h', ↓reduceIte]
      (repeat' split) <;> omega

theorem pending_off (o k t : Nat) : (runOff o).pending ⟨0, k⟩ t ↔ t = 2 * k + o := by
  unfold CoreRun.pending Schedule.completed_by
  rw [service_off]
  simp only [runOff, CoreRun.schedule]
  split <;> omega

theorem runs_some (o : Nat) {j : Job 1} {t : Nat} (h : (runOff o).runs t = some j) :
    t = 2 * j.index + o := by
  rw [job_eq j] at h
  exact (runs_iff o _ t).mp h

/-- The one task every core of the example has. -/
def task0 : Task := ⟨0, 0, 0, 1, 2, 0, none⟩

/-- **The run keeps every rule**, for any core with that task, whatever its
sections and protocol. -/
theorem obeys_off (o : Nat) {c : Core 1} (hc : c.task = fun _ => task0) (U : Nat) :
    ObeysCut c (runOff o) U where
  curve_work := curve_work_none_cut fun m => by rw [hc]; rfl
  releases i _ := by
    rw [hc]
    exact ⟨fun k => by simp [task0, runOff]; omega, fun _ => Nat.le_refl _,
      fun _ => by simp [task0, runOff]⟩
  in_order i k := by simp only [runOff]; omega
  cost_le j := by rw [hc]; simp [runOff, task0]
  only_pending j t h := by
    rw [job_eq j] at h ⊢
    exact (pending_off o _ t).mpr ((runs_iff o _ t).mp h)
  never_idle j t h := by
    rw [job_eq j] at h
    rw [(runs_iff o _ t).mpr ((pending_off o _ t).mp h)]
    simp
  start j j' t _ _ _ := by rw [hc]; simp [task0]
  preempt j j' t _ _ _ := by simp [held, runOff, hc, task0]
  hold j j' t hr hne _ hp := by
    have h₁ := runs_some o hr
    rw [job_eq j] at hp
    have h₂ := (pending_off o _ t).mp hp
    exact absurd (by rw [job_eq j, job_eq j']; congr 1; omega) hne
  frozen := frozen_unelevated (fun _ _ => rfl)
  sections := sections_unelevated (fun _ _ => rfl)

theorem in_rank_off (o : Nat) {c : Core 1} (hc : c.task = fun _ => task0) (l : Nat) :
    InRankOrder c (runOff o) l := by
  intro j j' t h _ hp _ _ ha
  have h₁ := runs_some o h
  rw [job_eq j'] at hp
  have h₂ := (pending_off o _ t).mp hp
  rw [job_eq j, job_eq j'] at ha
  simp only [ahead, hc, task0] at ha
  omega

/-! ## The system's run -/

def sysRun : SystemRun cs := fun ci h =>
  match ci, h with
  | 0, _ => runOff 0
  | 1, _ => runOff 2
  | _ + 2, h => absurd h (by simp [cs])

theorem orderly_facts (l : Nat) : orderly (effectiveTask facts none) l = true := by
  simp [orderly, noneOn, calm, sharedSlotOn, effectiveTask, facts, shares]

theorem rules_of (o : Nat) (k : Case5) (hk : k = case0 ∨ k = case1) (r : CoreRun k.n)
    (hr : HEq r (runOff o)) : k.Rules r := by
  rcases hk with rfl | rfl <;>
  · cases hr
    intro U _ c hct
    have hc : c.task = fun _ => task0 := hct
    show RunsCut (effectiveTask facts none) c (runOff o) U
    exact ⟨fun _ _ _ _ => obeys_off o hc U, fun l _ => in_rank_off o hc l,
      fun l _ hor => absurd (orderly_facts l) (by rw [hor]; decide)⟩

/-- Job `j` of core 0 publishes at its end, `2j + 1`; core 1 takes it 1 later. -/
def w0 : Delivery := ⟨id, fun j => 2 * j + 1, fun _ => 1⟩

theorem link0 (hp : stream.producer.1 < cs.size) (hc : stream.consumer.1 < cs.size)
    (hpm : stream.producer.2 < (cs[stream.producer.1]'hp).n)
    (hcm : stream.consumer.2 < (cs[stream.consumer.1]'hc).n) :
    Link stream (cs[stream.producer.1]'hp) (sysRun _ hp) ⟨_, hpm⟩ (cs[stream.consumer.1]'hc)
      (sysRun _ hc) ⟨_, hcm⟩ w0.σ w0.e w0.d := by
  show Link stream case0 (runOff 0) ⟨0, hpm⟩ case1 (runOff 2) ⟨0, hcm⟩ w0.σ w0.e w0.d
  refine ⟨fun j => by simp [w0], fun j => by simp [runOff, w0, stream], fun j t hd => ?_,
    fun _ => by simp [w0, stream], fun _ => by simp [w0, stream], fun j => by simp [runOff, w0],
    fun j => by simp [runOff, w0, stream]⟩
  have hd' : (runOff 0).schedule.completed_by ⟨0, j⟩ t := by
    simpa [Case5.Done, case0, w0] using hd
  unfold Schedule.completed_by at hd'
  rw [service_off] at hd'
  simp only [CoreRun.schedule, runOff] at hd'
  simp only [w0]
  split at hd' <;> omega

theorem keeps : Keeps cs ss sysRun where
  rules ci h := by
    match ci, h with
    | 0, _ => exact rules_of 0 case0 (Or.inl rfl) _ HEq.rfl
    | 1, _ => exact rules_of 2 case1 (Or.inr rfl) _ HEq.rfl
  in_order ci h i j := by
    match ci, h with
    | 0, _ => show (runOff 0).release i j ≤ (runOff 0).release i (j + 1); simp only [runOff]; omega
    | 1, _ => show (runOff 2).release i j ≤ (runOff 2).release i (j + 1); simp only [runOff]; omega
  stated ci h m hs := by
    match ci, h with
    | 0, _ =>
      show Releases 2 0 ((runOff 0).nominal m) ((runOff 0).release m)
      exact ⟨fun k => by simp [runOff]; omega, fun _ => Nat.le_refl _, fun _ => by simp [runOff]⟩
    | 1, _ => exact absurd hs (by simp [cs, case1])
  streams s st _ hst hp hc hpm hcm := by
    match s, hst with
    | 0, hst =>
      obtain rfl : st = stream := (Option.some.inj hst).symm
      exact ⟨_, _, _, link0 hp hc hpm hcm⟩

/-! ## The names and the deliveries -/

def names : Names where
  node g := if g = (0, 0) then "talker" else "relay"
  path _ := "cb"
  outs g := if g = (0, 0) then ["out"] else ["out2"]
  ext g := if g = (0, 0) then some "in" else none
  sout _ := "out"
  sin _ := "sub"
  msg g k _ := 2 * k + (if g = (0, 0) then 0 else 1)
  extMsg _ k := k

def dlv : Nat → Option Delivery := fun s => if s = 0 then some w0 else none

theorem dlv_cases {s : Nat} {st : StreamFacts} {w : Delivery} (h : Dlv ss dlv s st w) :
    s = 0 ∧ st = stream ∧ w = w0 := by
  obtain ⟨h₁, h₂⟩ := h
  match s, h₁, h₂ with
  | 0, h₁, h₂ => exact ⟨rfl, (Option.some.inj h₁).symm, (Option.some.inj h₂).symm⟩

theorem valid_iff {g : STask} : Valid cs g ↔ g = (0, 0) ∨ g = (1, 0) := by
  obtain ⟨a, b⟩ := g
  constructor
  · rintro ⟨h, hm⟩
    match a, h, b, hm with
    | 0, _, 0, _ => exact Or.inl rfl
    | 1, _, 0, _ => exact Or.inr rfl
  · rintro (h | h) <;> cases h
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

theorem delivers : Delivers cs ss sysRun names dlv where
  link s st w h := by
    obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
    exact ⟨holds0, by decide, by decide, by decide, by decide, link0 _ _ _ _⟩
  lossless s st w h k := by
    obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
    exact ⟨k, rfl⟩
  onePublish s st w s' st' w' j j' h h' hne _ _ _ := by
    obtain ⟨rfl, _, _⟩ := dlv_cases h
    obtain ⟨rfl, _, _⟩ := dlv_cases h'
    exact absurd rfl hne
  inj g g' hg hg' hn _ := by
    rcases valid_iff.mp hg with rfl | rfl <;> rcases valid_iff.mp hg' with rfl | rfl <;>
      first | rfl | (simp [names] at hn)
  sout_mem s st w h := by
    obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
    simp [names, stream]
  one_stream s st w s' st' w' h h' _ := by
    obtain ⟨rfl, _, _⟩ := dlv_cases h
    obtain ⟨rfl, _, _⟩ := dlv_cases h'
    rfl
  sin_unique s st w s' st' w' h h' _ _ := by
    obtain ⟨rfl, _, _⟩ := dlv_cases h
    obtain ⟨rfl, _, _⟩ := dlv_cases h'
    rfl
  sin_ext s st w g X h hg hX hn := by
    obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
    rcases valid_iff.mp hg with rfl | rfl
    · simp [names, stream] at hn
    · simp [names] at hX
  ext_unique g g' X hg hg' hX hX' _ := by
    rcases valid_iff.mp hg with rfl | rfl <;> rcases valid_iff.mp hg' with rfl | rfl <;>
      first | rfl | simp_all [names]
  consumer_no_ext s st w h := by
    obtain ⟨rfl, rfl, rfl⟩ := dlv_cases h
    simp [names, stream]

/-! ## The route, certified -/

def steps : List Link.Step := [⟨0, (1, 0), 1⟩]

theorem route : RouteOk cs ss names dlv (0, 0) 1 steps "out2" :=
  ⟨bound0, ⟨stream, w0, ⟨rfl, rfl⟩, rfl, rfl⟩, bound1, by simp [names]⟩

theorem labels : Labels (fun _ : Nat => some 1) [0, 1, 2]
    (chainOf names ss (0, 0) "in" 1 steps "out2").1 (chainOf names ss (0, 0) "in" 1 steps "out2").2 := by
  simp [Labels, chainOf, legOf, Leg.cost, steps, ss, stream]

theorem check3 : seriesCheck (fun _ : Nat => some 1) 3 [0, 1, 2] = true := by decide

/-- The change: the outside message taken by core 0's job 0 at 0. -/
theorem take0 : (σS cs ss sysRun names dlv).Has (.take (names.node (0, 0)) "in" 0 0) 0 :=
  sys_has_take.mpr ⟨rfl, Or.inr ⟨(0, 0), "in", 0, valid_iff.mpr (Or.inl rfl), rfl, rfl, rfl, rfl,
    by rw [relT_eq (by decide) (by decide)]; rfl⟩⟩

/-- **Certified, `B = 3`**: the change taken at 0 shows at core 1's `out2`
by 3, in a run that meets every premise. -/
example : ∃ a m' t', (σS cs ss sysRun names dlv).Has
      (.emit "relay" "cb" a "out2" m') t' ∧ Reflects (σS cs ss sysRun names dlv) (· = 0) m' ∧
      0 ≤ t' ∧ t' ≤ 3 := by
  obtain ⟨a, m', t', he, hm, h₁, h₂⟩ :=
    system_route_certified keeps delivers route rfl labels check3 (· = 0) take0 ⟨0, rfl, .refl⟩
  exact ⟨a, m', t', by simpa [chainOf, legOf, steps, names, lastLeg] using he, hm, h₁, h₂⟩

end RlmProofs.Link.SystemExample
