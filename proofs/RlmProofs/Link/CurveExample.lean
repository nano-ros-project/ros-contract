import RlmProofs.Link.SampledCheck
import RlmProofs.Link.SystemTraceExample

/-!
# A curve hop whose producer sends once, every premise met (ros-contract #237)

`sampled_route_sound` with a curve hop rests on `Keeps`, `CurveDelivers` and
`ChangeSends`. A curve hop is used because the producer does not publish on
every job, so the premises must be satisfiable by such a producer. This run
meets all of them.

* Core 0: the producer, released every 2 from 0, cost 1, which runs at once:
  job `k` runs `[2k, 2k + 1)`. It reads from outside (`in`). Only its job 0
  sends on the curve hop (`sends k ↔ k = 0`): it publishes at its end, 1.
* Core 1: the consumer, its releases stated with period 4, longer than the
  producer's, released at `4j + 3`, cost 1. Its job 0 is released by the
  producer's message, which arrives after 2. Its other jobs are released by
  other publishers the system does not name.
* Curve hop 0 runs from core 0's task to core 1's, with `dmax` 2.

The route `(0, 0) → curve 0 → (1, 0)` is certified with `B = 4`
(`1 + 2 + 1`), and `sampled_route_sound` gives its conclusion for the change
entering as outside input 0. Core 1's job 0 ends at 4 in this run, so no
smaller `B` holds of it.

The producer's job 0 is the first that reads the change, so `ChangeSends`
holds. Were every producer job to send, the consumer would have a job every 2,
and its stated period of 4 could not hold.
-/

namespace RlmProofs.Link.CurveExample

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency
open RlmProofs.Link RlmProofs.Link.SystemExample

/-- The consumer's task: level 0, cost 1, period 4, jitter 0. -/
def facts4 : CoreFacts 1 := { facts with task := fun _ => ⟨0, 0, 0, 1, 4, 0, none⟩ }

def caseC : Case5 := { case0 with f := facts4 }

def cs : Array Case5 := #[case0, caseC]

def kc : Array CurveFacts := #[⟨(1, 0), (0, 0), 2⟩]

def tmax : STask → Option Nat := fun _ => none

theorem bound0 : boundT cs #[] (0, 0) = some 1 := by decide +kernel

theorem boundC : boundT cs #[] (1, 0) = some 1 := by decide +kernel

/-- **Certified, `B = 4`**: `R_p + dmax + R_c`, no wait term. -/
theorem certified : sampledCheck cs #[] #[] kc tmax (0, 0) [.curve 0] 4 = .certified 4 := by
  decide +kernel

/-! ## The consumer's run -/

/-- Job `j` released at `4j + o` and run at once, for one instant. -/
def runOff4 (o : Nat) : CoreRun 1 where
  nominal _ k := 4 * k + o
  release _ k := 4 * k + o
  cost _ := 1
  runs t := if t % 4 = o % 4 ∧ o ≤ t then some ⟨0, (t - o) / 4⟩ else none

theorem runs_iff4 (o : Nat) (k t : Nat) : (runOff4 o).runs t = some ⟨0, k⟩ ↔ t = 4 * k + o := by
  simp only [runOff4]
  split
  · next h =>
    simp only [Option.some.injEq, Job.mk.injEq, true_and]
    omega
  · next h =>
    simp only [reduceCtorEq, false_iff]
    omega

theorem service_off4 (o k t : Nat) :
    (runOff4 o).schedule.service ⟨0, k⟩ t = if 4 * k + o < t then 1 else 0 := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : t = 4 * k + o
    · simp only [(runs_iff4 o k t).mpr h, ↓reduceIte]
      (repeat' split) <;> omega
    · have h' : ¬ (runOff4 o).runs t = some ⟨0, k⟩ := fun h' => h ((runs_iff4 o k t).mp h')
      simp only [h', ↓reduceIte]
      (repeat' split) <;> omega

theorem pending_off4 (o k t : Nat) : (runOff4 o).pending ⟨0, k⟩ t ↔ t = 4 * k + o := by
  unfold CoreRun.pending Schedule.completed_by
  rw [service_off4]
  simp only [runOff4, CoreRun.schedule]
  split <;> omega

theorem runs_some4 (o : Nat) {j : Job 1} {t : Nat} (h : (runOff4 o).runs t = some j) :
    t = 4 * j.index + o := by
  rw [job_eq j] at h
  exact (runs_iff4 o _ t).mp h

def task4 : Task := ⟨0, 0, 0, 1, 4, 0, none⟩

theorem obeys_off4 (o : Nat) {c : Core 1} (hc : c.task = fun _ => task4) (U : Nat) :
    ObeysCut c (runOff4 o) U where
  curve_work := curve_work_none_cut fun m => by rw [hc]; rfl
  releases i _ := by
    rw [hc]
    exact ⟨fun k => by simp [task4, runOff4]; omega, fun _ => Nat.le_refl _,
      fun _ => by simp [task4, runOff4]⟩
  in_order i k := by simp only [runOff4]; omega
  cost_le j := by rw [hc]; simp [runOff4, task4]
  only_pending j t h := by
    rw [job_eq j] at h ⊢
    exact (pending_off4 o _ t).mpr ((runs_iff4 o _ t).mp h)
  never_idle j t h := by
    rw [job_eq j] at h
    rw [(runs_iff4 o _ t).mpr ((pending_off4 o _ t).mp h)]
    simp
  start j j' t _ _ _ := by rw [hc]; simp [task4]
  preempt j j' t _ _ _ := by simp [held, runOff4, hc, task4]
  hold j j' t hr hne _ hp := by
    have h₁ := runs_some4 o hr
    rw [job_eq j] at hp
    have h₂ := (pending_off4 o _ t).mp hp
    exact absurd (by rw [job_eq j, job_eq j']; congr 1; omega) hne
  frozen := frozen_unelevated (fun _ _ => rfl)
  sections := sections_unelevated (fun _ _ => rfl)

theorem in_rank_off4 (o : Nat) {c : Core 1} (hc : c.task = fun _ => task4) (l : Nat) :
    InRankOrder c (runOff4 o) l := by
  intro j j' t h _ hp _ _ ha
  have h₁ := runs_some4 o h
  rw [job_eq j'] at hp
  have h₂ := (pending_off4 o _ t).mp hp
  rw [job_eq j, job_eq j'] at ha
  simp only [ahead, hc, task4] at ha
  omega

/-! ## The system's run -/

def sysRun : SystemRun cs := fun ci h =>
  match ci, h with
  | 0, _ => runOff 0
  | 1, _ => runOff4 3
  | _ + 2, h => absurd h (by simp [cs])

theorem orderly_facts4 (l : Nat) : orderly (effectiveTask facts4 none) l = true := by
  simp [orderly, noneOn, calm, sharedSlotOn, effectiveTask, facts4, facts, shares]

theorem rulesC : caseC.Rules (runOff4 3) := by
  intro U _ c hct
  have hc : c.task = fun _ => task4 := hct
  show RunsCut (effectiveTask facts4 none) c (runOff4 3) U
  exact ⟨fun _ _ _ _ => obeys_off4 3 hc U, fun l _ => in_rank_off4 3 hc l,
    fun l _ hor => absurd (orderly_facts4 l) (by rw [hor]; decide)⟩

theorem keeps : Keeps cs #[] sysRun where
  rules ci h := by
    match ci, h with
    | 0, _ => exact rules_of 0 case0 (Or.inl rfl) _ HEq.rfl
    | 1, _ => exact rulesC
  in_order ci h i j := by
    match ci, h with
    | 0, _ => show (runOff 0).release i j ≤ (runOff 0).release i (j + 1); simp only [runOff]; omega
    | 1, _ => show (runOff4 3).release i j ≤ (runOff4 3).release i (j + 1); simp only [runOff4]; omega
  stated ci h m _ := by
    match ci, h with
    | 0, _ =>
      show Releases 2 0 ((runOff 0).nominal m) ((runOff 0).release m)
      exact ⟨fun k => by simp [runOff]; omega, fun _ => Nat.le_refl _, fun _ => by simp [runOff]⟩
    | 1, _ =>
      show Releases 4 0 ((runOff4 3).nominal m) ((runOff4 3).release m)
      exact ⟨fun k => by simp [runOff4]; omega, fun _ => Nat.le_refl _, fun _ => by simp [runOff4]⟩
  streams s st _ hst := by simp at hst

/-! ## The names and the deliveries -/

def names : Names where
  node g := if g = (0, 0) then "lost" else "brake"
  path _ := "cb"
  outs g := if g = (0, 0) then [] else ["stop"]
  ext g := if g = (0, 0) then some "in" else none
  sout _ := "x"
  sin _ := "y"
  msg g k _ := 2 * k + (if g = (0, 0) then 0 else 1)
  extMsg _ k := k

def cn : CNames := ⟨fun _ => "c", fun _ => "c"⟩

/-- The curve hop's endpoints. -/
def kn : CNames := ⟨fun _ => "fault", fun _ => "obstacles"⟩

/-- Only the producer's job 0 sends: it leaves at 1 and releases the
consumer's job 0 at 3. -/
def wk : CurveDelivery := ⟨fun k => k = 0, fun _ => 0, fun _ => 1, fun _ => 2⟩

def dk : Nat → Option CurveDelivery := fun k => if k = 0 then some wk else none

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

theorem delivers : Delivers cs #[] sysRun names (fun _ => none) where
  link s st w h := by simp [Dlv] at h
  lossless s st w h := by simp [Dlv] at h
  onePublish s st w _ _ _ _ _ h := by simp [Dlv] at h
  inj g g' hg hg' hn _ := by
    rcases valid_iff.mp hg with rfl | rfl <;> rcases valid_iff.mp hg' with rfl | rfl <;>
      first | rfl | (simp [names] at hn)
  sout_mem s st w h := by simp [Dlv] at h
  one_stream s st w _ _ _ h := by simp [Dlv] at h
  sin_unique s st w _ _ _ h := by simp [Dlv] at h
  sin_ext s st w _ _ h := by simp [Dlv] at h
  ext_unique g g' X hg hg' hX hX' _ := by
    rcases valid_iff.mp hg with rfl | rfl <;> rcases valid_iff.mp hg' with rfl | rfl <;>
      first | rfl | simp_all [names]
  consumer_no_ext s st w h := by simp [Dlv] at h

theorem caches : CacheDelivers cs #[] sysRun (fun _ => none) tmax where
  flat c st w h := by simp at h
  gap g Tm h := by simp [tmax] at h

/-- The producer's job 0 is done at 1, its end. -/
theorem done0 {t : Nat} (h : case0.Done (runOff 0) ⟨0, by decide⟩ 0 t) : 1 ≤ t := by
  have hd : (runOff 0).schedule.completed_by ⟨0, 0⟩ t := by simpa [Case5.Done, case0] using h
  unfold Schedule.completed_by at hd
  rw [service_off] at hd
  simp only [CoreRun.schedule, runOff] at hd
  split at hd <;> omega

/-- **The curve hop takes what the producer sends**, and it sends on job 0
only. -/
theorem curves : CurveDelivers cs kc sysRun dk := by
  intro k st w hst hw
  match k, hst with
  | 0, hst =>
    obtain rfl : st = ⟨(1, 0), (0, 0), 2⟩ := (Option.some.inj hst).symm
    obtain rfl : w = wk := (Option.some.inj hw).symm
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    show Takes ⟨(1, 0), (0, 0), 2⟩ case0 (runOff 0) ⟨0, _⟩ caseC (runOff4 3) ⟨0, _⟩
      wk.sends wk.τ wk.e wk.d
    refine ⟨fun k hs => ?_, fun k t hs hd => ?_, fun _ _ => by simp [wk], fun k hs => ?_,
      fun k k' hs hs' _ => ?_⟩
    · obtain rfl : k = 0 := hs
      simp [runOff, wk]
    · obtain rfl : k = 0 := hs
      exact done0 hd
    · obtain rfl : k = 0 := hs
      simp [runOff4, wk]
    · obtain rfl : k = 0 := hs
      obtain rfl : k' = 0 := hs'
      rfl

/-- The change: the outside input from index 0 on. -/
abbrev New : MsgId → Prop := fun m => ∃ k, 0 ≤ k ∧ m = names.extMsg (0, 0) k

abbrev σ : Trace := σC cs #[] #[] sysRun names cn (fun _ => none) (fun _ => none) kc kn dk

/-- The producer's job 0 reads the change: outside input 0. -/
theorem reads0 : ReadsChange σ New names cs sysRun (0, 0) 0 :=
  ⟨"in", 0, 0, σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inr ⟨(0, 0), "in", valid_iff.mpr (Or.inl rfl),
    rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), ⟨0, ⟨0, Nat.le_refl _, rfl⟩, .refl⟩⟩

/-- **The first job that reads the change sends**: it is job 0. -/
theorem change_sends : ChangeSends σ New names cs sysRun (0, 0) wk.sends := by
  intro a _ hmin
  show a = 0
  rcases Nat.eq_zero_or_pos a with h | h
  · exact h
  · exact absurd reads0 (hmin 0 h)

/-- **Every premise met, and the bound**: the change entering as outside input
0 at 0 shows on core 1's `stop` by 4. -/
example : ∃ a m' t', σ.Has (.emit "brake" "cb" a "stop" m') t' ∧ Reflects σ New m' ∧ t' ≤ 4 := by
  obtain ⟨a, m', t', he, hm, ht⟩ := sampled_route_sound (CN := cn) (KN := kn) keeps delivers caches
    curves certified (by simp) (by simp) (fun k hk => by
      simp only [List.mem_singleton, Hop.curve.injEq] at hk
      subst hk; exact ⟨wk, rfl⟩)
    (show names.ext (0, 0) = some "in" from rfl) 0
    (fun k hk st w hst hw => by
      simp only [List.mem_singleton, Hop.curve.injEq] at hk
      subst hk
      obtain rfl : st = ⟨(1, 0), (0, 0), 2⟩ := (Option.some.inj hst).symm
      obtain rfl : w = wk := (Option.some.inj hw).symm
      exact change_sends)
    (fin := "stop") (by decide)
  exact ⟨a, m', t', he, hm, by simpa [relT, cs, sysRun, runOff] using ht⟩

end RlmProofs.Link.CurveExample
