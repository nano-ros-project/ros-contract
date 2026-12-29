import RlmProofs.Rta.Supply.Overhead

/-!
# A handler is a top-level task (#32, decision of 2026-12-29)

A tick or an interrupt source whose handler holds the processor at some
instants is charged by today's check as a sporadic task above every level.
This file proves that charge sound: a run of the executor that is idle while
the handler runs is a run of the core **extended** with the source as one more
task, and that run keeps every rule (`ObeysCut`, `never_idle` included), so
`answer_sound` and the `OwnTailRel` checks cover it unchanged.

## What a handler must do

The source's `k`-th instance arrives at `a k` and runs **at once and without a
break** for `d k ≤ C` instants: `[a k, a k + d k)`. Arrivals are at least `T`
apart, and `d k ≤ T`, so instances do not overlap. `Sparse` and `Prompt`
(stage 3, `LossSource`) follow (`lossSource`). The converse does not hold: a
handler that is `Prompt` but waits while the executor runs would be a pending
top-level job that does not run, which no executor rule allows. Prompt
without a break is what an interrupt handler at the highest priority does,
and what stating it as a task above every level assumes.

The source's task in the extended core (`extend`) has level and threshold
`ℓ`, cost `C`, period `T`, jitter 0, and no lock (`critical` 0). `ℓ` must be
more urgent than anything a job of the core holds (`hbelow`), lock ceilings
included: an interrupt preempts every callback.

## Several sources

The executor's run is stated with the rules of `ObeysCut` except that it may
be idle at the instants of a set `H` (`ObeysCutExcept`). The bridge
(`extend_obeys`) takes a run idle at `H ∪ handler` to a run of the extended
core idle at `H` only. Applied once per source, most urgent last, it reaches
`H = ∅`, which is `ObeysCut` (`ObeysCutExcept.obeysCut`). A handler that
preempts another is a more urgent task of the extended core; the less urgent
one is preempted as a started job is.

`demand_eq_loss`: the extended task's demand is stage 3's loss
`C · ⌈Δ/T⌉`, so the task charge and the lost-supply charge are one number.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

variable {n : Nat}

/-! ## A run that may be idle at `H` -/

/-- `ObeysCut`, idle allowed at the instants `H`: something else (a handler)
has the processor there. In `sections`, an instant of `H` counts as one where
more urgent work keeps the job from running. -/
structure ObeysCutExcept (c : Core n) (r : CoreRun n) (U : Nat) (H : Nat → Prop) : Prop where
  releases : ∀ i, (c.task i).level ≤ U →
    Releases (c.task i).period (c.task i).jitter (r.nominal i) (r.release i)
  in_order : ∀ i k, r.release i k ≤ r.release i (k + 1)
  cost_le : ∀ j, r.cost j ≤ (c.task j.task).cost
  only_pending : ∀ j t, r.runs t = some j → r.pending j t
  never_idle : ∀ j t, r.pending j t → r.runs t ≠ none ∨ H t
  start : ∀ j j' t, r.runs t = some j → ¬ r.started j t → r.pending j' t →
    ¬ (c.task j'.task).level < (c.task j.task).level
  preempt : ∀ j j' t, r.runs t = some j → r.started j t → r.pending j' t →
    ¬ (c.task j'.task).level < held c r j t
  hold : ∀ j j' t, r.runs t = some j' → j ≠ j' → r.started j t → r.pending j t →
    (c.task j'.task).level < held c r j t
  frozen : c.inherit = false → ∀ j t, r.runs t ≠ some j → r.elevated j (t + 1) = r.elevated j t
  sections : ∀ (x : Job n) (l u v : Nat), l < (c.task x.task).threshold →
    (∀ t, u ≤ t → t < v → r.runs t = some x → held c r x t ≤ l) →
    (∀ t, u ≤ t → t < v → (∃ p : Job n, r.pending p t ∧ (c.task p.task).level ≤ l) ∨ H t) →
    r.schedule.service x v ≤ r.schedule.service x u + c.critical x.task l
  curve_work : ∀ m (I : Curve), (c.task m).curve = some I → (c.task m).level ≤ U →
    ∀ a Δ N, r.windowWork m a Δ N ≤ I.bound Δ

/-- Idle nowhere is `ObeysCut`. -/
theorem ObeysCutExcept.obeysCut {c : Core n} {r : CoreRun n} {U : Nat}
    (h : ObeysCutExcept c r U fun _ => False) : ObeysCut c r U :=
  ⟨h.releases, h.in_order, h.cost_le, h.only_pending,
    fun j t hp => (h.never_idle j t hp).resolve_right id, h.start, h.preempt, h.hold, h.frozen,
    fun x l u v hl hr hp => h.sections x l u v hl hr fun t h₁ h₂ => Or.inl (hp t h₁ h₂),
    h.curve_work⟩

/-- The idle set matters only through which instants it holds at. -/
theorem ObeysCutExcept.congr {c : Core n} {r : CoreRun n} {U : Nat} {H H' : Nat → Prop}
    (h : ObeysCutExcept c r U H) (hH : ∀ t, H t ↔ H' t) : ObeysCutExcept c r U H' :=
  ⟨h.releases, h.in_order, h.cost_le, h.only_pending,
    fun j t hp => (h.never_idle j t hp).imp_right (hH t).mp, h.start, h.preempt, h.hold, h.frozen,
    fun x l u v hl hr hp => h.sections x l u v hl hr fun t h₁ h₂ => (hp t h₁ h₂).imp_right (hH t).mpr,
    h.curve_work⟩

/-- And `ObeysCut` is idle nowhere. -/
theorem ObeysCut.except {c : Core n} {r : CoreRun n} {U : Nat} (h : ObeysCut c r U) :
    ObeysCutExcept c r U fun _ => False :=
  ⟨h.releases, h.in_order, h.cost_le, h.only_pending, fun j t hp => Or.inl (h.never_idle j t hp),
    h.start, h.preempt, h.hold, h.frozen,
    fun x l u v hl hr hp => h.sections x l u v hl hr fun t h₁ h₂ => (hp t h₁ h₂).resolve_right id,
    h.curve_work⟩

/-! ## The source -/

/-- **A handler that runs at once and without a break**: instance `k` arrives
at `arrival k` and runs `[arrival k, arrival k + dur k)`. -/
structure Handler where
  /-- `C`: `tick_handler`, or a row's `handler`, each plus `overheads.interrupt`. -/
  cost : Nat
  /-- `T`: `tick_us`, or a row's `min_interarrival`. -/
  period : Nat
  arrival : Nat → Nat
  dur : Nat → Nat
  period_pos : 0 < period
  apart : ∀ k, arrival k + period ≤ arrival (k + 1)
  dur_le_cost : ∀ k, dur k ≤ cost
  dur_le_period : ∀ k, dur k ≤ period

namespace Handler

variable (x : Handler)

/-- It holds the processor at `t`. -/
def At (t : Nat) : Prop := ∃ k, x.arrival k ≤ t ∧ t < x.arrival k + x.dur k

theorem arrival_apart {k k' : Nat} (h : k < k') : x.arrival k + x.period ≤ x.arrival k' := by
  induction h with
  | refl => exact x.apart k
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (x.apart _))

/-- One instance at a time. -/
theorem instance_unique {t k k' : Nat} (h : x.arrival k ≤ t ∧ t < x.arrival k + x.dur k)
    (h' : x.arrival k' ≤ t ∧ t < x.arrival k' + x.dur k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hk | hk | hk
  · have := x.arrival_apart hk; have := x.dur_le_period k; omega
  · exact hk
  · have := x.arrival_apart hk; have := x.dur_le_period k'; omega

open Classical in
/-- The instance running at `t`. -/
noncomputable def inst (t : Nat) : Nat := if h : x.At t then Classical.choose h else 0

theorem inst_spec {t : Nat} (h : x.At t) :
    x.arrival (x.inst t) ≤ t ∧ t < x.arrival (x.inst t) + x.dur (x.inst t) := by
  unfold inst
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem inst_eq {t k : Nat} (h : x.arrival k ≤ t ∧ t < x.arrival k + x.dur k) : x.inst t = k :=
  x.instance_unique (x.inst_spec ⟨k, h⟩) h

open Classical in
/-- **Stage 3's premises follow**: as a `LossSource` it is sparse and prompt. -/
noncomputable def lossSource : LossSource where
  cost := x.cost
  period := x.period
  arrives t := decide (∃ k, x.arrival k = t)
  runs t := decide (x.At t)
  period_pos := x.period_pos
  sparse t t' h ht ht' := by
    obtain ⟨k, rfl⟩ := of_decide_eq_true ht
    obtain ⟨k', rfl⟩ := of_decide_eq_true ht'
    rcases Nat.lt_trichotomy k k' with hk | hk | hk
    · exact x.arrival_apart hk
    · subst hk; omega
    · have := x.arrival_apart hk; omega
  prompt t h := by
    obtain ⟨k, h₁, h₂⟩ := of_decide_eq_true h
    have := x.dur_le_cost k
    exact ⟨t - x.arrival k, by omega, by omega, decide_eq_true ⟨k, by omega⟩⟩

end Handler

/-! ## The extended core and run -/

/-- The core with the source as its last task, at level `ℓ`. -/
def extend (c : Core n) (x : Handler) (ℓ : Nat) : Core (n + 1) where
  task := Fin.lastCases ⟨ℓ, 0, ℓ, x.cost, x.period, 0, none⟩ c.task
  period_pos i := by
    induction i using Fin.lastCases with
    | last => simpa using x.period_pos
    | cast i => simpa using c.period_pos i
  threshold_le i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using c.threshold_le i
  critical := Fin.lastCases (fun _ => 0) c.critical
  inherit := c.inherit

/-- A job of the core, in the extended one. -/
def emb (j : Job n) : Job (n + 1) := ⟨j.task.castSucc, j.index⟩

theorem castSucc_ne_last (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- A job of the extended core: the core's, or `none` for the source's. -/
def unemb (y : Job (n + 1)) : Option (Job n) :=
  if h : y.task.val < n then some ⟨⟨y.task.val, h⟩, y.index⟩ else none

@[simp] theorem unemb_emb (j : Job n) : unemb (emb j) = some j := by
  simp [unemb, emb]

theorem emb_of_unemb {y : Job (n + 1)} {j : Job n} (h : unemb y = some j) : y = emb j := by
  unfold unemb at h
  split at h
  · next hlt =>
    cases Option.some.inj h
    cases y
    simp only [emb, Job.mk.injEq, and_true]
    exact Fin.ext rfl
  · exact absurd h (by simp)

theorem unemb_none {y : Job (n + 1)} (h : unemb y = none) : y.task = Fin.last n := by
  unfold unemb at h
  split at h
  · exact absurd h (by simp)
  · next hge => exact Fin.ext (by have := y.task.isLt; simp; omega)

/-- The source's job `k`. -/
def src (k : Nat) : Job (n + 1) := ⟨Fin.last n, k⟩

@[simp] theorem unemb_src (k : Nat) : unemb (src (n := n) k) = none := by simp [unemb, src]

theorem emb_ne_src (j : Job n) (k : Nat) : emb j ≠ src k := by
  intro h
  exact castSucc_ne_last j.task (congrArg Job.task h)

open Classical in
/-- The run of the extended core: the source's instance at its instants, the
executor's job elsewhere. -/
noncomputable def extendRun (r : CoreRun n) (x : Handler) : CoreRun (n + 1) where
  nominal := Fin.lastCases x.arrival r.nominal
  release := Fin.lastCases x.arrival r.release
  cost y := match unemb y with
    | none => x.dur y.index
    | some j => r.cost j
  runs t := if x.At t then some (src (x.inst t)) else (r.runs t).map emb
  elevated y t := match unemb y with
    | none => none
    | some j => r.elevated j t

/-! ## What the extended run does -/

section Facts

variable {c : Core n} {r : CoreRun n} {x : Handler} {ℓ : Nat}

theorem job_cases (y : Job (n + 1)) : (∃ j, y = emb j) ∨ ∃ k, y = src k := by
  cases h : unemb y with
  | some j => exact Or.inl ⟨j, emb_of_unemb h⟩
  | none =>
    refine Or.inr ⟨y.index, ?_⟩
    cases y
    simp only [src, Job.mk.injEq, and_true]
    exact unemb_none h

@[simp] theorem extend_task_emb (j : Job n) : (extend c x ℓ).task (emb j).task = c.task j.task := by
  simp [extend, emb]

@[simp] theorem extend_task_src (k : Nat) :
    (extend c x ℓ).task (src (n := n) k).task = ⟨ℓ, 0, ℓ, x.cost, x.period, 0, none⟩ := by
  simp [extend, src]

@[simp] theorem extend_task_last : (extend c x ℓ).task (Fin.last n) = ⟨ℓ, 0, ℓ, x.cost, x.period, 0, none⟩ := by
  simp [extend]

@[simp] theorem extend_task_cast (m : Fin n) : (extend c x ℓ).task m.castSucc = c.task m := by
  simp [extend]

@[simp] theorem extendRun_cost_emb (j : Job n) : (extendRun r x).cost (emb j) = r.cost j := by
  simp [extendRun]

@[simp] theorem extendRun_cost_src (k : Nat) : (extendRun r x).cost (src k) = x.dur k := by
  simp only [extendRun]
  rw [unemb_src]
  rfl

@[simp] theorem extendRun_release_emb (j : Job n) :
    (extendRun r x).release (emb j).task (emb j).index = r.release j.task j.index := by
  simp [extendRun, emb]

@[simp] theorem extendRun_release_src (k : Nat) :
    (extendRun r x).release (src (n := n) k).task (src (n := n) k).index = x.arrival k := by
  simp [extendRun, src]

/-- A task of the core costs, in a window, what it cost before. -/
theorem windowWork_emb (m : Fin n) (a Δ N : Nat) :
    (extendRun r x).windowWork m.castSucc a Δ N = r.windowWork m a Δ N := by
  unfold CoreRun.windowWork
  congr 1
  refine List.map_congr_left fun k _ => ?_
  have h₁ : (extendRun r x).release m.castSucc k = r.release m k := extendRun_release_emb ⟨m, k⟩
  have h₂ : (extendRun r x).cost ⟨m.castSucc, k⟩ = r.cost ⟨m, k⟩ := extendRun_cost_emb ⟨m, k⟩
  rw [h₁, h₂]

@[simp] theorem extendRun_elevated_emb (j : Job n) (t : Nat) :
    (extendRun r x).elevated (emb j) t = r.elevated j t := by
  simp [extendRun]

@[simp] theorem extendRun_elevated_src (k t : Nat) : (extendRun r x).elevated (src k) t = none := by
  simp only [extendRun]
  rw [unemb_src]

theorem runs_emb_iff (hidle : ∀ t, x.At t → r.runs t = none) (j : Job n) (t : Nat) :
    (extendRun r x).runs t = some (emb j) ↔ r.runs t = some j := by
  unfold extendRun
  by_cases hx : x.At t
  · simp only [hx, ↓reduceIte, hidle t hx]
    exact ⟨fun h => absurd (Option.some.inj h).symm (emb_ne_src _ _), fun h => absurd h (by simp)⟩
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp h
      have := congrArg unemb he
      simp at this
      rw [← this]
      exact hj'
    · intro h
      simp [h]

theorem runs_src_iff (k t : Nat) :
    (extendRun r x).runs t = some (src k) ↔ x.arrival k ≤ t ∧ t < x.arrival k + x.dur k := by
  unfold extendRun
  by_cases hx : x.At t
  · simp only [hx, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h
      have := congrArg Job.index h
      simp only [src] at this
      rw [← this]
      exact x.inst_spec hx
    · intro h
      rw [x.inst_eq h]
  · simp only [hx, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨j', _, he⟩ := Option.map_eq_some_iff.mp h
      exact absurd he (emb_ne_src _ _)
    · intro h
      exact absurd ⟨k, h⟩ hx

theorem runs_some_of_at {t : Nat} (hx : x.At t) : (extendRun r x).runs t = some (src (x.inst t)) := by
  simp [extendRun, hx]

theorem service_emb (hidle : ∀ t, x.At t → r.runs t = none) (j : Job n) (t : Nat) :
    (extendRun r x).schedule.service (emb j) t = r.schedule.service j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [service_succ, service_succ, ih]
    by_cases h : r.runs t = some j
    · simp only [(runs_emb_iff hidle j t).mpr h, h, ↓reduceIte]
    · have h' : ¬ (extendRun r x).runs t = some (emb j) := fun h' => h ((runs_emb_iff hidle j t).mp h')
      simp only [h, h', ↓reduceIte]

theorem service_src (k t : Nat) :
    (extendRun r x).schedule.service (src k) t =
      min (t - x.arrival k) (x.dur k) := by
  induction t with
  | zero => simp [Schedule.service, countTo, sumTo]
  | succ t ih =>
    rw [service_succ, ih]
    by_cases h : x.arrival k ≤ t ∧ t < x.arrival k + x.dur k
    · simp only [(runs_src_iff k t).mpr h, ↓reduceIte]
      omega
    · have h' : ¬ (extendRun r x).runs t = some (src k) := fun h' => h ((runs_src_iff k t).mp h')
      simp only [h', ↓reduceIte]
      omega

theorem pending_emb (hidle : ∀ t, x.At t → r.runs t = none) (j : Job n) (t : Nat) :
    (extendRun r x).pending (emb j) t ↔ r.pending j t := by
  unfold CoreRun.pending Schedule.completed_by
  rw [extendRun_release_emb, service_emb hidle]
  simp [CoreRun.schedule]

theorem started_emb (hidle : ∀ t, x.At t → r.runs t = none) (j : Job n) (t : Nat) :
    (extendRun r x).started (emb j) t ↔ r.started j t := by
  unfold CoreRun.started
  rw [service_emb hidle]

theorem pending_src (k t : Nat) :
    (extendRun r x).pending (src k) t ↔ x.arrival k ≤ t ∧ t < x.arrival k + x.dur k := by
  unfold CoreRun.pending Schedule.completed_by
  rw [extendRun_release_src, service_src]
  simp only [CoreRun.schedule, extendRun_cost_src]
  omega

theorem held_emb (j : Job n) (t : Nat) :
    held (extend c x ℓ) (extendRun r x) (emb j) t = held c r j t := by
  simp [held]

theorem held_src (k t : Nat) : held (extend c x ℓ) (extendRun r x) (src k) t = ℓ := by
  simp [held]

theorem not_at_of_runs_emb {j : Job n} {t : Nat}
    (h : (extendRun r x).runs t = some (emb j)) : ¬ x.At t := fun hx => by
  rw [runs_some_of_at hx] at h
  exact emb_ne_src _ _ (Option.some.inj h).symm

theorem level_above (hbelow : ∀ j t, ℓ < held c r j t) (j : Job n) :
    ℓ < (c.task j.task).level :=
  Nat.lt_of_lt_of_le (hbelow j 0) (Nat.le_trans (held_le_threshold c r j 0) (c.threshold_le _))

end Facts

/-! ## The bridge -/

/-- **The extended run keeps every rule**: a run of the executor that may be
idle at `H` and at the handler's instants, and is idle at the latter, is a
run of the core extended with the source as a task above everything it
holds, idle at `H` only. -/
theorem extend_obeys {c : Core n} {r : CoreRun n} {U : Nat} {H : Nat → Prop} {x : Handler} {ℓ : Nat}
    (h : ObeysCutExcept c r U fun t => H t ∨ x.At t)
    (hidle : ∀ t, x.At t → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCutExcept (extend c x ℓ) (extendRun r x) U H where
  releases i hU := by
    induction i using Fin.lastCases with
    | last =>
      simp only [extend_task_last, extendRun, Fin.lastCases_last]
      exact ⟨x.apart, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    | cast m =>
      simp only [extend_task_cast, extendRun, Fin.lastCases_castSucc] at hU ⊢
      exact h.releases m hU
  in_order i k := by
    induction i using Fin.lastCases with
    | last =>
      simp only [extendRun, Fin.lastCases_last]
      have := x.apart k
      omega
    | cast m =>
      simp only [extendRun, Fin.lastCases_castSucc]
      exact h.in_order m k
  cost_le y := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simpa using h.cost_le j
    · simpa using x.dur_le_cost k
  only_pending y t hr := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact (pending_emb hidle j t).mpr (h.only_pending j t ((runs_emb_iff hidle j t).mp hr))
    · exact (pending_src k t).mpr ((runs_src_iff k t).mp hr)
  never_idle y t hp := by
    by_cases hx : x.At t
    · exact Or.inl (by rw [runs_some_of_at hx]; simp)
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rcases h.never_idle j t ((pending_emb hidle j t).mp hp) with hr | hH | hA
      · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hr
        exact Or.inl (by rw [(runs_emb_iff hidle z t).mpr hz]; simp)
      · exact Or.inr hH
      · exact absurd hA hx
    · exact absurd ⟨k, (pending_src k t).mp hp⟩ hx
  start y y' t hr hns hp := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · have hnx := not_at_of_runs_emb hr
      rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
      · simpa using h.start j j' t ((runs_emb_iff hidle j t).mp hr)
          (fun hs => hns ((started_emb hidle j t).mpr hs)) ((pending_emb hidle j' t).mp hp)
      · exact absurd ⟨k', (pending_src k' t).mp hp⟩ hnx
    · rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
      · have := level_above hbelow j'
        simp only [extend_task_emb, extend_task_src]
        omega
      · simp
  preempt y y' t hr hs hp := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · have hnx := not_at_of_runs_emb hr
      rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
      · rw [held_emb]
        simpa using h.preempt j j' t ((runs_emb_iff hidle j t).mp hr)
          ((started_emb hidle j t).mp hs) ((pending_emb hidle j' t).mp hp)
      · exact absurd ⟨k', (pending_src k' t).mp hp⟩ hnx
    · rw [held_src]
      rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
      · have := level_above hbelow j'
        simp only [extend_task_emb]
        omega
      · simp
  hold y y' t hr hne hs hp := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [held_emb]
      rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
      · simpa using h.hold j j' t ((runs_emb_iff hidle j' t).mp hr) (fun he => hne (by rw [he]))
          ((started_emb hidle j t).mp hs) ((pending_emb hidle j t).mp hp)
      · simpa using hbelow j t
    · have hk := (pending_src k t).mp hp
      have hrun := (runs_src_iff (r := r) k t).mpr hk
      rw [hr] at hrun
      exact absurd (Option.some.inj hrun).symm hne
  frozen hc y t hne := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp only [extendRun_elevated_emb]
      exact h.frozen hc j t fun hr => hne ((runs_emb_iff hidle j t).mpr hr)
    · simp
  sections y l u v hl hrun hcov := by
    rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [service_emb hidle, service_emb hidle]
      have hcrit : (extend c x ℓ).critical (emb j).task l = c.critical j.task l := by
        simp [extend, emb]
      rw [hcrit]
      refine h.sections j l u v (by simpa using hl)
        (fun t h₁ h₂ hr => by
          have := hrun t h₁ h₂ ((runs_emb_iff hidle j t).mpr hr)
          rwa [held_emb] at this)
        fun t h₁ h₂ => ?_
      rcases hcov t h₁ h₂ with ⟨p, hp, hlv⟩ | hH
      · rcases job_cases p with ⟨p', rfl⟩ | ⟨k', rfl⟩
        · exact Or.inl ⟨p', (pending_emb hidle p' t).mp hp, by simpa using hlv⟩
        · exact Or.inr (Or.inr ⟨k', (pending_src k' t).mp hp⟩)
      · exact Or.inr (Or.inl hH)
    · simp only [extend_task_src] at hl
      refine Nat.le_trans (service_le_of_not_runs fun w h₁ h₂ hr => ?_) (Nat.le_add_right _ _)
      have := hrun w h₁ h₂ hr
      rw [held_src] at this
      omega
  curve_work m I hI hm a Δ N := by
    induction m using Fin.lastCases with
    | last => simp [extend] at hI
    | cast m =>
      rw [windowWork_emb]
      exact h.curve_work m I (by simpa [extend] using hI) (by simpa using hm) a Δ N

/-- **One source**: a run of the executor that is idle exactly while the
handler runs is, extended, a run that keeps every rule. -/
theorem extend_obeysCut {c : Core n} {r : CoreRun n} {U : Nat} {x : Handler} {ℓ : Nat}
    (h : ObeysCutExcept c r U x.At) (hidle : ∀ t, x.At t → r.runs t = none)
    (hbelow : ∀ j t, ℓ < held c r j t) :
    ObeysCut (extend c x ℓ) (extendRun r x) U :=
  (extend_obeys (H := fun _ => False) (h.congr fun _ => ⟨Or.inr, fun h => h.elim False.elim id⟩) hidle hbelow).obeysCut

/-- **Rank order carries over**: each level of the core keeps its order, and
the source's level holds one job at a time. -/
theorem extend_in_rank_order {c : Core n} {r : CoreRun n} {x : Handler} {ℓ l : Nat}
    (hidle : ∀ t, x.At t → r.runs t = none) (hbelow : ∀ j t, ℓ < held c r j t)
    (ho : InRankOrder c r l) : InRankOrder (extend c x ℓ) (extendRun r x) l := by
  intro y y' t hr hns hp hl hl' ha
  rcases job_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
    · refine ho j j' t ((runs_emb_iff hidle j t).mp hr) (fun hs => hns ((started_emb hidle j t).mpr hs))
        ((pending_emb hidle j' t).mp hp) (by simpa using hl) (by simpa using hl') ?_
      unfold ahead at ha ⊢
      simp only [extend_task_emb] at ha
      refine ha.imp_right fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp_right fun ⟨h₃, h₄⟩ => ⟨?_, h₄⟩⟩
      have := congrArg Fin.val h₃
      exact Fin.ext (by simpa [emb] using this)
    · have := level_above hbelow j
      simp only [extend_task_emb, extend_task_src] at hl hl'
      omega
  · rcases job_cases y' with ⟨j', rfl⟩ | ⟨k', rfl⟩
    · have := level_above hbelow j'
      simp only [extend_task_emb, extend_task_src] at hl hl'
      omega
    · have hk := (runs_src_iff (r := r) k t).mp hr
      have hk' := (pending_src (r := r) k' t).mp hp
      obtain rfl := x.instance_unique hk hk'
      unfold ahead at ha
      simp [src] at ha

/-- **The task charge is the lost-supply charge**: the source's demand in the
extended core is stage 3's `C · ⌈Δ/T⌉`. -/
theorem demand_eq_loss (c : Core n) (x : Handler) (ℓ Δ : Nat) :
    demand (extend c x ℓ) (Fin.last n) Δ = x.lossSource.loss Δ := by
  rw [demand_of_none (by simp)]
  simp only [extend_task_last, eta, LossSource.loss, Handler.lossSource]
  rw [Nat.mul_comm, show Δ + 0 + (x.period - 1) = Δ + x.period - 1 by have := x.period_pos; omega]

/-! ## Not vacuous -/

namespace Example

open Rta.Example

/-- `Rta.Response`'s one-task run, its task on level 1. -/
def single1 : Core 1 where
  task _ := ⟨1, 0, 1, 1, 2, 0, none⟩
  period_pos := by decide
  threshold_le := by decide

/-- A handler at every odd instant, for one instant: the run's idle ones. -/
def tick2 : Handler where
  cost := 1
  period := 2
  arrival k := 2 * k + 1
  dur _ := 1
  period_pos := by decide
  apart k := by omega
  dur_le_cost _ := Nat.le_refl _
  dur_le_period _ := by decide

theorem tick2_at (t : Nat) : tick2.At t ↔ t % 2 = 1 := by
  constructor
  · rintro ⟨k, h₁, h₂⟩
    simp only [tick2] at h₁ h₂
    omega
  · intro h
    exact ⟨t / 2, by simp only [tick2]; omega, by simp only [tick2]; omega⟩

theorem run_obeys1 : ObeysCutExcept single1 run 1 tick2.At := by
  have h := run_obeys.cut 1
  refine ⟨fun i _ => ?_, h.in_order, h.cost_le, h.only_pending,
    fun j t hp => Or.inl (h.never_idle j t hp), ?_, ?_, ?_, h.frozen, ?_, ?_⟩
  · exact (run_obeys.cut 1).releases i (by simp [single])
  · intro j j' t _ _ _
    simp [single1]
  · intro j j' t _ _ _
    simp [single1, held, run]
  · intro j j' t hr hne _ hp
    have h₁ := run_index j' t hr
    have h₂ := run_pending j t hp
    rcases j with ⟨i, k⟩
    rcases j' with ⟨i', k'⟩
    obtain rfl : i = i' := Subsingleton.elim _ _
    simp only at h₁ h₂
    have : k = k' := by omega
    subst this
    exact absurd rfl hne
  · intro x l u v hl hr _
    simp only [single1] at hl
    refine Nat.le_trans (service_le_of_not_runs fun w h₁ h₂ hw => ?_) (Nat.le_add_right _ _)
    have := hr w h₁ h₂ hw
    simp [held, run, single1] at this
    omega
  · exact curve_work_none_cut fun _ => rfl

/-- **The bridge applies**: the run extended with the handler as a task on
level 0 keeps every rule. -/
example : ObeysCut (extend single1 tick2 0) (extendRun run tick2) 1 :=
  extend_obeysCut run_obeys1
    (fun t ht => by
      have := (tick2_at t).mp ht
      simp only [run]
      split <;> first | omega | rfl)
    fun j t => by simp [held, run, single1]

end Example

end RlmProofs.Rta.Supply
