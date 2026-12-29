import RlmProofs.Twca.MissKey
import RlmProofs.Check.Response
import RlmProofs.Monitor.Supervised

/-!
# From a core's run to a trace

The response-time analysis speaks of a `CoreRun`: jobs, releases, the CPU's
schedule. The contract's keys speak of a `Trace`: activations and emits.
This file maps one to the other and carries a bound across.

**The map** (`traceOf r b`): each task `i` of the core is a node path
(`Binding`): node `b.node i`, path `b.path i`, outputs `b.outs i`. Job
`⟨i, k⟩` is activation `k` of that path:
* `release(N, P, k)` at the job's release;
* `emit(N, P, k, E, m)` on each output `E`, at the first instant at or after
  the release by which the job is done (`EmitsAt`). A job that is never done
  emits nothing.

This is the reading for a path whose response ends with its job
(`r_ends: "job"`); a tail that ends with the callback (`r_ends: "callback"`)
is not covered.

**What it carries:**
* `pathLatency_of_completed`: a response bound from the release on the run
  is `Keys.PathLatency` on the trace, and `pathLatency_of_answer` gives it
  from a `bounded` answer of the checker on every run obeying its rules;
* `actMissed_iff`, `actJudged_iff`, `judged_prefix`: on the trace an
  activation misses `L` exactly when its job is not done `L` after its
  release, and the judged activations are a prefix. They discharge the
  agreement premises of `Twca.miss_of_dmm` (`miss_of_fp_run`) and of
  `Monitor.JobsOf` (`jobsOf_run`).
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta

variable {n : Nat}

/-- Each task of the core as a node path. -/
structure Binding (n : Nat) where
  node : Fin n → NodeName
  path : Fin n → PathName
  outs : Fin n → List EndpointName
  msg : Fin n → Nat → EndpointName → MsgId

/-- No two tasks are the same path. -/
def Binding.Injective (b : Binding n) : Prop :=
  ∀ i i', b.node i = b.node i' → b.path i = b.path i' → i = i'

/-- Job `j` emits at `t`: the first instant at or after its release by which
it is done. -/
def EmitsAt (r : CoreRun n) (j : Job n) (t : Nat) : Prop :=
  r.release j.task j.index ≤ t ∧ r.schedule.completed_by j t ∧
    ∀ u, r.release j.task j.index ≤ u → u < t → ¬ r.schedule.completed_by j u

/-- **The trace of a run.** -/
def traceOf (r : CoreRun n) (b : Binding n) : Trace := fun te =>
  match te.ev with
  | .release N P k => ∃ i, b.node i = N ∧ b.path i = P ∧ te.t = r.release i k
  | .emit N P k E m => ∃ i, b.node i = N ∧ b.path i = P ∧ E ∈ b.outs i ∧ m = b.msg i k E ∧
      EmitsAt r ⟨i, k⟩ te.t
  | _ => False

theorem has_release {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n} {k t : Nat} :
    (traceOf r b).Has (.release (b.node i) (b.path i) k) t ↔ t = r.release i k := by
  constructor
  · rintro ⟨i', h₁, h₂, rfl⟩
    rw [hb i' i h₁ h₂]
  · rintro rfl
    exact ⟨i, rfl, rfl, rfl⟩

theorem has_emit {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n} {k : Nat}
    {E : EndpointName} {m : MsgId} {t : Nat} :
    (traceOf r b).Has (.emit (b.node i) (b.path i) k E m) t ↔
      E ∈ b.outs i ∧ m = b.msg i k E ∧ EmitsAt r ⟨i, k⟩ t := by
  constructor
  · rintro ⟨i', h₁, h₂, h₃⟩
    rw [hb i' i h₁ h₂] at h₃
    exact h₃
  · intro h
    exact ⟨i, rfl, rfl, h⟩

/-- A job done by `u`, at or after its release, emits at some `t ≤ u`. -/
theorem emitsAt_of_completed {r : CoreRun n} {j : Job n} {u : Nat}
    (hu : r.release j.task j.index ≤ u) (hc : r.schedule.completed_by j u) :
    ∃ t, EmitsAt r j t ∧ t ≤ u := by
  classical
  let a := r.release j.task j.index
  obtain ⟨x, hxu, ⟨hax, hx⟩, hmin⟩ := Monitor.exists_least
    (fun x => a ≤ x ∧ r.schedule.completed_by j x) u ⟨u, Nat.le_refl _, hu, hc⟩
  exact ⟨x, ⟨hax, hx, fun v hv hvx hcv => hmin v hvx ⟨hv, hcv⟩⟩, hxu⟩

/-- An emit means the job is done by then. -/
theorem EmitsAt.completed {r : CoreRun n} {j : Job n} {t : Nat} (h : EmitsAt r j t) {u : Nat}
    (hu : t ≤ u) : r.schedule.completed_by j u :=
  Schedule.completed_mono hu h.2.1

/-! ## A response bound is a path latency -/

/-- **A response bound from the release is `PathLatency` on the trace.** -/
theorem pathLatency_of_completed {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n}
    {R : Nat} (hR : ∀ k, r.schedule.completed_by ⟨i, k⟩ (r.release i k + R)) (h : Nat) :
    PathLatency (traceOf r b) (b.node i) (b.path i) (b.outs i) R h := by
  intro a t₀ ht₀ _ E hE
  rw [has_release hb] at ht₀
  subst ht₀
  obtain ⟨t, he, ht⟩ := emitsAt_of_completed (j := ⟨i, a⟩) (Nat.le_add_right _ _) (hR a)
  exact ⟨b.msg i a E, t, (has_emit hb).mpr ⟨hE, rfl, he⟩, he.1, ht⟩

/-- **From the checker**: a `bounded` answer from the actual release gives
`PathLatency` on the trace of every run that obeys the checker's rules. -/
theorem pathLatency_of_answer {f : Check.CoreFacts n} {i : Fin n} {w : Check.Found} {R : Nat}
    (ha : Check.answer f i w .actual R = .bounded) {b : Binding n} (hb : b.Injective) :
    ∃ c : Core n, c.task = f.task ∧ ∀ r, Check.Runs f c r → ∀ h,
      PathLatency (traceOf r b) (b.node i) (b.path i) (b.outs i) R h := by
  obtain ⟨c, hc, hall⟩ := Check.answer_sound ha
  exact ⟨c, hc, fun r hr h => pathLatency_of_completed hb (hall r hr) h⟩

/-! ## Misses on the trace are misses on the run -/

theorem actJudged_iff {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n} {L h a : Nat} :
    ActJudged (traceOf r b) (b.node i) (b.path i) L h a ↔ r.release i a + L ≤ h := by
  constructor
  · rintro ⟨t, ht, hh⟩
    rw [has_release hb] at ht
    subst ht; exact hh
  · intro hh
    exact ⟨_, (has_release hb).mpr rfl, hh⟩

/-- **An activation misses exactly when its job is not done `L` after its
release**, once judged and with some output. -/
theorem actMissed_iff {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n}
    (hout : b.outs i ≠ []) {L h a : Nat} :
    ActMissed (traceOf r b) (b.node i) (b.path i) (b.outs i) L h a ↔
      r.release i a + L ≤ h ∧ ¬ r.schedule.completed_by ⟨i, a⟩ (r.release i a + L) := by
  constructor
  · rintro ⟨t₀, ht₀, hh, E, hE, hno⟩
    rw [has_release hb] at ht₀
    subst ht₀
    refine ⟨hh, fun hc => ?_⟩
    obtain ⟨t, he, ht⟩ := emitsAt_of_completed (j := ⟨i, a⟩) (Nat.le_add_right _ _) hc
    exact hno (b.msg i a E) t ((has_emit hb).mpr ⟨hE, rfl, he⟩) ⟨he.1, ht⟩
  · rintro ⟨hh, hnc⟩
    obtain ⟨E, hE⟩ := List.exists_mem_of_ne_nil _ hout
    refine ⟨_, (has_release hb).mpr rfl, hh, E, hE, fun m t he ⟨_, ht⟩ => ?_⟩
    obtain ⟨_, _, he'⟩ := (has_emit hb).mp he
    exact hnc (he'.completed ht)

/-- **The judged activations are a prefix**, when releases are in order and
each job's index is at most its release. -/
theorem judged_prefix {r : CoreRun n} {i : Fin n} {L h : Nat}
    (hmono : ∀ k, r.release i k ≤ r.release i (k + 1)) (hidx : ∀ k, k ≤ r.release i k) :
    ∃ n₀, ∀ a, r.release i a + L ≤ h ↔ a < n₀ := by
  classical
  obtain ⟨n₀, _, hn₀, hmin⟩ := Monitor.exists_least (fun a => ¬ r.release i a + L ≤ h) (h + 1)
    ⟨h + 1, Nat.le_refl _, by have := hidx (h + 1); omega⟩
  refine ⟨n₀, fun a => ⟨fun ha => ?_, fun ha => Classical.byContradiction fun hn => hmin a ha hn⟩⟩
  apply Classical.byContradiction
  intro hge
  have : r.release i n₀ ≤ r.release i a := Twca.win_mono_le hmono (by omega)
  exact hn₀ (by omega)

/-! ## The agreement premises, discharged -/

/-- **TWCA on a fixed-priority level gives `miss` on the run's trace**, with
no agreement premise: `Twca.miss_of_fp`'s are discharged here. -/
theorem miss_of_fp_run {cr : Core n} {r : CoreRun n} {i : Fin n}
    (hO : ObeysCut cr r (cr.task i).level) (ho : InRankOrder cr r (cr.task i).level)
    {over : Fin n → Bool} {D Lmax : Nat} (hE : Twca.WindowsEnd cr r i Lmax)
    (hover : ∀ m, over m = true → (cr.task m).level ≤ (cr.task i).level) {Ω : Nat → Nat → Nat}
    (hΩ : ∀ w K j, 0 < K → j < n →
      Twca.sumUp (fun v => Twca.comb cr r over i Lmax v j) (Twca.win cr r i w)
        (Twca.win cr r i (w + K - 1) + 1 - Twca.win cr r i w) ≤ Ω j K)
    {y : Nat → Nat} {s : Nat} (hD : Twca.DualCert (Twca.UnschedO cr over i D) n y s)
    {b : Binding n} (hb : b.Injective) (hout : b.outs i ≠ []) {h mx K c : Nat}
    (hmx : eta (cr.task i).period (cr.task i).jitter Lmax *
      (Twca.sumUp (fun j => y j * Ω j K) 0 n / s) ≤ mx)
    (hc : eta (cr.task i).period (cr.task i).jitter Lmax *
      (Twca.sumUp (fun j => y j * Ω j (c + 1)) 0 n / s) ≤ c) :
    Miss (traceOf r b) (b.node i) (b.path i) (b.outs i) D mx K c h := by
  obtain ⟨n₀, hn₀⟩ := judged_prefix (L := D) (h := h) (hO.in_order i)
    (index_le_release hO i (Nat.le_refl _))
  refine Twca.miss_of_fp hO ho hE hover hΩ hD (n₀ := n₀)
    (fun a => (actJudged_iff hb).trans (hn₀ a)) (fun a ha => ?_) hmx hc
  rw [actMissed_iff hb hout]
  simp only [Twca.missO, decide_eq_true_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨(hn₀ a).mpr ha, h'⟩⟩

/-- **`Monitor.JobsOf` on the run's trace**: jobs carrying their release and
their emit instant, for every judged activation, are the path's
activations. -/
theorem jobsOf_run {r : CoreRun n} {b : Binding n} (hb : b.Injective) {i : Fin n}
    (hout : b.outs i ≠ []) {L h n₀ : Nat} (hn₀ : ∀ a, r.release i a + L ≤ h ↔ a < n₀)
    {jobs : Nat → Monitor.Job} (hrel : ∀ a, a < n₀ → (jobs a).release = r.release i a)
    (hfin : ∀ a, a < n₀ → EmitsAt r ⟨i, a⟩ (jobs a).finish) :
    Monitor.JobsOf (traceOf r b) (b.node i) (b.path i) (b.outs i) L h jobs n₀ where
  judged a := (actJudged_iff hb).trans (hn₀ a)
  agree a ha := by
    rw [actMissed_iff hb hout]
    have he := hfin a ha
    have hr := hrel a ha
    have h₁ : r.release i a ≤ (jobs a).finish := he.1
    simp only [Monitor.Job.misses, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hnc⟩
      apply Classical.byContradiction
      intro hle
      exact hnc (he.completed (by omega))
    · intro hlt
      refine ⟨(hn₀ a).mpr ha, fun hc => ?_⟩
      have := he.2.2 (r.release i a + L) (Nat.le_add_right _ _) (by omega)
      exact this hc

/-! ## A run carried across -/

namespace Example

/-- `Rta.Response`'s one-task run, as path `"p"` of node `"n"` with output
`"o"`. -/
def bind : Binding 1 := ⟨fun _ => "n", fun _ => "p", fun _ => ["o"], fun _ _ _ => 0⟩

theorem bind_injective : bind.Injective := fun i i' _ _ => Subsingleton.elim i i'

/-- **Not vacuous**: each job is done one instant after its release, so the
path's latency of 1 holds on the run's trace. -/
example (h : Nat) : PathLatency (traceOf Rta.Example.run bind) "n" "p" ["o"] 1 h := by
  have hR : ∀ k, Rta.Example.run.schedule.completed_by ⟨0, k⟩ (Rta.Example.run.release 0 k + 1) := by
    intro k
    show Rta.Example.run.cost ⟨0, k⟩ ≤ _
    rw [Rta.Example.run_service]
    simp [Rta.Example.run]
  exact pathLatency_of_completed (i := 0) bind_injective hR h

end Example

end RlmProofs.Link
