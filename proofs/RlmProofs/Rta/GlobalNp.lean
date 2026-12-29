import RlmProofs.Rta.GlobalIrqMoves

/-!
# Non-preemptible sections and spin locks on a global-FP cluster (#151, scope note v1.5)

A job running inside a **non-preemptible section** (preempt-off, IRQ-off outside
a handler, a raw spin lock held, or spun for) keeps its CPU until the section
ends. Under eager preemption that is the one thing a more urgent waiting job may
not preempt. So `ObeysNp` narrows the lag rule: a CPU that runs a less urgent job
**in** a section is not slack. And it adds the section rule, `np_block`, in the
same instant form as the lag rule: if `j` waits, no CPU is slack, and some CPU
runs a less urgent job in a section, then the instant lies within `B_k` after an
**anchor** of `j`. `B_k` is the longest section of a task less urgent than `k`,
a spin included (the decoder's `max(np, max over requests of (m − 1)·L + L)`).

**The anchors** are the events of `j` (`LagEvent`: a release or completion of a
job at least as urgent, `j`'s own release among them), and, unless the cluster
states `hold_resumes_on_event`, the instants at which `j` is held (`holds`).

**Why a global-FP kernel with eager preemption meets `np_block`** (the
realizer's argument, not a Lean proof; the model has no dispatcher):
- a section ends within `B` of its start, and a less urgent job enters one only
  while it runs;
- while `j` waits, a less urgent job is dispatched only onto a slack CPU, which
  the lag rule confines to within `Δ` of an event of `j`, a lag window, or onto
  a CPU freed while `j` is held;
- `j` starts to wait only at its release, or when a job at least as urgent takes
  its CPU, which is a dispatch at an event of `j`; or when its hold ends and
  another job has taken its CPU meanwhile.

So a blocked instant lies within `B_k` of the start of a waiting interval of
`j`, that is of an event of `j` or of the end of one of `j`'s hold stretches.
With `hold_resumes_on_event` the realizer states that after a hold `j` resumes
on its home CPU unless a job at least as urgent takes it at an event, and the
hold anchors go. On Linux SCHED_FIFO an interrupt exit reschedules only on
`need_resched`, set only by a wakeup or by push and pull at scheduling events;
SCHED_RR is excluded, since timeslice expiry reschedules with no event. On
Zephyr an ISR exit reschedules only if the ISR readied a thread.

**The charge.** The narrowed rule implies `ObeysIrqBy` with the held escape
widened by the anchored instants (`ObeysNp.toBy`), so the argument of
`global_irq_by_d_sound` applies with a held charge of
`H_k + B_k · (E_k + [holds] · H_k)`. Here `H_k` bounds `j`'s held instants and
so its hold stretches, and `E_k = lagEvents τ B_k k R` counts the event
instants (`lag_cover` at `Δ = B_k`). It is charged undivided, like `H`: at a
blocked instant `j` waits while CPUs run sections, which is no interference
the `/m` divides. `global_np_sound`. With every `B_k = 0` the charge is `H_k`.

**Spin locks** (FIFO, non-preemptive, non-nested) enter only through the facts:
a job's cost includes its spinning, `C' = C + Σ_requests (m − 1)·L`, and a less
urgent task's longest section includes a spin and its hold. Both are the
decoder's; the proof takes them as given.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask}

/-- **Some CPU is slack for `j` at `t`**, sections counted: idle, or running a
less urgent job outside a section, and not in a handler. -/
def TrulySlack {ns : Nat} (τ : Fin n → GTask) (g : IRun n m ns) (np : Job n → Nat → Bool) (j : Job n)
    (t : Nat) : Prop :=
  ∃ c, g.irq t c = none ∧
    (g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ (τ j.task).prio < (τ j'.task).prio ∧ np j' t = false)

/-- **Some CPU runs a less urgent job inside a section** at `t`. -/
def InSection {ns : Nat} (τ : Fin n → GTask) (g : IRun n m ns) (np : Job n → Nat → Bool) (j : Job n)
    (t : Nat) : Prop :=
  ∃ c, g.irq t c = none ∧ ∃ j', g.runs t c = some j' ∧ (τ j.task).prio < (τ j'.task).prio ∧ np j' t = true

/-- **`t` lies within `B_k` after an anchor of `j`**: an event of `j`, or, with
`holds`, an instant of its window at which it is held. -/
def NpAnchored {ns : Nat} (τ : Fin n → GTask) (g : IRun n m ns) (held : Job n → Nat → Bool)
    (B : Fin n → Nat) (holds : Bool) (j : Job n) (t : Nat) : Prop :=
  (∃ e, e ≤ t ∧ t < e + B j.task ∧ LagEvent τ g.toGRun j e) ∨
    (holds = true ∧ ∃ a, g.release j.task j.index ≤ a ∧ a ≤ t ∧ t < a + B j.task ∧ held j a = true)

/-- **The rule with sections** (scope note v1.5). `ObeysIrqBy`'s fields, the lag
rule asked only of a CPU slack with sections counted, and `np_block`. -/
structure ObeysNp (Δ : Nat) (τ : Fin n → GTask) (srcs : List IrqSrc) (g : IRun n m srcs.length)
    (held : Job n → Nat → Bool) (np : Job n → Nat → Bool) (B : Fin n → Nat) (holds : Bool) : Prop
    extends Basic τ g.toGRun where
  handler_free : ∀ t c s, g.irq t c = some s → g.runs t c = none
  nonreentrant : ∀ t c c' s, g.irq t c = some s → g.irq t c' = some s → c = c'
  src_releases : ∀ s, Releases srcs[s].period srcs[s].jitter (g.srcNominal s) (g.srcRelease s)
  src_live : ∀ s t, g.active s t = true →
    g.srcRelease s (g.srcOwn s t) ≤ t ∧ t < g.srcRelease s (g.srcOwn s t) + srcs[s].resp
  src_cost : ∀ s k M, countTo (fun t => g.active s t && decide (g.srcOwn s t = k)) M ≤ srcs[s].cost
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    TrulySlack τ g np j t → (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ held j t = true
  np_block : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    ¬ TrulySlack τ g np j t → InSection τ g np j t → NpAnchored τ g held B holds j t ∨ held j t = true

open Classical in
/-- The held escape widened by the anchored instants. -/
noncomputable def heldNp {ns : Nat} (τ : Fin n → GTask) (g : IRun n m ns) (held : Job n → Nat → Bool)
    (B : Fin n → Nat) (holds : Bool) (j : Job n) (t : Nat) : Bool :=
  held j t || decide (NpAnchored τ g held B holds j t)

/-- **The rule with sections keeps `ObeysIrqBy`, its held escape widened.** -/
theorem ObeysNp.toBy {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds}
    (h : ObeysNp Δ τ srcs g held np B holds) : ObeysIrqBy Δ τ srcs g (heldNp τ g held B holds) where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff hslack := by
    by_cases ht : TrulySlack τ g np j t
    · exact (h.lag t j hr hs hoff ht).imp_right fun hh => by simp [heldNp, hh]
    · obtain ⟨c, hirq, hc⟩ := hslack
      have hsec : InSection τ g np j t := by
        rcases hc with hn | ⟨j', hr', hp⟩
        · exact absurd ⟨c, hirq, Or.inl hn⟩ ht
        · cases hnp : np j' t
          · exact absurd ⟨c, hirq, Or.inr ⟨j', hr', hp, hnp⟩⟩ ht
          · exact ⟨c, hirq, j', hr', hp, hnp⟩
      refine Or.inr ?_
      rcases h.np_block t j hr hs hoff ht hsec with ha | hh
      · simp [heldNp, ha]
      · simp [heldNp, hh]

/-- **The same run with every instant held**: the source facts alone. -/
theorem ObeysNp.loose {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds}
    (h : ObeysNp Δ τ srcs g held np B holds) : ObeysIrqBy Δ τ srcs g fun _ _ => true where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag _ _ _ _ _ _ := Or.inr rfl

/-- **`held_le` from the source facts alone.** -/
theorem held_le_by {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held : Job n → Nat → Bool}
    (h : ObeysIrqBy Δ τ srcs g held) (hok : srcs.all IrqSrc.ok = true) (a L : Nat) :
    cnt g.inHandler a L ≤ heldCharge srcs L := by
  have hcov := cnt_cover (List.finRange srcs.length) (fun s => g.active s) (p := g.inHandler) (a := a) L
    fun e _ hp => by
      obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hp
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨s, List.mem_finRange s, List.any_eq_true.mpr ⟨c, List.mem_finRange c, by simp [hs]⟩⟩
  have hw : ∀ s ∈ List.finRange srcs.length, cnt (g.active s) a L ≤ srcs[s].U L := fun s _ => by
    obtain ⟨hT, hCT, hCR⟩ := ok_src hok s
    exact within_of_jobs (h.src_releases s) hT hCT hCR (h.src_live s) (h.src_cost s) a L
  exact Nat.le_trans hcov (Nat.le_trans (sum_le_mem hw) (Nat.le_of_eq (sum_finRange_getElem' srcs fun x => x.U L)))

/-- **`held_by_le` on a run with sections.** -/
theorem held_by_le_np {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {np B holds}
    {home : Job n → Nat → Option (Fin m)} (h : ObeysNp Δ τ srcs g (g.heldOn home) np B holds)
    (hok : srcs.all IrqSrc.ok = true) {aff : Fin srcs.length → List (Fin m)} (haff : AffOk g aff)
    {j : Job n} {a L M : Nat} (hv : Visits home j a L M) :
    cnt (g.heldOn home j) a L ≤ heldChargeBy srcs aff M L :=
  Nat.le_min.mpr ⟨Nat.le_trans (cnt_mono L fun _ _ hq => heldOn_inHandler g home hq)
      (held_le_by h.loose hok a L),
    held_on_le h.loose hok haff hv⟩

/-- And with no migration bound. -/
theorem held_le_np {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {np B holds}
    {home : Job n → Nat → Option (Fin m)} (h : ObeysNp Δ τ srcs g (g.heldOn home) np B holds)
    (hok : srcs.all IrqSrc.ok = true) (j : Job n) (a L : Nat) :
    cnt (g.heldOn home j) a L ≤ heldCharge srcs L :=
  Nat.le_trans (cnt_mono L fun _ _ hq => heldOn_inHandler g home hq) (held_le_by h.loose hok a L)

/-- **A run with no sections keeps the rule with sections**, whatever the
blocking and anchors. -/
theorem ObeysIrqBy.noSections {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length}
    {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held) (B : Fin n → Nat) (holds : Bool) :
    ObeysNp Δ τ srcs g held (fun _ _ => false) B holds where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff := fun ⟨c, hirq, hc⟩ =>
    h.lag t j hr hs hoff ⟨c, hirq, hc.imp_right fun ⟨j', hr', hp, _⟩ => ⟨j', hr', hp⟩⟩
  np_block _ _ _ _ _ _ := fun ⟨_, _, _, _, _, hnp⟩ => absurd hnp (by simp)

/-! ## Counting the anchored instants -/

/-- **Instants each within `B` after a held instant of the window are at most
`B` times the held instants.** -/
theorem near_holds {held : Nat → Bool} {P : Nat → Bool} {r L B : Nat}
    (hP : ∀ e < L, P (r + e) = true → ∃ a, r ≤ a ∧ a ≤ r + e ∧ r + e < a + B ∧ held a = true) :
    cnt P r L ≤ B * cnt held r L := by
  let Q : Nat → Nat → Bool := fun q t => held (r + q) && decide (r + q ≤ t ∧ t < r + q + B)
  have hcov := cnt_cover (List.range L) Q (p := P) (a := r) L fun e he hp => by
    obtain ⟨a, h1, h2, h3, h4⟩ := hP e he hp
    refine ⟨a - r, List.mem_range.mpr (by omega), ?_⟩
    simp only [Q, Bool.and_eq_true, decide_eq_true_eq, show r + (a - r) = a by omega]
    exact ⟨h4, by omega, by omega⟩
  refine Nat.le_trans hcov ?_
  have hq : ∀ q, cnt (Q q) r L ≤ if held (r + q) then B else 0 := by
    intro q
    cases hk : held (r + q)
    · refine Nat.le_of_eq (cnt_none L fun e _ => ?_)
      simp [Q, hk]
    · have := cnt_le_inside (p := Q q) (a := r) (lo := r + q) (hi := r + q + B) L fun e _ hp => by
        simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2
      simp only [↓reduceIte]
      omega
  refine Nat.le_trans (sum_le (List.range L) hq) ?_
  rw [sum_range_const, Nat.mul_comm]
  exact Nat.le_refl _

/-- **A job's widened held instants are at most `H + B · (E + [holds] · H)`.** -/
theorem heldNp_le {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds}
    (h : ObeysNp Δ τ srcs g held np B holds) {claimed : Fin n → Bool} {R : Fin n → Nat}
    (hs : Shape τ claimed R)
    (hcl : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true) {k : Fin n}
    (hk : claimed k = true) (idx : Nat) (hd : DoneBefore g.toGRun claimed R (g.release k idx + R k))
    {H : Nat} (hH : cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ H) :
    cnt (heldNp τ g held B holds ⟨k, idx⟩) (g.release k idx) (R k) ≤
      H + B k * (lagEvents τ (B k) k (R k) + if holds then H else 0) := by
  classical
  generalize hr : g.release k idx = r at hd hH
  let EV : Nat → Bool := fun t => decide (∃ e, e ≤ t ∧ t < e + B k ∧ LagEvent τ g.toGRun ⟨k, idx⟩ e)
  let HO : Nat → Bool := fun t =>
    holds && decide (∃ a, r ≤ a ∧ a ≤ t ∧ t < a + B k ∧ held ⟨k, idx⟩ a = true)
  have hsplit : cnt (heldNp τ g held B holds ⟨k, idx⟩) r (R k) ≤
      cnt (held ⟨k, idx⟩) r (R k) + (cnt EV r (R k) + cnt HO r (R k)) := by
    refine Nat.le_trans (cnt_mono (q := fun t => held ⟨k, idx⟩ t || (EV t || HO t)) (R k) fun e _ hq => ?_) ?_
    · simp only [heldNp, Bool.or_eq_true] at hq
      simp only [EV, HO, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hq with hq | hq
      · exact Or.inl hq
      have hq : NpAnchored τ g held B holds ⟨k, idx⟩ (r + e) := of_decide_eq_true hq
      rcases hq with hq | ⟨hh, a, ha⟩
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr ⟨hh, a, by rw [← hr]; exact ha.1, ha.2⟩)
    · exact Nat.le_trans (cnt_or _ _ _ _) (Nat.add_le_add_left (cnt_or _ _ _ _) _)
  have hev : cnt EV r (R k) ≤ B k * lagEvents τ (B k) k (R k) :=
    lag_cover (Δ := B k) h.toBasic hs hcl hk idx hd fun e _ hq => by
      simp only [EV, decide_eq_true_eq] at hq; exact hq
  have hho : cnt HO r (R k) ≤ B k * (if holds then H else 0) := by
    cases holds
    · simp only [HO, Bool.false_and]
      rw [cnt_none (R k) fun _ _ => rfl]
      exact Nat.zero_le _
    · simp only [↓reduceIte]
      refine Nat.le_trans (near_holds (held := held ⟨k, idx⟩) (B := B k) fun e _ hq => ?_)
        (Nat.mul_le_mul_left _ hH)
      simp only [HO, Bool.true_and, decide_eq_true_eq] at hq
      exact hq
  rw [Nat.mul_add]
  omega

/-- **Bertogna and Cirinei on `m` CPUs with interrupt sources and
non-preemptible sections** (scope note v1.5). On a run that keeps the rule with
sections, every job of a claimed task is done within its claim of its release,
each claim charged `H_k + B_k · (E_k + [holds] · H_k)` where `H_k` bounds the
held instants. -/
theorem global_np_sound {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds}
    (h : ObeysNp Δ τ srcs g held np B holds) {claimed : Fin n → Bool} {R : Fin n → Nat} {Hb : Fin n → Nat}
    (hc : ClaimsIrqBy Δ τ m srcs (fun k => Hb k + B k * (lagEvents τ (B k) k (R k) + if holds then Hb k else 0))
      claimed R)
    (hH : ∀ k, claimed k = true → ∀ idx, DoneBefore g.toGRun claimed R (g.release k idx + R k) →
      cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hb k)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) :=
  global_irq_by_d_sound h.toBy hc (fun k hk idx hd =>
    heldNp_le h hc.shape hc.closed hk idx hd (hH k hk idx hd)) hk idx

end RlmProofs.Rta.Global
