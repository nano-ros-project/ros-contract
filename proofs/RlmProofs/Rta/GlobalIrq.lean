import RlmProofs.Rta.GlobalLag

/-!
# Interrupt time on a global-FP cluster (#151, scope note v1.2)

A CPU in an interrupt handler runs no thread. This file charges that time to
the cluster's claims, per interrupt **source**: one IRQ line, or one per-CPU
source such as a CPU's local timer tick.

**The run** ([`IRun`]): a `GRun` plus, at each instant and CPU, the source
whose handler the CPU is in, if any. A source's handler occupancy comes in
jobs: job `k` of source `s` is released at `srcRelease s k`, the releases keep
`Releases T J`, and every instant the handler occupies belongs to one job
that runs only in `[release, release + R_s)` and for at most `C_s` instants.

**The rules** ([`ObeysIrq`]), each a hypothesis a realizer meets:
* `Basic`, as for every global run;
* a CPU in a handler runs no thread, and a source is in at most one CPU's
  handler at a time (non-reentrant, as a Linux genirq line or a Zephyr ISR);
* the lag rule of `ObeysLag`, where a CPU in a handler is never slack, plus
  one more escape: a released, unfinished job may also wait while some CPU is
  in a handler. That is what kernels do: an interrupted thread stays on its
  CPU, and no push or pull moves it for an interrupt.

**The charge, in a job of `k`'s window of length `R`:**
* **held instants**, some CPU in a handler: at most
  `H = Σ_s U_s(R)` with `U_s(L) = within(C_s, T_s, R_s + J_s, L)`,
  Bertogna and Cirinei's bound for the source (`src_work`). It is charged
  undivided, since `j` itself waits;
* **lag instants**: at most `Δ · E_k(R)`, as in `GlobalLag.lean`;
* **full instants**, every CPU in a handler or running work at least as
  urgent: each CPU maps to a task or, if it is in a handler, to a source,
  injectively. So each source is one more interferer in the capped sum.

The test ([`claimTestIrq`]), with `B = R − C − Δ·E − H + 1`:

  `C + Δ·E + H + ⌊(Σ_i min(W_i(R), B) + Σ_s min(U_s(R), B)) / m⌋ ≤ R`,
  with `C + Δ·E + H ≤ R`.

With no sources it is `claimTestLag` exactly ([`claimTestIrq_nil`]), and a
run that keeps `ObeysLag` keeps `ObeysIrq` with no sources
([`obeysIrq_nil`]).

**Not here:** non-preemptible sections; tightening `H` (a held job does not
migrate, so one CPU's sources would do); deriving `R_s` for nested
interrupts; a stated `U_s` curve in place of cost and arrivals.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

/-! ## Sources -/

/-- An interrupt source: the handler's cost (entry and exit and the softirq
work run at its exit included), its minimum inter-arrival time and jitter,
and its response bound counted from its actual release. -/
structure IrqSrc where
  cost : Nat
  period : Nat
  jitter : Nat
  resp : Nat
  deriving Repr, DecidableEq

/-- What a source occupies in any window of length `L`. -/
def IrqSrc.U (x : IrqSrc) (L : Nat) : Nat := within x.cost x.period (x.resp + x.jitter) L

/-- A source the bound applies to. -/
def IrqSrc.ok (x : IrqSrc) : Bool := decide (0 < x.period ∧ x.cost ≤ x.period ∧ x.cost ≤ x.resp)

/-- The held charge: every source, undivided. -/
def heldCharge (srcs : List IrqSrc) (R : Nat) : Nat := (srcs.map fun x => x.U R).sum

/-- A run of a cluster of `m` CPUs with `ns` interrupt sources. -/
structure IRun (n m ns : Nat) extends GRun n m where
  /-- The source whose handler CPU `c` is in at `t`, if any. -/
  irq : Nat → Fin m → Option (Fin ns)
  srcNominal : Fin ns → Nat → Nat
  srcRelease : Fin ns → Nat → Nat
  /-- The job of source `s` its handler runs at `t`. -/
  srcOwn : Fin ns → Nat → Nat

variable {n m : Nat} {τ : Fin n → GTask}

/-- Some CPU is in source `s`'s handler at `t`. -/
def IRun.active {ns : Nat} (g : IRun n m ns) (s : Fin ns) (t : Nat) : Bool :=
  (List.finRange m).any fun c => decide (g.irq t c = some s)

/-- Some CPU is in a handler at `t`. -/
def IRun.inHandler {ns : Nat} (g : IRun n m ns) (t : Nat) : Bool :=
  (List.finRange m).any fun c => (g.irq t c).isSome

/-- **The rules of global fixed priority with dispatch lag `Δ` and interrupt
sources `srcs`.** -/
structure ObeysIrq (Δ : Nat) (τ : Fin n → GTask) (srcs : List IrqSrc) (g : IRun n m srcs.length) : Prop
    extends Basic τ g.toGRun where
  handler_free : ∀ t c s, g.irq t c = some s → g.runs t c = none
  nonreentrant : ∀ t c c' s, g.irq t c = some s → g.irq t c' = some s → c = c'
  src_releases : ∀ s, Releases srcs[s].period srcs[s].jitter (g.srcNominal s) (g.srcRelease s)
  src_live : ∀ s t, g.active s t = true →
    g.srcRelease s (g.srcOwn s t) ≤ t ∧ t < g.srcRelease s (g.srcOwn s t) + srcs[s].resp
  src_cost : ∀ s k M, countTo (fun t => g.active s t && decide (g.srcOwn s t = k)) M ≤ srcs[s].cost
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    (∃ c, g.irq t c = none ∧
      (g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ (τ j.task).prio < (τ j'.task).prio)) →
    (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ g.inHandler t = true

/-- **With no sources, the lag rule is the whole rule.** -/
theorem obeysIrq_nil {Δ : Nat} {g : IRun n m ([] : List IrqSrc).length} (h : ObeysLag Δ τ g.toGRun) :
    ObeysIrq Δ τ [] g where
  toBasic := h.toBasic
  handler_free _ _ s := s.elim0
  nonreentrant _ _ _ s := s.elim0
  src_releases s := s.elim0
  src_live s := s.elim0
  src_cost s := s.elim0
  lag t j hr hs hoff := fun ⟨c, _, hc⟩ => Or.inl (h.lag t j hr hs hoff ⟨c, hc⟩)

/-! ## The test -/

/-- The test of one claim under dispatch lag `Δ` and sources `srcs`. -/
def claimTestIrq (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (srcs : List IrqSrc) (R : Fin n → Nat)
    (k : Fin n) : Bool :=
  srcs.all IrqSrc.ok && decide (0 < (τ k).period) &&
    decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) + heldCharge srcs (R k) ≤ R k) &&
    decide (R k + (τ k).jitter ≤ (τ k).period) &&
    decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) + heldCharge srcs (R k) +
      (((others τ k).map fun i => min (work τ R i (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - heldCharge srcs (R k) + 1)).sum +
        (srcs.map fun x => min (x.U (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - heldCharge srcs (R k) + 1)).sum) / m ≤ R k)

/-- **With no sources the test is `claimTestLag`.** -/
theorem claimTestIrq_nil {Δ : Nat} (R : Fin n → Nat) (k : Fin n) :
    claimTestIrq Δ τ m [] R k = claimTestLag Δ τ m R k := by
  simp [claimTestIrq, claimTestLag, heldCharge]

structure ClaimsIrq (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (srcs : List IrqSrc) (claimed : Fin n → Bool)
    (R : Fin n → Nat) : Prop where
  cpus : 0 < m
  test : ∀ k, claimed k = true → claimTestIrq Δ τ m srcs R k = true
  closed : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true

variable {Δ : Nat} {srcs : List IrqSrc} {claimed : Fin n → Bool} {R : Fin n → Nat}

theorem ClaimsIrq.facts (hc : ClaimsIrq Δ τ m srcs claimed R) {k : Fin n} (hk : claimed k = true) :
    srcs.all IrqSrc.ok = true ∧ 0 < (τ k).period ∧
    (τ k).cost + Δ * lagEvents τ Δ k (R k) + heldCharge srcs (R k) ≤ R k ∧
    R k + (τ k).jitter ≤ (τ k).period ∧
    (τ k).cost + Δ * lagEvents τ Δ k (R k) + heldCharge srcs (R k) +
      (((others τ k).map fun i => min (work τ R i (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - heldCharge srcs (R k) + 1)).sum +
        (srcs.map fun x => min (x.U (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - heldCharge srcs (R k) + 1)).sum) / m ≤ R k := by
  have := hc.test k hk
  simp only [claimTestIrq, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem ClaimsIrq.shape (hc : ClaimsIrq Δ τ m srcs claimed R) : Shape τ claimed R := fun _ hi =>
  have h := hc.facts hi
  ⟨h.2.1, by omega, h.2.2.2.1⟩

/-! ## Sums -/

theorem sum_finRange_getElem' {α : Type} (l : List α) (g : α → Nat) :
    ((List.finRange l.length).map fun q => g l[q]).sum = (l.map g).sum := by
  have h : (List.finRange l.length).map (fun q : Fin l.length => l[q]) = l :=
    List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)
  conv => rhs; rw [← h]
  rw [List.map_map]
  rfl

/-- **`m` CPUs, each mapped to a key of `L`, no two to one key, cover `m`
keys of `L`.** `cpus_le_tasks` for any type of key. -/
theorem cpus_le_keys {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) (ta : Fin m → Option α)
    (hin : ∀ c, ∃ i ∈ L, ta c = some i) (hinj : ∀ c c' i, ta c = some i → ta c' = some i → c = c') :
    m ≤ (L.map fun i => ((List.finRange m).any fun c => decide (ta c = some i)).toNat).sum := by
  have hcount : ((List.finRange m).map fun c => (L.map fun i => (decide (ta c = some i)).toNat).sum).sum = m := by
    have : ∀ c ∈ List.finRange m, (L.map fun i => (decide (ta c = some i)).toNat).sum = 1 := by
      intro c _
      obtain ⟨i, hi, hc⟩ := hin c
      rw [hc]
      simpa using sum_eq_one hL hi
    rw [List.map_congr_left this, sum_one, List.length_finRange]
  refine Nat.le_trans (Nat.le_of_eq hcount.symm) ?_
  rw [← sum_swap]
  refine sum_le_mem fun i _ => ?_
  cases hany : (List.finRange m).any fun c => decide (ta c = some i) with
  | true =>
    exact sum_le_one (List.nodup_finRange m) fun a _ b _ ha hb => hinj a b i (by simpa using ha) (by simpa using hb)
  | false =>
    rw [sum_zero fun c hc => by
      have := List.any_eq_false.mp hany c hc
      simp only [Bool.toNat_eq_zero]
      simpa using this]
    exact Nat.le_refl _

/-! ## What a source occupies -/

/-- **Bertogna and Cirinei for a stream of jobs on any predicate.** Instants
where `p` holds, each belonging to a job released by a `Releases T J`
sequence that runs only within `R` of its release and for at most `C`
instants, number at most `within(C, T, R + J, L)` in any window of length `L`.
The argument of `task_work`. -/
theorem within_of_jobs {p : Nat → Bool} {own nominal release : Nat → Nat} {C T J R : Nat}
    (hr : Releases T J nominal release) (hT : 0 < T) (hCT : C ≤ T) (hCR : C ≤ R)
    (live : ∀ t, p t = true → release (own t) ≤ t ∧ t < release (own t) + R)
    (cost : ∀ k M, countTo (fun t => p t && decide (own t = k)) M ≤ C) (a L : Nat) :
    cnt p a L ≤ within C T (R + J) L := by
  by_cases hM : C + C ≤ (a + L) - a + (R + J)
  · have hcover := cnt_cover (List.range (a + L)) (fun k t => p t && decide (own t = k)) (p := p) (a := a) L
      fun e _ hp => by
        have hl := live (a + e) hp
        have := index_le_nominal hr hT (own (a + e))
        have := hr.not_early (own (a + e))
        exact ⟨own (a + e), List.mem_range.mpr (by omega), by simp [hp]⟩
    have hper : ∀ k, cnt (fun t => p t && decide (own t = k)) a L ≤
        min C (min (nominal k + (R + J) - a) ((a + L) - nominal k)) := by
      intro k
      have hcost := Nat.le_trans (cnt_le_countTo _ a L) (cost k (a + L))
      have hbefore := cnt_le_inside (p := fun t => p t && decide (own t = k)) (a := a) (lo := a)
        (hi := nominal k + (R + J)) L fun e _ hon => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
          have hl := live (a + e) hon.1
          rw [hon.2] at hl
          have := hr.late_by k
          omega
      have hafter := cnt_le_inside (p := fun t => p t && decide (own t = k)) (a := a) (lo := nominal k)
        (hi := a + L) L fun e he hon => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
          have hl := live (a + e) hon.1
          rw [hon.2] at hl
          have := hr.not_early k
          omega
      omega
    refine Nat.le_trans hcover (Nat.le_trans (sum_le (List.range (a + L)) hper) ?_)
    rw [range_sum_eq]
    have hw := window_sum hT hCT (Nat.le_add_right a L) hM (fun k => hr.apart k) (a + L) 0
    rwa [Nat.add_sub_cancel_left] at hw
  · have hlen := cnt_le_length p a L
    rw [Nat.add_sub_cancel_left] at hM
    have hD : L + (R + J) - C < T := by omega
    unfold within wcap
    rw [Nat.div_eq_of_lt hD, Nat.mod_eq_of_lt hD]
    omega

theorem ok_src {srcs : List IrqSrc} (h : srcs.all IrqSrc.ok = true) (s : Fin srcs.length) :
    0 < srcs[s].period ∧ srcs[s].cost ≤ srcs[s].period ∧ srcs[s].cost ≤ srcs[s].resp := by
  have := List.all_eq_true.mp h srcs[s] (List.getElem_mem _)
  simpa [IrqSrc.ok] using this

/-- **A source occupies at most `U_s(L)` instants of any window.** -/
theorem src_work {g : IRun n m srcs.length} (h : ObeysIrq Δ τ srcs g) (hok : srcs.all IrqSrc.ok = true)
    (s : Fin srcs.length) (a L : Nat) : cnt (g.active s) a L ≤ srcs[s].U L := by
  obtain ⟨hT, hCT, hCR⟩ := ok_src hok s
  exact within_of_jobs (h.src_releases s) hT hCT hCR (h.src_live s) (h.src_cost s) a L

/-- **The held instants are at most `H`.** -/
theorem held_le {g : IRun n m srcs.length} (h : ObeysIrq Δ τ srcs g) (hok : srcs.all IrqSrc.ok = true)
    (a L : Nat) : cnt g.inHandler a L ≤ heldCharge srcs L := by
  have hcov := cnt_cover (List.finRange srcs.length) (fun s => g.active s) (p := g.inHandler) (a := a) L
    fun e _ hp => by
      obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hp
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨s, List.mem_finRange s, List.any_eq_true.mpr ⟨c, List.mem_finRange c, by simp [hs]⟩⟩
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem fun s _ => src_work h hok s a L) ?_)
  exact Nat.le_of_eq (sum_finRange_getElem' srcs fun x => x.U L)

/-! ## The lag instants -/

/-- **Instants that each lie within `Δ` after an event of a job of `k` are at
most `Δ · E_k(R)`.** `lag_instants`, with the rule's conclusion as a
hypothesis. -/
theorem lag_cover {G : GRun n m} (h : Basic τ G) (hs : Shape τ claimed R)
    (hcl : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true) {k : Fin n}
    (hk : claimed k = true) (idx : Nat) {r Rk : Nat} (hd : DoneBefore G claimed R (r + Rk))
    {P : Nat → Bool}
    (hP : ∀ e < Rk, P (r + e) = true → ∃ ev, ev ≤ r + e ∧ r + e < ev + Δ ∧ LagEvent τ G ⟨k, idx⟩ ev) :
    cnt P r Rk ≤ Δ * lagEvents τ Δ k Rk := by
  by_cases hR : Rk = 0
  · subst hR; exact Nat.zero_le _
  have hcov := cnt_cover (atLeast τ k)
    (fun i t => (List.range (r + Rk)).any fun idx => relNear G Δ i idx t || comNear G Δ i idx t)
    (p := P) (a := r) Rk fun e he hq => by
      obtain ⟨ev, hev, hlt, j', hp, hkind⟩ := hP e he hq
      obtain ⟨i, jx⟩ := j'
      dsimp only at hp hkind
      have hic := hcl i k hk hp
      obtain ⟨hT, _, _⟩ := hs i hic
      have hre : G.release i jx ≤ ev := by
        rcases hkind with he' | hc
        · omega
        · obtain ⟨c, hcr⟩ := runs_of_on (completesAt_on hc)
          exact (h.only_pending _ c _ hcr).1
      have := index_le_nominal (h.releases i) hT jx
      have := (h.releases i).not_early jx
      refine ⟨i, mem_atLeast.mpr hp, List.any_eq_true.mpr ⟨jx, List.mem_range.mpr (by omega), ?_⟩⟩
      rcases hkind with he' | hc
      · simp only [relNear, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (by omega)
      · simp only [comNear, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
        exact Or.inr ⟨r + e - ev, by omega, by omega, by rw [show r + e - (r + e - ev) = ev by omega]; exact hc⟩
  refine Nat.le_trans hcov ?_
  unfold lagEvents
  rw [← sum_mul_left]
  refine sum_le_mem fun i hi => ?_
  exact task_events h hs hd (hcl i k hk (mem_atLeast.mp hi)) (Nat.le_refl _) (by omega)

/-! ## The bound -/

/-- Every CPU is in a handler or runs a job at least as urgent as `p`. -/
def IRun.full {ns : Nat} (g : IRun n m ns) (τ : Fin n → GTask) (p t : Nat) : Bool :=
  (List.finRange m).all fun c => (g.irq t c).isSome || match g.runs t c with
    | some j' => decide ((τ j'.task).prio ≤ p)
    | none => false

theorem slack_of_not_full {ns : Nat} {g : IRun n m ns} {p t : Nat} (h : g.full τ p t = false) :
    ∃ c, g.irq t c = none ∧ (g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ p < (τ j'.task).prio) := by
  obtain ⟨c, _, hc⟩ := List.all_eq_false.mp h
  refine ⟨c, ?_⟩
  revert hc
  cases hi : g.irq t c with
  | some s => simp
  | none =>
    cases g.runs t c with
    | none => simp
    | some j' => simp only [Option.isSome_none, Bool.false_or, decide_eq_true_eq]; intro hc; exact ⟨by trivial, Or.inr ⟨j', rfl, by omega⟩⟩

theorem full_spec {ns : Nat} {g : IRun n m ns} {p t : Nat} (h : g.full τ p t = true) (c : Fin m) :
    (∃ s, g.irq t c = some s) ∨ ∃ j', g.runs t c = some j' ∧ (τ j'.task).prio ≤ p := by
  have := List.all_eq_true.mp h c (List.mem_finRange _)
  revert this
  cases hi : g.irq t c with
  | some s => intro _; exact Or.inl ⟨s, rfl⟩
  | none =>
    cases hr : g.runs t c with
    | none => simp
    | some j' => simp only [Option.isSome_none, Bool.false_or, decide_eq_true_eq]; intro hp; exact Or.inr ⟨j', rfl, hp⟩

/-- **One claimed job, due at `d`, is done by then** if every claimed job due
before `d` is, under dispatch lag `Δ` and interrupt sources. -/
theorem one_job_irq {g : IRun n m srcs.length} (h : ObeysIrq Δ τ srcs g) (hc : ClaimsIrq Δ τ m srcs claimed R)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) (hd : DoneBefore g.toGRun claimed R (g.release k idx + R k)) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  obtain ⟨hok, hT, hCE, hRJ, hrec⟩ := hc.facts hk
  have hs := hc.shape
  have hcl := h.cost_le ⟨k, idx⟩
  generalize hrel : g.release k idx = r at hd
  generalize hRk : R k = Rk at hCE hRJ hrec hd
  generalize hE : lagEvents τ Δ k Rk = E at hCE hrec
  generalize hH : heldCharge srcs Rk = H at hCE hrec
  apply Classical.byContradiction
  intro hlt
  have hlt : g.service ⟨k, idx⟩ (r + Rk) < g.cost ⟨k, idx⟩ := by omega
  let j : Job n := ⟨k, idx⟩
  have hcl' : g.cost j ≤ (τ k).cost := hcl
  have hpend : ∀ e < Rk, g.service j (r + e) < g.cost j := fun e _ =>
    Nat.lt_of_le_of_lt (service_mono j (by omega)) hlt
  -- blocked instants: full, held, or lag
  have hblk := cnt_not (g.on j) r Rk
  have hon : cnt (g.on j) r Rk < g.cost j := Nat.lt_of_le_of_lt (cnt_le_countTo _ r Rk) hlt
  have hsplit := cnt_and_split (fun t => !g.on j t) (g.full τ (τ k).prio) r Rk
  have hsplit2 := cnt_and_split (fun t => !g.on j t && !g.full τ (τ k).prio t) g.inHandler r Rk
  have hheld : cnt (fun t => (!g.on j t && !g.full τ (τ k).prio t) && g.inHandler t) r Rk ≤ H := by
    rw [← hH]
    exact Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2)
      (held_le h hok r Rk)
  have hlag : cnt (fun t => (!g.on j t && !g.full τ (τ k).prio t) && !g.inHandler t) r Rk ≤ Δ * E := by
    rw [← hE]
    refine lag_cover h.toBasic hs hc.closed hk idx hd fun e he hq => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨⟨hoff, hnf⟩, hnh⟩ := hq
    rcases h.lag (r + e) j (by show g.release k idx ≤ r + e; omega) (hpend e he) hoff
        (slack_of_not_full hnf) with hl | hh
    · exact hl
    · rw [hnh] at hh; cases hh
  generalize hx : cnt (fun t => !g.on j t && g.full τ (τ k).prio t) r Rk = x at hsplit
  have hxB : Rk - (τ k).cost - Δ * E - H + 1 ≤ x := by omega
  -- the keys: other tasks, then sources
  let L : List (Fin n ⊕ Fin srcs.length) :=
    (others τ k).map Sum.inl ++ (List.finRange srcs.length).map Sum.inr
  have hLn : L.Nodup := by
    refine List.nodup_append.mpr ⟨(others_nodup τ k).map Sum.inl fun _ _ hab h => hab (Sum.inl.inj h),
      (List.nodup_finRange _).map Sum.inr fun _ _ hab h => hab (Sum.inr.inj h), ?_⟩
    intro a ha b hb hab
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases hab
  let full : Nat → Bool := fun t => !g.on j t && g.full τ (τ k).prio t
  let keyOn : (Fin n ⊕ Fin srcs.length) → Nat → Bool
    | .inl i, t => g.onTask i t
    | .inr s, t => g.active s t
  let I : (Fin n ⊕ Fin srcs.length) → Nat := fun key => cnt (fun t => full t && keyOn key t) r Rk
  let W : (Fin n ⊕ Fin srcs.length) → Nat
    | .inl i => work τ R i Rk
    | .inr s => srcs[s].U Rk
  have hIx : ∀ key, I key ≤ x := fun key => hx ▸ cnt_mono Rk fun e _ hq => by
    simp only [Bool.and_eq_true] at hq; exact hq.1
  have hIW : ∀ key ∈ L, I key ≤ W key := by
    intro key hkey
    rcases List.mem_append.mp hkey with hm | hm
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have hic := hc.closed i k hk (mem_others.mp hi).2
      refine Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) ?_
      exact task_work h.toBasic hs hd hic (Nat.le_refl _)
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
      refine Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) ?_
      exact src_work h hok s r Rk
  -- at each full instant, the `m` CPUs cover `m` keys
  have hsum : m * x ≤ (L.map I).sum := by
    rw [sum_cnt, ← hx, cnt, countTo, ← sumTo_mul]
    refine sumTo_le Rk fun e he => ?_
    cases hfull : (!g.on j (r + e) && g.full τ (τ k).prio (r + e)) with
    | false => simp
    | true =>
      have hfull' := hfull
      simp only [Bool.toNat_true, Nat.mul_one]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfull
      obtain ⟨hj, hall⟩ := hfull
      have hother : ∀ c j', g.runs (r + e) c = some j' → j'.task ≠ k := by
        intro c j' hc' hjk
        obtain ⟨jt, jk⟩ := j'
        dsimp only at hjk
        subst hjk
        have hp := h.only_pending _ c _ hc'
        dsimp only at hp
        rcases Nat.lt_trichotomy jk idx with hlt' | heq | hgt
        · exact not_both h.toBasic hs hd hk hlt' (by omega) hp.2 (by omega)
        · subst heq
          have := on_of_runs hc'
          rw [hj] at this
          cases this
        · exact not_both h.toBasic hs hd hk hgt (by omega) (hpend e he) (by omega)
      let ta : Fin m → Option (Fin n ⊕ Fin srcs.length) := fun c =>
        match g.irq (r + e) c with
        | some s => some (.inr s)
        | none => (g.runs (r + e) c).map fun j' => .inl j'.task
      have hcount := cpus_le_keys hLn ta (fun c => ?_) (fun c c' key hci hci' => ?_)
      · refine Nat.le_trans hcount (sum_le_mem fun key hkey => ?_)
        cases hany : (List.finRange m).any fun c => decide (ta c = some key) with
        | false => simp
        | true =>
          obtain ⟨c, _, hc'⟩ := List.any_eq_true.mp hany
          have hc' := of_decide_eq_true hc'
          have hkon : keyOn key (r + e) = true := by
            simp only [ta] at hc'
            cases hi : g.irq (r + e) c with
            | some s =>
              rw [hi] at hc'
              cases hc'
              exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, by simp [hi]⟩
            | none =>
              rw [hi] at hc'
              cases hr : g.runs (r + e) c with
              | none => rw [hr] at hc'; cases hc'
              | some j' =>
                rw [hr] at hc'
                cases hc'
                show g.onTask j'.task (r + e) = true
                simp only [GRun.onTask, List.any_eq_true, decide_eq_true_eq]
                exact ⟨c, List.mem_finRange c, by simp [GRun.taskAt, hr]⟩
          show 1 ≤ ((full (r + e) && keyOn key (r + e))).toNat
          simp [full, hfull', hkon]
      · rcases full_spec hall c with ⟨s, hsc⟩ | ⟨j', hj', hpr⟩
        · exact ⟨.inr s, List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩),
            by simp [ta, hsc]⟩
        · have hnone : g.irq (r + e) c = none := by
            cases hi : g.irq (r + e) c with
            | none => rfl
            | some s => rw [h.handler_free _ _ _ hi] at hj'; cases hj'
          exact ⟨.inl j'.task, List.mem_append_left _
              (List.mem_map.mpr ⟨j'.task, mem_others.mpr ⟨hother c j' hj', hpr⟩, rfl⟩),
            by simp [ta, hnone, hj']⟩
      · simp only [ta] at hci hci'
        cases hi : g.irq (r + e) c with
        | some s =>
          rw [hi] at hci
          cases hci
          cases hi' : g.irq (r + e) c' with
          | some s' =>
            rw [hi'] at hci'
            cases hci'
            exact h.nonreentrant _ _ _ _ hi hi'
          | none =>
            rw [hi'] at hci'
            cases hr' : g.runs (r + e) c' with
            | none => rw [hr'] at hci'; cases hci'
            | some _ => rw [hr'] at hci'; cases hci'
        | none =>
          rw [hi] at hci
          cases hi' : g.irq (r + e) c' with
          | some s' =>
            rw [hi'] at hci'
            cases hci'
            cases hr : g.runs (r + e) c with
            | none => rw [hr] at hci; cases hci
            | some _ => rw [hr] at hci; cases hci
          | none =>
            rw [hi'] at hci'
            cases hr : g.runs (r + e) c with
            | none => rw [hr] at hci; cases hci
            | some j1 =>
              cases hr' : g.runs (r + e) c' with
              | none => rw [hr'] at hci'; cases hci'
              | some j2 =>
                rw [hr] at hci
                rw [hr'] at hci'
                simp only [Option.map_some, Option.some.injEq] at hci hci'
                rw [← hci'] at hci
                have ht : j1.task = j2.task := Sum.inl.inj hci
                by_cases hjj : j1 = j2
                · subst hjj; exact h.one_cpu _ c c' j1 hr hr'
                · exfalso
                  obtain ⟨t1, k1⟩ := j1
                  obtain ⟨t2, k2⟩ := j2
                  dsimp only at ht
                  subst ht
                  have hne : k1 ≠ k2 := fun he => hjj (by rw [he])
                  have hic : claimed t1 = true := hc.closed t1 k hk (by
                    rcases full_spec hall c with ⟨s, hsc⟩ | ⟨j', hj', hpr⟩
                    · rw [hi] at hsc; cases hsc
                    · rw [hr] at hj'
                      cases hj'
                      exact hpr)
                  have hp1 := h.only_pending _ c _ hr
                  have hp2 := h.only_pending _ c' _ hr'
                  dsimp only at hp1 hp2
                  rcases Nat.lt_or_gt_of_ne hne with h12 | h21
                  · exact not_both h.toBasic hs hd hic h12 (by omega) hp1.2 hp2.1
                  · exact not_both h.toBasic hs hd hic h21 (by omega) hp2.2 hp1.1
  have hcap := capped_sum L I W hxB (by omega) (fun key _ => hIx key) hIW hsum
  have hsplitL : (L.map fun key => min (W key) (Rk - (τ k).cost - Δ * E - H + 1)).sum =
      ((others τ k).map fun i => min (work τ R i Rk) (Rk - (τ k).cost - Δ * E - H + 1)).sum +
        (srcs.map fun x => min (x.U Rk) (Rk - (τ k).cost - Δ * E - H + 1)).sum := by
    simp only [L, List.map_append, List.sum_append, List.map_map]
    congr 1
    exact sum_finRange_getElem' srcs fun x => min (x.U Rk) (Rk - (τ k).cost - Δ * E - H + 1)
  rw [hsplitL] at hcap
  have hdiv : Rk - (τ k).cost - Δ * E - H + 1 ≤
      (((others τ k).map fun i => min (work τ R i Rk) (Rk - (τ k).cost - Δ * E - H + 1)).sum +
        (srcs.map fun x => min (x.U Rk) (Rk - (τ k).cost - Δ * E - H + 1)).sum) / m :=
    (Nat.le_div_iff_mul_le hc.cpus).mpr (by rw [Nat.mul_comm]; exact hcap)
  omega

/-- **Bertogna and Cirinei on `m` CPUs with dispatch lag `Δ` and interrupt
sources.** On a run that keeps the rules, every job of a claimed task is
done, its actual cost served, within its claim of its release. -/
theorem global_irq_sound {g : IRun n m srcs.length} (h : ObeysIrq Δ τ srcs g)
    (hc : ClaimsIrq Δ τ m srcs claimed R) {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  have hall : ∀ d, DoneBefore g.toGRun claimed R d := by
    intro d
    induction d with
    | zero => intro i idx _ h0; omega
    | succ d ih =>
      intro i idx hi hlt
      by_cases hlt' : g.release i idx + R i < d
      · exact ih i idx hi hlt'
      · have hdue : g.release i idx + R i = d := by omega
        exact one_job_irq h hc hi idx (hdue ▸ ih)
  exact one_job_irq h hc hk idx (hall _)

end RlmProofs.Rta.Global
