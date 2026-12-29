import RlmProofs.Rta.GlobalIrq

/-!
# The held charge, by the CPU a job is held on (#151, scope note v1.3)

`GlobalIrq.lean` lets a released, unfinished job wait while **some** CPU is in
a handler, and so charges it every source undivided: `H = Σ_s U_s(R)`. With
one tick source per CPU, that charges every CPU's tick to a job that runs on
one CPU at a time.

Kernels hold a job only on **its own** CPU: an interrupted thread stays
current there, and no push or pull moves it for an interrupt. Here the held
escape names that CPU, the job's **home** (`ObeysIrqBy` with `heldOn home`):
the realizer states which CPU a job is bound to at each instant (on Linux,
the runqueue it is on). Each source has an **affinity**, the CPUs its handler
can run on (`AffOk`).

A job's held instants in its window are then at most what the sources run
on the CPUs it is at home on there. If those are at most `M + 1` CPUs, the
charge is

  `H_M = Σ_{s, affinity not one CPU} U_s(R) + min(m, M + 1) · max_c Σ_{s, affinity {c}} U_s(R)`

(`held_on_le`): an IRQ line with a wider mask stays undivided, and a source
pinned to one CPU, such as that CPU's tick, is charged once per CPU visited.
`M` is stated per claim (scope note v1.3, B1); a realizer whose running
threads are never moved mid-run (Linux push and pull move only a task that is
not running) can state it as a migration count. The charge used is the
smaller of `H` and `H_M` (`heldChargeBy`): both are sound for the narrow rule.

`global_irq_by_sound` is the argument of `global_irq_sound` for any held
escape and per-claim charge; `global_irq_home_sound` is its instance. A run
of the narrow rule keeps `ObeysIrq` (`ObeysIrqBy.wide`), and with `heldCharge`
as the charge the test is `claimTestIrq` (`claimTestIrqBy_held`).
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask}

/-! ## The rule, for any held escape -/

/-- **`ObeysIrq`, the held escape `held j t` in place of "some CPU is in a
handler".** -/
structure ObeysIrqBy (Δ : Nat) (τ : Fin n → GTask) (srcs : List IrqSrc) (g : IRun n m srcs.length)
    (held : Job n → Nat → Bool) : Prop extends Basic τ g.toGRun where
  handler_free : ∀ t c s, g.irq t c = some s → g.runs t c = none
  nonreentrant : ∀ t c c' s, g.irq t c = some s → g.irq t c' = some s → c = c'
  src_releases : ∀ s, Releases srcs[s].period srcs[s].jitter (g.srcNominal s) (g.srcRelease s)
  src_live : ∀ s t, g.active s t = true →
    g.srcRelease s (g.srcOwn s t) ≤ t ∧ t < g.srcRelease s (g.srcOwn s t) + srcs[s].resp
  src_cost : ∀ s k M, countTo (fun t => g.active s t && decide (g.srcOwn s t = k)) M ≤ srcs[s].cost
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    (∃ c, g.irq t c = none ∧
      (g.runs t c = none ∨ ∃ j', g.runs t c = some j' ∧ (τ j.task).prio < (τ j'.task).prio)) →
    (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ held j t = true

/-- **A held escape inside "some CPU is in a handler" keeps `ObeysIrq`.** -/
theorem ObeysIrqBy.wide {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length}
    {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held)
    (hw : ∀ j t, held j t = true → g.inHandler t = true) : ObeysIrq Δ τ srcs g where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff hslack := (h.lag t j hr hs hoff hslack).imp_right (hw j t)

/-- **And `ObeysIrq` is the rule with "some CPU is in a handler".** -/
theorem ObeysIrq.by {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} (h : ObeysIrq Δ τ srcs g) :
    ObeysIrqBy Δ τ srcs g fun _ t => g.inHandler t :=
  { toBasic := h.toBasic, handler_free := h.handler_free, nonreentrant := h.nonreentrant,
    src_releases := h.src_releases, src_live := h.src_live, src_cost := h.src_cost, lag := h.lag }

/-! ## The test, for any per-claim held charge -/

/-- `claimTestIrq`, claim `k`'s held instants charged `Hc k`. -/
def claimTestIrqBy (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (srcs : List IrqSrc) (Hc : Fin n → Nat)
    (R : Fin n → Nat) (k : Fin n) : Bool :=
  srcs.all IrqSrc.ok && decide (0 < (τ k).period) &&
    decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) + Hc k ≤ R k) &&
    decide (R k + (τ k).jitter ≤ (τ k).period) &&
    decide ((τ k).cost + Δ * lagEvents τ Δ k (R k) + Hc k +
      (((others τ k).map fun i => min (work τ R i (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - Hc k + 1)).sum +
        (srcs.map fun x => min (x.U (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - Hc k + 1)).sum) / m ≤ R k)

/-- **With `heldCharge` as the charge, it is `claimTestIrq`.** -/
theorem claimTestIrqBy_held {Δ : Nat} {srcs : List IrqSrc} (R : Fin n → Nat) (k : Fin n) :
    claimTestIrqBy Δ τ m srcs (fun k => heldCharge srcs (R k)) R k = claimTestIrq Δ τ m srcs R k := rfl

structure ClaimsIrqBy (Δ : Nat) (τ : Fin n → GTask) (m : Nat) (srcs : List IrqSrc) (Hc : Fin n → Nat)
    (claimed : Fin n → Bool) (R : Fin n → Nat) : Prop where
  cpus : 0 < m
  test : ∀ k, claimed k = true → claimTestIrqBy Δ τ m srcs Hc R k = true
  closed : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true

variable {Δ : Nat} {srcs : List IrqSrc} {Hc : Fin n → Nat} {claimed : Fin n → Bool} {R : Fin n → Nat}

theorem ClaimsIrqBy.facts (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R) {k : Fin n} (hk : claimed k = true) :
    srcs.all IrqSrc.ok = true ∧ 0 < (τ k).period ∧
    (τ k).cost + Δ * lagEvents τ Δ k (R k) + Hc k ≤ R k ∧
    R k + (τ k).jitter ≤ (τ k).period ∧
    (τ k).cost + Δ * lagEvents τ Δ k (R k) + Hc k +
      (((others τ k).map fun i => min (work τ R i (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - Hc k + 1)).sum +
        (srcs.map fun x => min (x.U (R k))
          (R k - (τ k).cost - Δ * lagEvents τ Δ k (R k) - Hc k + 1)).sum) / m ≤ R k := by
  have := hc.test k hk
  simp only [claimTestIrqBy, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem ClaimsIrqBy.shape (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R) : Shape τ claimed R := fun _ hi =>
  have h := hc.facts hi
  ⟨h.2.1, by omega, h.2.2.2.1⟩

theorem src_work_by {g : IRun n m srcs.length} {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held)
    (hok : srcs.all IrqSrc.ok = true) (s : Fin srcs.length) (a L : Nat) : cnt (g.active s) a L ≤ srcs[s].U L := by
  obtain ⟨hT, hCT, hCR⟩ := ok_src hok s
  exact within_of_jobs (h.src_releases s) hT hCT hCR (h.src_live s) (h.src_cost s) a L

/-! ## The argument, for any held escape -/

/-- **`one_job_irq` for any held escape.** One claimed job, due at `d`, is done by then if every claimed job due
before `d` is, under dispatch lag `Δ` and interrupt sources. -/
theorem one_job_irq_by {g : IRun n m srcs.length} {held : Job n → Nat → Bool}
    (h : ObeysIrqBy Δ τ srcs g held) (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R)
    (hH : ∀ k, claimed k = true → ∀ idx, cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hc k)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) (hd : DoneBefore g.toGRun claimed R (g.release k idx + R k)) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  obtain ⟨hok, hT, hCE, hRJ, hrec⟩ := hc.facts hk
  have hs := hc.shape
  have hcl := h.cost_le ⟨k, idx⟩
  have hHk := hH k hk idx
  generalize hrel : g.release k idx = r at hd hHk
  generalize hRk : R k = Rk at hCE hRJ hrec hd hHk
  generalize hE : lagEvents τ Δ k Rk = E at hCE hrec
  generalize hHc : Hc k = H at hCE hrec hHk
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
  have hsplit2 := cnt_and_split (fun t => !g.on j t && !g.full τ (τ k).prio t) (held j) r Rk
  have hheld : cnt (fun t => (!g.on j t && !g.full τ (τ k).prio t) && held j t) r Rk ≤ H :=
    Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) hHk
  have hlag : cnt (fun t => (!g.on j t && !g.full τ (τ k).prio t) && !held j t) r Rk ≤ Δ * E := by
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
      exact src_work_by h hok s r Rk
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

/-- **`global_irq_sound` for any held escape**, each claim charged `Hc k`
for the instants its job is held. On a run that keeps the rules, every job of a claimed task is
done, its actual cost served, within its claim of its release. -/
theorem global_irq_by_sound {g : IRun n m srcs.length} {held : Job n → Nat → Bool}
    (h : ObeysIrqBy Δ τ srcs g held) (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R)
    (hH : ∀ k, claimed k = true → ∀ idx, cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hc k) {k : Fin n} (hk : claimed k = true) (idx : Nat) :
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
        exact one_job_irq_by h hc hH hi idx (hdue ▸ ih)
  exact one_job_irq_by h hc hH hk idx (hall _)

/-! ## The held escape on the job's home CPU -/

section Home

variable {g : IRun n m srcs.length}

/-- **`j` is held at `t`**: the CPU it is at home on, as the realizer states
`home`, is in a handler. -/
def IRun.heldOn {ns : Nat} (g : IRun n m ns) (home : Job n → Nat → Option (Fin m)) (j : Job n) (t : Nat) :
    Bool :=
  match home j t with
  | some c => (g.irq t c).isSome
  | none => false

theorem heldOn_inHandler {ns : Nat} (g : IRun n m ns) (home : Job n → Nat → Option (Fin m)) {j : Job n}
    {t : Nat} (h : g.heldOn home j t = true) : g.inHandler t = true := by
  unfold IRun.heldOn at h
  split at h
  · next c _ => exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, h⟩
  · cases h

/-- **Each source's handler runs only on its affinity.** -/
def AffOk {ns : Nat} (g : IRun n m ns) (aff : Fin ns → List (Fin m)) : Prop :=
  ∀ t c s, g.irq t c = some s → c ∈ aff s

/-- A source pinned to CPU `c`. -/
def pinnedTo {ns : Nat} (aff : Fin ns → List (Fin m)) (c : Fin m) (s : Fin ns) : Bool := decide (aff s = [c])

/-- A source whose affinity is not one CPU. -/
def multiCpu {ns : Nat} (aff : Fin ns → List (Fin m)) (s : Fin ns) : Bool := decide ((aff s).length ≠ 1)

/-- What the sources pinned to `c` run in a window of length `L`. -/
def pinnedCharge (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m)) (c : Fin m) (L : Nat) : Nat :=
  ((List.finRange srcs.length).map fun s => if pinnedTo aff c s then srcs[s].U L else 0).sum

/-- **The held charge of a job at home on at most `M + 1` CPUs**: the sources
that are not pinned undivided, and the most any one CPU's pinned sources run,
once per CPU visited. -/
def heldChargeOn (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m)) (M L : Nat) : Nat :=
  ((List.finRange srcs.length).map fun s => if multiCpu aff s then srcs[s].U L else 0).sum +
    min m (M + 1) * (List.finRange m).foldl (fun a c => max a (pinnedCharge srcs aff c L)) 0

/-- **The charge used**: the smaller of `heldCharge` and `heldChargeOn`. -/
def heldChargeBy (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m)) (M L : Nat) : Nat :=
  min (heldCharge srcs L) (heldChargeOn srcs aff M L)

/-- **A job is at home on at most `M + 1` CPUs in a window**: the CPUs its
home takes there are among `M + 1`. -/
def Visits (home : Job n → Nat → Option (Fin m)) (j : Job n) (a L M : Nat) : Prop :=
  ∃ V : List (Fin m), V.Nodup ∧ V.length ≤ M + 1 ∧ ∀ e < L, ∀ c, home j (a + e) = some c → c ∈ V

theorem le_sum_mem {α : Type} {l : List α} {x : α} (f : α → Nat) (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem le_foldl_max (l : List α) (f : α → Nat) (b : Nat) : b ≤ l.foldl (fun a c => max a (f c)) b := by
  induction l generalizing b with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem mem_le_foldl_max {l : List α} {x : α} (f : α → Nat) (hx : x ∈ l) (b : Nat) :
    f x ≤ l.foldl (fun a c => max a (f c)) b := by
  induction l generalizing b with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max ys f _)
    · exact ih hx _

theorem sum_le_length_mul {α : Type} (l : List α) (f : α → Nat) {B : Nat} (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h y (List.mem_cons_self ..)
    omega

/-- No more CPUs than the cluster has. -/
theorem nodup_length_le {V : List (Fin m)} (hV : V.Nodup) : V.length ≤ m := by
  have h1 : V.length = (V.map fun c => ((List.finRange m).map fun d => (decide (c = d)).toNat).sum).sum := by
    rw [← sum_one V]
    congr 1
    exact List.map_congr_left fun c _ => (sum_eq_one (List.nodup_finRange m) (List.mem_finRange c)).symm
  rw [h1, sum_swap]
  calc _ ≤ ((List.finRange m).map fun _ => (1 : Nat)).sum :=
        sum_le_mem fun d _ => sum_le_one hV fun a _ b _ ha hb => by
          simp only [decide_eq_true_eq] at ha hb; rw [ha, hb]
    _ = m := by rw [sum_one, List.length_finRange]

/-- **A job's held instants, by the CPUs it is at home on.** -/
theorem held_on_le {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held)
    (hok : srcs.all IrqSrc.ok = true) {aff : Fin srcs.length → List (Fin m)} (haff : AffOk g aff)
    {home : Job n → Nat → Option (Fin m)} {j : Job n} {a L M : Nat} (hv : Visits home j a L M) :
    cnt (g.heldOn home j) a L ≤ heldChargeOn srcs aff M L := by
  obtain ⟨V, hVn, hVl, hV⟩ := hv
  let Q : Fin srcs.length → Nat → Bool := fun s t =>
    match home j t with
    | some c => decide (g.irq t c = some s)
    | none => false
  have hcov := cnt_cover (List.finRange srcs.length) Q (p := g.heldOn home j) (a := a) L
    fun e _ hp => by
      unfold IRun.heldOn at hp
      split at hp
      · next c hc =>
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
        exact ⟨s, List.mem_finRange s, by simp [Q, hc, hs]⟩
      · cases hp
  -- each source: undivided, or not at all unless its one CPU is visited
  let ind : Fin srcs.length → Bool := fun s => multiCpu aff s || V.any fun c => pinnedTo aff c s
  have hQ : ∀ s ∈ List.finRange srcs.length, cnt (Q s) a L ≤ if ind s then srcs[s].U L else 0 := by
    intro s _
    cases hi : ind s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Nat.le_of_eq (cnt_none L fun e he => ?_)
      cases hq : Q s (a + e)
      · rfl
      · exfalso
        simp only [Q] at hq
        split at hq
        · next c hc =>
          have hirq := of_decide_eq_true hq
          have hca := haff _ _ _ hirq
          have hcV := hV e he c hc
          simp only [ind, Bool.or_eq_false_iff, multiCpu, decide_eq_false_iff_not, Decidable.not_not,
            List.any_eq_false, pinnedTo, decide_eq_true_eq] at hi
          obtain ⟨hlen, hnp⟩ := hi
          match hs : aff s, hlen with
          | [c'], _ =>
            rw [hs] at hca
            obtain rfl := List.mem_singleton.mp hca
            exact hnp c hcV hs
        · cases hq
    · simp only [↓reduceIte]
      refine Nat.le_trans (cnt_mono L fun e _ hq => ?_) (src_work_by h hok s a L)
      simp only [Q] at hq
      split at hq
      · next c _ =>
        exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, hq⟩
      · cases hq
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem hQ) ?_)
  -- split the sum: the sources not pinned, and the pinned ones of visited CPUs
  have hsplit : ∀ s ∈ List.finRange srcs.length, (if ind s then srcs[s].U L else 0) ≤
      (if multiCpu aff s then srcs[s].U L else 0) +
        (V.map fun c => if pinnedTo aff c s then srcs[s].U L else 0).sum := by
    intro s _
    cases hm : multiCpu aff s
    · cases hp : V.any fun c => pinnedTo aff c s
      · simp [ind, hm, hp]
      · obtain ⟨c, hc, hpc⟩ := List.any_eq_true.mp hp
        have := le_sum_mem (fun c => if pinnedTo aff c s then srcs[s].U L else 0) hc
        simp only [hpc, ↓reduceIte] at this
        simp only [ind, hm, hp, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        omega
    · simp [ind, hm]
  refine Nat.le_trans (sum_le_mem hsplit) ?_
  have hadd : ∀ (l : List (Fin srcs.length)) (f g : Fin srcs.length → Nat),
      (l.map fun s => f s + g s).sum = (l.map f).sum + (l.map g).sum := fun l f g => by
    induction l with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hadd]
  unfold heldChargeOn
  refine Nat.add_le_add_left ?_ _
  rw [sum_swap]
  -- the pinned sum: `|V|` CPUs, each at most the largest
  have hVm : V.length ≤ m := nodup_length_le hVn
  refine Nat.le_trans (sum_le_length_mul V _ fun c _ =>
    mem_le_foldl_max (fun c => pinnedCharge srcs aff c L) (List.mem_finRange c) 0) ?_
  exact Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨hVm, hVl⟩)

/-- **The held charge used is sound**: at most `heldCharge` (some CPU in a
handler) and at most `heldChargeOn` (by the CPUs visited). -/
theorem held_by_le {home : Job n → Nat → Option (Fin m)} (h : ObeysIrqBy Δ τ srcs g (g.heldOn home))
    (hok : srcs.all IrqSrc.ok = true) {aff : Fin srcs.length → List (Fin m)} (haff : AffOk g aff)
    {j : Job n} {a L M : Nat} (hv : Visits home j a L M) :
    cnt (g.heldOn home j) a L ≤ heldChargeBy srcs aff M L :=
  Nat.le_min.mpr ⟨Nat.le_trans (cnt_mono L fun _ _ hq => heldOn_inHandler g home hq)
      (held_le ((h.wide fun _ _ hq => heldOn_inHandler g home hq)) hok a L),
    held_on_le h hok haff hv⟩

/-- **Bertogna and Cirinei on `m` CPUs with dispatch lag `Δ` and interrupt
sources, a job held only on its home CPU** (scope note v1.3, B1). On a run
whose held escape is the job's home CPU, whose sources keep their affinity,
and in which each claimed job is at home on at most `M k + 1` CPUs in its
window, every job of a claimed task is done within its claim of its release,
each claim's held instants charged `heldChargeBy srcs aff (M k) (R k)`. -/
theorem global_irq_home_sound {home : Job n → Nat → Option (Fin m)}
    (h : ObeysIrqBy Δ τ srcs g (g.heldOn home)) {aff : Fin srcs.length → List (Fin m)} (haff : AffOk g aff)
    {M : Fin n → Nat}
    (hc : ClaimsIrqBy Δ τ m srcs (fun k => heldChargeBy srcs aff (M k) (R k)) claimed R)
    (hv : ∀ k, claimed k = true → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (R k) (M k))
    {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) :=
  global_irq_by_sound h hc (fun k hk idx => held_by_le h (hc.facts hk).1 haff (hv k hk idx)) hk idx

end Home

end RlmProofs.Rta.Global
