import RlmProofs.Rta.GlobalIrqBy

/-!
# Deriving the migration bound from the cluster's events (#151, scope note v1.4, B2)

`GlobalIrqBy.lean` charges a held job the sources of the at most `M + 1` CPUs
it is at home on in its window, with `M` stated. Here `M` is derived from a
realizer premise (`MovesOnEvents`, cluster key `moves_on_events`, beside
`no_midrun_migration`): each change of a job's home in its window maps,
injectively, to a release or completion of some job of the cluster, any
priority, at or before the move. On Linux push and pull run only at
scheduling events, and each moves a task at most once.

The moves are then at most the instants of the window at which some job is
released or completes (`cnt_inj`), and a job is at home on at most one CPU
more than it moves (`visits_of_moves`). With every task of the cluster claimed,
each task's events reach at most `2 · η_i(R) + 1` instants of the window
(`task_events` at `Δ = 1`), so `M = evAll τ R = Σ_i (2 · η_i(R) + 1)`
(`moves_visits`). A task with no claim has no bound on its completions, so the
derivation needs every task claimed.

`global_irq_moves_sound`: each claim charged `heldChargeBy … (evAll τ (R k))`.
It uses `global_irq_by_d_sound`, `global_irq_by_sound` with the held bound read
with every claimed job due before this one done, which the completion count
needs.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask}
variable {Δ : Nat} {srcs : List IrqSrc} {Hc : Fin n → Nat} {claimed : Fin n → Bool} {R : Fin n → Nat}

/-! ## The argument, the held bound read at the job's due instant -/

/-- **`one_job_irq_by`, the held bound read with every claimed job due
before this one done.** One claimed job, due at `d`, is done by then if every claimed job due
before `d` is, under dispatch lag `Δ` and interrupt sources. -/
theorem one_job_irq_by_d {g : IRun n m srcs.length} {held : Job n → Nat → Bool}
    (h : ObeysIrqBy Δ τ srcs g held) (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R)
    (hH : ∀ k, claimed k = true → ∀ idx, DoneBefore g.toGRun claimed R (g.release k idx + R k) →
      cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hc k)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) (hd : DoneBefore g.toGRun claimed R (g.release k idx + R k)) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  obtain ⟨hok, hT, hCE, hRJ, hrec⟩ := hc.facts hk
  have hs := hc.shape
  have hcl := h.cost_le ⟨k, idx⟩
  have hHk := hH k hk idx hd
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

/-- **`global_irq_by_sound`, the held bound read with every claimed job due
before this one done**, each claim charged `Hc k`
for the instants its job is held. On a run that keeps the rules, every job of a claimed task is
done, its actual cost served, within its claim of its release. -/
theorem global_irq_by_d_sound {g : IRun n m srcs.length} {held : Job n → Nat → Bool}
    (h : ObeysIrqBy Δ τ srcs g held) (hc : ClaimsIrqBy Δ τ m srcs Hc claimed R)
    (hH : ∀ k, claimed k = true → ∀ idx, DoneBefore g.toGRun claimed R (g.release k idx + R k) →
      cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hc k) {k : Fin n} (hk : claimed k = true) (idx : Nat) :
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
        exact one_job_irq_by_d h hc hH hi idx (hdue ▸ ih)
  exact one_job_irq_by_d h hc hH hk idx (hall _)

/-! ## Counting through an injection -/

theorem cnt_succ' (p : Nat → Bool) (a L : Nat) : cnt p a (L + 1) = cnt p a L + (p (a + L)).toNat := rfl

/-- One instant fewer. -/
theorem cnt_remove (Q : Nat → Bool) {a u : Nat} :
    ∀ L, a ≤ u → u < a + L → Q u = true → cnt (fun t => Q t && decide (t ≠ u)) a L + 1 = cnt Q a L
  | 0, _, h, _ => by omega
  | L + 1, hau, hu, hQ => by
    rw [cnt_succ', cnt_succ']
    by_cases hL : u = a + L
    · subst hL
      have heq : cnt (fun t => Q t && decide (t ≠ a + L)) a L = cnt Q a L :=
        Nat.le_antisymm (cnt_mono L fun e _ h => by simp only [Bool.and_eq_true] at h; exact h.1)
          (cnt_mono L fun e he h => by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h, by omega⟩)
      have h0 : (Q (a + L) && decide (a + L ≠ a + L)) = false := by simp
      rw [h0, heq, hQ]
      rfl
    · have ih := cnt_remove Q L hau (by omega) hQ
      have : (Q (a + L) && decide (a + L ≠ u)) = Q (a + L) := by simp [show a + L ≠ u by omega]
      rw [this]
      omega

/-- **An injection into earlier instants of the window counts**: if each
`P`-instant of `[a, a + L)` maps, injectively, to a `Q`-instant of the window at
or before it, there are no more `P`-instants than `Q`-instants. -/
theorem cnt_inj {P : Nat → Bool} {a : Nat} (f : Nat → Nat) :
    ∀ L (Q : Nat → Bool), (∀ t, a ≤ t → t < a + L → P t = true → a ≤ f t ∧ f t ≤ t ∧ Q (f t) = true) →
      (∀ t t', a ≤ t → t < a + L → a ≤ t' → t' < a + L → P t = true → P t' = true → f t = f t' → t = t') →
      cnt P a L ≤ cnt Q a L
  | 0, _, _, _ => Nat.le_refl _
  | L + 1, Q, hf, hinj => by
    rw [cnt_succ']
    cases hP : P (a + L) with
    | false =>
      simp only [Bool.toNat_false, Nat.add_zero]
      exact Nat.le_trans (cnt_inj f L Q (fun t h1 h2 hp => hf t h1 (by omega) hp)
        (fun t t' h1 h2 h3 h4 => hinj t t' h1 (by omega) h3 (by omega))) (cnt_prefix _ _ (Nat.le_succ _))
    | true =>
      obtain ⟨hu1, hu2, hQu⟩ := hf (a + L) (by omega) (by omega) hP
      let Q' : Nat → Bool := fun t => Q t && decide (t ≠ f (a + L))
      have ih := cnt_inj f L Q' (fun t h1 h2 hp => by
          obtain ⟨g1, g2, g3⟩ := hf t h1 (by omega) hp
          refine ⟨g1, g2, ?_⟩
          simp only [Q', g3, Bool.true_and, decide_eq_true_eq]
          intro he
          have := hinj t (a + L) h1 (by omega) (by omega) (by omega) hp hP he
          omega)
        (fun t t' h1 h2 h3 h4 => hinj t t' h1 (by omega) h3 (by omega))
      have hrm : cnt Q' a (L + 1) + 1 = cnt Q a (L + 1) := cnt_remove Q (L + 1) hu1 (by omega) hQu
      have hQ'm : cnt Q' a L ≤ cnt Q' a (L + 1) := cnt_prefix _ _ (Nat.le_succ _)
      simp only [Bool.toNat_true]
      omega

/-! ## Moves and the CPUs visited -/

/-- `j`'s home changes at `t`, after the window's first instant `r`. -/
def chg (home : Job n → Nat → Option (Fin m)) (j : Job n) (r t : Nat) : Bool :=
  decide (r < t ∧ home j t ≠ home j (t - 1))

/-- **A job is at home on at most one CPU more than it moves.** -/
theorem visits_of_moves (home : Job n → Nat → Option (Fin m)) (j : Job n) (r : Nat) :
    ∀ L, ∃ V : List (Fin m), V.Nodup ∧ V.length ≤ cnt (chg home j r) r L + min L 1 ∧
      ∀ e < L, ∀ c, home j (r + e) = some c → c ∈ V
  | 0 => ⟨[], List.nodup_nil, Nat.zero_le _, fun e he => absurd he (Nat.not_lt_zero _)⟩
  | L + 1 => by
    obtain ⟨V, hVn, hVl, hV⟩ := visits_of_moves home j r L
    have hle : cnt (chg home j r) r L ≤ cnt (chg home j r) r (L + 1) := cnt_prefix _ _ (Nat.le_succ _)
    cases hh : home j (r + L) with
    | none =>
      have : min L 1 ≤ min (L + 1) 1 := by omega
      exact ⟨V, hVn, by omega, fun e he c hc => by
        by_cases heL : e = L
        · subst heL; rw [hh] at hc; cases hc
        · exact hV e (by omega) c hc⟩
    | some c =>
      have : min L 1 ≤ min (L + 1) 1 := by omega
      by_cases hc : c ∈ V
      · exact ⟨V, hVn, by omega, fun e he c' hc' => by
          by_cases heL : e = L
          · subst heL; rw [hh] at hc'; cases hc'; exact hc
          · exact hV e (by omega) c' hc'⟩
      · refine ⟨c :: V, List.nodup_cons.mpr ⟨hc, hVn⟩, ?_, fun e he c' hc' => ?_⟩
        · simp only [List.length_cons]
          by_cases hL0 : L = 0
          · subst hL0
            have h0 : cnt (chg home j r) r 0 = 0 := rfl
            have : V.length = 0 := by omega
            simp only [Nat.zero_add, Nat.min_self]
            omega
          · have hchg : chg home j r (r + L) = true := by
              simp only [chg, decide_eq_true_eq]
              refine ⟨by omega, fun heq => ?_⟩
              rw [hh, show r + L - 1 = r + (L - 1) by omega] at heq
              exact hc (hV (L - 1) (by omega) c heq.symm)
            rw [cnt_succ', hchg]
            simp only [Bool.toNat_true]
            have : min (L + 1) 1 = 1 := by omega
            have : min L 1 = 1 := by omega
            omega
        · by_cases heL : e = L
          · subst heL; rw [hh] at hc'; cases hc'; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hV e (by omega) c' hc')

/-! ## The premise and the derived bound -/

/-- **Moves follow events** (cluster key `moves_on_events`): each change of
`j`'s home in `[a, a + L)` maps, injectively, to an instant of the window at or
before it at which some job of the cluster is released or completes. -/
def MovesOnEvents (g : GRun n m) (home : Job n → Nat → Option (Fin m)) (j : Job n) (a L : Nat) : Prop :=
  ∃ f : Nat → Nat,
    (∀ t, a ≤ t → t < a + L → chg home j a t = true →
      a ≤ f t ∧ f t ≤ t ∧ ∃ j' : Job n, g.release j'.task j'.index = f t ∨ g.completesAt j' (f t)) ∧
    (∀ t t', a ≤ t → t < a + L → a ≤ t' → t' < a + L → chg home j a t = true → chg home j a t' = true →
      f t = f t' → t = t')

/-- The derived migration bound: every task's events in a window of length `L`. -/
def evAll (τ : Fin n → GTask) (L : Nat) : Nat :=
  ((List.finRange n).map fun i => 2 * eta (τ i).period (τ i).jitter L + 1).sum

/-- **The moves are at most `evAll`, so a job is at home on at most
`evAll + 1` CPUs**, when every task is claimed. -/
theorem moves_visits {g : GRun n m} (h : Basic τ g) (hs : Shape τ claimed R) (hall : ∀ i, claimed i = true)
    {home : Job n → Nat → Option (Fin m)} {j : Job n} {r Rk : Nat} (hd : DoneBefore g claimed R (r + Rk))
    (hmv : MovesOnEvents g home j r Rk) : Visits home j r Rk (evAll τ Rk) := by
  by_cases hR : Rk = 0
  · subst hR
    exact ⟨[], List.nodup_nil, Nat.zero_le _, fun e he => absurd he (Nat.not_lt_zero _)⟩
  obtain ⟨V, hVn, hVl, hV⟩ := visits_of_moves home j r Rk
  have : min Rk 1 ≤ 1 := Nat.min_le_right _ _
  refine ⟨V, hVn, ?_, hV⟩
  obtain ⟨f, hf, hinj⟩ := hmv
  let Q : Nat → Bool := fun t => (List.finRange n).any fun i =>
    (List.range (r + Rk)).any fun idx => relNear g 1 i idx t || comNear g 1 i idx t
  have hmoves := cnt_inj (P := chg home j r) (a := r) f Rk Q (fun t h1 h2 hp => by
      obtain ⟨g1, g2, ⟨i, jx⟩, hk⟩ := hf t h1 h2 hp
      dsimp only at hk
      refine ⟨g1, g2, List.any_eq_true.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
      obtain ⟨hT, _, _⟩ := hs i (hall i)
      have hre : g.release i jx ≤ f t := by
        rcases hk with he' | hc
        · exact Nat.le_of_eq he'
        · obtain ⟨c, hcr⟩ := runs_of_on (completesAt_on hc)
          exact (h.only_pending _ c _ hcr).1
      have := index_le_nominal (h.releases i) hT jx
      have := (h.releases i).not_early jx
      refine List.any_eq_true.mpr ⟨jx, List.mem_range.mpr (by omega), ?_⟩
      rcases hk with he' | hc
      · simp only [relNear, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (by omega)
      · simp only [comNear, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
        exact Or.inr ⟨0, by omega, by omega, by simpa using hc⟩) hinj
  have hcov := cnt_cover (List.finRange n)
    (fun i t => (List.range (r + Rk)).any fun idx => relNear g 1 i idx t || comNear g 1 i idx t)
    (p := Q) (a := r) Rk fun e _ hq => by
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hq
      exact ⟨i, List.mem_finRange i, hi⟩
  have hev : cnt Q r Rk ≤ evAll τ Rk := by
    refine Nat.le_trans hcov (sum_le_mem fun i _ => ?_)
    have := task_events (Δ := 1) h hs hd (hall i) (Nat.le_refl _) (by omega)
    simpa using this
  omega

/-- **Bertogna and Cirinei on `m` CPUs with interrupt sources, a held job's
CPUs bounded by the cluster's events** (scope note v1.4, B2). On a run whose
held escape is the job's home CPU, whose sources keep their affinity, and whose
moves follow events, with every task claimed, every job of a claimed task is
done within its claim of its release, each claim's held instants charged
`heldChargeBy srcs aff (evAll τ (R k)) (R k)`. -/
theorem global_irq_moves_sound {g : IRun n m srcs.length} {home : Job n → Nat → Option (Fin m)}
    (h : ObeysIrqBy Δ τ srcs g (g.heldOn home)) {aff : Fin srcs.length → List (Fin m)} (haff : AffOk g aff)
    (hc : ClaimsIrqBy Δ τ m srcs (fun k => heldChargeBy srcs aff (evAll τ (R k)) (R k)) claimed R)
    (hall : ∀ i, claimed i = true)
    (hmv : ∀ k idx, MovesOnEvents g.toGRun home ⟨k, idx⟩ (g.release k idx) (R k))
    {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) :=
  global_irq_by_d_sound h hc (fun k hk idx hd => held_by_le h (hc.facts hk).1 haff
    (moves_visits h.toBasic hc.shape hall hd (hmv k idx))) hk idx

end RlmProofs.Rta.Global
