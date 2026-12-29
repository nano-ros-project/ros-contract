import RlmProofs.Rta.Workload

/-!
# Global fixed priority on `m` CPUs (Bertogna and Cirinei, with jitter) (#151)

Threads that may run on any of `m` identical CPUs of a cluster, scheduled by
global preemptive fixed priority. Prosa's classic tree proves this as
`bertogna_cirinei_response_time_bound_fp` (`classic/analysis/global/jitter/`,
Prosa v0.4); the definitions and hypotheses here follow it, the proof is
written anew.

**The run** ([`GRun`]): each CPU runs at most one job per instant. **The
premises** ([`Obeys`]), each a hypothesis:
* releases on a grid with jitter ([`Releases`]);
* each job has its actual cost, at most its task's `C`;
* a job runs only once released and before its actual cost is served, and on
  at most one CPU at a time;
* **work-conserving global fixed priority**: when a released, unfinished job
  does not run, every CPU runs a job at least as urgent. That is "the `m` most
  urgent ready jobs run". Linux's push and pull only approximate it; that gap
  is the realizer's premise. A narrower affinity than the whole cluster is not
  covered.

**The bound** ([`global_sound`]): claims `R k` for a set of tasks closed
upwards in urgency, each with `C k ≤ R k`, `R k + J k ≤ T k` and

  `C k + ⌊(1/m) · Σ_i min (W_i(R k)) (R k − C k + 1)⌋ ≤ R k`,

the sum over every other task at least as urgent as `k` (ties counted both
ways), with `W_i(L) = within C_i T_i (R_i + J_i) L`, Bertogna and Cirinei's
workload with the jitter added (`Rta/Workload.lean`). Then every job of a
claimed task is done (its actual cost served) within its claim of its release. The claims hold
jointly: the proof is one induction over the due instants of all of them, so
no claim is assumed of a task that is not itself checked.

Not here: the dispatch lag, non-preemptible sections, locks, affinity masks,
and callbacks that run to completion on a pool of workers (non-preemptive).
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

/-- A task of the cluster. A smaller `prio` is more urgent. -/
structure GTask where
  prio : Nat
  cost : Nat
  period : Nat
  jitter : Nat
  deriving DecidableEq, Repr

/-- A run on `m` CPUs: what each CPU runs in each instant `[t, t + 1)`. -/
structure GRun (n m : Nat) where
  nominal : Fin n → Nat → Nat
  release : Fin n → Nat → Nat
  runs : Nat → Fin m → Option (Job n)
  /-- What each job really takes: at most its task's cost. -/
  cost : Job n → Nat

variable {n m : Nat}

/-- `j` runs on some CPU at `t`. -/
def GRun.on (g : GRun n m) (j : Job n) (t : Nat) : Bool :=
  (List.finRange m).any fun c => decide (g.runs t c = some j)

/-- The task CPU `c` runs at `t`. -/
def GRun.taskAt (g : GRun n m) (t : Nat) (c : Fin m) : Option (Fin n) := (g.runs t c).map Job.task

/-- Some CPU runs a job of task `i` at `t`. -/
def GRun.onTask (g : GRun n m) (i : Fin n) (t : Nat) : Bool :=
  (List.finRange m).any fun c => decide (g.taskAt t c = some i)

/-- What `j` has run before `t`. -/
def GRun.service (g : GRun n m) (j : Job n) (t : Nat) : Nat := countTo (g.on j) t

/-- The rules a run keeps whatever its scheduler. -/
structure Basic (τ : Fin n → GTask) (g : GRun n m) : Prop where
  releases : ∀ i, Releases (τ i).period (τ i).jitter (g.nominal i) (g.release i)
  cost_le : ∀ j, g.cost j ≤ (τ j.task).cost
  only_pending : ∀ t c j, g.runs t c = some j →
    g.release j.task j.index ≤ t ∧ g.service j t < g.cost j
  one_cpu : ∀ t c c' j, g.runs t c = some j → g.runs t c' = some j → c = c'

/-- The rules a run keeps under work-conserving global fixed priority. -/
structure Obeys (τ : Fin n → GTask) (g : GRun n m) : Prop extends Basic τ g where
  work_conserving : ∀ t (j : Job n), g.release j.task j.index ≤ t →
    g.service j t < g.cost j → g.on j t = false →
    ∀ c, ∃ j', g.runs t c = some j' ∧ (τ j'.task).prio ≤ (τ j.task).prio

/-! ## Sums over lists -/

theorem sum_zero {α : Type} {L : List α} {f : α → Nat} (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sum_le_mem {α : Type} {L : List α} {f g : α → Nat} (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_mul_left {α : Type} (L : List α) (k : Nat) (f : α → Nat) :
    (L.map fun a => k * f a).sum = k * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_swap {α β : Type} (L : List α) (M : List β) (g : α → β → Nat) :
    (L.map fun a => (M.map fun b => g a b).sum).sum = (M.map fun b => (L.map fun a => g a b).sum).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_zero fun _ _ => rfl).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add M (fun b => g a b) (fun b => (L.map fun a => g a b).sum)).symm

theorem sum_eq_one {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) {x : α} (hx : x ∈ L) :
    (L.map fun i => (decide (x = i)).toNat).sum = 1 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      rw [sum_zero fun b hb => by simp only [Bool.toNat_eq_zero, decide_eq_false_iff_not]; rintro rfl; exact ha hb]
      simp
    · have hxL : x ∈ L := by simpa [hxa] using hx
      rw [ih hL' hxL]
      simp [hxa]

theorem sum_le_one {α : Type} {L : List α} (hL : L.Nodup) {P : α → Bool}
    (h : ∀ a ∈ L, ∀ b ∈ L, P a = true → P b = true → a = b) : (L.map fun a => (P a).toNat).sum ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons]
    cases hPa : P a with
    | false =>
      simp only [Bool.toNat_false, Nat.zero_add]
      exact ih hL' fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    | true =>
      rw [sum_zero fun b hb => by
        cases hPb : P b with
        | false => rfl
        | true => exact absurd (h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hPa hPb ▸ hb) ha]
      simp

theorem sum_one {α : Type} (L : List α) : (L.map fun _ => (1 : Nat)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

/-- **`m` CPUs, each on a task of `L`, no two on one task, cover `m` tasks of `L`.** -/
theorem cpus_le_tasks {L : List (Fin n)} (hL : L.Nodup) (ta : Fin m → Option (Fin n))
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

/-! ## Sums over a window -/

theorem sum_cnt {ι : Type} (L : List ι) (q : ι → Nat → Bool) (a : Nat) :
    ∀ Δ, (L.map fun i => cnt (q i) a Δ).sum = sumTo (fun e => (L.map fun i => (q i (a + e)).toNat).sum) Δ
  | 0 => by show _ = 0; exact sum_zero fun _ _ => rfl
  | Δ + 1 => by
    have hs : ∀ i, cnt (q i) a (Δ + 1) = cnt (q i) a Δ + (q i (a + Δ)).toNat := fun _ => rfl
    simp only [hs]
    rw [sum_add, sum_cnt L q a Δ]
    rfl

theorem sumTo_le {f g : Nat → Nat} : ∀ N, (∀ e < N, f e ≤ g e) → sumTo f N ≤ sumTo g N
  | 0, _ => Nat.le_refl _
  | N + 1, h => Nat.add_le_add (sumTo_le N fun e he => h e (by omega)) (h N (by omega))

theorem sumTo_mul (k : Nat) (f : Nat → Nat) : ∀ N, sumTo (fun e => k * f e) N = k * sumTo f N
  | 0 => by simp [sumTo]
  | N + 1 => by simp only [sumTo, sumTo_mul k f N, Nat.mul_add]

theorem cnt_not (p : Nat → Bool) (a : Nat) : ∀ Δ, cnt (fun t => !p t) a Δ + cnt p a Δ = Δ
  | 0 => rfl
  | Δ + 1 => by
    have ih := cnt_not p a Δ
    simp only [cnt, countTo, sumTo] at ih ⊢
    cases p (a + Δ) <;> simp <;> omega

/-- **Bertogna and Cirinei's cap.** If each of `x` instants is shared by `m`
of the `I i`, each `I i ≤ x`, then capping each at `B ≤ x` keeps `m · B`. -/
theorem capped_sum {ι : Type} (L : List ι) (I W : ι → Nat) {x B : Nat} (hB : B ≤ x) (hx : 0 < x)
    (hI : ∀ i ∈ L, I i ≤ x) (hW : ∀ i ∈ L, I i ≤ W i) (hsum : m * x ≤ (L.map I).sum) :
    m * B ≤ (L.map fun i => min (W i) B).sum := by
  have h1 : x * (m * B) ≤ B * (L.map I).sum := by
    rw [Nat.mul_left_comm x m B, Nat.mul_comm x B, ← Nat.mul_left_comm B m x]
    exact Nat.mul_le_mul_left B hsum
  have h2 : (L.map fun i => B * I i).sum ≤ (L.map fun i => x * min (W i) B).sum := by
    refine sum_le_mem fun i hi => ?_
    have hIx := hI i hi
    have hIW := hW i hi
    by_cases hIB : I i ≤ B
    · exact Nat.mul_le_mul hB (Nat.le_min.mpr ⟨hIW, hIB⟩)
    · refine Nat.le_trans (Nat.mul_le_mul_left B hIx) ?_
      rw [Nat.mul_comm B x]
      exact Nat.mul_le_mul_left x (Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩)
  rw [sum_mul_left, sum_mul_left] at h2
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hx

/-! ## The run -/

variable {τ : Fin n → GTask} {g : GRun n m}

theorem on_of_runs {t : Nat} {c : Fin m} {j : Job n} (h : g.runs t c = some j) : g.on j t = true := by
  simp only [GRun.on, List.any_eq_true, decide_eq_true_eq]
  exact ⟨c, List.mem_finRange _, h⟩

theorem runs_of_on {j : Job n} {t : Nat} (h : g.on j t = true) : ∃ c, g.runs t c = some j := by
  simp only [GRun.on, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, _, hc⟩ := h
  exact ⟨c, hc⟩

theorem runs_of_onTask {i : Fin n} {t : Nat} (h : g.onTask i t = true) :
    ∃ c j, g.runs t c = some j ∧ j.task = i := by
  simp only [GRun.onTask, List.any_eq_true, GRun.taskAt] at h
  obtain ⟨c, _, hc⟩ := h
  cases hr : g.runs t c with
  | none => simp [hr] at hc
  | some j =>
    simp only [hr, Option.map_some, Option.some.injEq, decide_eq_true_eq] at hc
    exact ⟨c, j, hr, hc⟩

theorem service_mono (j : Job n) {t t' : Nat} (h : t ≤ t') : g.service j t ≤ g.service j t' :=
  sumTo_mono _ h

theorem service_le_actual (h : Basic τ g) (j : Job n) : ∀ t, g.service j t ≤ g.cost j
  | 0 => Nat.zero_le _
  | t + 1 => by
    show countTo (g.on j) t + (g.on j t).toNat ≤ _
    cases hon : g.on j t with
    | false =>
      have := service_le_actual h j t
      simp only [GRun.service] at this
      simp only [Bool.toNat_false, Nat.add_zero]
      exact this
    | true =>
      obtain ⟨c, hc⟩ := runs_of_on hon
      have := (h.only_pending t c j hc).2
      simp only [GRun.service] at this
      simp only [Bool.toNat_true]
      omega

theorem service_le_cost (h : Basic τ g) (j : Job n) (t : Nat) : g.service j t ≤ (τ j.task).cost :=
  Nat.le_trans (service_le_actual h j t) (h.cost_le j)

theorem nominal_gap {T J : Nat} {nom rel : Nat → Nat} (hr : Releases T J nom rel) (k : Nat) :
    ∀ d, nom k + d * T ≤ nom (k + d)
  | 0 => by simp
  | d + 1 => by
    have := nominal_gap hr k d
    have := hr.apart (k + d)
    rw [Nat.succ_mul, ← Nat.add_assoc k]
    omega

theorem nominal_lt {T J : Nat} {nom rel : Nat → Nat} (hr : Releases T J nom rel) {a b : Nat}
    (hab : a < b) : nom a + T ≤ nom b := by
  have := nominal_gap hr a (b - a)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at this
  have : T ≤ (b - a) * T := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem index_le_nominal {T J : Nat} {nom rel : Nat → Nat} (hr : Releases T J nom rel) (hT : 0 < T)
    (k : Nat) : k ≤ nom k := by
  have := nominal_gap hr 0 k
  rw [Nat.zero_add] at this
  have : k ≤ k * T := Nat.le_mul_of_pos_right _ hT
  omega

/-! ## The claims -/

/-- The other tasks at least as urgent as `k`. -/
def others (τ : Fin n → GTask) (k : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => i != k && decide ((τ i).prio ≤ (τ k).prio)

theorem others_nodup (τ : Fin n → GTask) (k : Fin n) : (others τ k).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_others {τ : Fin n → GTask} {i k : Fin n} : i ∈ others τ k ↔ i ≠ k ∧ (τ i).prio ≤ (τ k).prio := by
  simp [others]

/-- Bertogna and Cirinei's workload of task `i` in a window of length `L`,
with its jitter. -/
def work (τ : Fin n → GTask) (R : Fin n → Nat) (i : Fin n) (L : Nat) : Nat :=
  within (τ i).cost (τ i).period (R i + (τ i).jitter) L

/-- The test of one claim. -/
def claimTest (τ : Fin n → GTask) (m : Nat) (R : Fin n → Nat) (k : Fin n) : Bool :=
  decide (0 < (τ k).period) && decide ((τ k).cost ≤ R k) && decide (R k + (τ k).jitter ≤ (τ k).period) &&
    decide ((τ k).cost + ((others τ k).map fun i => min (work τ R i (R k)) (R k - (τ k).cost + 1)).sum / m
      ≤ R k)

/-- What the claims give, as the induction needs it. -/
structure Claims (τ : Fin n → GTask) (m : Nat) (claimed : Fin n → Bool) (R : Fin n → Nat) : Prop where
  cpus : 0 < m
  test : ∀ k, claimed k = true → claimTest τ m R k = true
  closed : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true

variable {claimed : Fin n → Bool} {R : Fin n → Nat}

theorem Claims.facts (hc : Claims τ m claimed R) {k : Fin n} (hk : claimed k = true) :
    0 < (τ k).period ∧ (τ k).cost ≤ R k ∧ R k + (τ k).jitter ≤ (τ k).period ∧
    (τ k).cost + ((others τ k).map fun i => min (work τ R i (R k)) (R k - (τ k).cost + 1)).sum / m ≤ R k := by
  have := hc.test k hk
  simp only [claimTest, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- What each claim states of its own task, whatever the test. -/
def Shape (τ : Fin n → GTask) (claimed : Fin n → Bool) (R : Fin n → Nat) : Prop :=
  ∀ i, claimed i = true → 0 < (τ i).period ∧ (τ i).cost ≤ R i ∧ R i + (τ i).jitter ≤ (τ i).period

theorem Claims.shape (hc : Claims τ m claimed R) : Shape τ claimed R := fun _ hi =>
  have h := hc.facts hi
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Done by its due instant: every claimed job due before `d`. -/
def DoneBefore (g : GRun n m) (claimed : Fin n → Bool) (R : Fin n → Nat) (d : Nat) : Prop :=
  ∀ i idx, claimed i = true → g.release i idx + R i < d →
    g.cost ⟨i, idx⟩ ≤ g.service ⟨i, idx⟩ (g.release i idx + R i)

/-- **Two jobs of one claimed task are never both unfinished before `d`**:
the earlier is due by the later one's release. -/
theorem not_both (h : Basic τ g) (hs : Shape τ claimed R) {d : Nat} (hd : DoneBefore g claimed R d)
    {i : Fin n} (hi : claimed i = true) {a b t : Nat} (hab : a < b) (ht : t < d)
    (ha : g.service ⟨i, a⟩ t < g.cost ⟨i, a⟩) (hb : g.release i b ≤ t) : False := by
  obtain ⟨_, _, hRJ⟩ := hs i hi
  have hr := h.releases i
  have hgap := nominal_lt hr hab
  have := hr.not_early b
  have := hr.late_by a
  -- the earlier job is due by the later one's release
  have hdue : g.release i a + R i ≤ g.release i b := by omega
  have hdone := hd i a hi (by omega)
  have := service_mono (g := g) ⟨i, a⟩ (Nat.le_trans hdue hb)
  omega

/-- **The work of task `i` in `[a, a + Δ)`**, a window ending by `d`: at most
`within C T (R + J) Δ`. -/
theorem task_work (h : Basic τ g) (hs : Shape τ claimed R) {d : Nat} (hd : DoneBefore g claimed R d)
    {i : Fin n} (hi : claimed i = true) {a Δ : Nat} (had : a + Δ ≤ d) :
    cnt (g.onTask i) a Δ ≤ work τ R i Δ := by
  obtain ⟨hT, hCR, hRJ⟩ := hs i hi
  have hr := h.releases i
  unfold work
  generalize hC : (τ i).cost = C at hCR hRJ
  generalize hTi : (τ i).period = T at hT hRJ
  have hCT : C ≤ T := by omega
  by_cases hM : C + C ≤ (a + Δ) - a + (R i + (τ i).jitter)
  · have hcover := cnt_cover (List.range (a + Δ)) (fun k t => g.on ⟨i, k⟩ t) (p := g.onTask i) (a := a) Δ
      fun e he hpe => by
        obtain ⟨c, j, hj, hji⟩ := runs_of_onTask hpe
        obtain ⟨jt, jk⟩ := j
        dsimp only at hji
        subst hji
        have hp := (h.only_pending _ c _ hj).1
        have := index_le_nominal hr (hTi ▸ hT) jk
        have := hr.not_early jk
        dsimp only at hp
        exact ⟨jk, List.mem_range.mpr (by omega), on_of_runs hj⟩
    refine Nat.le_trans hcover ?_
    have hper : ∀ k, cnt (g.on ⟨i, k⟩) a Δ ≤
        min C (min (g.nominal i k + (R i + (τ i).jitter) - a) ((a + Δ) - g.nominal i k)) := by
      intro k
      have hcost : cnt (g.on ⟨i, k⟩) a Δ ≤ C :=
        Nat.le_trans (cnt_le_countTo _ a Δ) (hC ▸ service_le_cost h ⟨i, k⟩ (a + Δ))
      have hafter := cnt_le_inside (p := g.on ⟨i, k⟩) (a := a) (lo := g.nominal i k) (hi := a + Δ) Δ
        fun e he hon => by
          obtain ⟨c, hcr⟩ := runs_of_on hon
          have := (h.only_pending _ c _ hcr).1
          have := hr.not_early k
          dsimp only at *
          omega
      have hbefore : cnt (g.on ⟨i, k⟩) a Δ ≤ g.nominal i k + (R i + (τ i).jitter) - a := by
        have := hr.late_by k
        by_cases hdue : g.release i k + R i < d
        · have hdn := hd i k hi hdue
          have := cnt_le_inside (p := g.on ⟨i, k⟩) (a := a) (lo := a) (hi := g.release i k + R i) Δ
            fun e he hon => by
              obtain ⟨c, hcr⟩ := runs_of_on hon
              have hs := (h.only_pending _ c _ hcr).2
              refine ⟨Nat.le_add_right _ _, Nat.not_le.mp fun hle => ?_⟩
              have := service_mono (g := g) ⟨i, k⟩ hle
              omega
          omega
        · have := cnt_le_length (g.on ⟨i, k⟩) a Δ
          omega
      omega
    refine Nat.le_trans (sum_le _ hper) ?_
    rw [range_sum_eq]
    have hw := window_sum hT hCT (Nat.le_add_right a Δ) hM (fun k => hTi ▸ hr.apart k) (a + Δ) 0
    rwa [Nat.add_sub_cancel_left] at hw
  · have hlen := cnt_le_length (g.onTask i) a Δ
    rw [Nat.add_sub_cancel_left] at hM
    have hD : Δ + (R i + (τ i).jitter) - C < T := by omega
    unfold within wcap
    rw [Nat.div_eq_of_lt hD, Nat.mod_eq_of_lt hD]
    omega

/-- **One claimed job, due at `d`, is done by then** if every claimed job due
before `d` is. -/
theorem one_job (h : Obeys τ g) (hc : Claims τ m claimed R) {k : Fin n} (hk : claimed k = true) (idx : Nat)
    (hd : DoneBefore g claimed R (g.release k idx + R k)) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  obtain ⟨hT, hCR, hRJ, hrec⟩ := hc.facts hk
  have hcl := h.cost_le ⟨k, idx⟩
  have hr := h.releases k
  generalize hrel : g.release k idx = r at hd
  generalize hRk : R k = Rk at hCR hRJ hrec hd
  apply Classical.byContradiction
  intro hlt
  have hlt : g.service ⟨k, idx⟩ (r + Rk) < g.cost ⟨k, idx⟩ := by omega
  let j : Job n := ⟨k, idx⟩
  -- `j` is unfinished through the window, and blocked where it does not run
  have hblk := cnt_not (g.on j) r Rk
  have hon : cnt (g.on j) r Rk < g.cost j := Nat.lt_of_le_of_lt (cnt_le_countTo _ r Rk) hlt
  generalize hx : cnt (fun t => !g.on j t) r Rk = x at hblk
  have hcl' : g.cost j ≤ (τ k).cost := hcl
  have hxB : Rk - (τ k).cost + 1 ≤ x := by omega
  let I : Fin n → Nat := fun i => cnt (fun t => !g.on j t && g.onTask i t) r Rk
  have hIx : ∀ i, I i ≤ x := fun i => hx ▸ cnt_mono Rk fun e _ hq => by
    simp only [Bool.and_eq_true] at hq; exact hq.1
  have hIW : ∀ i ∈ others τ k, I i ≤ work τ R i Rk := by
    intro i hi
    have hic := hc.closed i k hk (mem_others.mp hi).2
    refine Nat.le_trans (cnt_mono Rk fun e _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.2) ?_
    exact task_work h.toBasic hc.shape hd hic (Nat.le_refl _)
  -- at each blocked instant, the `m` CPUs run `m` other tasks at least as urgent
  have hsum : m * x ≤ ((others τ k).map I).sum := by
    rw [sum_cnt, ← hx, cnt, countTo, ← sumTo_mul]
    refine sumTo_le Rk fun e he => ?_
    cases hj : g.on j (r + e) with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_and, Bool.toNat_true, Nat.mul_one]
      have hpend : g.service j (r + e) < g.cost j :=
        Nat.lt_of_le_of_lt (service_mono j (by omega)) hlt
      have hwc := h.work_conserving (r + e) j (by show g.release k idx ≤ r + e; omega) hpend hj
      -- each running job is of another task, claimed, and alone of its task
      have hother : ∀ c j', g.runs (r + e) c = some j' → j'.task ≠ k := by
        intro c j' hc' hjk
        obtain ⟨jt, jk⟩ := j'
        dsimp only at hjk
        subst hjk
        have hp := h.only_pending _ c _ hc'
        dsimp only at hp
        rcases Nat.lt_trichotomy jk idx with hlt' | heq | hgt
        · exact not_both h.toBasic hc.shape hd hk hlt' (by omega) hp.2 (by omega)
        · subst heq
          have := on_of_runs hc'
          rw [hj] at this
          cases this
        · exact not_both h.toBasic hc.shape hd hk hgt (by omega) hpend (by omega)
      refine cpus_le_tasks (others_nodup τ k) (g.taskAt (r + e)) (fun c => ?_) (fun c c' i hci hci' => ?_)
      · obtain ⟨j', hj', hpr⟩ := hwc c
        exact ⟨j'.task, mem_others.mpr ⟨hother c j' hj', hpr⟩, by simp [GRun.taskAt, hj']⟩
      · simp only [GRun.taskAt, Option.map_eq_some_iff] at hci hci'
        obtain ⟨j1, h1, rfl⟩ := hci
        obtain ⟨j2, h2, ht2⟩ := hci'
        by_cases hjj : j1 = j2
        · subst hjj; exact h.one_cpu _ c c' j1 h1 h2
        · exfalso
          obtain ⟨t1, k1⟩ := j1
          obtain ⟨t2, k2⟩ := j2
          dsimp only at ht2
          rw [ht2] at h2
          have hne : k1 ≠ k2 := fun he => hjj (by rw [he, ht2])
          have hic : claimed t1 = true := hc.closed t1 k hk (by
            obtain ⟨j', hj', hpr⟩ := hwc c
            rw [h1] at hj'
            cases hj'
            exact hpr)
          have hp1 := h.only_pending _ c _ h1
          have hp2 := h.only_pending _ c' _ h2
          dsimp only at hp1 hp2
          rcases Nat.lt_or_gt_of_ne hne with h12 | h21
          · exact not_both h.toBasic hc.shape hd hic h12 (by omega) hp1.2 hp2.1
          · exact not_both h.toBasic hc.shape hd hic h21 (by omega) hp2.2 hp1.1
  have hcap := capped_sum (others τ k) I (work τ R · Rk) hxB (by omega) (fun i _ => hIx i) hIW hsum
  have hdiv : Rk - (τ k).cost + 1 ≤
      ((others τ k).map fun i => min (work τ R i Rk) (Rk - (τ k).cost + 1)).sum / m :=
    (Nat.le_div_iff_mul_le hc.cpus).mpr (by rw [Nat.mul_comm]; exact hcap)
  omega

/-- **Bertogna and Cirinei on `m` CPUs, with jitter.** On a run that keeps the
rules, every job of a claimed task is done, its actual cost served, within its
claim of its release. -/
theorem global_sound (h : Obeys τ g) (hc : Claims τ m claimed R) {k : Fin n} (hk : claimed k = true)
    (idx : Nat) : g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  have hall : ∀ d, DoneBefore g claimed R d := by
    intro d
    induction d with
    | zero => intro i idx _ h0; omega
    | succ d ih =>
      intro i idx hi hlt
      by_cases hlt' : g.release i idx + R i < d
      · exact ih i idx hi hlt'
      · have hdue : g.release i idx + R i = d := by omega
        exact one_job h hc hi idx (hdue ▸ ih)
  exact one_job h hc hk idx (hall _)

end RlmProofs.Rta.Global
