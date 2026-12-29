import RlmProofs.Rta.GlobalNp

/-!
# FIFO suspension locks on a global-FP cluster (#151, scope note v1.6, P1)

A job that requests a lock held by another **suspends**. Under a boosted FIFO
suspension lock (FMLP-long's shape) it waits in FIFO order, and a holder is
**boosted** above every job not holding a lock. So a holder never waits for a
CPU behind non-boosted work. With at most `m` locks every boosted holder has a
CPU; scope note v1.6 refuses more locks than CPUs.

**The run's requests.** Each job has a list of requests (`Req`): a lock, the
instant it asks (`issue`), the instant it gets the lock (`grant`) and the
instant it gives it back (`done`). The premises (`LockRules`):
- a hold lasts at most `Lw ℓ` instants of wall-clock time: the decoder's stated
  hold, measured with interrupts on, plus the cluster's longest non-preemptible
  section, which a boosted holder cannot preempt (L1);
- a task has at most one request outstanding at a time, by `nests: false` and
  one thread per task (L2);
- **FIFO**: while a request waits, the lock is held by a request issued before
  it (a waiter waits only behind earlier requests, and not while the lock is
  free);
- a job's requests lie inside its life: issued after its release, and the job
  is unfinished while it holds;
- a job of task `i` makes at most `nreq i ℓ` requests to lock `ℓ`.

**The waits are bounded** (`wait_le`). While `y` waits, the lock is held by an
earlier request still outstanding when `y` was issued, at most one per other
task using the lock. So a request waits at most `(q_ℓ − 1) · Lw ℓ`, and a job of
`k` at most `S_k = Σ_ℓ nreq k ℓ · (q_ℓ − 1) · Lw ℓ` (`suspended_le`).

**Boost blocking is bounded** (`lowerHeld_le`). A CPU running a boosted holder
is not slack. While it runs a holder less urgent than `j`, `j` may wait, and the
instants are the holds of less urgent jobs overlapping `j`'s window. A job of a
claimed task `i` holds within its own life, so the jobs of `i` whose holds can
reach `[r, r + R_k)` are released in a window of length `R_k + R_i − 1`, giving
`P_k = Σ over less urgent i of η_i(R_k + R_i − 1) · Σ_ℓ nreq i ℓ · Lw ℓ`. This is
a union bound, as the scope note allows. It needs every less urgent task that
takes a lock to be claimed, since an unclaimed backlog has no such bound.

**The rule** (`ObeysLock`) is `ObeysNp`'s, with a CPU running a boosted job not
slack and a suspended job excused. It implies `ObeysNp` with the held escape
widened by the suspended and boost-blocked instants (`ObeysLock.toNp`), so
`global_np_sound` gives the bound (`global_lock_sound`), with a held charge of
`H + S + P`. With a suspension lock in the cluster the section anchors must
include those instants: a job that resumes from a wait or a boost block can
meet sections that started meanwhile. So `holds` is true there, and
`hold_resumes_on_event` is not available.

Interference is unchanged. Other jobs still run only in their windows, for at
most their cost, which includes their own holds (s-oblivious), and their
response bounds include their waits.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask}

/-- A lock request: its lock, when it is asked for, granted and given back. -/
structure Req where
  lock : Nat
  issue : Nat
  grant : Nat
  done : Nat
deriving DecidableEq, Repr

/-- `x` is held at `t`. -/
def Req.holding (x : Req) (t : Nat) : Bool := decide (x.grant ≤ t ∧ t < x.done)

/-- `x` waits at `t`. -/
def Req.waiting (x : Req) (t : Nat) : Bool := decide (x.issue ≤ t ∧ t < x.grant)

/-- The tasks that take lock `ℓ`. -/
def lockUsers (nreq : Fin n → Nat → Nat) (ℓ : Nat) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (0 < nreq i ℓ)

/-- **The premises on a run's requests.** -/
structure LockRules (g : GRun n m) (reqs : Job n → List Req) (nl : Nat) (nreq : Fin n → Nat → Nat)
    (Lw : Nat → Nat) : Prop where
  wf : ∀ j, ∀ x ∈ reqs j, x.issue ≤ x.grant ∧ x.grant ≤ x.done
  lock_lt : ∀ j, ∀ x ∈ reqs j, x.lock < nl
  hold_len : ∀ j, ∀ x ∈ reqs j, x.done ≤ x.grant + Lw x.lock
  count : ∀ j ℓ, ((reqs j).filter fun x => decide (x.lock = ℓ)).length ≤ nreq j.task ℓ
  one_out : ∀ j j', ∀ x ∈ reqs j, ∀ x' ∈ reqs j', j.task = j'.task →
    x.issue ≤ x'.issue → x'.issue < x.done → j = j' ∧ x = x'
  fifo : ∀ j, ∀ y ∈ reqs j, ∀ t, y.issue ≤ t → t < y.grant →
    ∃ j', ∃ x ∈ reqs j', x.lock = y.lock ∧ x.issue < y.issue ∧ x.grant ≤ t ∧ t < x.done
  in_job : ∀ j, ∀ x ∈ reqs j, g.release j.task j.index ≤ x.issue ∧
    ∀ t, t < x.done → g.service j t < g.cost j

/-! ## Sums over requests -/

theorem sum_map_const {α : Type} (L : List α) (c : Nat) : (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sum_range_ite (a c : Nat) : ∀ N, a < N → ((List.range N).map fun ℓ => if ℓ = a then c else 0).sum = c
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases hN : a = N
    · subst hN
      have : ((List.range a).map fun ℓ => if ℓ = a then c else 0).sum = 0 := by
        refine Nat.le_zero.mp (Nat.le_trans (sum_le_mem (g := fun _ => 0) fun ℓ hℓ => ?_)
          (Nat.le_of_eq (sum_zero fun _ _ => rfl)))
        have := List.mem_range.mp hℓ
        simp [show ℓ ≠ a by omega]
      simp [this]
    · rw [sum_range_ite a c N (by omega)]
      simp [show N ≠ a from fun e => hN e.symm]

/-- **A list's weighted sum, by lock.** -/
theorem sum_by_lock (w : Nat → Nat) (nl : Nat) :
    ∀ L : List Req, (∀ x ∈ L, x.lock < nl) →
      (L.map fun x => w x.lock).sum =
        ((List.range nl).map fun ℓ => (L.filter fun x => decide (x.lock = ℓ)).length * w ℓ).sum
  | [], _ => by simp; exact (sum_zero fun _ _ => rfl).symm
  | x :: L, h => by
    have ih := sum_by_lock w nl L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    have e : ((List.range nl).map fun ℓ => ((x :: L).filter fun y => decide (y.lock = ℓ)).length * w ℓ) =
        ((List.range nl).map fun ℓ => (if ℓ = x.lock then w ℓ else 0) +
          (L.filter fun y => decide (y.lock = ℓ)).length * w ℓ) := by
      refine List.map_congr_left fun ℓ _ => ?_
      by_cases hl : x.lock = ℓ
      · subst hl; simp [Nat.add_mul, Nat.add_comm]
      · simp [hl, show ℓ ≠ x.lock from fun e => hl e.symm]
    rw [e, sum_add, ← ih, show ((List.range nl).map fun ℓ => if ℓ = x.lock then w ℓ else 0).sum = w x.lock by
      have := sum_range_ite x.lock (w x.lock) nl hx
      rw [← this]
      congr 1
      refine List.map_congr_left fun ℓ _ => ?_
      by_cases hl : ℓ = x.lock <;> simp [hl]]
    simp

/-- **A job's requests weigh at most its task's stated counts.** -/
theorem reqs_weight_le {g : GRun n m} {reqs : Job n → List Req} {nl : Nat} {nreq : Fin n → Nat → Nat}
    {Lw : Nat → Nat} (hl : LockRules g reqs nl nreq Lw) (w : Nat → Nat) (j : Job n) :
    ((reqs j).map fun x => w x.lock).sum ≤ ((List.range nl).map fun ℓ => nreq j.task ℓ * w ℓ).sum := by
  rw [sum_by_lock w nl (reqs j) (hl.lock_lt j)]
  exact sum_le_mem fun ℓ _ => Nat.mul_le_mul_right _ (hl.count j ℓ)

/-! ## The waits -/

/-- The wait charge of a job of `k`: `S_k = Σ_ℓ nreq k ℓ · (q_ℓ − 1) · Lw ℓ`. -/
def waitCharge (nl : Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat) (k : Fin n) : Nat :=
  ((List.range nl).map fun ℓ => nreq k ℓ * (((lockUsers nreq ℓ).length - 1) * Lw ℓ)).sum

/-- The holds of a job of `k`: `Σ_ℓ nreq k ℓ · Lw ℓ`. -/
def holdWeight (nl : Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat) (k : Fin n) : Nat :=
  ((List.range nl).map fun ℓ => nreq k ℓ * Lw ℓ).sum

/-- `j` waits on one of its requests at `t`. -/
def suspended (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool := (reqs j).any fun y => y.waiting t

/-- `j` holds a lock at `t`: it is boosted. -/
def boosted (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool := (reqs j).any fun x => x.holding t

section
variable {g : GRun n m} {reqs : Job n → List Req} {nl : Nat} {nreq : Fin n → Nat → Nat} {Lw : Nat → Nat}

theorem mem_lockUsers (hl : LockRules g reqs nl nreq Lw) {j : Job n} {x : Req} (hx : x ∈ reqs j) :
    j.task ∈ lockUsers nreq x.lock := by
  refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
  have hmem : x ∈ (reqs j).filter fun y => decide (y.lock = x.lock) := List.mem_filter.mpr ⟨hx, by simp⟩
  exact Nat.lt_of_lt_of_le (List.length_pos_of_mem hmem) (hl.count j x.lock)

/-- **One request waits at most `(q_ℓ − 1) · Lw ℓ`**: behind at most one
earlier request of each other task using the lock. -/
theorem wait_le (hl : LockRules g reqs nl nreq Lw) {j : Job n} {y : Req} (hy : y ∈ reqs j) (a L : Nat) :
    cnt y.waiting a L ≤ ((lockUsers nreq y.lock).length - 1) * Lw y.lock := by
  classical
  let Wt : Fin n → Nat → Prop := fun i t => ∃ j', ∃ x ∈ reqs j', j'.task = i ∧ x.lock = y.lock ∧
    x.issue < y.issue ∧ y.issue < x.done ∧ x.grant ≤ t ∧ t < x.done
  have hcov := cnt_cover ((lockUsers nreq y.lock).erase j.task) (fun i t => decide (Wt i t)) (p := y.waiting)
    (a := a) L fun e _ hw => by
      simp only [Req.waiting, decide_eq_true_eq] at hw
      obtain ⟨j', x, hx, hxl, hxi, hxg, hxd⟩ := hl.fifo j y hy (a + e) hw.1 hw.2
      have hne : j'.task ≠ j.task := fun heq => by
        have := (hl.one_out j' j x hx y hy heq (by omega) (by omega)).2
        subst this; omega
      refine ⟨j'.task, List.mem_erase_of_ne hne |>.mpr (hxl ▸ mem_lockUsers hl hx), ?_⟩
      exact decide_eq_true ⟨j', x, hx, rfl, hxl, hxi, by omega, hxg, hxd⟩
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem (g := fun _ => Lw y.lock) fun i _ => ?_) ?_)
  · by_cases hex : ∃ j0, ∃ x0 ∈ reqs j0, j0.task = i ∧ x0.lock = y.lock ∧ x0.issue < y.issue ∧ y.issue < x0.done
    · obtain ⟨j0, x0, hx0, hj0, hl0, hi0, hd0⟩ := hex
      have := cnt_le_inside (p := fun t => decide (Wt i t)) (a := a) (lo := x0.grant) (hi := x0.done) L
        fun e _ hp => by
          obtain ⟨j1, x1, hx1, hj1, _, hi1, hd1, hg1, ht1⟩ := of_decide_eq_true hp
          have hsame : x1 = x0 := by
            rcases Nat.le_total x0.issue x1.issue with h01 | h10
            · exact ((hl.one_out j0 j1 x0 hx0 x1 hx1 (by rw [hj0, hj1]) h01 (by omega)).2).symm
            · exact (hl.one_out j1 j0 x1 hx1 x0 hx0 (by rw [hj0, hj1]) h10 (by omega)).2
          subst hsame
          exact ⟨hg1, ht1⟩
      have hlen := hl.hold_len j0 x0 hx0
      rw [hl0] at hlen
      omega
    · refine Nat.le_trans (Nat.le_of_eq (cnt_none L fun e _ => ?_)) (Nat.zero_le _)
      refine decide_eq_false fun ⟨j1, x1, hx1, hj1, hl1, hi1, hd1, _⟩ => hex ⟨j1, x1, hx1, hj1, hl1, hi1, hd1⟩
  · rw [sum_map_const, List.length_erase_of_mem (mem_lockUsers hl hy)]
    exact Nat.le_refl _

/-- **A job of `k` waits at most `S_k`.** -/
theorem suspended_le (hl : LockRules g reqs nl nreq Lw) (j : Job n) (a L : Nat) :
    cnt (suspended reqs j) a L ≤ waitCharge nl nreq Lw j.task := by
  have hcov := cnt_cover (reqs j) (fun y => y.waiting) (p := suspended reqs j) (a := a) L fun e _ hp => by
    obtain ⟨y, hy, hw⟩ := List.any_eq_true.mp hp
    exact ⟨y, hy, hw⟩
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem fun y hy => wait_le hl hy a L) ?_)
  have := reqs_weight_le hl (fun ℓ => ((lockUsers nreq ℓ).length - 1) * Lw ℓ) j
  exact this

/-- **A job holds locks for at most `Σ_ℓ nreq · Lw ℓ` instants.** -/
theorem boosted_le (hl : LockRules g reqs nl nreq Lw) (j : Job n) (a L : Nat) :
    cnt (boosted reqs j) a L ≤ holdWeight nl nreq Lw j.task := by
  have hcov := cnt_cover (reqs j) (fun x => x.holding) (p := boosted reqs j) (a := a) L fun e _ hp => by
    obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp hp
    exact ⟨x, hx, hh⟩
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem fun x hx => ?_) (reqs_weight_le hl Lw j))
  have := cnt_le_inside (p := x.holding) (a := a) (lo := x.grant) (hi := x.done) L fun e _ hp => by
    simp only [Req.holding, decide_eq_true_eq] at hp; exact hp
  have := hl.hold_len j x hx
  omega

end

/-! ## Boost blocking -/

open Classical in
/-- Some job less urgent than `j` holds a lock at `t`. -/
noncomputable def lowerHeld (τ : Fin n → GTask) (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool :=
  decide (∃ j' : Job n, (τ j.task).prio < (τ j'.task).prio ∧ boosted reqs j' t = true)

/-- The boost-blocking charge of a job of `k`:
`P_k = Σ over less urgent i of η_i(R_k + R_i − 1) · Σ_ℓ nreq i ℓ · Lw ℓ`. -/
def lowerCharge (τ : Fin n → GTask) (R : Fin n → Nat) (nl : Nat) (nreq : Fin n → Nat → Nat)
    (Lw : Nat → Nat) (k : Fin n) : Nat :=
  ((List.finRange n).map fun i => if (τ k).prio < (τ i).prio then
    eta (τ i).period (τ i).jitter (R k + R i - 1) * holdWeight nl nreq Lw i else 0).sum

theorem term_le_sum {α : Type} {L : List α} {f : α → Nat} {a : α} (ha : a ∈ L) : f a ≤ (L.map f).sum := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

section
variable {g : GRun n m} {reqs : Job n → List Req} {nl : Nat} {nreq : Fin n → Nat → Nat} {Lw : Nat → Nat}

/-- A task whose holds weigh nothing never holds a lock. -/
theorem not_boosted_of_weight (hl : LockRules g reqs nl nreq Lw) {j : Job n}
    (hw : holdWeight nl nreq Lw j.task = 0) (t : Nat) : boosted reqs j t = false := by
  refine List.any_eq_false.mpr fun x hx hh => ?_
  simp only [Req.holding, decide_eq_true_eq] at hh
  have hlt := hl.lock_lt j x hx
  have hterm := term_le_sum (f := fun ℓ => nreq j.task ℓ * Lw ℓ) (List.mem_range.mpr hlt)
  have hpos : 0 < nreq j.task x.lock := by
    have hmem : x ∈ (reqs j).filter fun y => decide (y.lock = x.lock) := List.mem_filter.mpr ⟨hx, by simp⟩
    exact Nat.lt_of_lt_of_le (List.length_pos_of_mem hmem) (hl.count j x.lock)
  have hL : Lw x.lock = 0 := by
    unfold holdWeight at hw
    have : nreq j.task x.lock * Lw x.lock = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h
    · omega
    · exact h
  have := hl.hold_len j x hx
  omega

/-- **The instants at which a less urgent job holds a lock, in a window of a
job of `k`, are at most `P_k`**, when every less urgent task that takes a lock
is claimed. -/
theorem lowerHeld_le (h : Basic τ g) (hl : LockRules g reqs nl nreq Lw) {claimed : Fin n → Bool}
    {R : Fin n → Nat} (hs : Shape τ claimed R) {k : Fin n}
    (hlow : ∀ i, (τ k).prio < (τ i).prio → 0 < holdWeight nl nreq Lw i → claimed i = true)
    {j : Job n} (hj : j.task = k) {r : Nat} (hd : DoneBefore g claimed R (r + R k)) :
    cnt (lowerHeld τ reqs j) r (R k) ≤ lowerCharge τ R nl nreq Lw k := by
  classical
  generalize hRk : R k = Rk at hd
  let P : Fin n → Nat → Bool := fun i t =>
    decide ((τ k).prio < (τ i).prio ∧ ∃ idx, boosted reqs ⟨i, idx⟩ t = true)
  have hcov := cnt_cover (List.finRange n) P (p := lowerHeld τ reqs j) (a := r) Rk fun e _ hp => by
    obtain ⟨⟨i, idx⟩, hlt, hb⟩ := of_decide_eq_true hp
    exact ⟨i, List.mem_finRange i, decide_eq_true ⟨hj ▸ hlt, idx, hb⟩⟩
  unfold lowerCharge
  rw [hRk]
  refine Nat.le_trans hcov (sum_le_mem fun i _ => ?_)
  by_cases hli : (τ k).prio < (τ i).prio
  · simp only [hli, ↓reduceIte]
    by_cases hw : holdWeight nl nreq Lw i = 0
    · rw [hw, Nat.mul_zero]
      refine Nat.le_of_eq (cnt_none Rk fun e _ => decide_eq_false fun ⟨_, idx, hb⟩ => ?_)
      rw [not_boosted_of_weight hl (j := ⟨i, idx⟩) hw] at hb
      cases hb
    have hic := hlow i hli (by omega)
    obtain ⟨hT, _, _⟩ := hs i hic
    by_cases hR0 : Rk = 0
    · subst hR0; simp [cnt, countTo, sumTo]
    let a := r + 1 - R i
    let rel : Nat → Bool := fun idx => decide (a ≤ g.release i idx ∧ g.release i idx < a + (r + Rk - a))
    -- a job of `i` holds in the window only if released in `[a, r + Rk)`
    have hcov2 := cnt_cover (List.range (r + Rk)) (fun idx t => boosted reqs ⟨i, idx⟩ t) (p := P i) (a := r) Rk
      fun e he hp => by
        obtain ⟨_, idx, hb⟩ := of_decide_eq_true hp
        obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp hb
        simp only [Req.holding, decide_eq_true_eq] at hh
        have hw' := hl.wf _ x hx
        have hin := (hl.in_job _ x hx).1
        dsimp only at hin
        have := index_le_nominal (h.releases i) hT idx
        have := (h.releases i).not_early idx
        exact ⟨idx, List.mem_range.mpr (by omega), hb⟩
    refine Nat.le_trans hcov2 ?_
    have hper : ∀ idx, cnt (fun t => boosted reqs ⟨i, idx⟩ t) r Rk ≤
        if rel idx then holdWeight nl nreq Lw i else 0 := by
      intro idx
      cases hrel : rel idx
      · refine Nat.le_of_eq (cnt_none Rk fun e he => ?_)
        refine List.any_eq_false.mpr fun x hx hh => ?_
        simp only [Req.holding, decide_eq_true_eq] at hh
        have hw' := hl.wf _ x hx
        obtain ⟨hin, hun⟩ := hl.in_job _ x hx
        dsimp only at hin
        have hpend := hun (r + e) hh.2
        -- unfinished at `r + e`, so released after `r + e - R i`
        have hlate : r + e < g.release i idx + R i := by
          apply Nat.lt_of_not_le
          intro hge
          by_cases hdue : g.release i idx + R i < r + Rk
          · have hdn := hd i idx hic hdue
            have := service_mono (g := g) ⟨i, idx⟩ hge
            omega
          · omega
        simp only [rel, decide_eq_false_iff_not, not_and] at hrel
        exact hrel (by omega) (by omega)
      · simp only [↓reduceIte]
        exact boosted_le hl ⟨i, idx⟩ r Rk
    refine Nat.le_trans (sum_le (List.range (r + Rk)) hper) ?_
    have hcnt : countTo rel (r + Rk) ≤ eta (τ i).period (τ i).jitter (Rk + R i - 1) :=
      Nat.le_trans ((h.releases i).releases_in_window hT a (r + Rk - a) (r + Rk))
        (eta_mono _ _ (by simp only [a]; omega))
    rw [sum_range_const]
    exact Nat.mul_le_mul_right _ hcnt
  · simp only [hli, ↓reduceIte]
    refine Nat.le_of_eq (cnt_none Rk fun e _ => decide_eq_false fun ⟨hl', _⟩ => hli hl')

end

/-! ## The rule -/

/-- The held escape widened by the job's waits and by less urgent holders. -/
noncomputable def heldLock (τ : Fin n → GTask) (reqs : Job n → List Req) (held : Job n → Nat → Bool)
    (j : Job n) (t : Nat) : Bool :=
  held j t || suspended reqs j t || lowerHeld τ reqs j t

/-- **The rule with sections and FIFO suspension locks.** `ObeysNp`'s, with a
CPU running a boosted holder not slack, and a job waiting on a lock excused. -/
structure ObeysLock (Δ : Nat) (τ : Fin n → GTask) (srcs : List IrqSrc) (g : IRun n m srcs.length)
    (held : Job n → Nat → Bool) (np : Job n → Nat → Bool) (B : Fin n → Nat) (holds : Bool)
    (reqs : Job n → List Req) : Prop extends Basic τ g.toGRun where
  handler_free : ∀ t c s, g.irq t c = some s → g.runs t c = none
  nonreentrant : ∀ t c c' s, g.irq t c = some s → g.irq t c' = some s → c = c'
  src_releases : ∀ s, Releases srcs[s].period srcs[s].jitter (g.srcNominal s) (g.srcRelease s)
  src_live : ∀ s t, g.active s t = true →
    g.srcRelease s (g.srcOwn s t) ≤ t ∧ t < g.srcRelease s (g.srcOwn s t) + srcs[s].resp
  src_cost : ∀ s k M, countTo (fun t => g.active s t && decide (g.srcOwn s t = k)) M ≤ srcs[s].cost
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    TrulySlack τ g (fun j' t => np j' t || boosted reqs j' t) j t →
    (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ held j t = true ∨ suspended reqs j t = true
  np_block : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    ¬ TrulySlack τ g (fun j' t => np j' t || boosted reqs j' t) j t → InSection τ g np j t →
    NpAnchored τ g (heldLock τ reqs held) B holds j t ∨ heldLock τ reqs held j t = true

/-- **The rule with locks keeps the rule with sections**, its held escape
widened by the waits and the less urgent holders. -/
theorem ObeysLock.toNp {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds reqs}
    (h : ObeysLock Δ τ srcs g held np B holds reqs) : ObeysNp Δ τ srcs g (heldLock τ reqs held) np B holds where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff hts := by
    obtain ⟨c, hirq, hc⟩ := hts
    have hfull : TrulySlack τ g (fun j' t => np j' t || boosted reqs j' t) j t →
        (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ heldLock τ reqs held j t = true := fun ht =>
      (h.lag t j hr hs hoff ht).imp_right fun hh => by
        rcases hh with hh | hh <;> simp [heldLock, hh]
    rcases hc with hn | ⟨j', hr', hp, hnp⟩
    · exact hfull ⟨c, hirq, Or.inl hn⟩
    · cases hb : boosted reqs j' t
      · exact hfull ⟨c, hirq, Or.inr ⟨j', hr', hp, by simp [hnp, hb]⟩⟩
      · refine Or.inr ?_
        have : lowerHeld τ reqs j t = true := by
          classical
          exact decide_eq_true ⟨j', hp, hb⟩
        simp [heldLock, this]
  np_block t j hr hs hoff hnts hsec := by
    refine h.np_block t j hr hs hoff (fun ⟨c, hirq, hc⟩ => hnts ⟨c, hirq, ?_⟩) hsec
    rcases hc with hn | ⟨j', hr', hp, hnp⟩
    · exact Or.inl hn
    · exact Or.inr ⟨j', hr', hp, by simp only [Bool.or_eq_false_iff] at hnp; exact hnp.1⟩

/-- **Bertogna and Cirinei on `m` CPUs with interrupt sources, non-preemptible
sections and FIFO suspension locks** (scope note v1.6, P1). Each claim is
charged a held charge of `H_k + S_k + P_k`, and the section blocking on it. -/
theorem global_lock_sound {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B reqs}
    (h : ObeysLock Δ τ srcs g held np B true reqs) {nl : Nat} {nreq : Fin n → Nat → Nat} {Lw : Nat → Nat}
    (hl : LockRules g.toGRun reqs nl nreq Lw) {claimed : Fin n → Bool} {R : Fin n → Nat} {Hb : Fin n → Nat}
    (hc : ClaimsIrqBy Δ τ m srcs (fun k =>
      (Hb k + waitCharge nl nreq Lw k + lowerCharge τ R nl nreq Lw k) +
        B k * (lagEvents τ (B k) k (R k) + (Hb k + waitCharge nl nreq Lw k + lowerCharge τ R nl nreq Lw k)))
      claimed R)
    (hlow : ∀ k i, claimed k = true → (τ k).prio < (τ i).prio → 0 < holdWeight nl nreq Lw i → claimed i = true)
    (hH : ∀ k, claimed k = true → ∀ idx, DoneBefore g.toGRun claimed R (g.release k idx + R k) →
      cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hb k)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  refine global_np_sound (Hb := fun k => Hb k + waitCharge nl nreq Lw k + lowerCharge τ R nl nreq Lw k)
    h.toNp (by simpa using hc) (fun k hk idx hd => ?_) hk idx
  refine Nat.le_trans (cnt_or _ _ _ _) (Nat.add_le_add (Nat.le_trans (cnt_or _ _ _ _)
    (Nat.add_le_add (hH k hk idx hd) (suspended_le hl _ _ _))) ?_)
  exact lowerHeld_le h.toBasic hl hc.shape (hlow k · hk) rfl hd

/-- **A run with no sections and no requests keeps the rule with locks.** -/
theorem ObeysIrqBy.noLocks {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length}
    {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held) (B : Fin n → Nat) (holds : Bool) :
    ObeysLock Δ τ srcs g held (fun _ _ => false) B holds (fun _ => []) where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff := fun ⟨c, hirq, hc⟩ =>
    (h.lag t j hr hs hoff ⟨c, hirq, hc.imp_right fun ⟨j', hr', hp, _⟩ => ⟨j', hr', hp⟩⟩).imp_right Or.inl
  np_block _ _ _ _ _ _ := fun ⟨_, _, _, _, _, hnp⟩ => absurd hnp (by simp)

/-- **No requests keep the lock premises.** -/
theorem LockRules.none (g : GRun n m) (nl : Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat) :
    LockRules g (fun _ => []) nl nreq Lw where
  wf _ _ h := by cases h
  lock_lt _ _ h := by cases h
  hold_len _ _ h := by cases h
  count _ _ := by simp
  one_out _ _ _ h := by cases h
  fifo _ _ h := by cases h
  in_job _ _ h := by cases h

end RlmProofs.Rta.Global
