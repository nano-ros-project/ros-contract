import RlmProofs.Rta.GlobalLock

/-!
# Priority-inheritance mutexes on a global-FP cluster (#151, scope note v1.7, P2)

A job that requests a lock held by another **suspends**, and the holder
**inherits**: while a lock has a waiter, its holder is dispatched at least as
urgently as that waiter. This is a pthread `PTHREAD_PRIO_INHERIT` mutex, Linux
`rt_mutex`, the protocol the scope note calls global PIP. Unlike P1
(`GlobalLock`), a holder is not boosted above everyone: it can be preempted by
work above the priority it inherits, so a hold's **wall-clock** length has no
bound. What is bounded is the holder's **service** inside a hold: at most
`Cs i ℓ` for a job of task `i` holding lock `ℓ`, a stated fact.

**Related work.** The shape of the bound follows Easwaran and Andersson,
*Resource Sharing in Global Fixed-Priority Preemptive Multiprocessor
Scheduling*, as read in the Dagstuhl Seminar Proceedings 10071 version (DOI
10.4230/DagSemProc.10071.11). The RTSS 2009 paper of the same title and abstract
(DOI 10.1109/RTSS.2009.37) was not read. Equation numbers here are the Dagstuhl
copy's. The proof below is our own Lean argument and does not rest on the paper.
Our `η` over claimed response bounds replaces their deadline-based carry-in, so
the joint-claim premise is ours, as in every global claim here.

**Requests are not nested**, so there are **no inheritance chains**: a holder
waits on no lock while it holds one (`one_out`), so the job a waiter depends on
is the holder itself, never a job the holder waits for. The proof relies on
that: a waiting job's progress is its holder's progress.

**The run's requests** (`PiRules`), each a `Req` (lock, issue, grant, done):
- a task has at most one request outstanding (non-nested, one thread per task);
- a lock is held by at most one request at a time (`excl`);
- **priority queue** (`prio_queue`): while `y` waits, the lock's holder is a
  request of a job at least as urgent as `y`'s, or the one that already held
  the lock when `y` was issued. A lower request is never granted ahead of a
  waiting higher one; ties may go either way;
- **service-bounded holds** (`hold_service`): a job of task `i` is served at most
  `Cs i ℓ` while it holds `ℓ`;
- requests lie in their job's life, and a job of `i` makes at most `nreq i ℓ`
  requests to `ℓ`.

**Proxy progress.** While `j` waits on a lock, its holder runs on `j`'s behalf.
The lag rule is asked of `j` with "`j` or its blocker runs" in place of "`j`
runs". A waiting instant at which the blocker runs is excused and counted by
service (`proxyRuns`):
- the blocker is **less urgent** than `j`: by `prio_queue` it is the request
  that held the lock at `y`'s issue, one per request, so at most
  `Σ_ℓ nreq k ℓ · max over less urgent users of Cs` (`DB_k`, Eq. (6));
- the blocker is **at least as urgent**: it holds a lock that `j`'s task uses,
  and those instants are at most
  `Σ over claimed i at least as urgent, i ≠ k, of η_i(R_k + R_i − 1) ·
  Σ over ℓ that k uses of nreq i ℓ · Cs i ℓ` (`dsr_k`, Eq. (7)).

**Inherited work below.** A CPU running a less urgent job that holds a lock with
a user more urgent than `j` (its ceiling above `j`, `ceilAbove`) is not slack: it
may run at a priority inherited from above `j`. Those instants are at most
`Σ over claimed less urgent i of η_i(R_k + R_i − 1) · Σ over ℓ with ceiling
above k of nreq i ℓ · Cs i ℓ` (`Ilp'_k`), undivided. Eq. (10) divides its `Ilp`
by `m`, so this stage-1 charge is looser by up to `m`.

**More anchors.** With `Δ > 0` a blocker must be dispatched when `j` asks for a
lock (the holder inherits then) and when `j` is granted (it runs again). Neither
is a `LagEvent`. The lag rule therefore also excuses the `Δ` instants after each
issue and grant of `j`'s requests (`nearReq`), at most `2 · Δ · N_k` with
`N_k = Σ_ℓ nreq k ℓ`: the scope note's `E' = E + 2 · N_k` at `Δ` instants per
anchor. These instants enter the held charge, so the section anchors count them
instant by instant, `B_k · 2 · Δ · N_k` where `B_k · 2 · N_k` would do: sound,
and looser at `Δ > 1`. At `Δ = 0` they are empty.

**The rule** (`ObeysPi`) is `ObeysNp`'s with these escapes. It implies `ObeysNp`
with the held escape widened by them (`ObeysPi.toNp`), so `global_np_sound`
gives the bound (`global_pi_sound`) with a held charge of
`H_k + 2·Δ·N_k + DB_k + dsr_k + Ilp'_k`. Hold stretches stay section anchors
(`holds = true`): a grant is not an event, so `hold_resumes_on_event` with a
`pi` lock is a decode error.

**Interference is unchanged.** Other jobs still run only in their windows, for
at most their cost, which includes their own holds (s-oblivious). Their
response bounds include their waits.

**Realizer premises.**
- Linux `PTHREAD_PRIO_INHERIT` mutexes and `rt_mutex`: waiters are ordered by
  priority, FIFO among equals; the holder inherits the top waiter's priority
  and is requeued when it changes; SCHED_FIFO.
- Non-nested requests, and no sleeping under the lock.
- Zephyr `k_mutex` only once its wait-queue order is confirmed from source at the
  pinned version.
- A mutex with no protocol (`std::mutex`, a default pthread mutex) stays
  refused: priority inversion under it is unbounded.
-/

namespace RlmProofs.Rta.Global

open RlmProofs.Rta

variable {n m : Nat} {τ : Fin n → GTask}

/-- **The premises on a run's requests under priority inheritance.** -/
structure PiRules (τ : Fin n → GTask) (g : GRun n m) (reqs : Job n → List Req) (nl : Nat)
    (nreq : Fin n → Nat → Nat) (Cs : Fin n → Nat → Nat) : Prop where
  wf : ∀ j, ∀ x ∈ reqs j, x.issue ≤ x.grant ∧ x.grant ≤ x.done
  lock_lt : ∀ j, ∀ x ∈ reqs j, x.lock < nl
  count : ∀ j ℓ, ((reqs j).filter fun x => decide (x.lock = ℓ)).length ≤ nreq j.task ℓ
  one_out : ∀ j j', ∀ x ∈ reqs j, ∀ x' ∈ reqs j', j.task = j'.task →
    x.issue ≤ x'.issue → x'.issue < x.done → j = j' ∧ x = x'
  excl : ∀ j j', ∀ x ∈ reqs j, ∀ x' ∈ reqs j', x.lock = x'.lock → ∀ t,
    x.holding t = true → x'.holding t = true → j = j' ∧ x = x'
  prio_queue : ∀ j, ∀ y ∈ reqs j, ∀ t, y.waiting t = true → ∀ j', ∀ x ∈ reqs j', x.lock = y.lock →
    x.holding t = true → (τ j'.task).prio ≤ (τ j.task).prio ∨ x.grant ≤ y.issue
  hold_service : ∀ j, ∀ x ∈ reqs j, ∀ a L, cnt (fun t => x.holding t && g.on j t) a L ≤ Cs j.task x.lock
  in_job : ∀ j, ∀ x ∈ reqs j, g.release j.task j.index ≤ x.issue ∧
    ∀ t, t < x.done → g.service j t < g.cost j

/-! ## Charges -/

/-- The largest of a list. -/
def maxOf : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxOf l)

theorem le_maxOf : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ maxOf l
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxOf h) (Nat.le_max_right _ _)

/-- Some user of lock `ℓ` is more urgent than `k`: `ℓ`'s ceiling is above `k`. -/
def ceilAbove (τ : Fin n → GTask) (nreq : Fin n → Nat → Nat) (k : Fin n) (ℓ : Nat) : Bool :=
  (List.finRange n).any fun u => decide (0 < nreq u ℓ) && decide ((τ u).prio < (τ k).prio)

/-- The longest hold of `ℓ` by a task less urgent than `k`. -/
def lowerCs (τ : Fin n → GTask) (nreq Cs : Fin n → Nat → Nat) (k : Fin n) (ℓ : Nat) : Nat :=
  maxOf ((List.finRange n).map fun i => if (τ k).prio < (τ i).prio ∧ 0 < nreq i ℓ then Cs i ℓ else 0)

/-- `2 · Δ · N_k`: the instants within `Δ` after an issue or a grant of a job of `k`. -/
def reqCharge (Δ nl : Nat) (nreq : Fin n → Nat → Nat) (k : Fin n) : Nat :=
  ((List.range nl).map fun ℓ => nreq k ℓ * (2 * Δ)).sum

/-- `DB_k = Σ_ℓ nreq k ℓ · max over less urgent users of Cs` (Eq. (6)). -/
def dbCharge (τ : Fin n → GTask) (nl : Nat) (nreq Cs : Fin n → Nat → Nat) (k : Fin n) : Nat :=
  ((List.range nl).map fun ℓ => nreq k ℓ * lowerCs τ nreq Cs k ℓ).sum

/-- The service a job of `i` spends holding locks that `lk` selects. -/
def pieceWeight (nl : Nat) (nreq Cs : Fin n → Nat → Nat) (lk : Nat → Bool) (i : Fin n) : Nat :=
  ((List.range nl).map fun ℓ => nreq i ℓ * if lk ℓ then Cs i ℓ else 0).sum

/-- Over the tasks `sel` selects: `η_i(R_k + R_i − 1)` jobs, each with its
`pieceWeight`. -/
def runCharge (τ : Fin n → GTask) (R : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (sel : Fin n → Bool) (lk : Nat → Bool) (k : Fin n) : Nat :=
  ((List.finRange n).map fun i => if sel i then
    eta (τ i).period (τ i).jitter (R k + R i - 1) * pieceWeight nl nreq Cs lk i else 0).sum

/-- Tasks at least as urgent as `k`, other than `k`. -/
def aboveSel (τ : Fin n → GTask) (k : Fin n) (i : Fin n) : Bool :=
  decide ((τ i).prio ≤ (τ k).prio) && decide (i ≠ k)

/-- Tasks less urgent than `k`. -/
def belowSel (τ : Fin n → GTask) (k : Fin n) (i : Fin n) : Bool := decide ((τ k).prio < (τ i).prio)

/-- Locks `k` uses. -/
def usesLk (nreq : Fin n → Nat → Nat) (k : Fin n) (ℓ : Nat) : Bool := decide (0 < nreq k ℓ)

/-- `dsr_k` (Eq. (7), undivided). -/
def dsrCharge (τ : Fin n → GTask) (R : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat) (k : Fin n) : Nat :=
  runCharge τ R nl nreq Cs (aboveSel τ k) (usesLk nreq k) k

/-- `Ilp'_k` (Eq. (10) without the `/m`). -/
def ilpCharge (τ : Fin n → GTask) (R : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat) (k : Fin n) : Nat :=
  runCharge τ R nl nreq Cs (belowSel τ k) (ceilAbove τ nreq k) k

/-- **The charge of priority-inheritance locks**: `2·Δ·N_k + DB_k + dsr_k + Ilp'_k`. -/
def piCharge (Δ : Nat) (τ : Fin n → GTask) (R : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (k : Fin n) : Nat :=
  reqCharge Δ nl nreq k + dbCharge τ nl nreq Cs k + dsrCharge τ R nl nreq Cs k + ilpCharge τ R nl nreq Cs k

/-! ## The escapes -/

/-- `j'` holds a lock whose ceiling is above `j`, and is less urgent than `j`:
it may run at a priority inherited from above `j`. -/
def inhAbove (τ : Fin n → GTask) (nreq : Fin n → Nat → Nat) (reqs : Job n → List Req) (j j' : Job n)
    (t : Nat) : Bool :=
  decide ((τ j.task).prio < (τ j'.task).prio) &&
    (reqs j').any fun x => ceilAbove τ nreq j.task x.lock && x.holding t

/-- `t` is within `Δ` after an issue or a grant of one of `j`'s requests. -/
def nearReq (Δ : Nat) (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool :=
  (reqs j).any fun y => decide (y.issue ≤ t ∧ t < y.issue + Δ) || decide (y.grant ≤ t ∧ t < y.grant + Δ)

open Classical in
/-- `j` waits on a lock and its holder runs. -/
noncomputable def proxyRuns (g : GRun n m) (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool :=
  decide (∃ y ∈ reqs j, y.waiting t = true ∧
    ∃ j', ∃ x ∈ reqs j', x.lock = y.lock ∧ x.holding t = true ∧ g.on j' t = true)

open Classical in
/-- A job of a task `sel` selects runs while holding a lock `lk` selects. -/
noncomputable def holdRun (g : GRun n m) (reqs : Job n → List Req) (sel : Fin n → Bool) (lk : Nat → Bool)
    (t : Nat) : Bool :=
  decide (∃ j' : Job n, sel j'.task = true ∧ ∃ x ∈ reqs j', lk x.lock = true ∧ x.holding t = true ∧
    g.on j' t = true)

open Classical in
/-- Some job that may run on a priority inherited from above `j` runs. -/
noncomputable def lowerInh (τ : Fin n → GTask) (g : GRun n m) (nreq : Fin n → Nat → Nat)
    (reqs : Job n → List Req) (j : Job n) (t : Nat) : Bool :=
  decide (∃ j' : Job n, g.on j' t = true ∧ inhAbove τ nreq reqs j j' t = true)

/-- The held escape widened by the escapes of priority inheritance. -/
noncomputable def heldPi (Δ : Nat) (τ : Fin n → GTask) (g : GRun n m) (nreq : Fin n → Nat → Nat)
    (reqs : Job n → List Req) (held : Job n → Nat → Bool) (j : Job n) (t : Nat) : Bool :=
  held j t || nearReq Δ reqs j t || proxyRuns g reqs j t || lowerInh τ g nreq reqs j t

/-! ## Counting -/

section
variable {g : GRun n m} {reqs : Job n → List Req} {nl : Nat} {nreq Cs : Fin n → Nat → Nat}

theorem PiRules.weight_le (hl : PiRules τ g reqs nl nreq Cs) (w : Nat → Nat) (j : Job n) :
    ((reqs j).map fun x => w x.lock).sum ≤ ((List.range nl).map fun ℓ => nreq j.task ℓ * w ℓ).sum := by
  rw [sum_by_lock w nl (reqs j) (hl.lock_lt j)]
  exact sum_le_mem fun ℓ _ => Nat.mul_le_mul_right _ (hl.count j ℓ)

theorem PiRules.user_pos (hl : PiRules τ g reqs nl nreq Cs) {j : Job n} {x : Req} (hx : x ∈ reqs j) :
    0 < nreq j.task x.lock := by
  have hmem : x ∈ (reqs j).filter fun y => decide (y.lock = x.lock) := List.mem_filter.mpr ⟨hx, by simp⟩
  exact Nat.lt_of_lt_of_le (List.length_pos_of_mem hmem) (hl.count j x.lock)

/-- **A holder never serves its own waiter's task**: with one request
outstanding per task, a job waiting on `y` and a job holding `x` at the same
instant are of different tasks. -/
theorem PiRules.task_ne (hl : PiRules τ g reqs nl nreq Cs) {j j' : Job n} {y x : Req} (hy : y ∈ reqs j)
    (hx : x ∈ reqs j') {t : Nat} (hw : y.waiting t = true) (hh : x.holding t = true) : j'.task ≠ j.task := by
  intro heq
  simp only [Req.waiting, Req.holding, decide_eq_true_eq] at hw hh
  have hyw := hl.wf j y hy
  have hxw := hl.wf j' x hx
  rcases Nat.le_total x.issue y.issue with hxy | hyx
  · have := (hl.one_out j' j x hx y hy heq hxy (by omega)).2
    subst this; omega
  · have := (hl.one_out j j' y hy x hx heq.symm hyx (by omega)).2
    subst this; omega

/-- **The instants near `j`'s requests are at most `2·Δ·N_k`.** -/
theorem nearReq_le (hl : PiRules τ g reqs nl nreq Cs) (Δ : Nat) (j : Job n) (a L : Nat) :
    cnt (nearReq Δ reqs j) a L ≤ reqCharge Δ nl nreq j.task := by
  have hcov := cnt_cover (reqs j)
    (fun y t => decide (y.issue ≤ t ∧ t < y.issue + Δ) || decide (y.grant ≤ t ∧ t < y.grant + Δ))
    (p := nearReq Δ reqs j) (a := a) L fun e _ hp => by
      obtain ⟨y, hy, hn⟩ := List.any_eq_true.mp hp
      exact ⟨y, hy, hn⟩
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem (g := fun _ => 2 * Δ) fun y _ => ?_) ?_)
  · refine Nat.le_trans (cnt_or _ _ _ _) ?_
    have h1 := cnt_le_inside (p := fun t => decide (y.issue ≤ t ∧ t < y.issue + Δ)) (a := a)
      (lo := y.issue) (hi := y.issue + Δ) L fun e _ hp => of_decide_eq_true hp
    have h2 := cnt_le_inside (p := fun t => decide (y.grant ≤ t ∧ t < y.grant + Δ)) (a := a)
      (lo := y.grant) (hi := y.grant + Δ) L fun e _ hp => of_decide_eq_true hp
    omega
  · exact hl.weight_le (fun _ => 2 * Δ) j

/-- A lower holder runs while `y` waits. -/
def lowerProxy (τ : Fin n → GTask) (g : GRun n m) (reqs : Job n → List Req) (j : Job n) (y : Req) (t : Nat) :
    Prop :=
  y.waiting t = true ∧ ∃ j', (τ j.task).prio < (τ j'.task).prio ∧ ∃ x ∈ reqs j', x.lock = y.lock ∧
    x.holding t = true ∧ g.on j' t = true

open Classical in
/-- **One request is served by a less urgent holder at most one lower hold's
service** (Eq. (6)): by the priority queue that holder already held the lock at
the request's issue, and only one request held it then. -/
theorem lowerProxy_le (hl : PiRules τ g reqs nl nreq Cs) {j : Job n} {y : Req} (hy : y ∈ reqs j) (a L : Nat) :
    cnt (fun t => decide (lowerProxy τ g reqs j y t)) a L ≤ lowerCs τ nreq Cs j.task y.lock := by
  classical
  have hat : ∀ t, lowerProxy τ g reqs j y t → ∃ j', (τ j.task).prio < (τ j'.task).prio ∧
      ∃ x ∈ reqs j', x.lock = y.lock ∧ x.grant ≤ y.issue ∧ y.issue < x.done ∧ x.holding t = true ∧
        g.on j' t = true := by
    intro t ⟨hw, j', hp, x, hx, hxl, hh, hon⟩
    rcases hl.prio_queue j y hy t hw j' x hx hxl hh with hq | hq
    · exact absurd hq (Nat.not_le.mpr hp)
    · have hw' := hw
      simp only [Req.waiting, Req.holding, decide_eq_true_eq] at hw' hh
      exact ⟨j', hp, x, hx, hxl, hq, by omega, by simp [Req.holding, hh], hon⟩
  by_cases hex : ∃ j0, (τ j.task).prio < (τ j0.task).prio ∧ ∃ x0 ∈ reqs j0, x0.lock = y.lock ∧
      x0.grant ≤ y.issue ∧ y.issue < x0.done
  · obtain ⟨j0, hp0, x0, hx0, hl0, hg0, hd0⟩ := hex
    have hmono : cnt (fun t => decide (lowerProxy τ g reqs j y t)) a L ≤
        cnt (fun t => x0.holding t && g.on j0 t) a L := cnt_mono L fun e _ hq => by
      obtain ⟨j1, _, x1, hx1, hl1, hg1, hd1, hh1, hon1⟩ := hat _ (of_decide_eq_true hq)
      have h01 := hl.excl j0 j1 x0 hx0 x1 hx1 (by rw [hl0, hl1]) y.issue
        (by simp [Req.holding]; omega) (by simp [Req.holding]; omega)
      obtain ⟨rfl, rfl⟩ := h01
      simp [hh1, hon1]
    refine Nat.le_trans hmono (Nat.le_trans (hl.hold_service j0 x0 hx0 a L) ?_)
    rw [hl0]
    refine le_maxOf (List.mem_map.mpr ⟨j0.task, List.mem_finRange _, ?_⟩)
    have hu := hl.user_pos hx0
    rw [hl0] at hu
    simp [hp0, hu]
  · refine Nat.le_trans (Nat.le_of_eq (cnt_none L fun e _ => decide_eq_false fun hq => ?_)) (Nat.zero_le _)
    obtain ⟨j1, hp1, x1, hx1, hl1, hg1, hd1, _⟩ := hat _ hq
    exact hex ⟨j1, hp1, x1, hx1, hl1, hg1, hd1⟩

/-- **A waiting job is served by its holder at most `DB_k` instants by less
urgent holders, and otherwise only while a job at least as urgent runs holding
a lock its task uses.** -/
theorem proxyRuns_le (hl : PiRules τ g reqs nl nreq Cs) (j : Job n) (a L : Nat) :
    cnt (proxyRuns g reqs j) a L ≤
      dbCharge τ nl nreq Cs j.task + cnt (holdRun g reqs (aboveSel τ j.task) (usesLk nreq j.task)) a L := by
  classical
  let lowAny : Nat → Bool := fun t => (reqs j).any fun y => decide (lowerProxy τ g reqs j y t)
  have hsplit : cnt (proxyRuns g reqs j) a L ≤
      cnt (fun t => lowAny t || holdRun g reqs (aboveSel τ j.task) (usesLk nreq j.task) t) a L :=
    cnt_mono L fun e _ hp => by
      obtain ⟨y, hy, hw, j', x, hx, hxl, hh, hon⟩ := of_decide_eq_true hp
      by_cases hlt : (τ j.task).prio < (τ j'.task).prio
      · have : lowAny (a + e) = true :=
          List.any_eq_true.mpr ⟨y, hy, decide_eq_true ⟨hw, j', hlt, x, hx, hxl, hh, hon⟩⟩
        simp [this]
      · have hne := hl.task_ne hy hx hw hh
        have hsel : aboveSel τ j.task j'.task = true := by
          simp [aboveSel, hne]; omega
        have hlk : usesLk nreq j.task x.lock = true := by
          simp only [usesLk, decide_eq_true_eq]; rw [hxl]; exact hl.user_pos hy
        have : holdRun g reqs (aboveSel τ j.task) (usesLk nreq j.task) (a + e) = true :=
          decide_eq_true ⟨j', hsel, x, hx, hlk, hh, hon⟩
        simp [this]
  refine Nat.le_trans hsplit (Nat.le_trans (cnt_or _ _ _ _) (Nat.add_le_add_right ?_ _))
  have hcov := cnt_cover (reqs j) (fun y t => decide (lowerProxy τ g reqs j y t)) (p := lowAny) (a := a) L
    fun e _ hp => List.any_eq_true.mp hp
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem fun y hy => lowerProxy_le hl hy a L) ?_)
  exact hl.weight_le (lowerCs τ nreq Cs j.task) j

/-- **Inherited work below `j` is work of a less urgent task holding a lock whose
ceiling is above `j`.** -/
theorem lowerInh_le_holdRun (j : Job n) (a L : Nat) :
    cnt (lowerInh τ g nreq reqs j) a L ≤ cnt (holdRun g reqs (belowSel τ j.task) (ceilAbove τ nreq j.task)) a L :=
  cnt_mono L fun e _ hp => by
    classical
    obtain ⟨j', hon, hi⟩ := of_decide_eq_true hp
    simp only [inhAbove, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hlt, hany⟩ := hi
    obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true] at hc
    exact decide_eq_true ⟨j', by simp [belowSel, hlt], x, hx, hc.1, hc.2, hon⟩

/-- A job of a task whose selected holds weigh nothing is never served in them. -/
theorem not_run_of_weight (hl : PiRules τ g reqs nl nreq Cs) {lk : Nat → Bool} {j : Job n}
    (hw : pieceWeight nl nreq Cs lk j.task = 0) {x : Req} (hx : x ∈ reqs j) (hlk : lk x.lock = true) (t : Nat) :
    (x.holding t && g.on j t) = false := by
  have hlt := hl.lock_lt j x hx
  have hterm := term_le_sum (f := fun ℓ => nreq j.task ℓ * if lk ℓ then Cs j.task ℓ else 0)
    (List.mem_range.mpr hlt)
  have hpos := hl.user_pos hx
  have hC : Cs j.task x.lock = 0 := by
    unfold pieceWeight at hw
    simp only [hlk, ↓reduceIte] at hterm
    have : nreq j.task x.lock * Cs j.task x.lock = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h
    · omega
    · exact h
  have h1 := hl.hold_service j x hx t 1
  rw [hC] at h1
  simp only [cnt, countTo, sumTo] at h1
  cases hb : (x.holding t && g.on j t)
  · rfl
  · simp [Nat.add_zero, hb] at h1

/-- **A job is served in its selected holds at most its `pieceWeight`.** -/
theorem jobRun_le (hl : PiRules τ g reqs nl nreq Cs) (lk : Nat → Bool) (j : Job n) (a L : Nat) :
    cnt (fun t => (reqs j).any fun x => lk x.lock && (x.holding t && g.on j t)) a L ≤
      pieceWeight nl nreq Cs lk j.task := by
  have hcov := cnt_cover (reqs j) (fun x t => lk x.lock && (x.holding t && g.on j t))
    (p := fun t => (reqs j).any fun x => lk x.lock && (x.holding t && g.on j t)) (a := a) L
    fun e _ hp => List.any_eq_true.mp hp
  refine Nat.le_trans hcov (Nat.le_trans (sum_le_mem
    (g := fun x => if lk x.lock then Cs j.task x.lock else 0) fun x hx => ?_)
    (hl.weight_le (fun ℓ => if lk ℓ then Cs j.task ℓ else 0) j))
  cases hlk : lk x.lock
  · simp only [Bool.false_and]
    exact Nat.le_of_eq (cnt_none L fun _ _ => rfl)
  · simp only [Bool.true_and, ↓reduceIte]
    exact hl.hold_service j x hx a L

/-- **The instants at which a job of a selected task runs holding a selected
lock, in a window of a job of `k`, are at most `runCharge`**, when every
selected task with such holds is claimed: a claimed task's holds lie in its
jobs' lives. -/
theorem holdRun_le (h : Basic τ g) (hl : PiRules τ g reqs nl nreq Cs) {claimed : Fin n → Bool}
    {R : Fin n → Nat} (hs : Shape τ claimed R) {sel : Fin n → Bool} {lk : Nat → Bool}
    (hcl : ∀ i, sel i = true → 0 < pieceWeight nl nreq Cs lk i → claimed i = true)
    {k : Fin n} {r : Nat} (hd : DoneBefore g claimed R (r + R k)) :
    cnt (holdRun g reqs sel lk) r (R k) ≤ runCharge τ R nl nreq Cs sel lk k := by
  classical
  generalize hRk : R k = Rk at hd
  let jr : Job n → Nat → Bool := fun j' t => (reqs j').any fun x => lk x.lock && (x.holding t && g.on j' t)
  let P : Fin n → Nat → Bool := fun i t => decide (sel i = true ∧ ∃ idx, jr ⟨i, idx⟩ t = true)
  have hcov := cnt_cover (List.finRange n) P (p := holdRun g reqs sel lk) (a := r) Rk fun e _ hp => by
    obtain ⟨⟨i, idx⟩, hsel, x, hx, hlk, hh, hon⟩ := of_decide_eq_true hp
    refine ⟨i, List.mem_finRange i, decide_eq_true ⟨hsel, idx, List.any_eq_true.mpr ⟨x, hx, ?_⟩⟩⟩
    simp [hlk, hh, hon]
  unfold runCharge
  rw [hRk]
  refine Nat.le_trans hcov (sum_le_mem fun i _ => ?_)
  by_cases hsi : sel i = true
  · simp only [hsi, ↓reduceIte]
    by_cases hw : pieceWeight nl nreq Cs lk i = 0
    · rw [hw, Nat.mul_zero]
      refine Nat.le_of_eq (cnt_none Rk fun e _ => decide_eq_false fun ⟨_, idx, hb⟩ => ?_)
      obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp hb
      simp only [Bool.and_eq_true] at hc
      have := not_run_of_weight hl (j := ⟨i, idx⟩) hw hx hc.1 (r + e)
      simp [hc.2.1, hc.2.2] at this
    have hic := hcl i hsi (by omega)
    obtain ⟨hT, _, _⟩ := hs i hic
    by_cases hR0 : Rk = 0
    · subst hR0; simp [cnt, countTo, sumTo]
    let a := r + 1 - R i
    let rel : Nat → Bool := fun idx => decide (a ≤ g.release i idx ∧ g.release i idx < a + (r + Rk - a))
    have hcov2 := cnt_cover (List.range (r + Rk)) (fun idx t => jr ⟨i, idx⟩ t) (p := P i) (a := r) Rk
      fun e he hp => by
        obtain ⟨_, idx, hb⟩ := of_decide_eq_true hp
        obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp hb
        simp only [Bool.and_eq_true, Req.holding, decide_eq_true_eq] at hc
        have hw' := hl.wf _ x hx
        have hin := (hl.in_job _ x hx).1
        dsimp only at hin
        have := index_le_nominal (h.releases i) hT idx
        have := (h.releases i).not_early idx
        exact ⟨idx, List.mem_range.mpr (by omega), hb⟩
    refine Nat.le_trans hcov2 ?_
    have hper : ∀ idx, cnt (fun t => jr ⟨i, idx⟩ t) r Rk ≤
        if rel idx then pieceWeight nl nreq Cs lk i else 0 := by
      intro idx
      cases hrel : rel idx
      · refine Nat.le_of_eq (cnt_none Rk fun e he => ?_)
        refine List.any_eq_false.mpr fun x hx hc => ?_
        simp only [Bool.and_eq_true, Req.holding, decide_eq_true_eq] at hc
        have hw' := hl.wf _ x hx
        obtain ⟨hin, hun⟩ := hl.in_job _ x hx
        dsimp only at hin
        have hpend := hun (r + e) hc.2.1.2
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
        exact jobRun_le hl lk ⟨i, idx⟩ r Rk
    refine Nat.le_trans (sum_le (List.range (r + Rk)) hper) ?_
    have hcnt : countTo rel (r + Rk) ≤ eta (τ i).period (τ i).jitter (Rk + R i - 1) :=
      Nat.le_trans ((h.releases i).releases_in_window hT a (r + Rk - a) (r + Rk))
        (eta_mono _ _ (by simp only [a]; omega))
    rw [sum_range_const]
    exact Nat.mul_le_mul_right _ hcnt
  · simp only [hsi, Bool.false_eq_true, ↓reduceIte]
    refine Nat.le_of_eq (cnt_none Rk fun e _ => decide_eq_false fun ⟨hs', _⟩ => hsi hs')

end

/-! ## The rule -/

/-- **The rule with sections and priority-inheritance locks.** `ObeysNp`'s,
with a CPU running a job that may inherit above `j` not slack, and `j`'s waiting
excused only while its holder runs or near one of its requests. -/
structure ObeysPi (Δ : Nat) (τ : Fin n → GTask) (srcs : List IrqSrc) (g : IRun n m srcs.length)
    (held : Job n → Nat → Bool) (np : Job n → Nat → Bool) (B : Fin n → Nat) (holds : Bool)
    (nreq : Fin n → Nat → Nat) (reqs : Job n → List Req) : Prop extends Basic τ g.toGRun where
  handler_free : ∀ t c s, g.irq t c = some s → g.runs t c = none
  nonreentrant : ∀ t c c' s, g.irq t c = some s → g.irq t c' = some s → c = c'
  src_releases : ∀ s, Releases srcs[s].period srcs[s].jitter (g.srcNominal s) (g.srcRelease s)
  src_live : ∀ s t, g.active s t = true →
    g.srcRelease s (g.srcOwn s t) ≤ t ∧ t < g.srcRelease s (g.srcOwn s t) + srcs[s].resp
  src_cost : ∀ s k M, countTo (fun t => g.active s t && decide (g.srcOwn s t = k)) M ≤ srcs[s].cost
  lag : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    TrulySlack τ g (fun j' t => np j' t || inhAbove τ nreq reqs j j' t) j t →
    (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨ held j t = true ∨
      nearReq Δ reqs j t = true ∨ proxyRuns g.toGRun reqs j t = true
  np_block : ∀ t (j : Job n), g.release j.task j.index ≤ t → g.service j t < g.cost j → g.on j t = false →
    ¬ TrulySlack τ g (fun j' t => np j' t || inhAbove τ nreq reqs j j' t) j t → InSection τ g np j t →
    NpAnchored τ g (heldPi Δ τ g.toGRun nreq reqs held) B holds j t ∨
      heldPi Δ τ g.toGRun nreq reqs held j t = true

/-- **The rule with inheritance keeps the rule with sections**, its held escape
widened by the escapes of inheritance. -/
theorem ObeysPi.toNp {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B holds nreq reqs}
    (h : ObeysPi Δ τ srcs g held np B holds nreq reqs) :
    ObeysNp Δ τ srcs g (heldPi Δ τ g.toGRun nreq reqs held) np B holds where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff hts := by
    obtain ⟨c, hirq, hc⟩ := hts
    have hfull : TrulySlack τ g (fun j' t => np j' t || inhAbove τ nreq reqs j j' t) j t →
        (∃ e, e ≤ t ∧ t < e + Δ ∧ LagEvent τ g.toGRun j e) ∨
          heldPi Δ τ g.toGRun nreq reqs held j t = true := fun ht =>
      (h.lag t j hr hs hoff ht).imp_right fun hh => by
        rcases hh with hh | hh | hh <;> simp [heldPi, hh]
    rcases hc with hn | ⟨j', hr', hp, hnp⟩
    · exact hfull ⟨c, hirq, Or.inl hn⟩
    · cases hi : inhAbove τ nreq reqs j j' t
      · exact hfull ⟨c, hirq, Or.inr ⟨j', hr', hp, by simp [hnp, hi]⟩⟩
      · refine Or.inr ?_
        have : lowerInh τ g.toGRun nreq reqs j t = true := by
          classical
          exact decide_eq_true ⟨j', on_of_runs (g := g.toGRun) hr', hi⟩
        simp [heldPi, this]
  np_block t j hr hs hoff hnts hsec := by
    refine h.np_block t j hr hs hoff (fun ⟨c, hirq, hc⟩ => hnts ⟨c, hirq, ?_⟩) hsec
    rcases hc with hn | ⟨j', hr', hp, hnp⟩
    · exact Or.inl hn
    · exact Or.inr ⟨j', hr', hp, by simp only [Bool.or_eq_false_iff] at hnp; exact hnp.1⟩

/-- **The escapes of a job of `k` are at most `piCharge`**, when every less
urgent task whose holds may inherit above `k` is claimed. -/
theorem heldPi_le {g : GRun n m} {reqs : Job n → List Req} {nl : Nat} {nreq Cs : Fin n → Nat → Nat}
    (h : Basic τ g) (hl : PiRules τ g reqs nl nreq Cs) {claimed : Fin n → Bool} {R : Fin n → Nat}
    (hs : Shape τ claimed R) (hcl : ∀ i k, claimed k = true → (τ i).prio ≤ (τ k).prio → claimed i = true)
    {k : Fin n} (hk : claimed k = true)
    (hlow : ∀ i, (τ k).prio < (τ i).prio → 0 < pieceWeight nl nreq Cs (ceilAbove τ nreq k) i → claimed i = true)
    (Δ : Nat) (held : Job n → Nat → Bool) {Hb : Nat} {j : Job n} (hj : j.task = k) {r : Nat}
    (hd : DoneBefore g claimed R (r + R k)) (hH : cnt (held j) r (R k) ≤ Hb) :
    cnt (heldPi Δ τ g nreq reqs held j) r (R k) ≤ Hb + piCharge Δ τ R nl nreq Cs k := by
  subst hj
  have hnear := nearReq_le hl Δ j r (R j.task)
  have hprox := proxyRuns_le hl j r (R j.task)
  have hdsr := holdRun_le h hl hs (sel := aboveSel τ j.task) (lk := usesLk nreq j.task)
    (fun i hi _ => hcl i j.task hk (by simp only [aboveSel, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1))
    hd
  have hilp := holdRun_le h hl hs (sel := belowSel τ j.task) (lk := ceilAbove τ nreq j.task)
    (fun i hi hw => hlow i (by simpa [belowSel] using hi) hw) hd
  have hinh := lowerInh_le_holdRun (τ := τ) (g := g) (nreq := nreq) (reqs := reqs) j r (R j.task)
  have h1 := cnt_or (fun t => held j t || nearReq Δ reqs j t || proxyRuns g reqs j t)
    (lowerInh τ g nreq reqs j) r (R j.task)
  have h2 := cnt_or (fun t => held j t || nearReq Δ reqs j t) (proxyRuns g reqs j) r (R j.task)
  have h3 := cnt_or (held j) (nearReq Δ reqs j) r (R j.task)
  unfold heldPi piCharge dsrCharge ilpCharge
  omega

/-- **Bertogna and Cirinei on `m` CPUs with interrupt sources, non-preemptible
sections and priority-inheritance mutexes** (scope note v1.7, P2). Each claim is
charged a held charge of `H_k + piCharge_k`, and the section blocking on it. -/
theorem global_pi_sound {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length} {held np B nreq reqs}
    (h : ObeysPi Δ τ srcs g held np B true nreq reqs) {nl : Nat} {Cs : Fin n → Nat → Nat}
    (hl : PiRules τ g.toGRun reqs nl nreq Cs) {claimed : Fin n → Bool} {R : Fin n → Nat} {Hb : Fin n → Nat}
    (hc : ClaimsIrqBy Δ τ m srcs (fun k =>
      (Hb k + piCharge Δ τ R nl nreq Cs k) +
        B k * (lagEvents τ (B k) k (R k) + (Hb k + piCharge Δ τ R nl nreq Cs k)))
      claimed R)
    (hlow : ∀ k i, claimed k = true → (τ k).prio < (τ i).prio →
      0 < pieceWeight nl nreq Cs (ceilAbove τ nreq k) i → claimed i = true)
    (hH : ∀ k, claimed k = true → ∀ idx, DoneBefore g.toGRun claimed R (g.release k idx + R k) →
      cnt (held ⟨k, idx⟩) (g.release k idx) (R k) ≤ Hb k)
    {k : Fin n} (hk : claimed k = true) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + R k) := by
  refine global_np_sound (Hb := fun k => Hb k + piCharge Δ τ R nl nreq Cs k)
    h.toNp (by simpa using hc) (fun k hk idx hd => ?_) hk idx
  exact heldPi_le h.toBasic hl hc.shape (fun i k hk hp => hc.closed i k hk hp) hk (hlow k · hk) Δ held rfl hd
    (hH k hk idx hd)

/-- **A run with no sections and no requests keeps the rule with inheritance.** -/
theorem ObeysIrqBy.noPi {Δ : Nat} {srcs : List IrqSrc} {g : IRun n m srcs.length}
    {held : Job n → Nat → Bool} (h : ObeysIrqBy Δ τ srcs g held) (B : Fin n → Nat) (holds : Bool)
    (nreq : Fin n → Nat → Nat) : ObeysPi Δ τ srcs g held (fun _ _ => false) B holds nreq (fun _ => []) where
  toBasic := h.toBasic
  handler_free := h.handler_free
  nonreentrant := h.nonreentrant
  src_releases := h.src_releases
  src_live := h.src_live
  src_cost := h.src_cost
  lag t j hr hs hoff := fun ⟨c, hirq, hc⟩ =>
    (h.lag t j hr hs hoff ⟨c, hirq, hc.imp_right fun ⟨j', hr', hp, _⟩ => ⟨j', hr', hp⟩⟩).imp_right Or.inl
  np_block _ _ _ _ _ _ := fun ⟨_, _, _, _, _, hnp⟩ => absurd hnp (by simp)

/-- **No requests keep the inheritance premises.** -/
theorem PiRules.none (τ : Fin n → GTask) (g : GRun n m) (nl : Nat) (nreq Cs : Fin n → Nat → Nat) :
    PiRules τ g (fun _ => []) nl nreq Cs where
  wf _ _ h := by cases h
  lock_lt _ _ h := by cases h
  count _ _ := by simp
  one_out _ _ _ h := by cases h
  excl _ _ _ h := by cases h
  prio_queue _ _ h := by cases h
  hold_service _ _ h := by cases h
  in_job _ _ h := by cases h

end RlmProofs.Rta.Global
