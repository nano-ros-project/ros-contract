import RlmProofs.Rta.Counting

/-!
# A pool of workers on a set of CPUs, bounded by its serialised core (rlm #172)

A multi-threaded executor is a *pool*: workers that share one ready set and
run on a set of CPUs. play_launch bounds it by serialising it onto one CPU
(play_launch #35, `pool::serialized`). This file proves that reduction.

**The run.** At each instant each CPU of the set runs a job of the pool, other
work at the pool's priority `p` or above, or something else (idle, less urgent
work, a non-preemptible section). `blocked t` marks an instant at which the
CPU a runnable worker would take is in a less urgent non-preemptible section
that began before that worker last woke. A job's `cost` is its callback's cost
plus its hand-off (take, look, release, enter): a worker waiting on the
ready-set lock is spinning or blocked behind another worker that holds it, so
its time is in that hand-off, which must cover the longest hold of the lock by
another worker.

**The premises** ([`Premises`]), each a hypothesis, never an axiom:
* a job runs only once released, and no more than its cost in total;
* **work conservation**, in instant form: at every instant at which a job of
  the pool is pending, a worker runs a job of the pool, or some CPU of the set
  runs other work at `p` or above, or the instant is `blocked`. The stock
  rclcpp `MultiThreadedExecutor` does not meet it: a ready callback can wait
  while workers are free (Teper et al., IEEE TCAD 43(11), 2024), the run of
  [`Example.starved`].

**The case facts** ([`Bounds`]), stated by the realizer for the executors it
knows, as `bursts` is today:
* the pool's demand released in any window of length `L` is at most `D L`;
* the work at `p` or above, summed over the CPUs of the set, in any window of
  length `L` is at most `I L`. Work at exactly `p` from another thread or pool
  is in it, never in the pool's own order;
* at most `N L` jobs of the pool are released in any window of length `L`;
* each job wakes at most three workers (the take, the look after its run, the
  return to waiting of the worker that gets the lock), plus one, and each wake
  is blocked by at most one less urgent section and the kernel's wake-up
  latency, `w` in all: the `blocked` instants of a window number at most
  `(3 * jobs + 1) * w`.

**The theorem** ([`pool_serialised_sound`]): where `R > 0` and
`D R + I R + (3 * N R + 1) * w ≤ R`, every job of the pool is done within `R`
of its release. That is uniprocessor fixed-priority analysis on the
serialised core: the pool as one thread at `p`, every load of the set at `p`
or above as a more urgent task, and the wake-ups as blocking. The bound does
not depend on the number of workers or where they run.

**Not here:** that `D`, `I` and `N` come from the tasks' periods and jitter
(`eta`, `Rta/Arrivals.lean`): they are taken as stated window bounds. Nor the
link to `rta-check`'s `reduction` marker, which stays refused until it is
wired to this theorem.
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta

/-- What one CPU of the set runs at an instant. -/
inductive Slot (n : Nat) where
  /-- A worker of the pool runs job `j`. -/
  | pool (j : Fin n)
  /-- Other work at the pool's priority `p` or above. -/
  | above
  /-- Anything else: idle, less urgent work, a non-preemptible section. -/
  | other
  deriving DecidableEq

/-- A run of a pool of `n` jobs on a set of CPUs. -/
structure PoolRun (n : Nat) where
  cpus : List Nat
  slot : Nat → Nat → Slot n
  release : Fin n → Nat
  /-- The callback's cost plus its hand-off. -/
  cost : Fin n → Nat
  /-- The CPU a runnable worker would take is in a less urgent
  non-preemptible section that began before that worker last woke. -/
  blocked : Nat → Bool

variable {n : Nat} (r : PoolRun n)

/-- How many CPUs run job `j` at `t`. -/
def execAt (j : Fin n) (t : Nat) : Nat :=
  (r.cpus.map fun c => if r.slot c t = .pool j then 1 else 0).sum

/-- Job `j`'s service before `t`. -/
def exec (j : Fin n) (t : Nat) : Nat := sumTo (fun x => execAt r j x) t

/-- Job `j`'s service in `[a, a + L)`. -/
def execIn (j : Fin n) (a L : Nat) : Nat := sumTo (fun e => execAt r j (a + e)) L

def Done (j : Fin n) (t : Nat) : Prop := r.cost j ≤ exec r j t

def pending (j : Fin n) (t : Nat) : Bool :=
  decide (r.release j ≤ t) && decide (exec r j t < r.cost j)

/-- Some CPU of the set runs a job of the pool at `t`. -/
def runsPool (t : Nat) : Bool :=
  r.cpus.any fun c => match r.slot c t with
    | .pool _ => true
    | _ => false

/-- CPU `c` runs work at `p` or above at `t`. -/
def aboveOn (c t : Nat) : Bool := decide (r.slot c t = .above)

/-- No job released before `a` is pending at `a`. -/
def Quiet (a : Nat) : Prop := ∀ j, r.release j < a → Done r j a

/-- The jobs released in `[a, a + L)`. -/
def releasedIn (a L : Nat) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (a ≤ r.release j ∧ r.release j < a + L)

/-- The premises of a run, each one a realizer must meet. -/
structure Premises : Prop where
  only_released : ∀ c t j, r.slot c t = .pool j → r.release j ≤ t
  cost_le : ∀ j t, exec r j t ≤ r.cost j
  /-- Work conservation, in instant form. -/
  work_conserving : ∀ t, (∃ j, pending r j t = true) →
    runsPool r t = true ∨ (∃ c ∈ r.cpus, r.slot c t = .above) ∨ r.blocked t = true

/-- The case's stated window bounds: demand `D`, interference `I`, job count
`N`, and the wake-up bound with `w`. -/
structure Bounds (D I N : Nat → Nat) (w : Nat) : Prop where
  demand : ∀ a L, ((releasedIn r a L).map r.cost).sum ≤ D L
  interference : ∀ a L, (r.cpus.map fun c => cnt (aboveOn r c) a L).sum ≤ I L
  runs : ∀ a L, (releasedIn r a L).length ≤ N L
  wakes : ∀ a L, cnt r.blocked a L ≤ (3 * (releasedIn r a L).length + 1) * w

/-- The serialised core's bound on a window of length `L`. -/
def serialised (D I N : Nat → Nat) (w L : Nat) : Nat := D L + I L + (3 * N L + 1) * w

/-! ## Sums -/

theorem le_sum_of_mem {ι : Type} {l : List ι} {x : ι} (g : ι → Nat) (hx : x ∈ l) :
    g x ≤ (l.map g).sum := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem sumTo_add (f g : Nat → Nat) (L : Nat) :
    sumTo (fun e => f e + g e) L = sumTo f L + sumTo g L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [sumTo, ih]; omega

theorem sum_zero {ι : Type} (l : List ι) (g : ι → Nat) (h : ∀ x ∈ l, g x = 0) :
    (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem sumTo_list {ι : Type} (l : List ι) (g : ι → Nat → Nat) (L : Nat) :
    sumTo (fun e => (l.map fun x => g x e).sum) L = (l.map fun x => sumTo (g x) L).sum := by
  induction L with
  | zero => exact (sum_zero l _ fun _ _ => rfl).symm
  | succ L ih =>
    simp only [sumTo]
    rw [ih, ← sum_add]

theorem le_sumTo {G : Nat → Nat} {L : Nat} (h : ∀ e < L, 1 ≤ G e) : L ≤ sumTo G L := by
  induction L with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    have := h L (Nat.lt_succ_self _)
    have := ih fun e he => h e (Nat.lt_succ_of_lt he)
    simp only [sumTo]
    omega

theorem sum_filter {ι : Type} (l : List ι) (P : ι → Bool) (g : ι → Nat) :
    ((l.filter P).map g).sum = (l.map fun x => if P x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases P x <;> simp [ih]

/-! ## Service -/

theorem exec_mono (j : Fin n) {s t : Nat} (h : s ≤ t) : exec r j s ≤ exec r j t :=
  sumTo_mono _ h

theorem exec_split (j : Fin n) (a L : Nat) : exec r j (a + L) = exec r j a + execIn r j a L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h1 : exec r j (a + (L + 1)) = exec r j (a + L) + execAt r j (a + L) := rfl
    have h2 : execIn r j a (L + 1) = execIn r j a L + execAt r j (a + L) := rfl
    rw [h1, h2, ih]
    omega

theorem execAt_pos {t c : Nat} {j : Fin n} (hc : c ∈ r.cpus) (hs : r.slot c t = .pool j) :
    1 ≤ execAt r j t := by
  have := le_sum_of_mem (fun c => if r.slot c t = .pool j then 1 else 0) hc
  unfold execAt
  simpa [hs] using this

theorem execAt_zero {t : Nat} {j : Fin n} (h : ∀ c ∈ r.cpus, r.slot c t ≠ .pool j) :
    execAt r j t = 0 :=
  sum_zero _ _ fun c hc => by simp [h c hc]

theorem sumTo_zero {f : Nat → Nat} {L : Nat} (h : ∀ e < L, f e = 0) : sumTo f L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [sumTo]
    rw [ih fun e he => h e (Nat.lt_succ_of_lt he), h L (Nat.lt_succ_self _)]

/-! ## One instant, then a window -/

/-- At an instant at which a job of the pool is pending, work conservation
puts a unit in one of the three sums. -/
theorem one_le_at (h : Premises r) {t : Nat} (hp : ∃ j, pending r j t = true) :
    1 ≤ ((List.finRange n).map fun j => execAt r j t).sum +
      (r.cpus.map fun c => (aboveOn r c t).toNat).sum + (r.blocked t).toNat := by
  rcases h.work_conserving t hp with hrun | ⟨c, hc, ha⟩ | hbl
  · obtain ⟨c, hc, hm⟩ := List.any_eq_true.mp hrun
    cases hs : r.slot c t with
    | pool j =>
      have h1 := execAt_pos r hc hs
      have h2 := le_sum_of_mem (fun j => execAt r j t) (List.mem_finRange j)
      omega
    | above => simp [hs] at hm
    | other => simp [hs] at hm
  · have h1 := le_sum_of_mem (fun c => (aboveOn r c t).toNat) hc
    have h2 : (aboveOn r c t).toNat = 1 := by simp [aboveOn, ha]
    omega
  · simp [hbl]

/-- **The window.** Over `[a, a + L)` with a job of the pool pending at every
instant, the length is at most the pool's service in the window, plus the
work at `p` or above summed over the CPUs, plus the `blocked` instants: a
union is at most the sum. -/
theorem window_count (h : Premises r) {a L : Nat}
    (hbusy : ∀ e < L, ∃ j, pending r j (a + e) = true) :
    L ≤ ((List.finRange n).map fun j => execIn r j a L).sum +
      (r.cpus.map fun c => cnt (aboveOn r c) a L).sum + cnt r.blocked a L := by
  have hle := le_sumTo (G := fun e =>
      ((List.finRange n).map fun j => execAt r j (a + e)).sum +
        (r.cpus.map fun c => (aboveOn r c (a + e)).toNat).sum + (r.blocked (a + e)).toNat)
    (L := L) fun e he => one_le_at r h (hbusy e he)
  rw [sumTo_add, sumTo_add, sumTo_list, sumTo_list] at hle
  exact hle

/-- **The demand.** From a quiet instant `a`, the pool's service in `[a, a + L)`
goes only to jobs released in the window, each at most its cost; and where
`a + L` is not quiet, some job of the window is not done, so it is less. -/
theorem service_lt (h : Premises r) {a L : Nat} (hq : Quiet r a) (hw : ¬ Quiet r (a + L)) :
    ((List.finRange n).map fun j => execIn r j a L).sum < ((releasedIn r a L).map r.cost).sum := by
  unfold releasedIn
  rw [sum_filter]
  refine (Check.sum_strict _ _ _ fun j => ?_).2 ?_
  · have hsplit := exec_split r j a L
    have hcost := h.cost_le j (a + L)
    by_cases hin : a ≤ r.release j ∧ r.release j < a + L
    · have hd : decide (a ≤ r.release j ∧ r.release j < a + L) = true := decide_eq_true hin
      simp only [hd, ↓reduceIte]
      omega
    · simp only [hin, decide_false]
      rcases Nat.lt_or_ge (r.release j) a with hlt | hge
      · have := hq j hlt
        unfold Done at this
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hlate : a + L ≤ r.release j := by omega
        have : execIn r j a L = 0 := sumTo_zero fun e he =>
          execAt_zero r fun c _ hs => by have := h.only_released c (a + e) j hs; omega
        simp [this]
  · have : ∃ j, r.release j < a + L ∧ ¬ Done r j (a + L) := by
      apply Classical.byContradiction
      intro hc
      apply hw
      intro j hj
      apply Classical.byContradiction
      intro hd
      exact hc ⟨j, hj, hd⟩
    obtain ⟨j, hj, hnd⟩ := this
    have hge : a ≤ r.release j := by
      apply Classical.byContradiction
      intro hlt
      exact hnd (Nat.le_trans (hq j (by omega)) (exec_mono r j (Nat.le_add_right _ _)))
    refine ⟨j, List.mem_finRange j, ?_⟩
    have hsplit := exec_split r j a L
    unfold Done at hnd
    simp only [hge, hj, and_self, decide_true, ↓reduceIte]
    omega

/-- The last quiet instant at or before `m`. -/
theorem last_quiet (m : Nat) : ∃ a ≤ m, Quiet r a ∧ ∀ t, a < t → t ≤ m → ¬ Quiet r t := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _), fun t h₁ h₂ => by omega⟩
  | succ m ih =>
    by_cases hq : Quiet r (m + 1)
    · exact ⟨m + 1, Nat.le_refl _, hq, fun t h₁ h₂ => by omega⟩
    · obtain ⟨a, ham, hqa, hmax⟩ := ih
      refine ⟨a, Nat.le_succ_of_le ham, hqa, fun t h₁ h₂ => ?_⟩
      rcases Nat.lt_or_ge t (m + 1) with ht | ht
      · exact hmax t h₁ (by omega)
      · rw [show t = m + 1 by omega]; exact hq

theorem pending_of {j : Fin n} {t : Nat} (hr : r.release j ≤ t) (hx : exec r j t < r.cost j) :
    pending r j t = true := by
  simp [pending, hr, hx]

/-- **The pool's serialised core bounds every job of the pool**
(`pool_serialised_sound`, rlm #172). In every run that keeps the premises
and the stated window bounds, where `R > 0` and the serialised core's bound
at `R` is at most `R`, each job is done within `R` of its release. -/
theorem pool_serialised_sound (h : Premises r) {D I N : Nat → Nat} {w R : Nat}
    (hb : Bounds r D I N w) (hR : 0 < R) (hfix : serialised D I N w R ≤ R) (j : Fin n) :
    Done r j (r.release j + R) := by
  apply Classical.byContradiction
  intro hnd
  have hnd' : exec r j (r.release j + R) < r.cost j := Nat.lt_of_not_le hnd
  obtain ⟨a, har, hqa, hmax⟩ := last_quiet r (r.release j)
  -- a job of the pool is pending at every instant of `[a, a + R)`
  have hbusy : ∀ e < R, ∃ i, pending r i (a + e) = true := by
    intro e he
    rcases Nat.lt_or_ge (a + e) (r.release j) with hlt | hge
    · have hnq := hmax (a + e + 1) (by omega) (by omega)
      have : ∃ i, r.release i < a + e + 1 ∧ ¬ Done r i (a + e + 1) := by
        apply Classical.byContradiction
        intro hc
        apply hnq
        intro i hi
        apply Classical.byContradiction
        intro hd
        exact hc ⟨i, hi, hd⟩
      obtain ⟨i, hi, hd⟩ := this
      have := exec_mono r i (show a + e ≤ a + e + 1 by omega)
      exact ⟨i, pending_of r (by omega) (by unfold Done at hd; omega)⟩
    · have := exec_mono r j (show a + e ≤ r.release j + R by omega)
      exact ⟨j, pending_of r hge (by omega)⟩
  -- `a + R` is not quiet
  have hnq : ¬ Quiet r (a + R) := by
    intro hq
    rcases Nat.lt_or_ge (r.release j) (a + R) with hlt | hge
    · have hd := hq j hlt
      have := exec_mono r j (show a + R ≤ r.release j + R by omega)
      unfold Done at hd
      omega
    · exact hmax (a + R) (by omega) hge hq
  have hcount := window_count r h hbusy
  have hserv := service_lt r h hqa hnq
  have hD := hb.demand a R
  have hI := hb.interference a R
  have hW := hb.wakes a R
  have hN : (3 * (releasedIn r a R).length + 1) * w ≤ (3 * N R + 1) * w :=
    Nat.mul_le_mul_right _ (by have := hb.runs a R; omega)
  unfold serialised at hfix
  generalize (3 * (releasedIn r a R).length + 1) * w = x at hW hN
  generalize (3 * N R + 1) * w = y at hN hfix
  omega

end RlmProofs.Rta.Pool
