import RlmProofs.Rta.Pool
import RlmProofs.Rta.Global

/-!
# A pool's window bounds from its tasks (rlm #172, format 11)

`Rta/Pool.lean` proves the serialised core sound from three window bounds,
`Bounds`: the pool's demand `D`, the interference `I` at the pool's priority
or above, and the job count `N`. There they are stated. This file derives
them from sporadic task facts, the ones an `rta-check` format-11 case gives.

**The facts** ([`PoolFacts`]):
* the pool's callbacks, `jobs`: cost (without the hand-off), period, release
  jitter and burst `b ≥ 1`. A callback has at most `eta T J L + (b − 1)`
  jobs released in a window of length `L`;
* one hand-off, `handoff`, charged once per job: a job's `PoolRun.cost` is at
  most its callback's cost plus `handoff`;
* the loads strictly more urgent than the pool, `above`, each confined to one
  CPU, with cost, period, release jitter and burst;
* the loads at exactly the pool's priority, `equal`, each confined to one
  CPU, with cost, period, release jitter, burst, and its own response bound
  `R` counted from the actual release;
* `wake`, the wake-up blocking `w`.

**The premise relating a run to the facts** ([`Sporadic`]), each field a
hypothesis a realizer meets, never an axiom:
* each callback releases at most `eta T J L + b − 1` pool jobs in any
  window `[a, a + L)`, the arrival curve of its facts (`arrive`). A burst
  is a refilling allowance, a bucket of `b` that may empty and refill, never
  a cap over the whole run. Where `b = 1`, `arrive_of_releases` derives
  the premise from a `Releases T J` sequence the jobs map injectively to;
* every slot `.above` on a CPU of the set belongs to a job `k` of an `above`
  or an `equal` load pinned to that CPU, released by then, holding at most
  its cost in slots. An `above` load releases at most `eta T J L + b − 1`
  jobs in any window (`aArrive`, from `Releases` where `b = 1`,
  `aArrive_of_releases`). The jobs of an `equal` load keep `Releases T J`,
  and each runs only in `[release, release + R)`; an `equal` load has no
  burst (`b = 1`);
* the `above` loads are the most urgent work on their CPU: whenever a job of
  one is pending, its CPU runs a job of an `above` load;
* the CPUs of the set are distinct.

**The bounds**, over a window of length `L`:
* `sporadic_demand`: `D L = Σ_jobs (eta + b − 1) · (cost + handoff)`;
* `sporadic_runs`: `N L = Σ_jobs (eta + b − 1)`;
* `sporadic_interference`: `I L = Σ_above (eta(T, J, L) + b − 1) · cost +
  Σ_equal within(cost, T, R + J, L)`.
  - An `above` group is charged what it releases, per CPU (`above_cpu`). The
    window is no busier than the one of the same length that starts where
    the group's busy interval containing it starts (`cnt_shift`), and from
    there only jobs released in the window run in it.
  - An `equal` load is charged Bertogna and Cirinei's workload
    (`Rta/Workload.lean`), the argument of `Global.task_work` on one CPU: the
    pool can delay it, so a job released before the window can run in it,
    and `within` counts every job that can reach the window.

The wake-up bound stays a stated hypothesis: play_launch's test pins it.

**The check** ([`poolCheck`]): the facts are well formed (positive periods;
each `equal` load with `cost ≤ T`, `cost ≤ R` and no burst), `R > 0`, and the
serialised core's bound at `R` is at most `R`. [`poolCheck_sound`]: then every
job of the pool is done within `R` of its release, through
`pool_serialised_sound`.
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta

/-! ## The facts and the check -/

/-- A callback of the pool. `cost` leaves out the hand-off. -/
structure JobFact where
  cost : Nat
  period : Nat
  jitter : Nat
  burst : Nat := 1
  deriving Repr, DecidableEq

/-- A load strictly more urgent than the pool, pinned to `cpu`. -/
structure AboveFact where
  cpu : Nat
  cost : Nat
  period : Nat
  jitter : Nat
  burst : Nat := 1
  deriving Repr, DecidableEq

/-- A load at exactly the pool's priority, pinned to `cpu`, with its own
response bound `resp` counted from its actual release. Its `burst` must be 1:
the check refuses anything else. -/
structure EqualFact where
  cpu : Nat
  cost : Nat
  period : Nat
  jitter : Nat
  resp : Nat
  burst : Nat := 1
  deriving Repr, DecidableEq

/-- A format-11 case's facts. -/
structure PoolFacts where
  wake : Nat
  handoff : Nat
  jobs : List JobFact
  above : List AboveFact
  equal : List EqualFact
  deriving Repr, DecidableEq

/-- The most jobs of a callback released in a window of length `L`. -/
def jobCount (x : JobFact) (L : Nat) : Nat := eta x.period x.jitter L + (x.burst - 1)

/-- The pool's demand released in a window of length `L`. -/
def demandAt (f : PoolFacts) (L : Nat) : Nat :=
  (f.jobs.map fun x => jobCount x L * (x.cost + f.handoff)).sum

/-- The most jobs of the pool released in a window of length `L`. -/
def runsAt (f : PoolFacts) (L : Nat) : Nat := (f.jobs.map fun x => jobCount x L).sum

/-- What an `above` load releases in a window of length `L`. -/
def aboveCharge (x : AboveFact) (L : Nat) : Nat := (eta x.period x.jitter L + (x.burst - 1)) * x.cost

/-- What an `equal` load runs in a window of length `L`. -/
def equalWork (x : EqualFact) (L : Nat) : Nat := within x.cost x.period (x.resp + x.jitter) L

/-- The work at the pool's priority or above in a window of length `L`. -/
def interfAt (f : PoolFacts) (L : Nat) : Nat :=
  (f.above.map fun x => aboveCharge x L).sum + (f.equal.map fun x => equalWork x L).sum

def JobFact.ok (x : JobFact) : Bool := decide (0 < x.period)

def AboveFact.ok (x : AboveFact) : Bool := decide (0 < x.period)

def EqualFact.ok (x : EqualFact) : Bool :=
  decide (0 < x.period ∧ x.cost ≤ x.period ∧ x.cost ≤ x.resp ∧ x.burst = 1)

/-- The facts are well formed. -/
def PoolFacts.ok (f : PoolFacts) : Bool :=
  f.jobs.all JobFact.ok && f.above.all AboveFact.ok && f.equal.all EqualFact.ok

/-- **The check**: well-formed facts, `R > 0`, and the serialised core's bound
at `R` at most `R`. -/
def poolCheck (f : PoolFacts) (R : Nat) : Bool :=
  f.ok && decide (0 < R) && decide (serialised (demandAt f) (interfAt f) (runsAt f) f.wake R ≤ R)

/-! ## The premise -/

/-- The job a slot `.above` belongs to: job `k` of `above` load `q` or of
`equal` load `q`. -/
inductive Owner (na ne : Nat) where
  | above (q : Fin na) (k : Nat)
  | equal (q : Fin ne) (k : Nat)
  deriving DecidableEq

/-- The `above` load a slot belongs to, if any. -/
def Owner.ab? {na ne : Nat} : Owner na ne → Option (Fin na)
  | .above q _ => some q
  | .equal _ _ => none

/-- The `equal` load a slot belongs to, if any. -/
def Owner.eq? {na ne : Nat} : Owner na ne → Option (Fin ne)
  | .above _ _ => none
  | .equal q _ => some q

variable {n : Nat}

/-- **A run's pool jobs and `above` slots come from the facts' tasks.** -/
structure Sporadic (r : PoolRun n) (f : PoolFacts) where
  /-- The callback each pool job belongs to. -/
  task : Fin n → Fin f.jobs.length
  /-- Each callback's arrival curve: at most `eta + b − 1` jobs released in
  any window. -/
  arrive : ∀ q a L, ((List.finRange n).map fun j =>
    (decide (task j = q) && decide (a ≤ r.release j ∧ r.release j < a + L)).toNat).sum ≤
      jobCount f.jobs[q] L
  cost_le : ∀ j, r.cost j ≤ f.jobs[task j].cost + f.handoff
  cpus_nodup : r.cpus.Nodup
  owner : Nat → Nat → Owner f.above.length f.equal.length
  /-- `above` loads: job `k`'s release and actual cost. -/
  aRelease : Fin f.above.length → Nat → Nat
  aArrive : ∀ q u L M, countTo (fun k => decide (u ≤ aRelease q k ∧ aRelease q k < u + L)) M ≤
    eta f.above[q].period f.above[q].jitter L + (f.above[q].burst - 1)
  aCost : Fin f.above.length → Nat → Nat
  aCost_le : ∀ q k, aCost q k ≤ f.above[q].cost
  above_cpu : ∀ c ∈ r.cpus, ∀ t q k, r.slot c t = .above → owner c t = .above q k → f.above[q].cpu = c
  above_released : ∀ c ∈ r.cpus, ∀ t q k, r.slot c t = .above → owner c t = .above q k →
    aRelease q k ≤ t
  above_cost : ∀ q k M,
    countTo (fun t => decide (r.slot f.above[q].cpu t = .above ∧ owner f.above[q].cpu t = .above q k)) M ≤
      aCost q k
  /-- The `above` loads are the most urgent work on their CPU. -/
  above_first : ∀ q k t, f.above[q].cpu ∈ r.cpus → aRelease q k ≤ t →
    countTo (fun u => decide (r.slot f.above[q].cpu u = .above ∧ owner f.above[q].cpu u = .above q k)) t <
      aCost q k →
    r.slot f.above[q].cpu t = .above ∧ (owner f.above[q].cpu t).ab?.isSome
  /-- `equal` loads: their releases; each job runs within `R`. -/
  eNominal : Fin f.equal.length → Nat → Nat
  eRelease : Fin f.equal.length → Nat → Nat
  eReleases : ∀ q, Releases f.equal[q].period f.equal[q].jitter (eNominal q) (eRelease q)
  equal_cpu : ∀ c ∈ r.cpus, ∀ t q k, r.slot c t = .above → owner c t = .equal q k → f.equal[q].cpu = c
  equal_live : ∀ c ∈ r.cpus, ∀ t q k, r.slot c t = .above → owner c t = .equal q k →
    eRelease q k ≤ t ∧ t < eRelease q k + f.equal[q].resp
  equal_cost : ∀ q k M,
    countTo (fun t => decide (r.slot f.equal[q].cpu t = .above ∧ owner f.equal[q].cpu t = .equal q k)) M ≤
      f.equal[q].cost

/-! ## Sums -/

/-- The term of a nodup list's sum picked out by an indicator. -/
theorem sum_pick {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) {x : α} (hx : x ∈ L)
    (G : α → Nat) : (L.map fun k => G k * (decide (x = k)).toNat).sum = G x := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    obtain ⟨hy, hL⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hxy : x = y
    · subst hxy
      rw [Global.sum_zero (f := fun k => G k * (decide (x = k)).toNat) fun k hk => by
        have : x ≠ k := fun h => hy (h ▸ hk)
        simp [this]]
      simp
    · have hx' : x ∈ L := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxy
        · exact h
      rw [ih hL hx']
      simp [hxy]

theorem sum_finRange_getElem {α : Type} (l : List α) (g : α → Nat) :
    ((List.finRange l.length).map fun q => g l[q]).sum = (l.map g).sum := by
  have h : (List.finRange l.length).map (fun q : Fin l.length => l[q]) = l :=
    List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)
  conv => rhs; rw [← h]
  rw [List.map_map]
  rfl

/-- **An injection's image is counted once.** Members of a nodup list that
`Q` selects, mapped injectively below `M` onto places where `p` holds, number
at most `p`'s count below `M`. -/
theorem inj_count {α : Type} {l : List α} (hl : l.Nodup) (φ : α → Nat) (p : Nat → Bool) :
    ∀ (M : Nat) (Q : α → Bool), (∀ x ∈ l, ∀ y ∈ l, Q x = true → Q y = true → φ x = φ y → x = y) →
      (∀ x ∈ l, Q x = true → φ x < M ∧ p (φ x) = true) →
      (l.map fun x => (Q x).toNat).sum ≤ countTo p M
  | 0, Q, _, h => by
    rw [Global.sum_zero (f := fun x => (Q x).toNat) fun x hx => by
      cases hq : Q x with
      | false => rfl
      | true => have := (h x hx hq).1; omega]
    exact Nat.zero_le _
  | M + 1, Q, hinj, h => by
    have hsplit : (l.map fun x => (Q x).toNat).sum ≤
        (l.map fun x => (Q x && decide (φ x < M)).toNat).sum +
          (l.map fun x => (Q x && decide (φ x = M)).toNat).sum := by
      rw [← sum_add]
      refine Global.sum_le_mem fun x hx => ?_
      cases hq : Q x with
      | false => simp
      | true =>
        have := (h x hx hq).1
        by_cases hlt : φ x < M
        · simp [hlt]
        · have : φ x = M := by omega
          simp [this]
    have h1 := inj_count hl φ p M (fun x => Q x && decide (φ x < M))
      (fun x hx y hy hqx hqy => by
        simp only [Bool.and_eq_true] at hqx hqy
        exact hinj x hx y hy hqx.1 hqy.1)
      (fun x hx hq => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        exact ⟨hq.2, (h x hx hq.1).2⟩)
    have h2 : (l.map fun x => (Q x && decide (φ x = M)).toNat).sum ≤ (p M).toNat := by
      cases hpM : p M with
      | true =>
        exact Global.sum_le_one (P := fun x => Q x && decide (φ x = M)) hl fun x hx y hy hqx hqy => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
          exact hinj x hx y hy hqx.1 hqy.1 (by omega)
      | false =>
        rw [Global.sum_zero (f := fun x => (Q x && decide (φ x = M)).toNat) fun x hx => by
          cases hq : Q x with
          | false => simp
          | true =>
            have := (h x hx hq).2
            by_cases he : φ x = M
            · rw [he, hpM] at this; cases this
            · simp [he]]
        exact Nat.zero_le _
    show _ ≤ countTo p M + (p M).toNat
    omega

/-- Group a sum over jobs by the callback each belongs to. -/
theorem regroup {m : Nat} (task : Fin n → Fin m) (W : Fin n → Bool) (G : Fin m → Nat) :
    ((List.finRange n).map fun j => if W j = true then G (task j) else 0).sum =
      ((List.finRange m).map fun k =>
        G k * ((List.finRange n).map fun j => (decide (task j = k) && W j).toNat).sum).sum := by
  have hj : ∀ j, (if W j = true then G (task j) else 0) =
      ((List.finRange m).map fun k => G k * (decide (task j = k) && W j).toNat).sum := by
    intro j
    cases hw : W j with
    | false =>
      rw [Global.sum_zero (f := fun k => G k * (decide (task j = k) && false).toNat) fun k _ => by simp]
      rfl
    | true =>
      simp only [Bool.and_true, ↓reduceIte]
      exact (sum_pick (List.nodup_finRange m) (List.mem_finRange (task j)) G).symm
  rw [List.map_congr_left fun j _ => hj j, Global.sum_swap]
  congr 1
  exact List.map_congr_left fun k _ => Global.sum_mul_left _ _ _

/-! ## The pool's own jobs -/

variable {r : PoolRun n} {f : PoolFacts}

/-- Job `j` is released in `[a, a + L)`. -/
def inWin (r : PoolRun n) (a L : Nat) (j : Fin n) : Bool :=
  decide (a ≤ r.release j ∧ r.release j < a + L)

theorem releasedIn_eq (a L : Nat) : releasedIn r a L = (List.finRange n).filter (inWin r a L) := rfl

/-- **One callback's jobs in a window**: at most `eta + b − 1`. -/
theorem jobs_of_task (s : Sporadic r f) (q : Fin f.jobs.length) (a L : Nat) :
    ((List.finRange n).map fun j => (decide (s.task j = q) && inWin r a L j).toNat).sum ≤
      jobCount f.jobs[q] L :=
  s.arrive q a L

/-- **Where `b = 1`, the arrival curve rests on `Releases`**: jobs that map
injectively to `(task, index)` pairs whose releases keep `Releases T J`
arrive at most `eta T J L` in any window, within `jobCount`. -/
theorem arrive_of_releases (task : Fin n → Fin f.jobs.length) (index : Fin n → Nat)
    (inj : ∀ i j, task i = task j → index i = index j → i = j)
    (nominal release : Fin f.jobs.length → Nat → Nat)
    (releases : ∀ q, Releases f.jobs[q].period f.jobs[q].jitter (nominal q) (release q))
    (hT : ∀ q : Fin f.jobs.length, 0 < f.jobs[q].period)
    (release_eq : ∀ j, r.release j = release (task j) (index j)) (q : Fin f.jobs.length) (a L : Nat) :
    ((List.finRange n).map fun j =>
      (decide (task j = q) && decide (a ≤ r.release j ∧ r.release j < a + L)).toNat).sum ≤
      jobCount f.jobs[q] L := by
  let p : Nat → Bool := fun k => decide (a ≤ release q k ∧ release q k < a + L)
  let M := ((List.finRange n).map fun j => index j + 1).sum
  have hreg := inj_count (List.nodup_finRange n) index p M
    (fun j => decide (task j = q) && decide (a ≤ r.release j ∧ r.release j < a + L))
    (fun x _ y _ hqx hqy hφ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
      exact inj x y (hqx.1.trans hqy.1.symm) hφ)
    (fun x _ hq => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      refine ⟨le_sum_of_mem (fun j => index j + 1) (List.mem_finRange x), ?_⟩
      have hrel := release_eq x
      rw [hq.1] at hrel
      simp only [p, decide_eq_true_eq]
      omega)
  have hwin : countTo p M ≤ eta f.jobs[q].period f.jobs[q].jitter L :=
    (releases q).releases_in_window (hT q) a L M
  unfold jobCount
  omega

/-- **The pool's demand** in a window is at most `D L`. -/
theorem sporadic_demand (s : Sporadic r f) (a L : Nat) : ((releasedIn r a L).map r.cost).sum ≤ demandAt f L := by
  rw [releasedIn_eq, sum_filter]
  calc _ ≤ ((List.finRange n).map fun j =>
          if inWin r a L j = true then (fun q => f.jobs[q].cost + f.handoff) (s.task j) else 0).sum :=
        Global.sum_le_mem fun j _ => by
          by_cases hw : inWin r a L j = true
          · simp only [hw, ↓reduceIte]; exact s.cost_le j
          · simp [hw]
    _ = _ := regroup s.task (inWin r a L) (fun q => f.jobs[q].cost + f.handoff)
    _ ≤ ((List.finRange f.jobs.length).map fun q =>
          jobCount f.jobs[q] L * (f.jobs[q].cost + f.handoff)).sum :=
        Global.sum_le_mem fun q _ => by
          show (f.jobs[q].cost + f.handoff) * _ ≤ _
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (jobs_of_task s q a L)
    _ = demandAt f L := sum_finRange_getElem f.jobs fun x => jobCount x L * (x.cost + f.handoff)

/-- **The pool's job count** in a window is at most `N L`. -/
theorem sporadic_runs (s : Sporadic r f) (a L : Nat) : (releasedIn r a L).length ≤ runsAt f L := by
  rw [← Global.sum_one, releasedIn_eq, sum_filter]
  calc _ = ((List.finRange n).map fun j =>
          if inWin r a L j = true then (fun _ => 1) (s.task j) else 0).sum := rfl
    _ = _ := regroup s.task (inWin r a L) (fun _ => 1)
    _ ≤ ((List.finRange f.jobs.length).map fun q => jobCount f.jobs[q] L).sum :=
        Global.sum_le_mem fun q _ => by
          show 1 * _ ≤ _
          rw [Nat.one_mul]
          exact jobs_of_task s q a L
    _ = runsAt f L := sum_finRange_getElem f.jobs fun x => jobCount x L

/-! ## Counting a window -/

theorem cnt_split_at (p : Nat → Bool) (a x : Nat) : ∀ y, cnt p a (x + y) = cnt p a x + cnt p (a + x) y
  | 0 => rfl
  | y + 1 => by
    have ih := cnt_split_at p a x y
    show cnt p a (x + y) + (p (a + (x + y))).toNat =
      cnt p a x + (cnt p (a + x) y + (p (a + x + y)).toNat)
    rw [ih, Nat.add_assoc a x y]
    omega

/-- **A window is no busier than the one of the same length that starts
where the busy interval containing it starts.** Where `p` holds throughout
`[s, s + d)`, the window `[s + d, s + d + L)` holds `p` no more often than
`[s, s + L)`: the part of the later window past `s + L` is at most as long as
the busy part `[s, s + d)` the earlier one has instead. -/
theorem cnt_shift (p : Nat → Bool) {s d : Nat} (hbusy : ∀ e < d, p (s + e) = true) (L : Nat) :
    cnt p (s + d) L ≤ cnt p s L := by
  by_cases hdL : L ≤ d
  · rw [cnt_all (p := p) (a := s) L fun e he => hbusy e (by omega)]
    exact cnt_le_length _ _ _
  · have h1 := cnt_split_at p s d L
    have h2 := cnt_split_at p s L d
    have h3 := cnt_all (p := p) (a := s) d hbusy
    have h4 := cnt_le_length p (s + L) d
    rw [Nat.add_comm L d] at h2
    omega

/-- The last instant at or before `m` at which `Q` holds, where it holds at 0. -/
theorem last_holds (Q : Nat → Prop) (h0 : Q 0) (m : Nat) :
    ∃ s ≤ m, Q s ∧ ∀ t, s < t → t ≤ m → ¬ Q t := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, h0, fun t h₁ h₂ => by omega⟩
  | succ m ih =>
    by_cases hq : Q (m + 1)
    · exact ⟨m + 1, Nat.le_refl _, hq, fun t h₁ h₂ => by omega⟩
    · obtain ⟨a, ham, hqa, hmax⟩ := ih
      refine ⟨a, Nat.le_succ_of_le ham, hqa, fun t h₁ h₂ => ?_⟩
      rcases Nat.lt_or_ge t (m + 1) with ht | ht
      · exact hmax t h₁ (by omega)
      · rw [show t = m + 1 by omega]; exact hq

theorem sum_range_const' (N C : Nat) : ((List.range N).map fun _ => C).sum = N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.succ_mul]

/-- At most one of a nodup list's members is `x`. -/
theorem sum_is_le_one {L : List Nat} (hL : L.Nodup) (x : Nat) :
    (L.map fun c => (decide (x = c)).toNat).sum ≤ 1 :=
  Global.sum_le_one (P := fun c => decide (x = c)) hL fun a _ b _ ha hb => by
    have ha := of_decide_eq_true ha
    have hb := of_decide_eq_true hb
    exact ha.symm.trans hb

/-! ## The loads strictly more urgent than the pool -/

/-- **Where `b = 1`, an `above` load's arrival curve rests on `Releases`.** -/
theorem aArrive_of_releases {T J b : Nat} {nominal release : Nat → Nat} (h : Releases T J nominal release)
    (hT : 0 < T) (u L M : Nat) :
    countTo (fun k => decide (u ≤ release k ∧ release k < u + L)) M ≤ eta T J L + (b - 1) :=
  Nat.le_trans (h.releases_in_window hT u L M) (Nat.le_add_right _ _)

/-- A slot on `above` load `q`'s CPU that belongs to `q`'s job `k`. -/
def aboveJob (s : Sporadic r f) (q : Fin f.above.length) (k t : Nat) : Bool :=
  decide (r.slot f.above[q].cpu t = .above ∧ s.owner f.above[q].cpu t = .above q k)

/-- A slot on `above` load `q`'s CPU that belongs to `q`. -/
def aboveOf (s : Sporadic r f) (q : Fin f.above.length) (t : Nat) : Bool :=
  decide (r.slot f.above[q].cpu t = .above ∧ (s.owner f.above[q].cpu t).ab? = some q)

/-- A slot on CPU `c` that belongs to `above` load `q`, pinned to `c`. -/
def aboveAt (s : Sporadic r f) (c : Nat) (q : Fin f.above.length) (t : Nat) : Bool :=
  decide (f.above[q].cpu = c ∧ r.slot c t = .above ∧ (s.owner c t).ab? = some q)

/-- A slot on CPU `c` that belongs to some `above` load. -/
def strictOn (s : Sporadic r f) (c t : Nat) : Bool :=
  decide (r.slot c t = .above ∧ (s.owner c t).ab?.isSome)

/-- `above` load `q`'s job `k` is released in `[u, u + L)`. -/
def aWin (s : Sporadic r f) (q : Fin f.above.length) (u L k : Nat) : Bool :=
  decide (u ≤ s.aRelease q k ∧ s.aRelease q k < u + L)

/-- The job number of the owner of the slot on `above` load `q`'s CPU at `t`. -/
def aKey (s : Sporadic r f) (q : Fin f.above.length) (t : Nat) : Nat :=
  match s.owner f.above[q].cpu t with
  | .above _ k => k
  | .equal _ _ => 0

/-- No job of an `above` load on CPU `c` released before `u` is pending at `u`. -/
def AQuiet (s : Sporadic r f) (c u : Nat) : Prop :=
  ∀ q k, f.above[q].cpu = c → s.aRelease q k < u → s.aCost q k ≤ countTo (aboveJob s q k) u

/-- Between the last quiet instant and a later one, the `above` loads keep
their CPU busy. -/
theorem strict_busy (s : Sporadic r f) {c : Nat} (hc : c ∈ r.cpus) {t : Nat}
    (hnq : ¬ AQuiet s c (t + 1)) : strictOn s c t = true := by
  have : ∃ q k, f.above[q].cpu = c ∧ s.aRelease q k < t + 1 ∧
      countTo (aboveJob s q k) (t + 1) < s.aCost q k := by
    apply Classical.byContradiction
    intro hno
    apply hnq
    intro q k hq hr
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨q, k, hq, hr, Nat.lt_of_not_le hlt⟩
  obtain ⟨q, k, hq, hr, hlt⟩ := this
  have hmono : countTo (aboveJob s q k) t ≤ countTo (aboveJob s q k) (t + 1) :=
    sumTo_mono _ (Nat.le_succ t)
  subst hq
  have := s.above_first q k t hc (Nat.le_of_lt_succ hr) (Nat.lt_of_le_of_lt hmono hlt)
  unfold strictOn
  exact decide_eq_true this

/-- From a quiet instant, only jobs released in the window run in it: an
`above` load releases at most `(eta + b − 1) · cost`. -/
theorem above_from_quiet (s : Sporadic r f) {c : Nat} (hc : c ∈ r.cpus) {u : Nat} (hq : AQuiet s c u)
    (L : Nat) : cnt (strictOn s c) u L ≤ ((List.finRange f.above.length).map fun q =>
      aboveCharge f.above[q] L * (decide (f.above[q].cpu = c)).toNat).sum := by
  have hcover : cnt (strictOn s c) u L ≤
      ((List.finRange f.above.length).map fun q => cnt (aboveAt s c q) u L).sum :=
    cnt_cover _ _ L fun e _ hp => by
      unfold strictOn at hp
      have hp := of_decide_eq_true hp
      cases ho : s.owner c (u + e) with
      | above q k =>
        refine ⟨q, List.mem_finRange q, ?_⟩
        unfold aboveAt
        exact decide_eq_true ⟨s.above_cpu c hc (u + e) q k hp.1 ho, hp.1, by rw [ho]; rfl⟩
      | equal q k =>
        rw [ho] at hp
        exact absurd hp.2 (by simp [Owner.ab?])
  refine Nat.le_trans hcover (Global.sum_le_mem fun q _ => ?_)
  by_cases hcq : f.above[q].cpu = c
  · rw [decide_eq_true hcq, Bool.toNat_true, Nat.mul_one]
    have hc' : f.above[q].cpu ∈ r.cpus := hcq ▸ hc
    have hof : cnt (aboveAt s c q) u L ≤ cnt (aboveOf s q) u L :=
      cnt_mono L fun e _ h => by
        unfold aboveAt at h
        unfold aboveOf
        have h := of_decide_eq_true h
        rw [hcq]
        exact decide_eq_true ⟨h.2.1, h.2.2⟩
    refine Nat.le_trans hof ?_
    -- every job number met in the window is below `M`
    let M := ((List.range L).map fun e => aKey s q (u + e) + 1).sum
    have hcov := cnt_cover (List.range M) (fun k => aboveJob s q k) (p := aboveOf s q) (a := u) L
      fun e he hp => by
        unfold aboveOf at hp
        have hp := of_decide_eq_true hp
        cases ho : s.owner f.above[q].cpu (u + e) with
        | equal q' k => rw [ho] at hp; simp [Owner.ab?] at hp
        | above q' k =>
          rw [ho] at hp
          have hqq : q' = q := by simpa [Owner.ab?] using hp.2
          subst hqq
          refine ⟨k, ?_, by unfold aboveJob; exact decide_eq_true ⟨hp.1, ho⟩⟩
          have hkey : aKey s q' (u + e) = k := by unfold aKey; rw [ho]
          have := le_sum_of_mem (fun e => aKey s q' (u + e) + 1) (List.mem_range.mpr he)
          exact List.mem_range.mpr (by simp only [hkey] at this; omega)
    refine Nat.le_trans hcov ?_
    -- only the jobs released in the window count
    have hreg : ((List.range M).map fun k => cnt (aboveJob s q k) u L).sum ≤
        countTo (aWin s q u L) M * f.above[q].cost := by
      rw [← sum_range_const]
      refine Global.sum_le_mem fun k _ => ?_
      by_cases hw : aWin s q u L k = true
      · simp only [hw, ↓reduceIte]
        exact Nat.le_trans (cnt_le_countTo _ u L)
          (Nat.le_trans (s.above_cost q k (u + L)) (s.aCost_le q _))
      · have hz : cnt (aboveJob s q k) u L = 0 := cnt_none L fun e _ => by
          cases hj : aboveJob s q k (u + e) with
          | false => rfl
          | true =>
            exfalso
            have hj' := of_decide_eq_true hj
            have hrel : s.aRelease q k ≤ u + e := s.above_released _ hc' (u + e) q k hj'.1 hj'.2
            have hlt : s.aRelease q k < u := by
              simp only [aWin, decide_eq_true_eq] at hw
              omega
            have hquiet := hq q k hcq hlt
            have hstep : countTo (aboveJob s q k) (u + e + 1) = countTo (aboveJob s q k) (u + e) + 1 := by
              show sumTo _ (u + e) + (aboveJob s q k (u + e)).toNat = _
              rw [hj]; rfl
            have hm : countTo (aboveJob s q k) u ≤ countTo (aboveJob s q k) (u + e) :=
              sumTo_mono _ (Nat.le_add_right u e)
            have hcap : countTo (aboveJob s q k) (u + e + 1) ≤ s.aCost q k := s.above_cost q k (u + e + 1)
            omega
        have hw' : aWin s q u L k = false := by simpa using hw
        simp only [hw', Bool.false_eq_true, ↓reduceIte, hz, Nat.le_refl]
    have harr : countTo (aWin s q u L) M ≤
        eta f.above[q].period f.above[q].jitter L + (f.above[q].burst - 1) := s.aArrive q u L M
    unfold aboveCharge
    exact Nat.le_trans hreg (Nat.mul_le_mul_right _ harr)
  · rw [cnt_none L fun e _ => by unfold aboveAt; exact decide_eq_false fun h => hcq h.1]
    exact Nat.zero_le _

/-- **An `above` group's work on its CPU** in any window: at most what it
releases in a window of the same length, `Σ (eta + b − 1) · cost` over the
loads pinned to that CPU. -/
theorem above_cpu (s : Sporadic r f) {c : Nat} (hc : c ∈ r.cpus) (a L : Nat) :
    cnt (strictOn s c) a L ≤ ((List.finRange f.above.length).map fun q =>
      aboveCharge f.above[q] L * (decide (f.above[q].cpu = c)).toNat).sum := by
  obtain ⟨u, hua, hqu, hmax⟩ := last_holds (AQuiet s c)
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) a
  have hbusy : ∀ e < a - u, strictOn s c (u + e) = true := fun e he =>
    strict_busy s hc (hmax (u + e + 1) (by omega) (by omega))
  have hshift := cnt_shift (strictOn s c) hbusy L
  rw [show u + (a - u) = a by omega] at hshift
  exact Nat.le_trans hshift (above_from_quiet s hc hqu L)

/-- Summed over the CPUs of the set: at most `Σ_above (eta + b − 1) · cost`. -/
theorem above_total (s : Sporadic r f) (a L : Nat) : (r.cpus.map fun c => cnt (strictOn s c) a L).sum ≤
    (f.above.map fun x => aboveCharge x L).sum := by
  calc _ ≤ (r.cpus.map fun c => ((List.finRange f.above.length).map fun q =>
          aboveCharge f.above[q] L * (decide (f.above[q].cpu = c)).toNat).sum).sum :=
        Global.sum_le_mem fun c hc => above_cpu s hc a L
    _ = _ := Global.sum_swap _ _ _
    _ ≤ ((List.finRange f.above.length).map fun q => aboveCharge f.above[q] L).sum :=
        Global.sum_le_mem fun q _ => by
          rw [Global.sum_mul_left]
          have := sum_is_le_one s.cpus_nodup f.above[q].cpu
          exact Nat.le_trans (Nat.mul_le_mul_left _ this) (Nat.le_of_eq (Nat.mul_one _))
    _ = _ := sum_finRange_getElem f.above fun x => aboveCharge x L

/-! ## The loads at exactly the pool's priority -/

/-- A slot on `equal` load `q`'s CPU that belongs to `q`'s job `k`. -/
def equalJob (s : Sporadic r f) (q : Fin f.equal.length) (k t : Nat) : Bool :=
  decide (r.slot f.equal[q].cpu t = .above ∧ s.owner f.equal[q].cpu t = .equal q k)

/-- A slot on `equal` load `q`'s CPU that belongs to `q`. -/
def equalOf (s : Sporadic r f) (q : Fin f.equal.length) (t : Nat) : Bool :=
  decide (r.slot f.equal[q].cpu t = .above ∧ (s.owner f.equal[q].cpu t).eq? = some q)

/-- A slot on CPU `c` that belongs to `equal` load `q`, pinned to `c`. -/
def equalAt (s : Sporadic r f) (c : Nat) (q : Fin f.equal.length) (t : Nat) : Bool :=
  decide (f.equal[q].cpu = c ∧ r.slot c t = .above ∧ (s.owner c t).eq? = some q)

/-- A slot on CPU `c` that belongs to some `equal` load. -/
def equalOn (s : Sporadic r f) (c t : Nat) : Bool :=
  decide (r.slot c t = .above ∧ (s.owner c t).eq?.isSome)

/-- **One `equal` load's work in a window**: at most `within(C, T, R + J, L)`. -/
theorem equal_task (s : Sporadic r f) (q : Fin f.equal.length) (hok : f.equal[q].ok = true)
    (hc : f.equal[q].cpu ∈ r.cpus) (a L : Nat) : cnt (equalOf s q) a L ≤ equalWork f.equal[q] L := by
  simp only [EqualFact.ok, decide_eq_true_eq] at hok
  obtain ⟨hT, hCT, hCR, -⟩ := hok
  have hr := s.eReleases q
  unfold equalWork
  by_cases hM : f.equal[q].cost + f.equal[q].cost ≤ (a + L) - a + (f.equal[q].resp + f.equal[q].jitter)
  · have hcover := cnt_cover (List.range (a + L)) (fun k => equalJob s q k) (p := equalOf s q) (a := a) L
      fun e _ hp => by
        unfold equalOf at hp
        have hp := of_decide_eq_true hp
        cases ho : s.owner f.equal[q].cpu (a + e) with
        | above q' k => rw [ho] at hp; simp [Owner.eq?] at hp
        | equal q' k =>
          rw [ho] at hp
          have hqq : q' = q := by simpa [Owner.eq?] using hp.2
          subst hqq
          refine ⟨k, ?_, by unfold equalJob; exact decide_eq_true ⟨hp.1, ho⟩⟩
          have := (s.equal_live _ hc (a + e) q' k hp.1 ho).1
          have := Global.index_le_nominal hr hT k
          have := hr.not_early k
          exact List.mem_range.mpr (by omega)
    have hper : ∀ k, cnt (equalJob s q k) a L ≤
        min f.equal[q].cost (min (s.eNominal q k + (f.equal[q].resp + f.equal[q].jitter) - a)
          ((a + L) - s.eNominal q k)) := by
      intro k
      have hcost : cnt (equalJob s q k) a L ≤ f.equal[q].cost :=
        Nat.le_trans (cnt_le_countTo _ a L) (s.equal_cost q k (a + L))
      have hbefore := cnt_le_inside (p := equalJob s q k) (a := a) (lo := a)
        (hi := s.eNominal q k + (f.equal[q].resp + f.equal[q].jitter)) L fun e _ hon => by
          have hon := of_decide_eq_true hon
          have hl := s.equal_live _ hc (a + e) q k hon.1 hon.2
          have := hr.late_by k
          omega
      have hafter := cnt_le_inside (p := equalJob s q k) (a := a) (lo := s.eNominal q k)
        (hi := a + L) L fun e he hon => by
          have hon := of_decide_eq_true hon
          have hl := s.equal_live _ hc (a + e) q k hon.1 hon.2
          have := hr.not_early k
          omega
      omega
    have hregular := Nat.le_trans (sum_le (List.range (a + L)) hper)
      (by
        rw [range_sum_eq]
        have hw := window_sum hT hCT (Nat.le_add_right a L) hM (fun k => hr.apart k) (a + L) 0
        rwa [Nat.add_sub_cancel_left] at hw)
    omega
  · have hlen := cnt_le_length (equalOf s q) a L
    rw [Nat.add_sub_cancel_left] at hM
    have hD : L + (f.equal[q].resp + f.equal[q].jitter) - f.equal[q].cost < f.equal[q].period := by omega
    unfold within wcap
    rw [Nat.div_eq_of_lt hD, Nat.mod_eq_of_lt hD]
    omega

/-- Summed over the CPUs of the set: at most `Σ_equal equalWork`. -/
theorem equal_total (s : Sporadic r f) (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true)
    (a L : Nat) : (r.cpus.map fun c => cnt (equalOn s c) a L).sum ≤
      (f.equal.map fun x => equalWork x L).sum := by
  have h1 : ∀ c ∈ r.cpus, cnt (equalOn s c) a L ≤
      ((List.finRange f.equal.length).map fun q => cnt (equalAt s c q) a L).sum := fun c hc =>
    cnt_cover _ _ L fun e _ hp => by
      unfold equalOn at hp
      have hp := of_decide_eq_true hp
      cases ho : s.owner c (a + e) with
      | above q o =>
        rw [ho] at hp
        exact absurd hp.2 (by simp [Owner.eq?])
      | equal q o =>
        refine ⟨q, List.mem_finRange q, ?_⟩
        unfold equalAt
        exact decide_eq_true ⟨s.equal_cpu c hc (a + e) q o hp.1 ho, hp.1, by rw [ho]; rfl⟩
  have hq : ∀ q : Fin f.equal.length,
      (r.cpus.map fun c => cnt (equalAt s c q) a L).sum ≤ equalWork f.equal[q] L := by
    intro q
    have hle : ∀ c ∈ r.cpus, cnt (equalAt s c q) a L ≤
        cnt (equalOf s q) a L * (decide (f.equal[q].cpu = c)).toNat := by
      intro c _
      by_cases hcq : f.equal[q].cpu = c
      · subst hcq
        rw [decide_eq_true rfl, Bool.toNat_true, Nat.mul_one]
        exact cnt_mono L fun e _ h => by
          unfold equalAt at h
          unfold equalOf
          have h := of_decide_eq_true h
          exact decide_eq_true ⟨h.2.1, h.2.2⟩
      · rw [cnt_none L fun e _ => by unfold equalAt; exact decide_eq_false fun h => hcq h.1]
        exact Nat.zero_le _
    refine Nat.le_trans (Global.sum_le_mem hle) ?_
    rw [Global.sum_mul_left]
    by_cases hmem : f.equal[q].cpu ∈ r.cpus
    · rw [Global.sum_eq_one s.cpus_nodup hmem, Nat.mul_one]
      exact equal_task s q (hok q) hmem a L
    · rw [Global.sum_zero (f := fun c => (decide (f.equal[q].cpu = c)).toNat) fun c hc => by
        have : f.equal[q].cpu ≠ c := fun h => hmem (h ▸ hc)
        show (decide (f.equal[q].cpu = c)).toNat = 0
        rw [decide_eq_false this]
        rfl]
      simp
  calc _ ≤ (r.cpus.map fun c =>
          ((List.finRange f.equal.length).map fun q => cnt (equalAt s c q) a L).sum).sum :=
        Global.sum_le_mem h1
    _ = _ := Global.sum_swap _ _ _
    _ ≤ ((List.finRange f.equal.length).map fun q => equalWork f.equal[q] L).sum :=
        Global.sum_le_mem fun q _ => hq q
    _ = _ := sum_finRange_getElem f.equal fun x => equalWork x L

/-- **The work at the pool's priority or above**, summed over the CPUs of the
set, in a window is at most `I L`. -/
theorem sporadic_interference (s : Sporadic r f)
    (heq : ∀ q : Fin f.equal.length, f.equal[q].ok = true)
    (a L : Nat) : (r.cpus.map fun c => cnt (aboveOn r c) a L).sum ≤ interfAt f L := by
  have hsplit : ∀ c ∈ r.cpus, cnt (aboveOn r c) a L ≤ cnt (strictOn s c) a L + cnt (equalOn s c) a L :=
    fun c _ => Nat.le_trans (cnt_mono (q := fun t => strictOn s c t || equalOn s c t) L fun e _ h => by
      unfold aboveOn at h
      have h := of_decide_eq_true h
      cases ho : s.owner c (a + e) with
      | above q o =>
        have : strictOn s c (a + e) = true := by
          unfold strictOn; exact decide_eq_true ⟨h, by rw [ho]; rfl⟩
        simp [this]
      | equal q o =>
        have : equalOn s c (a + e) = true := by
          unfold equalOn; exact decide_eq_true ⟨h, by rw [ho]; rfl⟩
        simp [this]) (cnt_or _ _ a L)
  refine Nat.le_trans (Global.sum_le_mem hsplit) ?_
  rw [sum_add]
  unfold interfAt
  exact Nat.add_le_add (above_total s a L) (equal_total s heq a L)

/-! ## The check -/

theorem ok_all {α : Type} {l : List α} {P : α → Bool} (h : l.all P = true) (q : Fin l.length) :
    P l[q] = true :=
  List.all_eq_true.mp h l[q] (List.getElem_mem _)

/-- **The sporadic facts meet the window bounds**: with the wake-up bound
stated, a run that keeps `Sporadic` keeps `Bounds` at the facts' sums. -/
theorem sporadic_bounds (s : Sporadic r f) (hok : f.ok = true)
    (hwake : ∀ a L, cnt r.blocked a L ≤ (3 * (releasedIn r a L).length + 1) * f.wake) :
    Bounds r (demandAt f) (interfAt f) (runsAt f) f.wake := by
  simp only [PoolFacts.ok, Bool.and_eq_true] at hok
  exact ⟨sporadic_demand s, sporadic_interference s (ok_all hok.2), sporadic_runs s, hwake⟩

/-- **The check is sound** (`poolCheck_sound`, rlm #172). In every run that
keeps the premises, comes from the facts' tasks, and keeps the stated
wake-up bound, where the check answers `true` at `R`, each job of the pool is
done within `R` of its actual release. -/
theorem poolCheck_sound (h : Premises r) (s : Sporadic r f)
    (hwake : ∀ a L, cnt r.blocked a L ≤ (3 * (releasedIn r a L).length + 1) * f.wake)
    {R : Nat} (hc : poolCheck f R = true) (j : Fin n) : Done r j (r.release j + R) := by
  simp only [poolCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hok, hR⟩, hfix⟩ := hc
  exact pool_serialised_sound r h (sporadic_bounds s hok hwake) hR hfix j

end RlmProofs.Rta.Pool
