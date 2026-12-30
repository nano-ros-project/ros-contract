import RlmProofs.Rta.PoolSporadic

/-!
# Timers armed late by the executor (ros-contract #220)

rclcpp's executor reads the clock, computes the next timeout and sleeps. If
more urgent work preempts it between the read and the sleep, the timer is
armed late by that much. This file proves the release jitter that follows.

**The premise** (`Armed`, kept by the realizer and named in the ledger): the
executor arms release `k` of a timer once a section of at most `s` instants
has run, from an instant `start k` no more than `J0` after the nominal
release. The section runs at the timer's level and is preempted only by more
urgent work: while it is not done, every instant runs it or a more urgent job
(`only_urgent`).

**The more urgent work** (`Urgent`) is a list of loads, each with a cost, a
period, a jitter and a burst, and an arrival curve of `eta + burst − 1` jobs
in any window, the same premises as the strictly more urgent loads of a pool
(`Pool.Sporadic`). Their stated jitters are premises of their own, checked
for each of them on its own, so a checker closes them from the most urgent
level down with no joint iteration.

* `urgent_window`: the more urgent loads run at most
  `work f L = Σ (eta(T, J, L) + burst − 1) · C` instants in any window of
  length `L`.
* `armed_within`: with `s + work f L ≤ L`, release `k` is armed by
  `start k + L`.
* `late_by`, `releases`: every release is within `J0 + L` of its nominal
  point, so a stated jitter of at least `J0 + L` is a sound release premise
  (`releases_of_le`).
-/

namespace RlmProofs.Rta.SetLate

open RlmProofs.Rta

/-- A load more urgent than the timer's level, as the format states it. -/
structure Load where
  cost : Nat
  period : Nat
  jitter : Nat
  burst : Nat := 1
  deriving Repr, DecidableEq

/-- What a load releases in a window of length `L`. -/
def charge (x : Load) (L : Nat) : Nat := (eta x.period x.jitter L + (x.burst - 1)) * x.cost

/-- What all of them release in a window of length `L`. -/
def work (f : List Load) (L : Nat) : Nat := (f.map fun x => charge x L).sum

theorem charge_mono (x : Load) {a b : Nat} (h : a ≤ b) : charge x a ≤ charge x b :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (eta_mono _ _ h) _)

theorem work_mono (f : List Load) {a b : Nat} (h : a ≤ b) : work f a ≤ work f b :=
  Global.sum_le_mem fun x _ => charge_mono x h

/-- What the core runs in an instant: the section that arms release `k`, job
`k` of more urgent load `q`, or anything else. -/
inductive Slot (u : Nat) where
  | sec (k : Nat)
  | job (q : Fin u) (k : Nat)
  | rest
  deriving DecidableEq

/-- A more urgent job runs. -/
def Slot.isJob {u : Nat} : Slot u → Bool
  | .job _ _ => true
  | _ => false

/-- **The more urgent loads on the core**: their releases, an arrival curve
for each, and the costs of their jobs. A job runs only once released, no
longer than its cost, and while one is pending some more urgent job runs. -/
structure Urgent (f : List Load) where
  slot : Nat → Slot f.length
  release : Fin f.length → Nat → Nat
  arrive : ∀ q a L M, countTo (fun k => decide (a ≤ release q k ∧ release q k < a + L)) M ≤
    eta f[q].period f[q].jitter L + (f[q].burst - 1)
  cost : Fin f.length → Nat → Nat
  cost_le : ∀ q k, cost q k ≤ f[q].cost
  released : ∀ t q k, slot t = .job q k → release q k ≤ t
  runs_le : ∀ q k M, countTo (fun t => decide (slot t = .job q k)) M ≤ cost q k
  first : ∀ q k t, release q k ≤ t → countTo (fun u => decide (slot u = .job q k)) t < cost q k →
    (slot t).isJob = true

variable {f : List Load}

/-! ## What the more urgent loads run in a window -/

/-- Job `k` of load `q` runs at `t`. -/
def jobOf (s : Urgent f) (q : Fin f.length) (k t : Nat) : Bool := decide (s.slot t = .job q k)

/-- A job of load `q` runs at `t`. -/
def ofLoad (s : Urgent f) (q : Fin f.length) (t : Nat) : Bool :=
  match s.slot t with
  | .job q' _ => decide (q' = q)
  | _ => false

/-- Some more urgent job runs at `t`. -/
def urgentAt (s : Urgent f) (t : Nat) : Bool := (s.slot t).isJob

/-- The job number of what runs at `t`, if a more urgent job does. -/
def key (s : Urgent f) (t : Nat) : Nat :=
  match s.slot t with
  | .job _ k => k
  | _ => 0

/-- Job `k` of load `q` is released in `[u, u + L)`. -/
def win (s : Urgent f) (q : Fin f.length) (u L k : Nat) : Bool :=
  decide (u ≤ s.release q k ∧ s.release q k < u + L)

/-- No more urgent job released before `u` is pending at `u`. -/
def Quiet (s : Urgent f) (u : Nat) : Prop :=
  ∀ q k, s.release q k < u → s.cost q k ≤ countTo (jobOf s q k) u

/-- Between a quiet instant and the next, the more urgent loads keep the core. -/
theorem busy_of_not_quiet (s : Urgent f) {t : Nat} (hnq : ¬ Quiet s (t + 1)) : urgentAt s t = true := by
  have : ∃ q k, s.release q k < t + 1 ∧ countTo (jobOf s q k) (t + 1) < s.cost q k := by
    apply Classical.byContradiction
    intro hno
    apply hnq
    intro q k hr
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨q, k, hr, Nat.lt_of_not_le hlt⟩
  obtain ⟨q, k, hr, hlt⟩ := this
  have hmono : countTo (jobOf s q k) t ≤ countTo (jobOf s q k) (t + 1) :=
    sumTo_mono _ (Nat.le_succ t)
  exact s.first q k t (Nat.le_of_lt_succ hr) (Nat.lt_of_le_of_lt hmono hlt)

/-- From a quiet instant, only jobs released in the window run in it. -/
theorem from_quiet (s : Urgent f) {u : Nat} (hq : Quiet s u) (L : Nat) :
    cnt (urgentAt s) u L ≤ ((List.finRange f.length).map fun q => charge f[q] L).sum := by
  have hcover : cnt (urgentAt s) u L ≤
      ((List.finRange f.length).map fun q => cnt (ofLoad s q) u L).sum :=
    cnt_cover _ _ L fun e _ hp => by
      unfold urgentAt at hp
      cases ho : s.slot (u + e) with
      | job q k =>
        refine ⟨q, List.mem_finRange q, ?_⟩
        unfold ofLoad
        rw [ho]
        exact decide_eq_true rfl
      | sec k => rw [ho] at hp; exact absurd hp (by simp [Slot.isJob])
      | rest => rw [ho] at hp; exact absurd hp (by simp [Slot.isJob])
  refine Nat.le_trans hcover (Global.sum_le_mem fun q _ => ?_)
  -- every job number met in the window is below `M`
  let M := ((List.range L).map fun e => key s (u + e) + 1).sum
  have hcov := cnt_cover (List.range M) (fun k => jobOf s q k) (p := ofLoad s q) (a := u) L
    fun e he hp => by
      unfold ofLoad at hp
      cases ho : s.slot (u + e) with
      | sec k => rw [ho] at hp; simp at hp
      | rest => rw [ho] at hp; simp at hp
      | job q' k =>
        rw [ho] at hp
        have hqq : q' = q := of_decide_eq_true hp
        subst hqq
        refine ⟨k, ?_, by unfold jobOf; exact decide_eq_true ho⟩
        have hkey : key s (u + e) = k := by unfold key; rw [ho]
        have := Pool.le_sum_of_mem (fun e => key s (u + e) + 1) (List.mem_range.mpr he)
        exact List.mem_range.mpr (by simp only [hkey] at this; omega)
  refine Nat.le_trans hcov ?_
  -- only the jobs released in the window count
  have hreg : ((List.range M).map fun k => cnt (jobOf s q k) u L).sum ≤
      countTo (win s q u L) M * f[q].cost := by
    rw [← sum_range_const]
    refine Global.sum_le_mem fun k _ => ?_
    by_cases hw : win s q u L k = true
    · simp only [hw, ↓reduceIte]
      exact Nat.le_trans (cnt_le_countTo _ u L)
        (Nat.le_trans (s.runs_le q k (u + L)) (s.cost_le q _))
    · have hz : cnt (jobOf s q k) u L = 0 := cnt_none L fun e _ => by
        cases hj : jobOf s q k (u + e) with
        | false => rfl
        | true =>
          exfalso
          have hj' := of_decide_eq_true hj
          have hrel : s.release q k ≤ u + e := s.released (u + e) q k hj'
          have hlt : s.release q k < u := by
            simp only [win, decide_eq_true_eq] at hw
            omega
          have hquiet := hq q k hlt
          have hstep : countTo (jobOf s q k) (u + e + 1) = countTo (jobOf s q k) (u + e) + 1 := by
            show sumTo _ (u + e) + (jobOf s q k (u + e)).toNat = _
            rw [hj]; rfl
          have hm : countTo (jobOf s q k) u ≤ countTo (jobOf s q k) (u + e) :=
            sumTo_mono _ (Nat.le_add_right u e)
          have hcap : countTo (jobOf s q k) (u + e + 1) ≤ s.cost q k := s.runs_le q k (u + e + 1)
          omega
      have hw' : win s q u L k = false := by simpa using hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte, hz, Nat.le_refl]
  have harr : countTo (win s q u L) M ≤ eta f[q].period f[q].jitter L + (f[q].burst - 1) :=
    s.arrive q u L M
  unfold charge
  exact Nat.le_trans hreg (Nat.mul_le_mul_right _ harr)

/-- **The more urgent loads' work in any window** of length `L`: at most
`work f L`. -/
theorem urgent_window (s : Urgent f) (a L : Nat) : cnt (urgentAt s) a L ≤ work f L := by
  obtain ⟨u, hua, hqu, hmax⟩ := Pool.last_holds (Quiet s)
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) a
  have hbusy : ∀ e < a - u, urgentAt s (u + e) = true := fun e he =>
    busy_of_not_quiet s (hmax (u + e + 1) (by omega) (by omega))
  have hshift := Pool.cnt_shift (urgentAt s) hbusy L
  rw [show u + (a - u) = a by omega] at hshift
  refine Nat.le_trans hshift (Nat.le_trans (from_quiet s hqu L) (Nat.le_of_eq ?_))
  exact Pool.sum_finRange_getElem f fun x => charge x L

/-! ## The timer -/

/-- The section that arms release `k` runs at `t`. -/
def secOf (s : Urgent f) (k t : Nat) : Bool := decide (s.slot t = .sec k)

/-- **A timer armed by the executor** (the premise of #220): release `k` is
armed once its section has run `sec` instants from `start k`, no more than
`J0` after the nominal release; until then every instant runs the section or
a more urgent job. -/
structure Armed (s : Urgent f) (T J0 sec : Nat) (nominal release : Nat → Nat) where
  start : Nat → Nat
  apart : ∀ k, nominal k + T ≤ nominal (k + 1)
  not_early : ∀ k, nominal k ≤ release k
  start_by : ∀ k, start k ≤ nominal k + J0
  only_urgent : ∀ k t, start k ≤ t → cnt (secOf s k) (start k) (t - start k) < sec →
    secOf s k t = true ∨ urgentAt s t = true
  armed : ∀ k t, start k ≤ t → sec ≤ cnt (secOf s k) (start k) (t - start k) → release k ≤ t

variable {s : Urgent f} {T J0 sec : Nat} {nominal release : Nat → Nat}

/-- **Armed within `L`** of the section's start, for any `L` with
`sec + work f L ≤ L`. -/
theorem armed_within (h : Armed s T J0 sec nominal release) {L : Nat} (hL : sec + work f L ≤ L)
    (k : Nat) : release k ≤ h.start k + L := by
  by_cases hc : sec ≤ cnt (secOf s k) (h.start k) L
  · exact h.armed k _ (Nat.le_add_right _ _) (by rw [Nat.add_sub_cancel_left]; exact hc)
  · exfalso
    have hall : ∀ e < L, (fun t => secOf s k t || urgentAt s t) (h.start k + e) = true := by
      intro e he
      have hlt : cnt (secOf s k) (h.start k) e < sec :=
        Nat.lt_of_le_of_lt (cnt_prefix _ _ (Nat.le_of_lt he)) (Nat.lt_of_not_le hc)
      rcases h.only_urgent k (h.start k + e) (Nat.le_add_right _ _)
          (by rw [Nat.add_sub_cancel_left]; exact hlt) with h' | h'
      · simp [h']
      · simp [h']
    have hfull := cnt_all (p := fun t => secOf s k t || urgentAt s t) (a := h.start k) L hall
    have hor := cnt_or (secOf s k) (urgentAt s) (h.start k) L
    have hu := urgent_window s (h.start k) L
    have hc' := Nat.lt_of_not_le hc
    omega

/-- **Every release within `J0 + L` of its nominal point.** -/
theorem late_by (h : Armed s T J0 sec nominal release) {L : Nat} (hL : sec + work f L ≤ L) (k : Nat) :
    release k ≤ nominal k + (J0 + L) := by
  have := armed_within h hL k
  have := h.start_by k
  omega

/-- The timer's releases keep period `T` and jitter `J0 + L`. -/
theorem releases (h : Armed s T J0 sec nominal release) {L : Nat} (hL : sec + work f L ≤ L) :
    Releases T (J0 + L) nominal release :=
  ⟨h.apart, h.not_early, late_by h hL⟩

/-- **A stated jitter of at least `J0 + L` is a sound release premise.** -/
theorem releases_of_le (h : Armed s T J0 sec nominal release) {L J : Nat} (hL : sec + work f L ≤ L)
    (hJ : J0 + L ≤ J) : Releases T J nominal release :=
  ⟨h.apart, h.not_early, fun k => Nat.le_trans (late_by h hL k) (Nat.add_le_add_left hJ _)⟩

end RlmProofs.Rta.SetLate
