import RlmProofs.Rta.PoolCarry
import RlmProofs.Rta.GlobalIrq

/-!
# The pool's carry-in work, callback by callback (ros-contract #208)

`pool_carry_cpu` charges the pool's jobs on a CPU `c` by the pool's demand in
a window `R − 1` longer. A callback whose releases keep a period `T` and a
jitter `J` (burst 1, as `arrive_of_releases` reads them) is charged instead
Bertogna and Cirinei's `within(C + h, T, R + J, L)`: each of its jobs runs on
`c` only while it is live, in `[release, release + R)`, and for at most its
cost (`GlobalIrq.within_of_jobs`). That is the charge play_launch's pinned
test computes.

`carryWithin f R c L` is the loads on `c` plus, for each callback, `within`
where `withinOk` holds (burst 1, `C + h ≤ T`, `C + h ≤ R`) and the demand form
otherwise (`pool_carry_within_cpu`). It is a curve (`carryWithin_mono`), so a
core below the pool takes it as its top task's charge as it does
`carryCharge` (`PoolBelow.lean`).
-/

namespace RlmProofs.Rta.Pool

open RlmProofs.Rta

variable {n : Nat} {r : PoolRun n} {f : PoolFacts}

/-! ## The pool's instants on `c`, by callback -/

/-- `c` runs a job of callback `q` at `t`. -/
def poolOnQ (s : Sporadic r f) (c : Nat) (q : Fin f.jobs.length) (t : Nat) : Bool :=
  match r.slot c t with
  | .pool j => decide (s.task j = q)
  | _ => false

theorem pool_split (s : Sporadic r f) (c u L : Nat) :
    cnt (poolOn r c) u L ≤ ((List.finRange f.jobs.length).map fun q => cnt (poolOnQ s c q) u L).sum :=
  cnt_cover _ _ L fun e _ hp => by
    unfold poolOn at hp
    split at hp
    · next j hs => exact ⟨s.task j, List.mem_finRange _, by simp [poolOnQ, hs]⟩
    · cases hp

/-- A job of the pool that runs at `t` is live there. -/
theorem live_of_runs (h : Premises r) {R : Nat} (hR : ∀ j, Done r j (r.release j + R))
    {c : Nat} (hc : c ∈ r.cpus) {j : Fin n} {t : Nat} (hs : r.slot c t = .pool j) :
    r.release j ≤ t ∧ t < r.release j + R := by
  refine ⟨h.only_released c t j hs, ?_⟩
  have hrun := execAt_pos r hc hs
  have hcost : exec r j t < r.cost j := by
    have := h.cost_le j (t + 1)
    have : exec r j (t + 1) = exec r j t + execAt r j t := rfl
    omega
  apply Classical.byContradiction
  intro hle
  have := exec_mono r j (show r.release j + R ≤ t by omega)
  have := hR j
  unfold Done at this
  omega

theorem sum_ite_le {α : Type} (l : List α) (g : α → Bool) (K : Nat) :
    (l.map fun x => if g x then K else 0).sum = K * (l.map fun x => (g x).toNat).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    cases g x <;> simp

/-- **One callback, the demand form**: its jobs on `c` in a window of length
`L` were released in one `R − 1` longer. -/
theorem pool_carry_q (h : Premises r) (s : Sporadic r f) {R : Nat}
    (hR : ∀ j, Done r j (r.release j + R)) {c : Nat} (hc : c ∈ r.cpus) (q : Fin f.jobs.length)
    (u L : Nat) :
    cnt (poolOnQ s c q) u L ≤ jobCount f.jobs[q] (L + R - 1) * (f.jobs[q].cost + f.handoff) := by
  let a := u + 1 - R
  let W := L + R - 1
  let g : Fin n → Bool := fun j => decide (s.task j = q) && decide (a ≤ r.release j ∧ r.release j < a + W)
  have hcov := cnt_cover (List.finRange n)
    (fun j t => g j && decide (r.slot c t = .pool j)) (p := poolOnQ s c q) (a := u) L
    fun e _ hp => by
      unfold poolOnQ at hp
      split at hp
      · next j hs =>
        have hq := of_decide_eq_true hp
        have hl := live_of_runs h hR hc hs
        refine ⟨j, List.mem_finRange _, ?_⟩
        simp only [g, hq, hs, decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]
        omega
      · cases hp
  refine Nat.le_trans hcov ?_
  have hj : ∀ j ∈ List.finRange n, cnt (fun t => g j && decide (r.slot c t = .pool j)) u L ≤
      if g j then f.jobs[q].cost + f.handoff else 0 := fun j _ => by
    cases hg : g j
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_of_eq (cnt_none L fun _ _ => rfl)
    · simp only [Bool.true_and, ↓reduceIte]
      have hq : s.task j = q := by simp only [g, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1
      exact Nat.le_trans (cnt_on_le_cost h j c hc u L) (hq ▸ s.cost_le j)
  refine Nat.le_trans (sum_map_mono _ hj) ?_
  rw [sum_ite_le, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (s.arrive q a W)

/-- **A callback's releases keep a period and a jitter**: its jobs, indexed in
release order, are a `Releases T J` sequence, as `arrive_of_releases` reads
them. -/
structure CallbackReleases (r : PoolRun n) (s : Sporadic r f) (q : Fin f.jobs.length) where
  index : Fin n → Nat
  nominal : Nat → Nat
  release : Nat → Nat
  releases : Releases f.jobs[q].period f.jobs[q].jitter nominal release
  inj : ∀ i j, s.task i = q → s.task j = q → index i = index j → i = j
  release_eq : ∀ j, s.task j = q → r.release j = release (index j)

/-- **One callback, the within form**: with its releases a `Releases T J`
sequence and each job done within `R`, its jobs run on `c` for at most
`within(C + h, T, R + J, L)` instants of a window of length `L`. -/
theorem pool_within_q (h : Premises r) (s : Sporadic r f) {R : Nat}
    (hR : ∀ j, Done r j (r.release j + R)) {c : Nat} (hc : c ∈ r.cpus) {q : Fin f.jobs.length}
    (cr : CallbackReleases r s q) (hT : 0 < f.jobs[q].period)
    (hCT : f.jobs[q].cost + f.handoff ≤ f.jobs[q].period) (hCR : f.jobs[q].cost + f.handoff ≤ R)
    (u L : Nat) :
    cnt (poolOnQ s c q) u L ≤
      within (f.jobs[q].cost + f.handoff) f.jobs[q].period (R + f.jobs[q].jitter) L := by
  let own : Nat → Nat := fun t => match r.slot c t with
    | .pool j => cr.index j
    | _ => 0
  refine Global.within_of_jobs (own := own) cr.releases hT hCT hCR (fun t hp => ?_) (fun k M => ?_) u L
  · unfold poolOnQ at hp
    split at hp
    · next j hs =>
      have hq := of_decide_eq_true hp
      have hown : own t = cr.index j := by simp only [own, hs]
      rw [hown, ← cr.release_eq j hq]
      exact live_of_runs h hR hc hs
    · cases hp
  · by_cases hex : ∃ j, s.task j = q ∧ cr.index j = k
    · obtain ⟨j₀, hq₀, hk₀⟩ := hex
      have hpt : ∀ t, (poolOnQ s c q t && decide (own t = k)) = true →
          decide (r.slot c t = .pool j₀) = true := fun t ht => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain ⟨hp, ho⟩ := ht
        unfold poolOnQ at hp
        split at hp
        · next j hs =>
          have hq := of_decide_eq_true hp
          simp only [own, hs] at ho
          obtain rfl := cr.inj j j₀ hq hq₀ (by rw [ho, hk₀])
          exact decide_eq_true hs
        · cases hp
      have hle := cnt_mono (a := 0) (p := fun t => poolOnQ s c q t && decide (own t = k))
        (q := fun t => decide (r.slot c t = .pool j₀)) M fun e _ he => hpt (0 + e) he
      simp only [cnt, Nat.zero_add] at hle
      refine Nat.le_trans hle ?_
      have := cnt_on_le_cost h j₀ c hc 0 M
      simp only [cnt, Nat.zero_add] at this
      exact Nat.le_trans this (hq₀ ▸ s.cost_le j₀)
    · have hz := cnt_none (a := 0) (p := fun t => poolOnQ s c q t && decide (own t = k)) M
        fun e _ => by
          cases hp : poolOnQ s c q (0 + e)
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            unfold poolOnQ at hp
            split at hp
            · next j hs =>
              intro ho
              simp only [own, hs] at ho
              exact hex ⟨j, of_decide_eq_true hp, ho⟩
            · cases hp
      simp only [cnt, Nat.zero_add] at hz
      rw [hz]
      exact Nat.zero_le _

/-! ## The charge -/

/-- Callback `q` is charged by `within`: burst 1, `C + h ≤ T`, `C + h ≤ R`. -/
def withinOk (f : PoolFacts) (R : Nat) (q : Fin f.jobs.length) : Bool :=
  decide (f.jobs[q].burst = 1 ∧ 0 < f.jobs[q].period ∧
    f.jobs[q].cost + f.handoff ≤ f.jobs[q].period ∧ f.jobs[q].cost + f.handoff ≤ R)

/-- What callback `q` runs on a CPU in a window of length `L`. -/
def chargeQ (f : PoolFacts) (R : Nat) (q : Fin f.jobs.length) (L : Nat) : Nat :=
  if withinOk f R q then within (f.jobs[q].cost + f.handoff) f.jobs[q].period (R + f.jobs[q].jitter) L
  else jobCount f.jobs[q] (L + R - 1) * (f.jobs[q].cost + f.handoff)

/-- **The carry-in charge on CPU `c`, callback by callback.** -/
def carryWithin (f : PoolFacts) (R c L : Nat) : Nat :=
  loadsOn f c L + ((List.finRange f.jobs.length).map fun q => chargeQ f R q L).sum

theorem chargeQ_mono (f : PoolFacts) (R : Nat) (q : Fin f.jobs.length) {L L' : Nat} (h : L ≤ L') :
    chargeQ f R q L ≤ chargeQ f R q L' := by
  unfold chargeQ
  split
  · next hw =>
    have := of_decide_eq_true hw
    exact within_mono this.2.1 this.2.2.1 h
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (eta_mono _ _ (by omega)) _)

theorem carryWithin_mono {f : PoolFacts} (hok : f.ok = true) (R c : Nat) {L L' : Nat} (h : L ≤ L') :
    carryWithin f R c L ≤ carryWithin f R c L' :=
  Nat.add_le_add (loadsOn_mono hok c h) (sum_map_mono _ fun q _ => chargeQ_mono f R q h)

/-- The pool's jobs on `c`, callback by callback. -/
theorem pool_carry_within (h : Premises r) (s : Sporadic r f) {R : Nat}
    (hR : ∀ j, Done r j (r.release j + R)) {c : Nat} (hc : c ∈ r.cpus)
    (crs : ∀ q, withinOk f R q = true → CallbackReleases r s q) (u L : Nat) :
    cnt (poolOn r c) u L ≤ ((List.finRange f.jobs.length).map fun q => chargeQ f R q L).sum := by
  refine Nat.le_trans (pool_split s c u L) (sum_map_mono _ fun q _ => ?_)
  unfold chargeQ
  split
  · next hw =>
    have hw' := of_decide_eq_true hw
    exact pool_within_q h s hR hc (crs q hw) hw'.2.1 hw'.2.2.1 hw'.2.2.2 u L
  · exact pool_carry_q h s hR hc q u L

/-- **What `c` runs at the pool's priority or above, from any bound on the
pool's own instants there**: the loads on `c` plus that bound. -/
theorem busy_of_pool (s : Sporadic r f)
    (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true) {c : Nat} (hc : c ∈ r.cpus)
    {X : Nat → Nat} (hpool : ∀ u L, cnt (poolOn r c) u L ≤ X L) (a L : Nat) :
    cnt (busyOn r c) a L ≤ loadsOn f c L + X L := by
  -- the start of `c`'s busy stretch containing `a`
  obtain ⟨u, hua, hqu, hmax⟩ := last_holds (fun u => u = 0 ∨ r.slot c (u - 1) = .other) (Or.inl rfl) a
  have hbusy : ∀ e < a - u, busyOn r c (u + e) = true := fun e he => by
    have := hmax (u + e + 1) (by omega) (by omega)
    simp only [not_or, Nat.add_sub_cancel] at this
    exact decide_eq_true this.2
  have hshift := cnt_shift (busyOn r c) hbusy L
  rw [show u + (a - u) = a by omega] at hshift
  refine Nat.le_trans hshift ?_
  -- at `u` the `above` loads on `c` are quiet
  have hq : AQuiet s c u := by
    intro q k hcq hrel
    apply Classical.byContradiction
    intro hlt
    have hlt : countTo (aboveJob s q k) u < s.aCost q k := Nat.lt_of_not_le hlt
    rcases hqu with hu | hfree
    · omega
    have hmono : countTo (aboveJob s q k) (u - 1) ≤ countTo (aboveJob s q k) u :=
      sumTo_mono _ (by omega)
    subst hcq
    have := s.above_first q k (u - 1) hc (by omega) (Nat.lt_of_le_of_lt hmono hlt)
    rw [hfree] at this
    cases this.1
  -- split `c`'s busy instants by owner
  have hsplit : cnt (busyOn r c) u L ≤
      cnt (strictOn s c) u L + cnt (equalOn s c) u L + cnt (poolOn r c) u L := by
    refine Nat.le_trans (cnt_mono (q := fun t => (strictOn s c t || equalOn s c t) || poolOn r c t) L
      fun e _ hb => ?_) (Nat.le_trans (cnt_or _ _ u L) (Nat.add_le_add_right (cnt_or _ _ u L) _))
    have hb := of_decide_eq_true hb
    cases hs : r.slot c (u + e) with
    | other => exact absurd hs hb
    | pool j => simp [poolOn, hs]
    | above =>
      cases ho : s.owner c (u + e) with
      | above q k =>
        have : strictOn s c (u + e) = true := by
          unfold strictOn; exact decide_eq_true ⟨hs, by rw [ho]; rfl⟩
        simp [this]
      | equal q k =>
        have : equalOn s c (u + e) = true := by
          unfold equalOn; exact decide_eq_true ⟨hs, by rw [ho]; rfl⟩
        simp [this]
  have habove := above_from_quiet s hc hq L
  rw [sum_finRange_getElem f.above fun x => aboveCharge x L * (decide (x.cpu = c)).toNat] at habove
  have hequal := equal_on_cpu s hok hc u L
  have hpool := hpool u L
  unfold loadsOn
  omega

/-- **A CPU `c` of the pool's set runs work at the pool's priority or above for
at most `carryWithin f R c L` instants of any window of length `L`**, when
every job of the pool is done within `R` of its release and each callback
charged by `within` keeps its period and jitter. -/
theorem pool_carry_within_cpu (h : Premises r) (s : Sporadic r f)
    (hok : ∀ q : Fin f.equal.length, f.equal[q].ok = true) {R : Nat}
    (hR : ∀ j, Done r j (r.release j + R)) {c : Nat} (hc : c ∈ r.cpus)
    (crs : ∀ q, withinOk f R q = true → CallbackReleases r s q) (a L : Nat) :
    cnt (busyOn r c) a L ≤ carryWithin f R c L :=
  busy_of_pool s hok hc (pool_carry_within h s hR hc crs) a L

/-- **The same with the format 11 check.** -/
theorem pool_carry_within_check (h : Premises r) (s : Sporadic r f)
    (hwake : ∀ a L, cnt r.blocked a L ≤ (3 * (releasedIn r a L).length + 1) * f.wake)
    {R : Nat} (hcheck : poolCheck f R = true) {c : Nat} (hc : c ∈ r.cpus)
    (crs : ∀ q, withinOk f R q = true → CallbackReleases r s q) (a L : Nat) :
    cnt (busyOn r c) a L ≤ carryWithin f R c L := by
  have hok : f.ok = true := by
    simp only [poolCheck, Bool.and_eq_true] at hcheck
    exact hcheck.1.1
  have hok' : ∀ q : Fin f.equal.length, f.equal[q].ok = true := fun q => by
    unfold PoolFacts.ok at hok
    simp only [Bool.and_eq_true] at hok
    exact ok_all hok.2 q
  exact pool_carry_within_cpu h s hok' (poolCheck_sound h s hwake hcheck) hc crs a L

end RlmProofs.Rta.Pool
