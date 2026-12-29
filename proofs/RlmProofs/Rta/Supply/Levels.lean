import RlmProofs.Rta.Supply.Abstract
import RlmProofs.Rta.Response

/-!
# The supply an executor level gets (stage 2 of #32)

A job of task `i`, on level `l`, has the processor whenever no job of a more
urgent level runs (`levelSupplied`). That is all the supply the level is
denied from outside it: blocking by a less urgent job holding a section, and
the level's own work, stay in the job's intra-supply interference, where the
analysis already charges them (#32).

`SBF_l Δ = Δ − Σ_{m more urgent} demand m Δ` (`levelSBF`):

* **valid in every busy interval** of a job of `i` under the scheduler's rules
  (`level_sbf_valid`): at the interval's quiet start every more urgent job
  released before it is done, so what more urgent levels run in `[t₁, t)` is
  what they release there, at most their demand;
* **unit** (`level_sbf_unit`), since demand grows with the window;
* **no intra-supply interference once a job has started**, when its threshold
  is its level (`no_intra_after_start`): a started job is preempted only by
  more urgent levels, which are blackout.

`solves_gives_fixed_point` is the sanity check: the inequalities of
`SolvesShared` give aRSA's fixed point for each job `q` of the busy period,
with `rtct = 1`, `F = s q + 1` and `intra_IBF = B + X + q·C + Σ_{same level,
ahead} demand`. So the restricted-supply route subsumes today's bound.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

variable {n : Nat} {c : Core n} {r : CoreRun n} {U : Nat}

/-- Task `m` is of a more urgent level than `i`. -/
def urgent (c : Core n) (i m : Fin n) : Bool := decide ((c.task m).level < (c.task i).level)

/-- **The level's supply**: no job of a more urgent level runs. -/
noncomputable def levelSupplied (c : Core n) (r : CoreRun n) (i : Fin n) (t : Nat) : Bool :=
  !runsSome r (fun x => (c.task x.task).level < (c.task i).level) t

/-- **The supply-bound function of `i`'s level**. -/
def levelSBF (c : Core n) (i : Fin n) (Δ : Nat) : Nat :=
  Δ - sumOver n (urgent c i) (fun m => demand c m Δ)

theorem sumOver_mono {K : Fin n → Bool} {g h : Fin n → Nat} (hle : ∀ m, g m ≤ h m) :
    sumOver n K g ≤ sumOver n K h := by
  unfold sumOver
  exact sum_le _ fun m => by split <;> simp [hle m]

theorem level_sbf_unit (i : Fin n) : UnitSBF (levelSBF c i) := by
  intro Δ
  have := sumOver_mono (K := urgent c i) (g := fun m => demand c m Δ) (h := fun m => demand c m (Δ + 1))
    fun m => demand_mono m (Nat.le_succ Δ)
  unfold levelSBF
  omega

theorem level_sbf_zero (i : Fin n) : levelSBF c i 0 = 0 := by
  unfold levelSBF
  omega

/-- **The level's SBF is valid in every busy interval of a job of `i`.** -/
theorem level_sbf_valid {i : Fin n} (h : ObeysCut c r (c.task i).level) :
    ValidBusySBF r.schedule (delays c r) (levelSupplied c r i) (fun j => j.task = i) (levelSBF c i) := by
  refine ⟨level_sbf_zero i, fun j t₁ t₂ hj hb t ht₁ _ => ?_⟩
  have hq : Quiet c r j t₁ := (quiet_iff j t₁).mp hb.2.1
  obtain ⟨Δ, rfl⟩ := Nat.exists_eq_add_of_le ht₁
  rw [show t₁ + Δ - t₁ = Δ by omega]
  have hadd := countIn_add (p := levelSupplied c r i) (q := runsSome r (fun x => (c.task x.task).level < (c.task i).level)) (a := t₁) Δ
    fun t _ _ => by simp [levelSupplied]
  -- what more urgent levels run is what they release in the window
  have hcover := cnt_cover (List.finRange n)
    (fun m t => urgent c i m && runsSome r (fun y => y.task = m) t) (p := runsSome r (fun x => (c.task x.task).level < (c.task i).level)) (a := t₁) Δ
    fun e _ he => by
      obtain ⟨y, hr, hy⟩ := runsSome_iff.mp he
      refine ⟨y.task, List.mem_finRange _, ?_⟩
      simp only [urgent, hy, decide_true, Bool.true_and]
      exact runsSome_of hr rfl
  have hper : ∀ m, cnt (fun t => urgent c i m && runsSome r (fun y => y.task = m) t) t₁ Δ ≤
      if urgent c i m then demand c m Δ else 0 := by
    intro m
    cases hu : urgent c i m
    · simp [cnt_none]
    · simp only [Bool.true_and, ↓reduceIte]
      have hmU : (c.task m).level ≤ (c.task i).level := by
        have := of_decide_eq_true hu; omega
      refine Nat.le_trans (task_count h m (releasedIn r m t₁ Δ) (t₁ + Δ) fun e he hpe => ?_).1
        (released_count h m hmU t₁ Δ _)
      obtain ⟨y, hr, rfl⟩ := runsSome_iff.mp hpe
      have hpend := h.only_pending y _ hr
      have hsince : t₁ ≤ r.release y.task y.index := Nat.not_lt.mp fun hlt => by
        have hnb : ¬ Behind c j y := by
          unfold Behind
          have := of_decide_eq_true hu
          rw [hj]
          omega
        exact hpend.2 (completed_mono (Nat.le_add_right _ _) (hq y hnb hlt))
      have hidx := index_le_release h y.task hmU y.index
      have hrel := hpend.1
      exact ⟨y.index, by omega, decide_eq_true ⟨hsince, by omega⟩, hr⟩
  have hsum : cnt (runsSome r (fun x => (c.task x.task).level < (c.task i).level)) t₁ Δ ≤ sumOver n (urgent c i) (fun m => demand c m Δ) :=
    Nat.le_trans hcover (sum_le _ hper)
  rw [countIn_eq_cnt, countIn_eq_cnt] at hadd
  rw [countIn_eq_cnt]
  unfold levelSBF
  omega

/-- **A started job is delayed only by blackouts**, when its threshold is its
level: whatever runs while it waits preempts it, so it is more urgent. -/
theorem no_intra_after_start {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (hth : (c.task i).threshold = (c.task i).level) :
    NoIntraAfterRtct r.schedule (delays c r) (levelSupplied c r i) (fun j => j.task = i) 1 := by
  intro j t₁ t₂ t hj _ _ _ hserv hnc
  have hst : r.started j t := hserv
  cases hs : r.schedule.served j t
  · -- `j` waits, so another job runs, and it preempts `j`
    have hpend : r.pending j t := ⟨Nat.le_of_lt (release_le_of_started h hst), hnc⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (h.never_idle j t hpend)
    have hne : j ≠ x := by
      rintro rfl
      simp [CoreRun.schedule, hx] at hs
    have hlt := Nat.lt_of_lt_of_le (h.hold j x t hx hne hst hpend) (held_le_threshold c r j t)
    rw [hj, hth] at hlt
    have hrs : runsSome r (fun x => (c.task x.task).level < (c.task i).level) t = true :=
      runsSome_of (P := fun x => (c.task x.task).level < (c.task i).level) hx hlt
    simp [intra, levelSupplied, hrs]
  · simp [intra, delays, delayed, hs]

/-! ## The sanity check: today's bound is aRSA's fixed point -/

/-- Tasks of `i`'s level that may start before it. -/
def sameAhead (c : Core n) (i m : Fin n) : Bool := before c i m && !urgent c i m

/-- **aRSA's intra-supply bound** for job `q` of the busy period: blocking,
what starts behind, the earlier jobs of its task, and its level's tasks
ahead. -/
def levelIntraIBF (c : Core n) (i : Fin n) (B : Nat) (X : Fin n → Nat) (q Δ : Nat) : Nat :=
  B + total X + q * (c.task i).cost + sumOver n (sameAhead c i) (fun m => demand c m Δ)

theorem sumOver_split (K₁ K₂ : Fin n → Bool) (g : Fin n → Nat) :
    sumOver n (fun m => K₁ m || K₂ m) g + sumOver n (fun m => K₁ m && K₂ m) g =
      sumOver n K₁ g + sumOver n K₂ g := by
  unfold sumOver
  rw [← sum_add, ← sum_add]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  cases h1 : K₁ m <;> cases h2 : K₂ m <;> simp [h1, h2]

theorem sumOver_sub {K : Fin n → Bool} {g h : Fin n → Nat} (hle : ∀ m, g m ≤ h m) :
    sumOver n K (fun m => h m - g m) + sumOver n K g = sumOver n K h := by
  unfold sumOver
  rw [← sum_add]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have := hle m
  by_cases hk : K m = true <;> simp [hk] <;> omega

/-- **`SolvesShared` gives aRSA's fixed point** for every job `q` of the busy
period, when task `i`'s threshold is its level. -/
theorem solves_gives_fixed_point {i : Fin n} (hth : (c.task i).threshold = (c.task i).level)
    (hC : 0 < (c.task i).cost)
    {B : Nat} {X : Fin n → Nat} {L : Nat} {s f : Nat → Nat} (hs : SolvesShared c i B X L s f)
    {q : Nat} (hq : q < eta (c.task i).period (c.task i).jitter L) :
    1 + levelIntraIBF c i B X q (s q + 1) ≤ levelSBF c i (s q + 1) ∧
      levelSBF c i (s q + 1) + ((c.task i).cost - 1) ≤ levelSBF c i (f q) := by
  have hstart := hs.start q hq
  have hfin := hs.finish q hq
  -- `before` is the more urgent tasks and those of the level ahead
  have hbefore : ∀ Δ, sumOver n (before c i) (fun m => demand c m Δ) =
      sumOver n (urgent c i) (fun m => demand c m Δ) + sumOver n (sameAhead c i) (fun m => demand c m Δ) := by
    intro Δ
    have := sumOver_split (urgent c i) (sameAhead c i) (fun m => demand c m Δ)
    have hor : (fun m => urgent c i m || sameAhead c i m) = before c i := by
      funext m
      unfold sameAhead urgent before
      by_cases hm : m = i
      · subst hm; simp
      · cases hb : decide (m ≠ i ∧ ((c.task m).level < (c.task i).level ∨
            (c.task m).level = (c.task i).level ∧ (c.task m).rank ≤ (c.task i).rank)) <;>
          cases hu : decide ((c.task m).level < (c.task i).level) <;> simp_all <;> omega
    have hand : (fun m => urgent c i m && sameAhead c i m) = fun _ => false := by
      funext m
      unfold sameAhead
      cases urgent c i m <;> simp
    rw [hor, hand] at this
    have hz : sumOver n (fun _ => false) (fun m => demand c m Δ) = 0 := by
      unfold sumOver
      simp only [Bool.false_eq_true, ↓reduceIte]
      generalize List.finRange n = l
      induction l <;> simp_all
    omega
  -- `preempts` is the more urgent tasks
  have hpre : preempts c i = urgent c i := by
    funext m
    unfold preempts urgent
    rw [hth]
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm]
  rw [hpre] at hfin
  have hb₁ := hbefore (s q + 1)
  have hsub := sumOver_sub (K := urgent c i) (g := fun m => demand c m (s q + 1))
    (h := fun m => demand c m (f q)) fun m => demand_mono m (by
      have := hs.finish q hq; omega)
  unfold levelIntraIBF levelSBF
  constructor <;> omega

end RlmProofs.Rta.Supply
