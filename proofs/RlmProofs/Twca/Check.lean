import RlmProofs.Twca.MissKey
import RlmProofs.Check.Monotone

/-!
# TWCA stage 4: the deadline-miss check (#32, #35)

The Lean side of format 8's `twca` block, on option (c)'s shape: ticks and
interrupt handlers are top-level tasks (`Rta/Supply/AsTask.lean`), overload
is any task flagged `over` that is no less urgent than the claim's task.

* `dmm_bound_boxed`: `dmm_bound` with `Ω` needed at the one `K` it bounds
  only, and the dual certificate needed only inside a **box**, a cap on each
  overload task's count in one window. The box is finite, so a checker can
  test every light combination in it.
* `comb_cap`: one window holds at most `eta d_j J_j Lmax` jobs of overload
  task `j`, the per-window box cap when `Ω` is derived.
* `omega_periodic`: for a periodic claim task, `K` consecutive windows are
  impacted by at most `eta d_j J_j ((K - 1)·T_i + J_i + 2·Lmax)` jobs of `j`:
  the derived `Ω`.
* `windowsEnd_of`: `WindowsEnd Lmax` from the busy-period inequality the
  checker solves at full demand.
* `twcaCheck`, `twca_check_sound`: the checker and its soundness.
-/

namespace RlmProofs.Twca

open RlmProofs.Rta RlmProofs.Keys

/-! ## A boxed dual certificate -/

/-- Each overload task's count is within its cap. -/
def InBox (m : Nat) (cap : Nat → Nat) (cc : Combination) : Prop := ∀ j, j < m → cc j ≤ cap j

theorem sumUp_first {f : Nat → Nat} {a n : Nat} (hn : 0 < n) : f a ≤ sumUp f a n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp] at ih ⊢; have := ih (by omega); omega

theorem sumUp_len_mono (f : Nat → Nat) (a : Nat) {n n' : Nat} (h : n ≤ n') : sumUp f a n ≤ sumUp f a n' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega]
    simp only [sumUp]
    have := ih (by omega)
    omega

/-- The windows of `K` consecutive activations, as `overload_bound` sums them. -/
def spanSum (win : Nat → Nat) (c : Nat → Combination) (j w K : Nat) : Nat :=
  sumUp (fun v => c v j) (win w) (win (w + K - 1) + 1 - win w)

/-- Fewer activations, no more overload. -/
theorem spanSum_mono {win : Nat → Nat} (hm : ∀ k, win k ≤ win (k + 1)) (c : Nat → Combination)
    (j w : Nat) {K K' : Nat} (hK : 0 < K) (h : K ≤ K') : spanSum win c j w K ≤ spanSum win c j w K' :=
  sumUp_len_mono _ _ (by have := win_mono_le hm (show w + K - 1 ≤ w + K' - 1 by omega); omega)

/-- One window is within the overload of any `K ≥ 1` windows from it. -/
theorem window_le_span {win : Nat → Nat} (hm : ∀ k, win k ≤ win (k + 1)) (c : Nat → Combination)
    (j w : Nat) {K : Nat} (hK : 0 < K) : c (win w) j ≤ spanSum win c j w K := by
  unfold spanSum
  exact sumUp_first (f := fun v => c v j) (by have := win_mono_le hm (show w ≤ w + K - 1 by omega); omega)

/-- **TWCA's bound with a boxed certificate**, `Ω` stated at the one `K`
bounded: `dmm_bound`'s proof, with every missing window's combination in the
box. -/
theorem dmm_bound_boxed {miss : Nat → Bool} {win : Nat → Nat} {c : Nat → Combination}
    {Unsched : Combination → Prop} {m Nb : Nat} {y : Nat → Nat} {s : Nat} {cap : Nat → Nat}
    {K : Nat} {Ωk : Nat → Nat}
    (win_mono : ∀ k, win k ≤ win (k + 1))
    (jobs_per_window : ∀ v w K, countWin (fun k => win k == v) w K ≤ Nb)
    (miss_unschedulable : ∀ k, miss k = true → Unsched (c (win k)))
    (hbox : ∀ k, InBox m cap (c (win k)))
    (hΩ : ∀ w j, 0 < K → j < m → spanSum win c j w K ≤ Ωk j)
    (hpos : 0 < s) (D : ∀ cc, Unsched cc → InBox m cap cc → s ≤ weight m y cc) (w : Nat) :
    countWin miss w K ≤ Nb * (sumUp (fun j => y j * Ωk j) 0 m / s) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [countWin]
  let a := win w
  let n := win (w + K - 1) + 1 - win w
  have hspan : ∀ j, j < K → a ≤ win (w + j) ∧ win (w + j) < a + n := by
    intro j hj
    have h₁ := win_mono_le win_mono (show w ≤ w + j by omega)
    have h₂ := win_mono_le win_mono (show w + j ≤ w + K - 1 by omega)
    have h₃ := win_mono_le win_mono (show w ≤ w + K - 1 by omega)
    exact ⟨h₁, by omega⟩
  let mw : Nat → Nat := fun v => countWin (fun k => miss k && win k == v) w K
  let ind : Nat → Nat := fun v => if 0 < mw v then 1 else 0
  have htotal : countWin miss w K = sumUp mw a n := countWin_by_window miss win w a n K hspan
  have hper : ∀ v, mw v ≤ Nb * ind v := by
    intro v
    by_cases h : 0 < mw v
    · have hle : mw v ≤ countWin (fun k => win k == v) w K :=
        countWin_mono (fun k hk => by simp only [Bool.and_eq_true] at hk; exact hk.2) w K
      simp only [ind, h, ↓reduceIte, Nat.mul_one]
      exact Nat.le_trans hle (jobs_per_window v w K)
    · simp only [ind, h, ↓reduceIte, Nat.mul_zero]; omega
  have hweight : ∀ v, s * ind v ≤ weight m y (c v) := by
    intro v
    by_cases h : 0 < mw v
    · obtain ⟨j, _, hj⟩ := countWin_pos h
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      have := D _ (hj.2 ▸ miss_unschedulable _ hj.1) (hj.2 ▸ hbox _)
      simp only [ind, h, ↓reduceIte, Nat.mul_one]
      exact this
    · simp only [ind, h, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  have hfit : s * sumUp ind a n ≤ sumUp (fun j => y j * Ωk j) 0 m := by
    rw [← sumUp_mul_left]
    calc sumUp (fun v => s * ind v) a n
        ≤ sumUp (fun v => weight m y (c v)) a n := sumUp_le n fun i _ => hweight _
      _ = sumUp (fun j => y j * sumUp (fun v => c v j) a n) 0 m := by
          simp only [weight]
          rw [sumUp_swap (fun v j => y j * c v j)]
          congr 1; funext j; exact sumUp_mul_left _ _ _ _
      _ ≤ sumUp (fun j => y j * Ωk j) 0 m := sumUp_le m fun j hj => by
          rw [Nat.zero_add]
          exact Nat.mul_le_mul_left _ (hΩ w j hK hj)
  have hcount : sumUp ind a n ≤ sumUp (fun j => y j * Ωk j) 0 m / s :=
    (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hfit)
  calc countWin miss w K = sumUp mw a n := htotal
    _ ≤ sumUp (fun v => Nb * ind v) a n := sumUp_le n fun i _ => hper _
    _ = Nb * sumUp ind a n := sumUp_mul_left _ _ _ _
    _ ≤ Nb * (sumUp (fun j => y j * Ωk j) 0 m / s) := Nat.mul_le_mul_left _ hcount

/-! ## On a fixed-priority level -/

variable {n : Nat} {c : Core n} {r : CoreRun n}

section Windows

open Classical

/-- `hyps_fp`'s `jobs_per_window`, which needs no `Ω`. -/
theorem jobs_per_window_fp {i : Fin n} (h : ObeysCut c r (c.task i).level) {Lmax : Nat}
    (hE : WindowsEnd c r i Lmax) (v w K : Nat) :
    countWin (fun k => win c r i k == v) w K ≤ eta (c.task i).period (c.task i).jitter Lmax := by
  refine Nat.le_trans (countWin_le_countTo (q := releasedIn r i v Lmax) K fun j _ hj => ?_)
    ((h.releases i (Nat.le_refl _)).releases_in_window (c.period_pos i) v Lmax _)
  have hv : win c r i (w + j) = v := by simpa using hj
  have h₁ := lastQ_le (c := c) (r := r) i (r.release i (w + j))
  have h₂ := in_window_lt (c := c) (r := r) hE (t := r.release i (w + j))
  simp only [win] at hv
  rw [hv] at h₁ h₂
  exact decide_eq_true ⟨h₁, h₂⟩

/-- `hyps_fp`'s `miss_unschedulable`, which needs no `Ω`. -/
theorem miss_unschedulable_fp {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (ho : InRankOrder c r (c.task i).level) {over : Fin n → Bool} {D Lmax : Nat}
    (hE : WindowsEnd c r i Lmax) (hover : ∀ m, over m = true → (c.task m).level ≤ (c.task i).level)
    (k : Nat) (hk : missO c r i D k = true) : UnschedO c over i D (comb c r over i Lmax (win c r i k)) := by
  have hmiss : ¬ r.schedule.completed_by ⟨i, k⟩ (r.release i k + D) := by simpa [missO] using hk
  refine miss_unschedulableO h ho (fun a ha hq hl => ?_) hmiss
  have hwa : win c r i k = a := lastQ_unique i ha hq hl
  intro m hm Δ hb M
  rw [hwa]
  simp only [comb, m.isLt, ↓reduceDIte, Fin.eta, hm, ↓reduceIte]
  have hmU : (c.task m).level ≤ (c.task i).level := hover m hm
  have hΔ : Δ ≤ Lmax := by
    apply Classical.byContradiction
    intro hlt
    obtain ⟨d, hd, hdL, hqd⟩ := hE a (hwa ▸ lastQ_quiet i _)
    exact hb.inside (a + d) (by omega) (by omega) hqd
  refine Nat.le_trans (countTo_stop (N := a + Lmax) (fun x hx => ?_) M)
    (countTo_mono_pred (fun x hx => ?_) _)
  · obtain ⟨_, hx₂⟩ := of_decide_eq_true hx
    have := index_le_release h m hmU x
    omega
  · obtain ⟨hx₁, hx₂⟩ := of_decide_eq_true hx
    refine decide_eq_true (lastQ_unique i hx₁ hb.quiet fun u h₁ h₂ => ?_)
    exact hb.inside u h₁ (by omega)

/-- The overload jobs a span of window starts holds: those whose own window
starts in it. -/
theorem span_le_count {i : Fin n} {over : Fin n → Bool} {Lmax : Nat} (m : Fin n) (A len : Nat) :
    sumUp (fun v => comb c r over i Lmax v m.val) A len ≤
      countTo (fun k => decide (A ≤ lastQ c r i (r.release m k) ∧ lastQ c r i (r.release m k) < A + len))
        (A + len + Lmax) := by
  -- each term counts the jobs whose window starts at `v`, all below `A + len + Lmax`
  have hterm : ∀ v, A ≤ v → v < A + len → comb c r over i Lmax v m.val ≤
      countTo (fun k => decide (lastQ c r i (r.release m k) = v)) (A + len + Lmax) := by
    intro v _ hv
    simp only [comb, m.isLt, ↓reduceDIte, Fin.eta]
    split
    · exact sumTo_mono _ (by omega)
    · exact Nat.zero_le _
  refine Nat.le_trans (sumUp_le (g := fun v => countTo (fun k => decide (lastQ c r i (r.release m k) = v))
    (A + len + Lmax)) len fun e he => hterm (A + e) (by omega) (by omega)) ?_
  -- swap: each job counted once, at its own window
  have hswap : sumUp (fun v => countTo (fun k => decide (lastQ c r i (r.release m k) = v))
      (A + len + Lmax)) A len =
      countTo (fun k => decide (A ≤ lastQ c r i (r.release m k) ∧ lastQ c r i (r.release m k) < A + len))
        (A + len + Lmax) := by
    have e1 : ∀ v, countTo (fun k => decide (lastQ c r i (r.release m k) = v)) (A + len + Lmax) =
        sumUp (fun k => if lastQ c r i (r.release m k) = v then 1 else 0) 0 (A + len + Lmax) := by
      intro v
      generalize A + len + Lmax = N
      induction N with
      | zero => rfl
      | succ N ih => rw [countTo_succ, ih]; simp only [sumUp, Nat.zero_add]; split <;> simp_all
    have e2 : countTo (fun k => decide (A ≤ lastQ c r i (r.release m k) ∧ lastQ c r i (r.release m k) < A + len))
        (A + len + Lmax) =
        sumUp (fun k => if A ≤ lastQ c r i (r.release m k) ∧ lastQ c r i (r.release m k) < A + len then 1 else 0)
          0 (A + len + Lmax) := by
      generalize A + len + Lmax = N
      induction N with
      | zero => rfl
      | succ N ih => rw [countTo_succ, ih]; simp only [sumUp, Nat.zero_add]; split <;> simp_all
    rw [e2]
    simp only [e1]
    rw [sumUp_swap (fun v k => if lastQ c r i (r.release m k) = v then 1 else 0)]
    congr 1
    funext k
    exact sumUp_indicator _ A len
  rw [hswap]
  exact Nat.le_refl _

/-- All released before the span's end plus `Lmax`. -/
theorem span_le_released {i : Fin n} {over : Fin n → Bool}
    {Lmax : Nat} (hE : WindowsEnd c r i Lmax) (m : Fin n) (A len : Nat) :
    sumUp (fun v => comb c r over i Lmax v m.val) A len ≤
      countTo (releasedIn r m A (len + Lmax)) (A + len + Lmax) := by
  refine Nat.le_trans (span_le_count m A len) (countTo_mono_pred (fun k hk => ?_) _)
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true hk
  have h₃ := lastQ_le (c := c) (r := r) i (r.release m k)
  have h₄ := in_window_lt (c := c) (r := r) hE (t := r.release m k)
  exact decide_eq_true ⟨by omega, by omega⟩

/-- **The per-window cap**: one window holds at most `eta d_j J_j Lmax` jobs
of overload task `j`. -/
theorem comb_cap {i : Fin n} (h : ObeysCut c r (c.task i).level) {over : Fin n → Bool}
    {Lmax : Nat} (hE : WindowsEnd c r i Lmax) (m : Fin n) (hm : (c.task m).level ≤ (c.task i).level)
    (a : Nat) : comb c r over i Lmax a m.val ≤ eta (c.task m).period (c.task m).jitter Lmax := by
  simp only [comb, m.isLt, ↓reduceDIte, Fin.eta]
  split
  · refine Nat.le_trans (countTo_mono_pred (fun k hk => ?_) _)
      ((h.releases m hm).releases_in_window (c.period_pos m) a Lmax _)
    have hk := of_decide_eq_true hk
    have h₃ := lastQ_le (c := c) (r := r) i (r.release m k)
    have h₄ := in_window_lt (c := c) (r := r) hE (t := r.release m k)
    rw [hk] at h₃ h₄
    exact decide_eq_true ⟨h₃, h₄⟩
  · exact Nat.zero_le _

/-- `eta` grows with the window. -/
theorem eta_mono (T J : Nat) {Δ Δ' : Nat} (h : Δ ≤ Δ') : eta T J Δ ≤ eta T J Δ' :=
  Nat.div_le_div_right (by omega)

/-- The claim task's releases are periodic: nominal releases exactly `T` apart. -/
def Periodic (r : CoreRun n) (i : Fin n) (T : Nat) : Prop := ∀ k, r.nominal i (k + 1) = r.nominal i k + T

theorem periodic_nominal {i : Fin n} {T : Nat} (hp : Periodic r i T) (w : Nat) :
    ∀ d, r.nominal i (w + d) = r.nominal i w + d * T
  | 0 => by simp
  | d + 1 => by rw [show w + (d + 1) = (w + d) + 1 by omega, hp, periodic_nominal hp w d, Nat.succ_mul]; omega

/-- **The derived `Ω`, for a periodic claim task.** -/
theorem omega_periodic {i : Fin n} (h : ObeysCut c r (c.task i).level) {over : Fin n → Bool}
    {Lmax : Nat} (hE : WindowsEnd c r i Lmax) (hp : Periodic r i (c.task i).period)
    (m : Fin n) (hm : (c.task m).level ≤ (c.task i).level) (w K : Nat) (hK : 0 < K) :
    spanSum (win c r i) (comb c r over i Lmax) m.val w K ≤
      eta (c.task m).period (c.task m).jitter ((K - 1) * (c.task i).period + (c.task i).jitter + 2 * Lmax) := by
  unfold spanSum
  generalize hA : win c r i w = A
  generalize hlen : win c r i (w + K - 1) + 1 - A = len
  refine Nat.le_trans (span_le_released hE m A len) ?_
  refine Nat.le_trans ((h.releases m hm).releases_in_window (c.period_pos m) A (len + Lmax) _) ?_
  apply eta_mono
  -- the span from the first window's start to the last one's end
  have hRi := h.releases i (Nat.le_refl _)
  have h₁ := in_window_lt (c := c) (r := r) hE (t := r.release i w)
  have h₂ := lastQ_le (c := c) (r := r) i (r.release i (w + K - 1))
  have h₃ := hRi.late_by (w + K - 1)
  have h₄ := hRi.not_early w
  have h₅ := periodic_nominal hp w (K - 1)
  rw [show w + (K - 1) = w + K - 1 by omega] at h₅
  have hwm := win_mono_le (fun k => lastQ_mono (c := c) (r := r) i (h.in_order i k))
    (show w ≤ w + K - 1 by omega)
  simp only [win] at hA hlen hwm
  omega

/-- **Busy windows end within `L`** when `L` solves the busy-period
inequality at full demand, on a level in rank order. -/
theorem windowsEnd_of {i : Fin n} (h : ObeysCut c r (c.task i).level)
    (ho : InRankOrder c r (c.task i).level) {B L : Nat} (hB : Blocking c i B) (hL0 : 0 < L)
    (hL : B + sumOver n (competes c i) (fun m => demand c m L) ≤ L) : WindowsEnd c r i L := by
  intro a ha
  -- a quiet instant inside, else busy to `a + L`
  by_cases hin : ∃ t, a < t ∧ t < a + L ∧ QuietT c r i t
  · obtain ⟨t, h₁, h₂, h₃⟩ := hin
    exact ⟨t - a, by omega, by omega, by rw [show a + (t - a) = t by omega]; exact h₃⟩
  · have hinside : ∀ t, a < t → t < a + L → ¬ QuietT c r i t := fun t h₁ h₂ hq => hin ⟨t, h₁, h₂, hq⟩
    by_cases hbeg : ∃ p, ¬ Behind c ⟨i, 0⟩ p ∧ r.release p.task p.index = a ∧ 0 < r.cost p
    · have hb : Busy c r ⟨i, 0⟩ a (a + L) := ⟨ha, hinside, fun _ => hbeg⟩
      refine ⟨L, hL0, Nat.le_refl _, ?_⟩
      exact quiet_by h (j := ⟨i, 0⟩) (Nat.le_refl _) (X := fun _ => 0) (T := a + L)
        (order_of_rank h (ho.before _)) (Nat.le_refl _) hB (by rw [total_zero, Nat.add_zero]; exact hL) hb
    · -- nothing competing begins at `a`: `a + 1` is quiet
      refine ⟨1, by omega, hL0, fun p hp hrel => ?_⟩
      rcases Nat.lt_or_ge (r.release p.task p.index) a with hlt | hge
      · exact completed_mono (Nat.le_succ a) (ha p hp hlt)
      · have heq : r.release p.task p.index = a := by omega
        have hc0 : r.cost p = 0 := by
          apply Classical.byContradiction
          intro hc
          exact hbeg ⟨p, hp, heq, by omega⟩
        show r.schedule.cost p ≤ r.schedule.service p (a + 1)
        simp only [CoreRun.schedule] at *
        omega

/-- **A stated `Ω`**, with no `Lmax` in it: the jobs of task `j` whose own
window starts among the windows of `K` consecutive jobs of `i` number at most
`v`. -/
def StatedOmega (c : Core n) (r : CoreRun n) (i j : Fin n) (K v : Nat) : Prop :=
  ∀ w N, countTo (fun k => decide (win c r i w ≤ lastQ c r i (r.release j k) ∧
    lastQ c r i (r.release j k) < win c r i (w + K - 1) + 1)) N ≤ v

theorem spanSum_le_stated {i j : Fin n} {over : Fin n → Bool} {Lmax K v : Nat}
    (hs : StatedOmega c r i j K v) (w : Nat) (hK : 0 < K) (hm : ∀ k, win c r i k ≤ win c r i (k + 1)) :
    spanSum (win c r i) (comb c r over i Lmax) j.val w K ≤ v := by
  unfold spanSum
  have hwm := win_mono_le hm (show w ≤ w + K - 1 by omega)
  refine Nat.le_trans (span_le_count j _ _) ?_
  rw [show win c r i w + (win c r i (w + K - 1) + 1 - win c r i w) = win c r i (w + K - 1) + 1 by omega]
  exact hs w _

end Windows

/-! ## The check, computed -/

section Compute

/-- The greatest of a list, 0 if empty. -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: l => max a (listMax l)

theorem le_listMax {a : Nat} : ∀ {l : List Nat}, a ∈ l → a ≤ listMax l
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ h => Nat.le_trans (le_listMax h) (Nat.le_max_right _ _)

/-- `blocks`, decided. -/
def blocksB (c : Core n) (i m : Fin n) : Bool :=
  decide ((c.task m).threshold ≤ (c.task i).level ∧ ((c.task i).level < (c.task m).level ∨
    (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank))

/-- `lockBlocks`, decided. -/
def lockBlocksB (c : Core n) (i m : Fin n) : Bool :=
  decide ((c.task i).level < (c.task m).threshold ∧ ((c.task i).level < (c.task m).level ∨
    (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank))

/-- **The blocking the check charges**: the longest that any one task may
block for, and under inheritance their sum. -/
def blockingOf (c : Core n) (i : Fin n) : Nat :=
  max (listMax ((List.finRange n).map fun m => if blocksB c i m then (c.task m).cost else 0))
    (max (listMax ((List.finRange n).map fun m => if lockBlocksB c i m then c.critical m (c.task i).level else 0))
      (if c.inherit then sumOver n (behindTask c i) (share c i) else 0))

theorem blocking_of (c : Core n) (i : Fin n) : Blocking c i (blockingOf c i) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun hinh => ?_⟩
  · have hb : blocksB c i m = true := decide_eq_true hm
    have hmem : (if blocksB c i m then (c.task m).cost else 0) ∈
        (List.finRange n).map fun m => if blocksB c i m then (c.task m).cost else 0 :=
      List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
    have hl := le_listMax hmem
    simp only [hb, ↓reduceIte] at hl
    unfold blockingOf
    exact Nat.le_trans hl (Nat.le_max_left _ _)
  · have hb : lockBlocksB c i m = true := decide_eq_true hm
    have hmem : (if lockBlocksB c i m then c.critical m (c.task i).level else 0) ∈
        (List.finRange n).map fun m => if lockBlocksB c i m then c.critical m (c.task i).level else 0 :=
      List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
    have hl := le_listMax hmem
    simp only [hb, ↓reduceIte] at hl
    unfold blockingOf
    exact Nat.le_trans hl (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · unfold blockingOf
    rw [hinh]
    simp only [↓reduceIte]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- **The extended check, decided**, for a combination `cc`, with nothing
behind (an orderly level), and every job's finish within the deadline `D`. -/
def solvesOB (c : Core n) (over : Fin n → Bool) (cc : Fin n → Nat) (i : Fin n) (B L : Nat)
    (s f : Nat → Nat) (D : Nat) : Bool :=
  decide (0 < L) &&
  decide (B + sumOver n (competes c i) (fun m => demandO c over cc m L) ≤ L) &&
  (List.range (eta (c.task i).period (c.task i).jitter L)).all fun q =>
    decide (B + q * (c.task i).cost + sumOver n (before c i) (fun m => demandO c over cc m (s q + 1)) ≤ s q) &&
    decide (s q + (c.task i).cost +
      sumOver n (preempts c i) (fun m => demandO c over cc m (f q) - demandO c over cc m (s q + 1)) ≤ f q) &&
    decide (f q ≤ D + (q * (c.task i).period - (c.task i).jitter))

theorem checkPasses_of {c : Core n} {over : Fin n → Bool} {cc : Fin n → Nat} {i : Fin n} {B L : Nat}
    {s f : Nat → Nat} {D : Nat} (hB : Blocking c i B) (h : solvesOB c over cc i B L s f D = true) :
    CheckPasses c over i D cc := by
  simp only [solvesOB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hL⟩, hq⟩ := h
  exact ⟨B, L, s, f, ⟨hB, h0, by rw [total_zero, Nat.add_zero]; exact hL,
    fun q hq' => by rw [total_zero, Nat.add_zero]; exact (hq q hq').1.1,
    fun q hq' => (hq q hq').1.2⟩, fun q hq' => (hq q hq').2⟩

/-- Up to `k` rounds of `g` from `x`, stopping early at a fixed point (where
more rounds change nothing). -/
def iter (g : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => let y := g x; if y = x then x else iter g y k

/-- **The search**, never trusted: the busy period, and each job's start and
finish, by `fuel` rounds of iteration. `solvesOB` judges what it finds. -/
def passesO (c : Core n) (over : Fin n → Bool) (cc : Fin n → Nat) (i : Fin n) (B D fuel : Nat) : Bool :=
  let t := c.task i
  let L := iter (fun L => B + sumOver n (competes c i) (fun m => demandO c over cc m L)) 1 fuel
  let s := fun q => iter (fun x => B + q * t.cost + sumOver n (before c i) (fun m => demandO c over cc m (x + 1)))
    0 fuel
  let f := fun q => let sq := s q; iter (fun x => sq + t.cost +
    sumOver n (preempts c i) (fun m => demandO c over cc m x - demandO c over cc m (sq + 1))) (sq + t.cost) fuel
  solvesOB c over cc i B L s f D

theorem checkPasses_of_passesO {c : Core n} {over : Fin n → Bool} {cc : Fin n → Nat} {i : Fin n}
    {D fuel : Nat} (h : passesO c over cc i (blockingOf c i) D fuel = true) : CheckPasses c over i D cc :=
  checkPasses_of (blocking_of c i) h

/-- **Every combination in the box** passes `test`: each task of `js` takes
every value up to its cap, the others keep their value in `cc`. -/
def allBox (test : (Nat → Nat) → Bool) (cap : Nat → Nat) : List Nat → (Nat → Nat) → Bool
  | [], cc => test cc
  | j :: js, cc => (List.range (cap j + 1)).all fun v => allBox test cap js fun x => if x = j then v else cc x

theorem allBox_spec {test : (Nat → Nat) → Bool} {cap : Nat → Nat} :
    ∀ (js : List Nat) (cc : Nat → Nat), allBox test cap js cc = true →
      ∀ cc', (∀ j ∈ js, cc' j ≤ cap j) → (∀ x, x ∉ js → cc' x = cc x) → test cc' = true
  | [], cc, h, cc', _, hout => by
    have : cc' = cc := funext fun x => hout x List.not_mem_nil
    rw [this]; exact h
  | j :: js, cc, h, cc', hin, hout => by
    simp only [allBox, List.all_eq_true, List.mem_range] at h
    refine allBox_spec js _ (h (cc' j) (by have := hin j List.mem_cons_self; omega)) cc'
      (fun x hx => hin x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_)
    by_cases hxj : x = j
    · subst hxj; simp
    · simp only [hxj, ↓reduceIte]
      exact hout x (fun hm => by
        rcases List.mem_cons.mp hm with h' | h'
        · exact hxj h'
        · exact hx h')

/-- The number of combinations in the box. -/
def boxSize (cap : Nat → Nat) (js : List Nat) : Nat := (js.map fun j => cap j + 1).foldl (· * ·) 1

end Compute

/-! ## `twcaCheck` -/

open RlmProofs.Check

/-- Why a claim gets no `miss` answer. -/
inductive TwcaUnknown where
  /-- `Ω` would have to be derived, and the claim's task is not periodic. -/
  | sporadic_claim
  /-- An overload task is less urgent than the claim's task (stage 2's limit). -/
  | over_below_level
  /-- No busy-period length solves the full-demand inequality. -/
  | no_lmax
  /-- More than `boxCap` combinations. -/
  | box_too_large
  /-- A combination lighter than `s` was not shown to pass, or `s = 0`. -/
  | combination_fails
  /-- The claim's level works in passes (stage 2's limit). -/
  | passes
  /-- What `answer` refuses. -/
  | unanalysable (why : Why)
  deriving DecidableEq, Repr

inductive TwcaAnswer where
  | certified (dmmK dmmC : Nat)
  | exceeds (dmmK dmmC : Nat)
  | unknown (why : TwcaUnknown)
  deriving DecidableEq, Repr

/-- A claim's `twca` block. -/
structure TwcaBlock (n : Nat) where
  /-- The overload tasks. -/
  over : Fin n → Bool
  /-- A stated `Ω`: `some (K, v)`, at most `v` overload jobs in the windows of
  `K` consecutive jobs (assumed); `none`, derived. -/
  omega : Fin n → Option (Nat × Nat)
  /-- The claim's task is released periodically (a timer). -/
  periodic : Bool
  deadline : Nat
  /-- The target, `miss { max, in = window, max_consecutive = consecutive }`. -/
  max : Nat
  window : Nat
  consecutive : Nat
  /-- The dual certificate. -/
  y : Fin n → Nat
  s : Nat

/-- At most this many combinations are tested. -/
def boxCap : Nat := 1000000

section Defs

variable (c : Core n) (b : TwcaBlock n) (i : Fin n) (L : Nat)

/-- `g` on indices below `n`, 0 above. -/
def finN (g : Fin n → Nat) (j : Nat) : Nat := if h : j < n then g ⟨j, h⟩ else 0

/-- `Ω_j(K)`: stated where it covers `K`, else derived for a periodic claim. -/
def omegaAt (K : Nat) (j : Fin n) : Option Nat :=
  match b.omega j with
  | some (K', v) => if 0 < K ∧ K ≤ K' then some v
      else if b.periodic then
        some (eta (c.task j).period (c.task j).jitter ((K - 1) * (c.task i).period + (c.task i).jitter + 2 * L))
      else none
  | none => if b.periodic then
        some (eta (c.task j).period (c.task j).jitter ((K - 1) * (c.task i).period + (c.task i).jitter + 2 * L))
      else none

/-- Every overload task has an `Ω` at `K`. -/
def omegaOk (K : Nat) : Bool := (List.finRange n).all fun j => !b.over j || (omegaAt c b i L K j).isSome

def omegaVal (K : Nat) (j : Fin n) : Nat := if b.over j then (omegaAt c b i L K j).getD 0 else 0

/-- The box cap: one window's overload, `eta d_j J_j L`, and a stated `Ω`. -/
def capOf (j : Fin n) : Nat :=
  if b.over j then
    match b.omega j with
    | some (K', v) => if 0 < K' then min v (eta (c.task j).period (c.task j).jitter L)
        else eta (c.task j).period (c.task j).jitter L
    | none => eta (c.task j).period (c.task j).jitter L
  else 0

/-- `dmm(K)`. -/
def dmmOf (K : Nat) : Nat :=
  eta (c.task i).period (c.task i).jitter L *
    (sumUp (fun j => finN b.y j * finN (omegaVal c b i L K) j) 0 n / b.s)

/-- The overload tasks, by index. -/
def overIdx : List Nat := ((List.finRange n).filter b.over).map (·.val)

/-- A combination is heavy enough, or the extended check passes it. -/
def boxTest (fuel : Nat) (cc : Nat → Nat) : Bool :=
  decide (b.s ≤ weight n (finN b.y) cc) || passesO c b.over (fun m => cc m.val) i (blockingOf c i) b.deadline fuel

/-- The full-demand busy period the check searches for. -/
def lmaxOf (fuel : Nat) : Nat :=
  iter (fun L => blockingOf c i + sumOver n (competes c i) (fun m => demand c m L)) 1 fuel

end Defs

/-- **The TWCA check** of a claim's `twca` block. -/
def twcaCheck (f : CoreFacts n) (i : Fin n) (b : TwcaBlock n) (fuel : Nat) : TwcaAnswer :=
  match excluded f i with
  | some why => .unknown (.unanalysable why)
  | none =>
    match f.core? with
    | none => .unknown (.unanalysable .invalid)
    | some c =>
      let L := lmaxOf c i fuel
      if orderly f (c.task i).level = false then .unknown .passes
      else if (List.finRange n).any (fun m => b.over m && decide ((c.task i).level < (c.task m).level)) then
        .unknown .over_below_level
      else if !(decide (0 < L) &&
          decide (blockingOf c i + sumOver n (competes c i) (fun m => demand c m L) ≤ L)) then .unknown .no_lmax
      else if !(omegaOk c b i L b.window && omegaOk c b i L (b.consecutive + 1)) then .unknown .sporadic_claim
      else if b.s = 0 then .unknown .combination_fails
      else if boxCap < boxSize (finN (capOf c b L)) (overIdx b) then .unknown .box_too_large
      else if !allBox (boxTest c b i fuel) (finN (capOf c b L)) (overIdx b) (fun _ => 0) then
        .unknown .combination_fails
      else if dmmOf c b i L b.window ≤ b.max ∧ dmmOf c b i L (b.consecutive + 1) ≤ b.consecutive then
        .certified (dmmOf c b i L b.window) (dmmOf c b i L (b.consecutive + 1))
      else .exceeds (dmmOf c b i L b.window) (dmmOf c b i L (b.consecutive + 1))

/-! ## Soundness -/

section Sound

open Classical

theorem sumUp_congr {f g : Nat → Nat} {a : Nat} :
    ∀ m, (∀ j, j < m → f (a + j) = g (a + j)) → sumUp f a m = sumUp g a m
  | 0, _ => rfl
  | m + 1, h => by simp only [sumUp]; rw [sumUp_congr m fun j hj => h j (by omega), h m (by omega)]

theorem comb_not_over {i : Fin n} {over : Fin n → Bool} {Lmax : Nat} {j : Nat}
    (hj : ∀ h : j < n, over ⟨j, h⟩ = false) (a : Nat) : comb c r over i Lmax a j = 0 := by
  unfold comb
  split
  · next h => simp [hj h]
  · rfl

theorem spanSum_not_over {i : Fin n} {over : Fin n → Bool} {Lmax : Nat} {j : Nat}
    (hj : ∀ h : j < n, over ⟨j, h⟩ = false) (w K : Nat) :
    spanSum (win c r i) (comb c r over i Lmax) j w K = 0 := by
  unfold spanSum
  rw [show (fun v => comb c r over i Lmax v j) = fun _ => 0 from funext (comb_not_over hj)]
  generalize win c r i (w + K - 1) + 1 - win c r i w = len
  induction len with
  | zero => rfl
  | succ len ih => simp only [sumUp, ih]

variable {b : TwcaBlock n} {i : Fin n} {L : Nat}

/-- What `omegaAt` gives bounds the overload of `K` windows. -/
theorem omegaAt_sound (h : ObeysCut c r (c.task i).level) (hE : WindowsEnd c r i L)
    (hper : b.periodic = true → Periodic r i (c.task i).period)
    (hst : ∀ j K' v, b.over j = true → b.omega j = some (K', v) → StatedOmega c r i j K' v)
    (j : Fin n) (hj : b.over j = true) (hjl : (c.task j).level ≤ (c.task i).level)
    {K v : Nat} (hK : 0 < K) (hv : omegaAt c b i L K j = some v) (w : Nat) :
    spanSum (win c r i) (comb c r b.over i L) j.val w K ≤ v := by
  have hm : ∀ k, win c r i k ≤ win c r i (k + 1) := fun k => lastQ_mono i (h.in_order i k)
  have derived : b.periodic = true →
      spanSum (win c r i) (comb c r b.over i L) j.val w K ≤
        eta (c.task j).period (c.task j).jitter ((K - 1) * (c.task i).period + (c.task i).jitter + 2 * L) :=
    fun hp => omega_periodic h hE (hper hp) j hjl w K hK
  unfold omegaAt at hv
  split at hv
  · next K' v' hom =>
    split at hv
    · next hc =>
      cases hv
      exact Nat.le_trans (spanSum_mono hm _ _ _ hK hc.2) (spanSum_le_stated (hst j K' _ hj hom) w (by omega) hm)
    · split at hv
      · next hp => cases hv; exact derived hp
      · cases hv
  · split at hv
    · next hp => cases hv; exact derived hp
    · cases hv

/-- **The box holds every window's combination.** -/
theorem box_sound (h : ObeysCut c r (c.task i).level) (hE : WindowsEnd c r i L)
    (hst : ∀ j K' v, b.over j = true → b.omega j = some (K', v) → StatedOmega c r i j K' v)
    (hover : ∀ m, b.over m = true → (c.task m).level ≤ (c.task i).level) (k : Nat) :
    InBox n (finN (capOf c b L)) (comb c r b.over i L (win c r i k)) := by
  have hm : ∀ k, win c r i k ≤ win c r i (k + 1) := fun k => lastQ_mono i (h.in_order i k)
  intro j hj
  simp only [finN, hj, ↓reduceDIte]
  cases ho : b.over ⟨j, hj⟩
  · rw [comb_not_over (j := j) (fun h' => by simpa using ho) _]
    exact Nat.zero_le _
  · have hcap := comb_cap h (over := b.over) hE ⟨j, hj⟩ (hover _ ho) (win c r i k)
    simp only [capOf, ho, ↓reduceIte]
    split
    · next K' v hom =>
      split
      · next hK' =>
        have := Nat.le_trans (window_le_span hm (comb c r b.over i L) j k hK')
          (spanSum_le_stated (over := b.over) (Lmax := L) (hst ⟨j, hj⟩ K' v ho hom) k hK' hm)
        exact Nat.le_min.mpr ⟨this, hcap⟩
      · exact hcap
    · exact hcap

/-- **The bound for one `K`**, on a core whose run keeps the rules. -/
theorem dmm_of_check {fuel : Nat} (h : ObeysCut c r (c.task i).level) (ho : InRankOrder c r (c.task i).level)
    (hover : ∀ m, b.over m = true → (c.task m).level ≤ (c.task i).level)
    (hL0 : 0 < lmaxOf c i fuel)
    (hL : blockingOf c i + sumOver n (competes c i) (fun m => demand c m (lmaxOf c i fuel)) ≤ lmaxOf c i fuel)
    (hs : 0 < b.s)
    (hbox : allBox (boxTest c b i fuel) (finN (capOf c b (lmaxOf c i fuel))) (overIdx b) (fun _ => 0) = true)
    (hper : b.periodic = true → Periodic r i (c.task i).period)
    (hst : ∀ j K' v, b.over j = true → b.omega j = some (K', v) → StatedOmega c r i j K' v)
    {K : Nat} (hok : omegaOk c b i (lmaxOf c i fuel) K = true) (w : Nat) :
    countWin (missO c r i b.deadline) w K ≤ dmmOf c b i (lmaxOf c i fuel) K := by
  generalize hLdef : lmaxOf c i fuel = L at *
  have hE : WindowsEnd c r i L := windowsEnd_of h ho (blocking_of c i) hL0 hL
  refine dmm_bound_boxed (win := win c r i) (c := comb c r b.over i L) (Unsched := UnschedO c b.over i b.deadline)
    (cap := finN (capOf c b L))
    (fun k => lastQ_mono i (h.in_order i k)) (jobs_per_window_fp h hE)
    (miss_unschedulable_fp h ho hE hover) (box_sound h hE hst hover) (fun w j hK hj => ?_) hs
    (fun cc hun hin => ?_) w
  · -- `Ω` at `K`
    cases hov : b.over ⟨j, hj⟩
    · rw [spanSum_not_over (j := j) (fun h' => by simpa using hov)]
      exact Nat.zero_le _
    · simp only [finN, hj, ↓reduceDIte, omegaVal, hov, ↓reduceIte]
      have := List.all_eq_true.mp hok ⟨j, hj⟩ (List.mem_finRange _)
      simp only [hov, Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at this
      obtain ⟨v, hv⟩ := this
      rw [hv, Option.getD_some]
      exact omegaAt_sound h hE hper hst ⟨j, hj⟩ hov (hover _ hov) hK hv w
  · -- the dual certificate, from the box
    let cc' : Nat → Nat := fun x => if x < n then cc x else 0
    have htest := allBox_spec (overIdx b) (fun _ => 0) hbox cc' (fun j hjm => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hjm
        have := hin m.val m.isLt
        simp only [cc', m.isLt, ↓reduceIte]
        exact this)
      (fun x hx => by
        simp only [cc']
        split
        · next hxn =>
          have hz : finN (capOf c b L) x = 0 := by
            simp only [finN, hxn, ↓reduceDIte, capOf]
            have : b.over ⟨x, hxn⟩ = false := by
              cases hb' : b.over ⟨x, hxn⟩
              · rfl
              · exact absurd (List.mem_map.mpr ⟨⟨x, hxn⟩, List.mem_filter.mpr ⟨List.mem_finRange _, hb'⟩, rfl⟩) hx
            simp [this]
          have := hin x hxn
          omega
        · rfl)
    have hw : weight n (finN b.y) cc' = weight n (finN b.y) cc :=
      sumUp_congr n fun j hj => by simp only [cc', Nat.zero_add] at *; simp [show j < n by omega]
    simp only [boxTest, Bool.or_eq_true, decide_eq_true_eq] at htest
    rcases htest with hle | hpass
    · rw [hw] at hle; exact hle
    · have hcc : (fun m : Fin n => cc' m.val) = fun m => cc m.val := funext fun m => by simp [cc', m.isLt]
      rw [hcc] at hpass
      exact absurd (checkPasses_of_passesO hpass) hun

/-- **`twcaCheck` is sound.** A `certified` answer gives the claimed `miss`
bounds on every run that keeps the core's rules, with the claim's task
periodic where the block says so and each stated `Ω` true. -/
theorem twca_check_sound {f : CoreFacts n} {i : Fin n} {b : TwcaBlock n} {fuel dK dC : Nat}
    (ha : twcaCheck f i b fuel = .certified dK dC) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsCut f c r (c.task i).level →
      (b.periodic = true → Periodic r i (c.task i).period) →
      (∀ j K' v, b.over j = true → b.omega j = some (K', v) → StatedOmega c r i j K' v) →
      (∀ w, countWin (missO c r i b.deadline) w b.window ≤ b.max) ∧
      ∀ w, countWin (missO c r i b.deadline) w (b.consecutive + 1) ≤ b.consecutive := by
  unfold twcaCheck at ha
  split at ha
  · cases ha
  · next hex =>
    split at ha
    · cases ha
    · next c hc =>
      have htask : c.task = f.task := by
        unfold CoreFacts.core? at hc
        split at hc
        · rw [← Option.some.inj hc]
        · exact absurd hc (by simp)
      simp only at ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · cases ha
      split at ha
      · next hor hob hlm hom hs0 hbs hab hfin =>
        refine ⟨c, hc, htask, fun r hr hper hst => ?_⟩
        obtain ⟨h₁, h₂, h₃, h₄, _, _, _⟩ := excluded_eq_none.mp hex
        have hrun := (hr.rules h₁ h₂ h₃ h₄)
        have horr : orderly f (c.task i).level = true := by simpa using hor
        have hro := hr.in_order _ horr
        have hover : ∀ m, b.over m = true → (c.task m).level ≤ (c.task i).level := by
          intro m hm
          apply Classical.byContradiction
          intro hlt
          exact hob (List.any_eq_true.mpr ⟨m, List.mem_finRange _, by simp [hm]; omega⟩)
        have hL0 : 0 < lmaxOf c i fuel := by
          apply Classical.byContradiction
          intro hcon
          exact hlm (by simp [hcon])
        have hL : blockingOf c i + sumOver n (competes c i) (fun m => demand c m (lmaxOf c i fuel))
            ≤ lmaxOf c i fuel := by
          apply Classical.byContradiction
          intro hcon
          exact hlm (by simp [hcon])
        have hok1 : omegaOk c b i (lmaxOf c i fuel) b.window = true := by
          cases h : omegaOk c b i (lmaxOf c i fuel) b.window
          · exact absurd (by simp [h]) hom
          · rfl
        have hok2 : omegaOk c b i (lmaxOf c i fuel) (b.consecutive + 1) = true := by
          cases h : omegaOk c b i (lmaxOf c i fuel) (b.consecutive + 1)
          · exact absurd (by simp [h]) hom
          · rfl
        have hs : 0 < b.s := Nat.pos_of_ne_zero hs0
        have hbox : allBox (boxTest c b i fuel) (finN (capOf c b (lmaxOf c i fuel))) (overIdx b) (fun _ => 0) = true := by
          simpa using hab
        cases ha
        exact ⟨fun w => Nat.le_trans (dmm_of_check hrun hro hover hL0 hL hs hbox hper hst hok1 w) hfin.1,
          fun w => Nat.le_trans (dmm_of_check hrun hro hover hL0 hL hs hbox hper hst hok2 w) hfin.2⟩
      · cases ha

theorem countWin_le_len (p : Nat → Bool) (w K : Nat) : countWin p w K ≤ K := by
  unfold countWin
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- **`twcaCheck` gives `Keys.Miss`**, when the claim's jobs are a path's
activations and a job misses exactly when its activation does (stage 3's
premises). -/
theorem twca_check_miss {f : CoreFacts n} {i : Fin n} {b : TwcaBlock n} {fuel dK dC : Nat}
    (ha : twcaCheck f i b fuel = .certified dK dC) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsCut f c r (c.task i).level →
      (b.periodic = true → Periodic r i (c.task i).period) →
      (∀ j K' v, b.over j = true → b.omega j = some (K', v) → StatedOmega c r i j K' v) →
      ∀ {σ : Trace} {N : NodeName} {P : PathName} {outs : List EndpointName} {L h n₀ : Nat},
        (∀ a, ActJudged σ N P L h a ↔ a < n₀) →
        (∀ a, a < n₀ → (ActMissed σ N P outs L h a ↔ missO c r i b.deadline a = true)) →
        Miss σ N P outs L b.max b.window b.consecutive h := by
  obtain ⟨c, hc, htask, hall⟩ := twca_check_sound ha
  refine ⟨c, hc, htask, fun r hr hper hst σ N P outs L h n₀ hjudged hagree => ?_⟩
  obtain ⟨hK, hC⟩ := hall r hr hper hst
  refine miss_of_dmm (dmm := fun K' => min (if K' = b.window then b.max else K')
      (if K' = b.consecutive + 1 then b.consecutive else K')) hjudged hagree (fun w K' => ?_)
    (Nat.le_trans (Nat.min_le_left _ _) (by simp)) (Nat.le_trans (Nat.min_le_right _ _) (by simp))
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · split
    · next he => rw [he]; exact hK w
    · exact countWin_le_len _ _ _
  · split
    · next he => rw [he]; exact hC w
    · exact countWin_le_len _ _ _

end Sound

/-! ## A tick, an interrupt's bursts, and a periodic claim -/

namespace Example

/-- Option (c): the tick and an interrupt's burst excess are top-level tasks.
Task 0, the tick: level 0, cost 1, every 10. Task 1, the burst excess: level
0, cost 2, at least 100 apart, overload. Task 2, the claim: level 1, cost 3, a
timer every 10, deadline 5. Typically it ends by 4; a burst in its window
makes it 6. -/
def facts : CoreFacts 3 where
  task m := match m with
    | 0 => ⟨0, 0, 0, 1, 10, 0, none⟩
    | 1 => ⟨0, 1, 0, 2, 100, 0, none⟩
    | _ => ⟨1, 0, 1, 3, 10, 0, none⟩
  budgeted _ := some false
  suspends _ := some false
  waits _ := some false
  bursts _ := some false
  locks := some false
  tail := some false
  slot := none

/-- The block: task 1 overload with `Ω` derived, the claim periodic, the
target `miss { max = 2, in = 10, max_consecutive = 1 }`, and the certificate
`y = 1`, `s = 1`: one burst job in a window is what it takes to miss. -/
def block : TwcaBlock 3 where
  over m := m == 1
  omega _ := none
  periodic := true
  deadline := 5
  max := 2
  window := 10
  consecutive := 1
  y _ := 1
  s := 1

/-- **Certified**: `dmm(10) = 2`, `dmm(2) = 1`. The busy period is 6, so a
window holds one claim job and at most one burst job; 10 consecutive claim
jobs span 102 with the windows' slack, where bursts 100 apart fit 2. -/
theorem certified : twcaCheck facts 2 block 10 = .certified 2 1 := by decide +kernel

/-- A target the bound does not meet is answered `exceeds`. -/
example : twcaCheck facts 2 { block with max := 1 } 10 = .exceeds 2 1 := by decide +kernel

/-- With the claim's task sporadic and `Ω` not stated, nothing is derived. -/
example : twcaCheck facts 2 { block with periodic := false } 10 = .unknown .sporadic_claim := by
  decide +kernel

/-- A stated `Ω` for 10 windows serves for 2 as well, and is assumed; it is
coarser at 2 than the derived one, so `max_consecutive = 1` is not met. -/
example : twcaCheck facts 2 { block with periodic := false, omega := fun _ => some (10, 2) } 10 =
    .exceeds 2 2 := by decide +kernel

end Example

end RlmProofs.Twca
