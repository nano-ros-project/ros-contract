import RlmProofs.Rta.StreamTree
import RlmProofs.Rta.Demand
import RlmProofs.Twca.Check

/-!
# A stream tree's member windows, read off a run of the core (rlm #230)

The pieces of the format-21 soundness theorem that read the executor's rules.

* `exists_last_quiet`, `busy_around`: a job pending over `[release, b)` lies
  in a busy interval that starts at the last quiet instant at or before its
  release.
* `started_before_of_less_urgent`: a job of a less urgent level that runs
  while that job is pending had started before the interval.
* `less_urgent_while_pending_le`: under a ceiling protocol, the instants in
  any window at which such a job runs while that job is pending number at
  most the job's blocking term. This is a path member's share of
  `MemberWindow.block_le`.
-/

namespace RlmProofs.Rta

open Classical

variable {n : Nat} {c : Core n} {r : CoreRun n} {U H : Nat}

/-! ## Counting over shifted windows -/

/-- A window's count, as a prefix count of the instants from `a` on. -/
theorem cnt_eq_countTo_from (p : Nat → Bool) (a : Nat) :
    ∀ Δ, cnt p a Δ + countTo (fun t => decide (a ≤ t) && p t) a =
      countTo (fun t => decide (a ≤ t) && p t) (a + Δ)
  | 0 => by
    show 0 + _ = _
    simp
  | Δ + 1 => by
    have ih := cnt_eq_countTo_from p a Δ
    have hd : (decide (a ≤ a + Δ) && p (a + Δ)) = p (a + Δ) := by simp
    show cnt p a Δ + (p (a + Δ)).toNat + countTo (fun t => decide (a ≤ t) && p t) a =
      countTo (fun t => decide (a ≤ t) && p t) (a + Δ) + (decide (a ≤ a + Δ) && p (a + Δ)).toNat
    rw [hd]
    omega

theorem countTo_from_zero (p : Nat → Bool) (a : Nat) :
    ∀ N, N ≤ a → countTo (fun t => decide (a ≤ t) && p t) N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show countTo _ N + _ = 0
    rw [countTo_from_zero p a N (by omega)]
    simp [show ¬ a ≤ N by omega]

theorem cnt_eq_countTo (p : Nat → Bool) (a Δ : Nat) :
    cnt p a Δ = countTo (fun t => decide (a ≤ t) && p t) (a + Δ) := by
  have := cnt_eq_countTo_from p a Δ
  rw [countTo_from_zero p a a (Nat.le_refl a)] at this
  omega

theorem countTo_le_of_imp {p q : Nat → Bool} : ∀ N, (∀ t < N, p t = true → q t = true) →
    countTo p N ≤ countTo q N
  | 0, _ => Nat.le_refl _
  | N + 1, h => by
    show countTo p N + (p N).toNat ≤ countTo q N + (q N).toNat
    have ih := countTo_le_of_imp N fun t ht => h t (by omega)
    cases hp : p N
    · simp; omega
    · simp [h N (by omega) hp]; omega

theorem countTo_const_after {q : Nat → Bool} {b : Nat} (hq : ∀ t, b ≤ t → q t = false) :
    ∀ k, countTo q (b + k) = countTo q b
  | 0 => rfl
  | k + 1 => by
    show countTo q (b + k) + (q (b + k)).toNat = countTo q b
    rw [countTo_const_after hq k, hq (b + k) (by omega)]
    rfl

/-- **A window's count, moved into another window**: if every instant of
`[a, a + Δ)` that `p` holds at lies in `[a', b')` and `q` holds there, then
`p`'s count over `[a, a + Δ)` is at most `q`'s over `[a', b')`. -/
theorem cnt_le_cnt_window {p q : Nat → Bool} {a Δ a' b' : Nat}
    (h : ∀ t, a ≤ t → t < a + Δ → p t = true → a' ≤ t ∧ t < b' ∧ q t = true) :
    cnt p a Δ ≤ cnt q a' (b' - a') := by
  rw [cnt_eq_countTo, cnt_eq_countTo]
  let Q : Nat → Bool := fun t => decide (a' ≤ t) && decide (t < b') && q t
  have h₁ : countTo (fun t => decide (a ≤ t) && p t) (a + Δ) ≤ countTo Q (a + Δ) :=
    countTo_le_of_imp _ fun t ht hp => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨h₁, h₂, h₃⟩ := h t hp.1 ht hp.2
      simp [Q, h₁, h₂, h₃]
  have hQ : ∀ t, b' ≤ t → Q t = false := fun t ht => by simp [Q, show ¬ t < b' by omega]
  have h₂ : countTo Q (a + Δ) ≤ countTo Q (b' + (a + Δ)) := sumTo_mono _ (by omega)
  rw [countTo_const_after hQ] at h₂
  have h₃ : countTo Q b' ≤ countTo (fun t => decide (a' ≤ t) && q t) (a' + (b' - a')) := by
    by_cases hab : a' ≤ b'
    · rw [show a' + (b' - a') = b' by omega]
      exact countTo_le_of_imp _ fun t _ hq => by
        simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hq
        simp [hq.1.1, hq.2]
    · have : countTo Q b' = 0 := by
        have := countTo_le_of_imp (p := Q) (q := fun _ => false) b' fun t _ hq => by
          simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hq
          omega
        have h0 := countTo_false b'
        omega
      rw [this]; exact Nat.zero_le _
  omega

/-! ## A busy interval around a pending job -/

/-- The last quiet instant for `j` at or before `N`. -/
theorem exists_last_quiet (j : Job n) :
    ∀ N, ∃ g ≤ N, Quiet c r j g ∧ ∀ t, g < t → t ≤ N → ¬ Quiet c r j t
  | 0 => ⟨0, Nat.le_refl 0, quiet_zero j, fun t h₁ h₂ => absurd h₁ (by omega)⟩
  | N + 1 => by
    by_cases hq : Quiet c r j (N + 1)
    · exact ⟨N + 1, Nat.le_refl _, hq, fun t h₁ h₂ => absurd h₁ (by omega)⟩
    · obtain ⟨g, hg, hgq, hmax⟩ := exists_last_quiet j N
      refine ⟨g, by omega, hgq, fun t h₁ h₂ => ?_⟩
      rcases Nat.lt_or_eq_of_le h₂ with hlt | heq
      · exact hmax t h₁ (by omega)
      · rw [heq]; exact hq

/-- **A job pending over `[release, b)` lies in a busy interval** that starts
at the last quiet instant at or before its release. -/
theorem busy_around (j : Job n) {b : Nat} (hb : r.release j.task j.index < b)
    (hpend : ∀ t, r.release j.task j.index ≤ t → t < b → ¬ r.schedule.completed_by j t) :
    ∃ a ≤ r.release j.task j.index, Busy c r j a b := by
  obtain ⟨g, hg, hgq, hmax⟩ := exists_last_quiet (c := c) (r := r) j (r.release j.task j.index)
  refine ⟨g, hg, hgq, fun t h₁ h₂ => ?_, fun _ => ?_⟩
  · by_cases ht : t ≤ r.release j.task j.index
    · exact hmax t h₁ ht
    · intro hq
      exact hpend t (by omega) h₂ (hq j (not_behind_self j) (by omega))
  · rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · have hnq := hmax (g + 1) (Nat.lt_succ_self g) (by omega)
      obtain ⟨p, hp⟩ := Classical.not_forall.mp hnq
      obtain ⟨hcomp, hp⟩ := Classical.not_imp.mp hp
      obtain ⟨hrel, hnc⟩ := Classical.not_imp.mp hp
      have hrel' : r.release p.task p.index = g := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrel) with h | h
        · exact absurd (completed_mono (Nat.le_succ g) (hgq p hcomp h)) hnc
        · exact h
      refine ⟨p, hcomp, hrel', Nat.pos_of_ne_zero fun h0 => hnc ?_⟩
      show r.schedule.cost p ≤ _
      simp only [CoreRun.schedule]
      omega
    · refine ⟨j, not_behind_self j, heq.symm, Nat.pos_of_ne_zero fun h0 => ?_⟩
      apply hpend _ (Nat.le_refl _) hb
      show r.schedule.cost j ≤ _
      simp only [CoreRun.schedule]
      omega

/-- **A less urgent job that runs in the interval had started before it**:
it could not have started inside, where a competing job always waits. -/
theorem started_before_of_less_urgent (h : ObeysCutBy c r U H) {j : Job n} {a b : Nat}
    (hb : Busy c r j a b) {t : Nat} (_h₁ : a ≤ t) (h₂ : t < b) {x : Job n}
    (hr : r.runs t = some x) (hlev : (c.task j.task).level < (c.task x.task).level) :
    r.started x a := by
  apply Classical.byContradiction
  intro hna
  have hst : r.started x (t + 1) := by
    show 0 < r.schedule.service x (t + 1)
    rw [service_succ]
    simp [hr]
  obtain ⟨u, hu₁, hu₂, hru, hnsu⟩ := first_service hna hst
  obtain ⟨p, hp, _, hpend⟩ := hb.waiting_at h hu₁ (by omega)
  have hpl := level_le_of_competing hp
  exact h.start x p u hru hnsu hpend (by omega)

/-- **What runs from a less urgent level while a job is pending** (rlm #230):
under a ceiling protocol, in any window, at most `blockingOf` of the job's
task. Of the jobs of a less urgent level, only one that had started before
the job's busy interval runs while the job is pending
(`Busy.one_early_behind_at`), and it runs at most the blocking term there
(`Busy.early_behind_count_at`, `Twca.blocking_of`). -/
theorem less_urgent_while_pending_le (h : ObeysCutBy c r U H) (hc : c.inherit = false)
    (j : Job n) (a Δ : Nat) :
    cnt (fun t => decide (r.pending j t ∧ ∃ x, r.runs t = some x ∧
        (c.task j.task).level < (c.task x.task).level)) a Δ ≤
      RlmProofs.Twca.blockingOf c j.task := by
  let P : Nat → Bool := fun t => decide (r.pending j t ∧ ∃ x, r.runs t = some x ∧
    (c.task j.task).level < (c.task x.task).level)
  -- `b`: the end of the window, or the job's first completion in it
  have hcase : (∃ t, a ≤ t ∧ t < a + Δ ∧ P t = true) ∨ ¬ ∃ t, a ≤ t ∧ t < a + Δ ∧ P t = true :=
    Classical.em _
  rcases hcase with ⟨t₀, ht₀a, ht₀b, hPt₀⟩ | hnone
  · -- `j` is pending over `[release, b)` with `b` the end of the window
    -- clipped at its first completion
    have hP₀ := of_decide_eq_true hPt₀
    have hrel₀ : r.release j.task j.index ≤ t₀ := hP₀.1.1
    let E := a + Δ
    have hfirst : ∀ N, (∃ t, r.release j.task j.index ≤ t ∧ t ≤ N ∧ r.schedule.completed_by j t) →
        ∃ f, r.release j.task j.index ≤ f ∧ r.schedule.completed_by j f ∧
          ∀ t, r.release j.task j.index ≤ t → t < f → ¬ r.schedule.completed_by j t := by
      intro N
      induction N with
      | zero =>
        rintro ⟨t, h₁, h₂, h₃⟩
        exact ⟨t, h₁, h₃, fun t' h₁' h₂' => absurd h₂' (by omega)⟩
      | succ N ih =>
        rintro ⟨t, h₁, h₂, h₃⟩
        by_cases hex : ∃ t, r.release j.task j.index ≤ t ∧ t ≤ N ∧ r.schedule.completed_by j t
        · exact ih hex
        · refine ⟨t, h₁, h₃, fun t' h₁' h₂' hc' => hex ⟨t', h₁', by omega, hc'⟩⟩
    -- the busy interval's end
    have hbex : ∃ b, t₀ < b ∧ (∀ t, r.release j.task j.index ≤ t → t < b →
        ¬ r.schedule.completed_by j t) ∧ (∀ t, t < E → P t = true → t < b) := by
      by_cases hc' : ∃ t, r.release j.task j.index ≤ t ∧ t ≤ E ∧ r.schedule.completed_by j t
      · obtain ⟨f, hf₁, hf₂, hf₃⟩ := hfirst E hc'
        refine ⟨f, ?_, hf₃, fun t _ hPt => ?_⟩
        · apply Nat.lt_of_not_le
          intro hle
          exact hP₀.1.2 (completed_mono hle hf₂)
        · apply Nat.lt_of_not_le
          intro hle
          exact (of_decide_eq_true hPt).1.2 (completed_mono hle hf₂)
      · refine ⟨E, by omega, fun t h₁ h₂ hct => hc' ⟨t, h₁, by omega, hct⟩, fun t ht _ => ht⟩
    obtain ⟨b, hb₀, hbpend, hbP⟩ := hbex
    obtain ⟨a₀, ha₀, hbusy⟩ := busy_around (c := c) (r := r) j (by omega) hbpend
    -- every less urgent job running there while `j` waits is one job `l`
    obtain ⟨x₀, hx₀r, hx₀l⟩ := hP₀.2
    have hrun : ∀ t, a ≤ t → t < a + Δ → P t = true →
        a₀ ≤ t ∧ t < b ∧ ∃ x, r.runs t = some x ∧ Behind c j x ∧ r.started x a₀ := by
      intro t h₁ h₂ hPt
      have hP := of_decide_eq_true hPt
      have hta : a₀ ≤ t := Nat.le_trans ha₀ hP.1.1
      have htb : t < b := hbP t h₂ hPt
      obtain ⟨x, hxr, hxl⟩ := hP.2
      exact ⟨hta, htb, x, hxr, Or.inl hxl,
        started_before_of_less_urgent h hbusy hta htb hxr hxl⟩
    have hx₀ := hrun t₀ ht₀a ht₀b hPt₀
    obtain ⟨l, hlr, hlb, hls⟩ := hx₀.2.2
    have hsame : ∀ t, a ≤ t → t < a + Δ → P t = true → a₀ ≤ t ∧ t < b ∧ isRun r l t = true := by
      intro t h₁ h₂ hPt
      obtain ⟨hta, htb, x, hxr, hxb, hxs⟩ := hrun t h₁ h₂ hPt
      have := hbusy.one_early_behind_at h hc hta htb hx₀.1 hx₀.2.1 hxr hlr hxb hlb hxs hls
      subst this
      exact ⟨hta, htb, decide_eq_true hxr⟩
    calc cnt P a Δ ≤ cnt (isRun r l) a₀ (b - a₀) := cnt_le_cnt_window hsame
      _ ≤ RlmProofs.Twca.blockingOf c j.task :=
        hbusy.early_behind_count_at h (by omega) hlb hls (RlmProofs.Twca.blocking_of c j.task)
  · -- nothing to count
    have : cnt P a Δ = 0 := cnt_none Δ fun e he => by
      cases hPe : P (a + e)
      · rfl
      · exact absurd ⟨a + e, by omega, by omega, hPe⟩ hnone
    rw [this]; exact Nat.zero_le _

/-! ## One member's window, read off the run -/

/-- A count of instants at each of which one of `m` predicates holds is at
most their counts summed. -/
theorem winCount_exists_le {p : Nat → Bool} {Q : Nat → Nat → Bool} (a Δ : Nat) :
    ∀ m, (∀ t, a ≤ t → t < a + Δ → p t = true → ∃ i < m, Q i t = true) →
      winCount p a Δ ≤ sumTo (fun i => winCount (Q i) a Δ) m
  | 0, hp => by
    have := countTo_le_or (p := fun t => p (a + t)) (q := fun _ => false) (q' := fun _ => false) Δ
      fun t ht hpt => by
        obtain ⟨i, hi, _⟩ := hp (a + t) (by omega) (by omega) hpt
        omega
    have h0 := countTo_false Δ
    show countTo _ Δ ≤ 0
    omega
  | m + 1, hp => by
    let p' : Nat → Bool := fun t => p t && !Q m t
    have hsplit := countTo_le_or (p := fun t => p (a + t)) (q := fun t => p' (a + t))
      (q' := fun t => Q m (a + t)) Δ fun t _ hpt => by
        cases hq : Q m (a + t)
        · exact Or.inl (by simp [p', hpt, hq])
        · exact Or.inr rfl
    have ih := winCount_exists_le (p := p') (Q := Q) a Δ m fun t h₁ h₂ hpt => by
      simp only [p', Bool.and_eq_true, Bool.not_eq_true'] at hpt
      obtain ⟨i, hi, hQ⟩ := hp t h₁ h₂ hpt.1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact ⟨i, hlt, hQ⟩
      · subst heq; rw [hpt.2] at hQ; exact absurd hQ (by decide)
    show countTo _ Δ ≤ sumTo (fun i => winCount (Q i) a Δ) m + winCount (Q m) a Δ
    unfold winCount at ih ⊢
    omega

/-- Some job of the path, job `i` being `⟨p i, q i⟩`, is pending at `t`. -/
def pathPending (r : CoreRun n) (p : Nat → Fin n) (q : Nat → Nat) (hops t : Nat) : Prop :=
  ∃ i ≤ hops, r.pending ⟨p i, q i⟩ t

/-- A job of the tree runs while the path waits. -/
noncomputable def ownAt (r : CoreRun n) (p : Nat → Fin n) (q : Nat → Nat) (hops : Nat) (inTree : Job n → Prop)
    (t : Nat) : Bool :=
  decide (pathPending r p q hops t ∧ ∃ x, r.runs t = some x ∧ inTree x)

/-- A job outside the tree, of the tree's lowest member level `low` or a more
urgent one, runs while the path waits. -/
noncomputable def otherAt (c : Core n) (r : CoreRun n) (p : Nat → Fin n) (q : Nat → Nat) (hops : Nat)
    (inTree : Job n → Prop) (low t : Nat) : Bool :=
  decide (pathPending r p q hops t ∧
    ∃ x, r.runs t = some x ∧ ¬ inTree x ∧ (c.task x.task).level ≤ low)

/-- **One member's bound, read off the run** (rlm #230). Along a path of
`hops` hops from a chain's root job, released at `a`, to a member's job, job
`i` being `⟨p i, q i⟩` on levels no less urgent than `low`, each hop's message
emitted no later than its producer's job is done and delivered `d` later: if
`R` covers the summed deliveries `D`, the path members' blocking terms, the
tree's own work `C` and the others' `I`, the member's job is done by `a + R`.

What the tree and the others may run in the window (`hown`, `hother`) is the
part the joint theorem bounds with Lemma A; here it is assumed. Everything
else is the executor's rules: an instant of the window is either one at which
no path job is pending, which is in some hop's delivery (`in_transit`), or one
at which the CPU runs something (`never_idle`), which is a job of the tree, a
job outside it of level `low` or more urgent, or one of a less urgent level,
which blocks (`less_urgent_while_pending_le`). -/
theorem member_done_within (h : ObeysCutBy c r U H) (hc : c.inherit = false)
    (hops : Nat) (p : Nat → Fin n) (q : Nat → Nat) (e d : Nat → Nat)
    (inTree : Job n → Prop) (a R low D C I : Nat)
    (hroot : r.release (p 0) (q 0) = a)
    (hemit : ∀ i < hops, ∀ u, r.schedule.completed_by ⟨p i, q i⟩ u → e (i + 1) ≤ u)
    (hdel : ∀ i < hops, r.release (p (i + 1)) (q (i + 1)) = e (i + 1) + d (i + 1))
    (hD : sumTo (fun i => d (i + 1)) hops ≤ D)
    (hlow : ∀ i ≤ hops, (c.task (p i)).level ≤ low)
    (hown : ¬ r.schedule.completed_by ⟨p hops, q hops⟩ (a + R) →
      winCount (ownAt r p q hops inTree) a R + 1 ≤ C)
    (hother : winCount (otherAt c r p q hops inTree low) a R ≤ I)
    (heq : D + sumTo (fun i => RlmProofs.Twca.blockingOf c (p i)) (hops + 1) + C + I ≤ R) :
    r.schedule.completed_by ⟨p hops, q hops⟩ (a + R) := by
  apply Classical.byContradiction
  intro hnc
  have hnc' : ∀ t, t ≤ a + R → ¬ r.schedule.completed_by ⟨p hops, q hops⟩ t :=
    fun t ht hct => hnc (completed_mono ht hct)
  let transit : Nat → Bool := fun t =>
    decide (¬ pathPending r p q hops t ∧ ¬ r.schedule.completed_by ⟨p hops, q hops⟩ t)
  let Q : Nat → Nat → Bool := fun i t => decide (r.pending ⟨p i, q i⟩ t ∧
    ∃ x, r.runs t = some x ∧ (c.task (p i)).level < (c.task x.task).level)
  let block : Nat → Bool := fun t => decide (pathPending r p q hops t ∧
    ∃ x, r.runs t = some x ∧ ¬ inTree x ∧ low < (c.task x.task).level)
  have hcov : ∀ t, a ≤ t → t < a + R + 1 → t < a + R →
      transit t || ownAt r p q hops inTree t || otherAt c r p q hops inTree low t || block t := by
    intro t _ _ ht
    by_cases hpend : pathPending r p q hops t
    · obtain ⟨i, _, hpi⟩ := hpend
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (h.never_idle _ t hpi)
      by_cases hin : inTree x
      · have : ownAt r p q hops inTree t = true := decide_eq_true ⟨⟨i, by omega, hpi⟩, x, hx, hin⟩
        simp [this]
      · by_cases hl : (c.task x.task).level ≤ low
        · have : otherAt c r p q hops inTree low t = true :=
            decide_eq_true ⟨⟨i, by omega, hpi⟩, x, hx, hin, hl⟩
          simp [this]
        · have : block t = true := decide_eq_true ⟨⟨i, by omega, hpi⟩, x, hx, hin, by omega⟩
          simp [this]
    · have : transit t = true := decide_eq_true ⟨hpend, hnc' t (by omega)⟩
      simp [this]
  have htransit : winCount transit a R ≤ D := by
    refine Nat.le_trans (winCount_le_windows (e := e) (d := d) a R hops fun t h₁ _ htr => ?_) hD
    have htr := of_decide_eq_true htr
    exact in_transit (done := fun i u => r.schedule.completed_by ⟨p i, q i⟩ u) hroot h₁ hops
      hemit hdel htr.2 fun i hi hp => htr.1 ⟨i, hi, hp⟩
  have hblock : winCount block a R ≤ sumTo (fun i => RlmProofs.Twca.blockingOf c (p i)) (hops + 1) := by
    refine Nat.le_trans (winCount_exists_le (Q := Q) a R (hops + 1) fun t _ _ hb => ?_)
      (sumTo_le_pt _ fun i _ => less_urgent_while_pending_le h hc ⟨p i, q i⟩ a R)
    obtain ⟨⟨i, hi, hpi⟩, x, hx, _, hl⟩ := of_decide_eq_true hb
    exact ⟨i, by omega, decide_eq_true ⟨hpi, x, hx, by have := hlow i hi; omega⟩⟩
  let mw : MemberWindow := {
    a := a, R := R, fin := a + R + 1, D := D,
    Bpath := sumTo (fun i => RlmProofs.Twca.blockingOf c (p i)) (hops + 1), C := C, I := I,
    transit := transit, own := ownAt r p q hops inTree,
    other := otherAt c r p q hops inTree low, block := block,
    covers := hcov, transit_le := htransit, own_lt := fun _ => hown hnc,
    other_le := hother, block_le := hblock }
  have := mw.done_within heq
  simp only [mw] at this
  omega

/-! ## A tree's chains in the run -/

/-- **A stream tree's chains in a run** (rlm #230): its `M` members' tasks,
the root first, and which job of each member chain `k` holds, if any. Chain
`k` is the root's job `k`, and one job per member at most
(`OneJobPerMember`). A task outside every tree is the one-member tree of its
own jobs (`single`), so the joint theorem treats both alike. -/
structure TreeOnRun (n : Nat) where
  M : Nat
  task : Nat → Fin n
  job : Nat → Nat → Option Nat
  root_job : ∀ k, job k 0 = some k

namespace TreeOnRun

/-- Task `τ` as a tree of one member: chain `k` is its job `k`. -/
def single (τ : Fin n) : TreeOnRun n := ⟨1, fun _ => τ, fun k _ => some k, fun _ => rfl⟩

/-- `x` is chain `k`'s job of some member. -/
def InChain (T : TreeOnRun n) (k : Nat) (x : Job n) : Prop :=
  ∃ mem < T.M, x.task = T.task mem ∧ T.job k mem = some x.index

/-- `x` is a job of the tree. -/
def InTree (T : TreeOnRun n) (x : Job n) : Prop := ∃ k, T.InChain k x

/-- The work of chain `k` at instant `t`: 1 when a job of it runs. -/
noncomputable def w (T : TreeOnRun n) (r : CoreRun n) (k t : Nat) : Nat :=
  (decide (∃ x, r.runs t = some x ∧ T.InChain k x)).toNat

/-- The tree's cost: its members' costs summed. -/
def cost (T : TreeOnRun n) (c : Core n) : Nat := sumTo (fun mem => (c.task (T.task mem)).cost) T.M

/-- Chain `k`'s job of member `mem`, if it has one, runs at `t`. -/
noncomputable def runsMember (T : TreeOnRun n) (r : CoreRun n) (k mem t : Nat) : Bool :=
  match T.job k mem with
  | some j => isRun r ⟨T.task mem, j⟩ t
  | none => false

theorem chainWorkIn_eq (T : TreeOnRun n) (r : CoreRun n) (a Δ k : Nat) :
    chainWorkIn (T.w r) a Δ k =
      winCount (fun t => decide (∃ x, r.runs t = some x ∧ T.InChain k x)) a Δ := rfl

theorem runsMember_of {T : TreeOnRun n} {r : CoreRun n} {k t : Nat} {x : Job n}
    (hx : r.runs t = some x) {mem : Nat} (htask : x.task = T.task mem)
    (hjob : T.job k mem = some x.index) : T.runsMember r k mem t = true := by
  unfold runsMember
  rw [hjob]
  exact decide_eq_true (by rw [hx]; cases x; simp_all)

theorem chain_cover {T : TreeOnRun n} {r : CoreRun n} {k : Nat} (a Δ : Nat) :
    ∀ t, a ≤ t → t < a + Δ → decide (∃ x, r.runs t = some x ∧ T.InChain k x) = true →
      ∃ mem < T.M, T.runsMember r k mem t = true := by
  intro t _ _ ht
  obtain ⟨x, hx, mem, hmem, htask, hjob⟩ := of_decide_eq_true ht
  exact ⟨mem, hmem, runsMember_of hx htask hjob⟩

theorem runsMember_le (h : ObeysCutBy c r U H) (T : TreeOnRun n) (k mem a Δ : Nat) :
    winCount (T.runsMember r k mem) a Δ ≤ (c.task (T.task mem)).cost := by
  unfold runsMember
  cases hj : T.job k mem with
  | none =>
    show winCount (fun _ => false) a Δ ≤ _
    have h0 : cnt (fun _ : Nat => false) a Δ = 0 := cnt_none (p := fun _ => false) Δ fun _ _ => rfl
    exact Nat.le_trans (Nat.le_of_eq h0) (Nat.zero_le _)
  | some j => exact cnt_isRun_le_cost_at h ⟨T.task mem, j⟩ a Δ

/-- **A chain does at most the tree's cost in any window.** -/
theorem chainWork_le_cost (h : ObeysCutBy c r U H) (T : TreeOnRun n) (k a Δ : Nat) :
    chainWorkIn (T.w r) a Δ k ≤ T.cost c := by
  rw [chainWorkIn_eq]
  exact Nat.le_trans (winCount_exists_le a Δ T.M (chain_cover a Δ))
    (sumTo_le_pt _ fun mem _ => runsMember_le h T k mem a Δ)

/-- **A chain with a member's job unfinished at the window's end** does at
least one unit less than the tree's cost in the window. -/
theorem chainWork_held (h : ObeysCutBy c r U H) (T : TreeOnRun n) {k mem0 j0 a Δ : Nat}
    (hmem0 : mem0 < T.M) (hj0 : T.job k mem0 = some j0)
    (hnc : ¬ r.schedule.completed_by ⟨T.task mem0, j0⟩ (a + Δ)) :
    chainWorkIn (T.w r) a Δ k + 1 ≤ T.cost c := by
  rw [chainWorkIn_eq]
  refine Nat.le_trans (Nat.add_le_add_right (winCount_exists_le a Δ T.M (chain_cover a Δ)) 1) ?_
  refine sumTo_add_le_of_le T.M hmem0 (fun mem _ => runsMember_le h T k mem a Δ) ?_
  have hrun : winCount (T.runsMember r k mem0) a Δ = cnt (isRun r ⟨T.task mem0, j0⟩) a Δ := by
    unfold runsMember; rw [hj0]; rfl
  rw [hrun]
  have h₁ := cnt_isRun_add_service (r := r) ⟨T.task mem0, j0⟩ a Δ
  have h₂ : r.schedule.service ⟨T.task mem0, j0⟩ (a + Δ) < r.cost ⟨T.task mem0, j0⟩ :=
    Nat.lt_of_not_le hnc
  have h₃ : r.cost ⟨T.task mem0, j0⟩ ≤ (c.task (T.task mem0)).cost := h.cost_le _
  omega

/-- A chain works only from its root's release on, when each member's job is
released no earlier than the root's. -/
theorem w_after (h : ObeysCutBy c r U H) (T : TreeOnRun n)
    (hrel : ∀ k mem j, mem < T.M → T.job k mem = some j →
      r.release (T.task 0) k ≤ r.release (T.task mem) j)
    {k t : Nat} (hw : T.w r k t ≠ 0) : r.release (T.task 0) k ≤ t := by
  have hd : decide (∃ x, r.runs t = some x ∧ T.InChain k x) = true := by
    unfold w at hw
    cases hd : decide (∃ x, r.runs t = some x ∧ T.InChain k x) <;> simp_all
  obtain ⟨x, hx, mem, hmem, htask, hjob⟩ := of_decide_eq_true hd
  have hp := (h.only_pending x t hx).1
  have := hrel k mem x.index hmem hjob
  rw [← htask] at this
  omega

/-- **A chain ends once its members' jobs are done**: no job of it runs from
then on. -/
theorem w_zero_of_done (h : ObeysCutBy c r U H) (T : TreeOnRun n) {k E : Nat}
    (hdone : ∀ mem j, mem < T.M → T.job k mem = some j →
      r.schedule.completed_by ⟨T.task mem, j⟩ E)
    {t : Nat} (ht : E ≤ t) : T.w r k t = 0 := by
  unfold w
  cases hd : decide (∃ x, r.runs t = some x ∧ T.InChain k x) with
  | false => rfl
  | true =>
    obtain ⟨x, hx, mem, hmem, htask, hjob⟩ := of_decide_eq_true hd
    have hc := hdone mem x.index hmem hjob
    rw [← htask] at hc
    exact absurd (completed_mono ht hc) (h.only_pending x t hx).2

/-- **What the tree runs while a path waits**, counted over chains: when every
chain with a job running in the window has index below `N`. -/
theorem own_le_chains (T : TreeOnRun n) (p : Nat → Fin n) (q : Nat → Nat) (hops a Δ N : Nat)
    (hN : ∀ t, a ≤ t → t < a + Δ → ∀ x k, r.runs t = some x → T.InChain k x → k < N) :
    winCount (ownAt r p q hops T.InTree) a Δ ≤ sumTo (chainWorkIn (T.w r) a Δ) N := by
  refine Nat.le_trans (winCount_exists_le (Q := fun k t =>
    decide (∃ x, r.runs t = some x ∧ T.InChain k x)) a Δ N fun t h₁ h₂ ho => ?_) (Nat.le_refl _)
  obtain ⟨_, x, hx, k, hk⟩ := of_decide_eq_true ho
  exact ⟨k, hN t h₁ h₂ x k hx hk, decide_eq_true ⟨x, hx, hk⟩⟩

end TreeOnRun

/-! ## The trees of a core, jointly -/

/-- A job index is at most its release, for releases that keep a positive
period. -/
theorem index_le_release_of {T J : Nat} {nom rel : Nat → Nat} (h : Releases T J nom rel)
    (hT : 0 < T) (k : Nat) : k ≤ rel k := by
  have h₁ := h.nominal_apart 0 k
  have h₂ := h.not_early k
  have h₃ := Nat.le_mul_of_pos_right k hT
  rw [Nat.zero_add] at h₁
  omega

/-- **The sources a core's trees are charged against** (rlm #230): every
stream tree of the core, and every task outside the trees that some tree
charges (a one-member `TreeOnRun.single`), with each one's bound `R`, root
releases, and for a tree its members' paths and bounds. -/
structure CoreTrees (n : Nat) where
  S : Nat
  src : Nat → TreeOnRun n
  R : Nat → Nat
  nominal : Nat → Nat → Nat
  /-- `true`: a stream tree, whose bound is proved; `false`: a task outside
  the trees, whose bound is a premise (its own claim's). -/
  isTree : Nat → Bool
  /-- Member `mem` of tree `s`: its bound from its chain's root release. -/
  Rm : Nat → Nat → Nat
  /-- Tree `s`'s least urgent member level. -/
  low : Nat → Nat
  /-- The sources tree `s` charges besides itself: `other s i` for `i < nO s`. -/
  nO : Nat → Nat
  other : Nat → Nat → Nat
  /-- Member `mem`'s path from the root: `hops`, and the member at each step. -/
  hops : Nat → Nat → Nat
  pathMem : Nat → Nat → Nat → Nat
  /-- The path's summed deliveries. -/
  D : Nat → Nat → Nat

namespace CoreTrees

variable (ct : CoreTrees n)

/-- Source `s` as the joint theorem reads it. -/
noncomputable def treeRun (c : Core n) (r : CoreRun n) (s : Nat) : TreeRun where
  T := (c.task ((ct.src s).task 0)).period
  J := (c.task ((ct.src s).task 0)).jitter
  C := (ct.src s).cost c
  R := ct.R s
  nominal := ct.nominal s
  release := r.release ((ct.src s).task 0)
  w := (ct.src s).w r

/-- The run's part, for each source. -/
structure Facts (c : Core n) (r : CoreRun n) : Prop where
  releases : ∀ s < ct.S, Releases (c.task ((ct.src s).task 0)).period
    (c.task ((ct.src s).task 0)).jitter (ct.nominal s) (r.release ((ct.src s).task 0))
  after_root : ∀ s < ct.S, ∀ k mem j, mem < (ct.src s).M → (ct.src s).job k mem = some j →
    r.release ((ct.src s).task 0) k ≤ r.release ((ct.src s).task mem) j
  /-- A task outside the trees ends within its own bound. -/
  single_ends : ∀ s < ct.S, ct.isTree s = false → ∀ k t, (ct.src s).w r k t ≠ 0 →
    t < r.release ((ct.src s).task 0) k + ct.R s
  /-- A tree member's job of chain `k` lies at the end of a path of jobs of
  chain `k`, each hop's message emitted no later than its producer is done
  and delivered `d` later, the deliveries summing to at most `D`. -/
  path : ∀ s < ct.S, ct.isTree s = true → ∀ mem < (ct.src s).M, ∀ k j,
    (ct.src s).job k mem = some j →
    ∃ q e d : Nat → Nat,
      ct.pathMem s mem (ct.hops s mem) = mem ∧ q (ct.hops s mem) = j ∧
      ct.pathMem s mem 0 = 0 ∧ q 0 = k ∧
      (∀ i ≤ ct.hops s mem, ct.pathMem s mem i < (ct.src s).M ∧
        (ct.src s).job k (ct.pathMem s mem i) = some (q i)) ∧
      (∀ i < ct.hops s mem, ∀ u,
        r.schedule.completed_by ⟨(ct.src s).task (ct.pathMem s mem i), q i⟩ u → e (i + 1) ≤ u) ∧
      (∀ i < ct.hops s mem, r.release ((ct.src s).task (ct.pathMem s mem (i + 1))) (q (i + 1)) =
        e (i + 1) + d (i + 1)) ∧
      sumTo (fun i => d (i + 1)) (ct.hops s mem) ≤ ct.D s mem

/-- The check's part, for each tree. -/
structure Checked (c : Core n) : Prop where
  pos : ∀ s < ct.S, 0 < (c.task ((ct.src s).task 0)).period
  low_le : ∀ s < ct.S, ct.isTree s = true → ∀ mem < (ct.src s).M,
    (c.task ((ct.src s).task mem)).level ≤ ct.low s
  other_lt : ∀ s < ct.S, ct.isTree s = true → ∀ i < ct.nO s, ct.other s i < ct.S
  /-- Every job of tree `s`'s lowest member level or a more urgent one, and
  not of `s`, is a job of a source `s` charges. -/
  cover : ∀ s < ct.S, ct.isTree s = true → ∀ x : Job n,
    (c.task x.task).level ≤ ct.low s → ¬ (ct.src s).InTree x →
    ∃ i < ct.nO s, ((ct.src (ct.other s i))).InTree x
  Rm_pos : ∀ s < ct.S, ct.isTree s = true → ∀ mem < (ct.src s).M, 0 < ct.Rm s mem
  Rm_le : ∀ s < ct.S, ct.isTree s = true → ∀ mem < (ct.src s).M, ct.Rm s mem ≤ ct.R s
  /-- **The format-21 equation**, for each member. -/
  eq : ∀ s < ct.S, ct.isTree s = true → ∀ mem < (ct.src s).M,
    ct.D s mem +
      sumTo (fun i => RlmProofs.Twca.blockingOf c ((ct.src s).task (ct.pathMem s mem i)))
        (ct.hops s mem + 1) +
      eta (c.task ((ct.src s).task 0)).period (c.task ((ct.src s).task 0)).jitter
        (ct.Rm s mem + ct.R s) * (ct.src s).cost c +
      sumTo (fun i => eta (c.task ((ct.src (ct.other s i)).task 0)).period
        (c.task ((ct.src (ct.other s i)).task 0)).jitter (ct.Rm s mem + ct.R (ct.other s i)) *
          (ct.src (ct.other s i)).cost c) (ct.nO s) ≤ ct.Rm s mem

theorem w_ne_zero_iff {T : TreeOnRun n} {r : CoreRun n} {k t : Nat} :
    T.w r k t ≠ 0 ↔ ∃ x, r.runs t = some x ∧ T.InChain k x := by
  unfold TreeOnRun.w
  constructor
  · intro hw
    cases hd : decide (∃ x, r.runs t = some x ∧ T.InChain k x) with
    | false => rw [hd] at hw; exact absurd rfl hw
    | true => exact of_decide_eq_true hd
  · intro hex
    rw [decide_eq_true hex]
    decide

variable {ct}

theorem kept (h : ObeysCutBy c r U H) (hf : ct.Facts c r) (hk : ct.Checked c) {s : Nat}
    (hs : s < ct.S) : (ct.treeRun c r s).Kept where
  releases := hf.releases s hs
  pos := hk.pos s hs
  after _ _ hw := TreeOnRun.w_after h _ (hf.after_root s hs) hw
  cost k a Δ := TreeOnRun.chainWork_le_cost h _ k a Δ

/-- A chain with a job running at `t` has index at most `t`. -/
theorem index_le (h : ObeysCutBy c r U H) (hf : ct.Facts c r) (hk : ct.Checked c) {s : Nat}
    (hs : s < ct.S) {k t : Nat} (hw : (ct.src s).w r k t ≠ 0) : k ≤ t :=
  Nat.le_trans (index_le_release_of (hf.releases s hs) (hk.pos s hs) k)
    (TreeOnRun.w_after h _ (hf.after_root s hs) hw)

/-- **A tree member's bound** (rlm #230): under `TreesWithin` (every earlier
chain of every source ends within its bound), a member's job of chain `k` is
done within its own `R_m` of the chain's root release. -/
theorem member_done_of_within (h : ObeysCutBy c r U H) (hc : c.inherit = false)
    (hf : ct.Facts c r) (hk : ct.Checked c) {s : Nat} (hs : s < ct.S)
    (htree : ct.isTree s = true) {k : Nat} (hW : TreesWithin (ct.treeRun c r) ct.S s k) :
    ∀ mem < (ct.src s).M, ∀ j, (ct.src s).job k mem = some j →
      r.schedule.completed_by ⟨(ct.src s).task mem, j⟩
        (r.release ((ct.src s).task 0) k + ct.Rm s mem) := by
  let a := r.release ((ct.src s).task 0) k
  intro mem hmem j hj
  obtain ⟨q, e, d, hpe, hqe, hp0, hq0, hjobs, hemit, hdel, hD⟩ :=
    hf.path s hs htree mem hmem k j hj
  let P : Nat → Fin n := fun i => (ct.src s).task (ct.pathMem s mem i)
  let Rm := ct.Rm s mem
  let N := a + Rm
  have hRm := hk.Rm_pos s hs htree mem hmem
  have hroot : r.release (P 0) (q 0) = a := by simp only [P, hp0, hq0]; rfl
  have hlast : (⟨P (ct.hops s mem), q (ct.hops s mem)⟩ : Job n) = ⟨(ct.src s).task mem, j⟩ := by
    simp only [P, hpe, hqe]
  -- the own tree, with chain `k` held back
  have hown : ¬ r.schedule.completed_by ⟨P (ct.hops s mem), q (ct.hops s mem)⟩ (a + Rm) →
      winCount (ownAt r P q (ct.hops s mem) (ct.src s).InTree) a Rm + 1 ≤
        eta (c.task ((ct.src s).task 0)).period (c.task ((ct.src s).task 0)).jitter
          (Rm + ct.R s) * (ct.src s).cost c := by
    intro hnc
    rw [hlast] at hnc
    have hchains := TreeOnRun.own_le_chains (r := r) (ct.src s) P q (ct.hops s mem) a Rm N
      fun t _ ht x k' hx hin => Nat.lt_of_le_of_lt
        (index_le h hf hk hs (w_ne_zero_iff.mpr ⟨x, hx, hin⟩)) ht
    have hheld := TreeOnRun.chainWork_held (c := c) h (ct.src s) hmem hj hnc
    have hk0 : k < N := Nat.lt_of_le_of_lt
      (index_le_release_of (hf.releases s hs) (hk.pos s hs) k) (by omega)
    have := tree_work_le_overlap_but (hf.releases s hs) (hk.pos s hs)
      (fun _ _ hw => TreeOnRun.w_after h _ (hf.after_root s hs) hw) a
      (fun k' t hk' hw => hW s hs k' hk' t hw)
      (fun k' a' Δ' => TreeOnRun.chainWork_le_cost h _ k' a' Δ') Rm N hRm hk0 rfl hheld
    have hR : (ct.treeRun c r s).R = ct.R s := rfl
    rw [hR] at this
    omega
  -- the other sources
  have hother : winCount (otherAt c r P q (ct.hops s mem) (ct.src s).InTree (ct.low s)) a Rm ≤
      sumTo (fun i => eta (c.task ((ct.src (ct.other s i)).task 0)).period
        (c.task ((ct.src (ct.other s i)).task 0)).jitter (Rm + ct.R (ct.other s i)) *
          (ct.src (ct.other s i)).cost c) (ct.nO s) := by
    refine Nat.le_trans (winCount_exists_le (Q := fun i t =>
      decide (∃ k' < N, (ct.src (ct.other s i)).w r k' t ≠ 0)) a Rm (ct.nO s)
      fun t _ ht ho => ?_) (sumTo_le_pt _ fun i hi => ?_)
    · obtain ⟨_, x, hx, hnin, hl⟩ := of_decide_eq_true ho
      obtain ⟨i, hi, k', hk'⟩ := hk.cover s hs htree x hl hnin
      have hw : (ct.src (ct.other s i)).w r k' t ≠ 0 := w_ne_zero_iff.mpr ⟨x, hx, hk'⟩
      exact ⟨i, hi, decide_eq_true ⟨k', Nat.lt_of_le_of_lt
        (index_le h hf hk (hk.other_lt s hs htree i hi) hw) ht, hw⟩⟩
    · have hos := hk.other_lt s hs htree i hi
      refine Nat.le_trans (winCount_exists_le (Q := fun k' t =>
        decide (∃ x, r.runs t = some x ∧ (ct.src (ct.other s i)).InChain k' x)) a Rm N
        fun t _ _ hq => ?_) ?_
      · obtain ⟨k', hk', hw⟩ := of_decide_eq_true hq
        exact ⟨k', hk', decide_eq_true (w_ne_zero_iff.mp hw)⟩
      · exact (hW.work_le hos (kept h hf hk hos) Rm N)
  have hdone := member_done_within h hc (ct.hops s mem) P q e d (ct.src s).InTree a Rm
    (ct.low s) (ct.D s mem) _ _ hroot hemit hdel hD
    (fun i hi => hk.low_le s hs htree _ (hjobs i hi).1) hown hother
    (hk.eq s hs htree mem hmem)
  rw [hlast] at hdone
  exact hdone

/-- **The trees of a core** (rlm #230): every chain of every source ends
within its bound, and every tree member's job of chain `k` is done within its
own `R_m` of the chain's root release. -/
theorem trees_end (h : ObeysCutBy c r U H) (hc : c.inherit = false)
    (hf : ct.Facts c r) (hk : ct.Checked c) :
    ∀ s < ct.S, ∀ k, (ct.treeRun c r s).Ends k := by
  refine trees_done_within (ct.treeRun c r) ct.S fun s hs k hW => ?_
  cases htree : ct.isTree s with
  | false => exact fun t hw => hf.single_ends s hs htree k t hw
  | true =>
    let a := r.release ((ct.src s).task 0) k
    have hmember := member_done_of_within h hc hf hk hs htree hW
    intro t hw
    apply Nat.lt_of_not_le
    intro hle
    apply hw
    refine TreeOnRun.w_zero_of_done h (ct.src s) (E := a + ct.R s) (fun mem j hmem hj => ?_) hle
    exact completed_mono (by have := hk.Rm_le s hs htree mem hmem; omega) (hmember mem hmem j hj)

/-- **A tree member's job is done within its `R_m`** of its chain's root
release, in every chain (rlm #230). -/
theorem member_done (h : ObeysCutBy c r U H) (hc : c.inherit = false)
    (hf : ct.Facts c r) (hk : ct.Checked c) {s : Nat} (hs : s < ct.S)
    (htree : ct.isTree s = true) (k : Nat) :
    ∀ mem < (ct.src s).M, ∀ j, (ct.src s).job k mem = some j →
      r.schedule.completed_by ⟨(ct.src s).task mem, j⟩
        (r.release ((ct.src s).task 0) k + ct.Rm s mem) :=
  member_done_of_within h hc hf hk hs htree fun j hj k' _ => trees_end h hc hf hk j hj k'

end CoreTrees

/-! ## A tree's chains, built from its links -/

/-- **A stream tree's shape on one core, with its links in a run** (rlm #230):
members `0 … M - 1`, member 0 the root; each other member `m` is released by
one link from its parent: its job `j` by the message its parent's job `σ m j`
emits at `e m j`, delivered `d m j ≤ dmax m` later. -/
structure TreeShape (n : Nat) where
  M : Nat
  task : Nat → Fin n
  parent : Nat → Nat
  depth : Nat → Nat
  σ : Nat → Nat → Nat
  e : Nat → Nat → Nat
  d : Nat → Nat → Nat
  dmax : Nat → Nat

namespace TreeShape

variable (ts : TreeShape n)

/-- What the shape and the run keep. -/
structure Keeps (r : CoreRun n) : Prop where
  parent_lt : ∀ m, 0 < m → m < ts.M → ts.parent m < ts.M
  depth_zero : ts.depth 0 = 0
  depth_parent : ∀ m, 0 < m → m < ts.M → ts.depth m = ts.depth (ts.parent m) + 1
  mono : ∀ m, 0 < m → m < ts.M → ∀ j, ts.σ m j < ts.σ m (j + 1)
  best : ∀ m, 0 < m → m < ts.M → ∀ j, r.release (ts.task (ts.parent m)) (ts.σ m j) ≤ ts.e m j
  emits : ∀ m, 0 < m → m < ts.M → ∀ j t,
    r.schedule.completed_by ⟨ts.task (ts.parent m), ts.σ m j⟩ t → ts.e m j ≤ t
  released : ∀ m, 0 < m → m < ts.M → ∀ j, r.release (ts.task m) j = ts.e m j + ts.d m j
  dmax : ∀ m, 0 < m → m < ts.M → ∀ j, ts.d m j ≤ ts.dmax m
  M_pos : 0 < ts.M

/-- The job of member `m` released by its parent's job `x`, if any. -/
noncomputable def inv (m x : Nat) : Option Nat :=
  if h : ∃ j, ts.σ m j = x then some (Classical.choose h) else none

/-- Chain `k`'s job of member `m`, following `fuel` links up. -/
noncomputable def jobAt (k : Nat) : Nat → Nat → Option Nat
  | _, 0 => some k
  | 0, _ + 1 => none
  | f + 1, m + 1 => (jobAt k f (ts.parent (m + 1))).bind (ts.inv (m + 1))

/-- Chain `k`'s job of member `m`. -/
noncomputable def job (k m : Nat) : Option Nat := ts.jobAt k (ts.depth m) m

/-- The tree's chains in the run. -/
noncomputable def onRun : TreeOnRun n :=
  ⟨ts.M, ts.task, ts.job, fun k => by simp [job, jobAt]⟩

/-- The ancestor `d` links up. -/
def anc (m : Nat) : Nat → Nat
  | 0 => m
  | d + 1 => ts.parent (anc m d)

variable {ts} {r : CoreRun n}

theorem inv_spec {m x j : Nat} (h : ts.inv m x = some j) : ts.σ m j = x := by
  unfold inv at h
  split at h
  · rename_i hex
    have := Classical.choose_spec hex
    rw [← Option.some.inj h]
    exact this
  · exact absurd h (by simp)

theorem σ_strict (hk : ts.Keeps r) {m : Nat} (h₀ : 0 < m) (hM : m < ts.M) :
    ∀ {i j}, i < j → ts.σ m i < ts.σ m j := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    have := hk.mono m h₀ hM j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
    · exact Nat.lt_trans (ih h) this
    · rw [h]; exact this

theorem inv_σ (hk : ts.Keeps r) {m : Nat} (h₀ : 0 < m) (hM : m < ts.M) (j : Nat) :
    ts.inv m (ts.σ m j) = some j := by
  have hex : ∃ j', ts.σ m j' = ts.σ m j := ⟨j, rfl⟩
  unfold inv
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr
  have hs := Classical.choose_spec hex
  rcases Nat.lt_trichotomy (Classical.choose hex) j with hlt | heq | hgt
  · have := σ_strict hk h₀ hM hlt; omega
  · exact heq
  · have := σ_strict hk h₀ hM hgt; omega

theorem job_zero (k : Nat) : ts.job k 0 = some k := by simp [job, jobAt]

theorem job_parent (hk : ts.Keeps r) {m : Nat} (h₀ : 0 < m) (hM : m < ts.M) (k : Nat) :
    ts.job k m = (ts.job k (ts.parent m)).bind (ts.inv m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold job
  rw [hk.depth_parent _ h₀ hM]
  rfl

/-- **Every job of a member is in some chain**: its parent's job is, by
induction up the tree, and it is that job's child. -/
theorem job_cover (hk : ts.Keeps r) :
    ∀ D m, ts.depth m ≤ D → m < ts.M → ∀ j, ∃ k, ts.job k m = some j
  | D, 0, _, _, j => ⟨j, job_zero j⟩
  | 0, m + 1, hD, hM, _ => by
    have := hk.depth_parent (m + 1) (Nat.succ_pos m) hM
    omega
  | D + 1, m + 1, hD, hM, j => by
    have hp := hk.parent_lt (m + 1) (Nat.succ_pos m) hM
    have hd := hk.depth_parent (m + 1) (Nat.succ_pos m) hM
    obtain ⟨k, hkj⟩ := job_cover hk D (ts.parent (m + 1)) (by omega) hp (ts.σ (m + 1) j)
    refine ⟨k, ?_⟩
    rw [job_parent hk (Nat.succ_pos m) hM, hkj]
    exact inv_σ hk (Nat.succ_pos m) hM j

/-- **A member's job of chain `k` is released no earlier than the root's.** -/
theorem job_after_root (hk : ts.Keeps r) :
    ∀ D m, ts.depth m ≤ D → m < ts.M → ∀ k j, ts.job k m = some j →
      r.release (ts.task 0) k ≤ r.release (ts.task m) j
  | D, 0, _, _, k, j, h => by
    rw [job_zero] at h
    rw [← Option.some.inj h]
    exact Nat.le_refl _
  | 0, m + 1, hD, hM, _, _, _ => by
    have := hk.depth_parent (m + 1) (Nat.succ_pos m) hM
    omega
  | D + 1, m + 1, hD, hM, k, j, h => by
    have hp := hk.parent_lt (m + 1) (Nat.succ_pos m) hM
    have hd := hk.depth_parent (m + 1) (Nat.succ_pos m) hM
    rw [job_parent hk (Nat.succ_pos m) hM] at h
    cases hx : ts.job k (ts.parent (m + 1)) with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some x =>
      rw [hx] at h
      have hσ := inv_spec h
      have ih := job_after_root hk D (ts.parent (m + 1)) (by omega) hp k x hx
      have h₁ := hk.best (m + 1) (Nat.succ_pos m) hM j
      have h₂ := hk.released (m + 1) (Nat.succ_pos m) hM j
      rw [hσ] at h₁
      omega

/-- Member `m`'s path, root first: step `i` is the ancestor `depth m - i` up. -/
def pathMem (ts : TreeShape n) (m i : Nat) : Nat := ts.anc m (ts.depth m - i)

/-- Member `m`'s path's summed `dmax`. -/
def pathD (ts : TreeShape n) (m : Nat) : Nat :=
  sumTo (fun i => ts.dmax (ts.pathMem m (i + 1))) (ts.depth m)

theorem eq_zero_of_depth (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) (h : ts.depth m = 0) : m = 0 := by
  apply Classical.byContradiction
  intro h0
  have := hk.depth_parent m (Nat.pos_of_ne_zero h0) hM
  omega

theorem anc_spec (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) :
    ∀ d, d ≤ ts.depth m → ts.anc m d < ts.M ∧ ts.depth (ts.anc m d) = ts.depth m - d
  | 0, _ => ⟨hM, by simp [anc]⟩
  | d + 1, hd => by
    obtain ⟨h₁, h₂⟩ := anc_spec hk hM d (by omega)
    have hne : ts.anc m d ≠ 0 := fun h0 => by rw [h0, hk.depth_zero] at h₂; omega
    have hp := hk.depth_parent _ (Nat.pos_of_ne_zero hne) h₁
    exact ⟨hk.parent_lt _ (Nat.pos_of_ne_zero hne) h₁, by show ts.depth (ts.parent _) = _; omega⟩

theorem pathMem_lt (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) (i : Nat) :
    ts.pathMem m i < ts.M := (anc_spec hk hM _ (by omega)).1

theorem pathMem_depth (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) {i : Nat} (hi : i ≤ ts.depth m) :
    ts.depth (ts.pathMem m i) = i := by
  have := (anc_spec hk hM (ts.depth m - i) (by omega)).2
  unfold pathMem
  omega

theorem pathMem_last (m : Nat) : ts.pathMem m (ts.depth m) = m := by simp [pathMem, anc]

theorem pathMem_zero (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) : ts.pathMem m 0 = 0 :=
  eq_zero_of_depth hk (pathMem_lt hk hM 0) (pathMem_depth hk hM (Nat.zero_le _))

theorem pathMem_parent {m i : Nat} (hi : i < ts.depth m) :
    ts.parent (ts.pathMem m (i + 1)) = ts.pathMem m i := by
  unfold pathMem
  rw [show ts.depth m - i = (ts.depth m - (i + 1)) + 1 by omega]
  rfl

theorem pathMem_pos (hk : ts.Keeps r) {m : Nat} (hM : m < ts.M) {i : Nat} (hi : i < ts.depth m) :
    0 < ts.pathMem m (i + 1) := by
  apply Nat.pos_of_ne_zero
  intro h0
  have := pathMem_depth hk hM (show i + 1 ≤ ts.depth m by omega)
  rw [h0, hk.depth_zero] at this
  omega

/-- Along member `m`'s path, chain `k` has a job at each step, once it has one
of `m`. -/
theorem job_path (hk : ts.Keeps r) {m k j : Nat} (hM : m < ts.M) (hj : ts.job k m = some j) :
    ∀ d, d ≤ ts.depth m → ∃ x, ts.job k (ts.anc m d) = some x
  | 0, _ => ⟨j, hj⟩
  | d + 1, hd => by
    obtain ⟨x, hx⟩ := job_path hk hM hj d (by omega)
    have h₁ := (anc_spec hk hM d (by omega)).1
    have h₂ := (anc_spec hk hM d (by omega)).2
    have hne : ts.anc m d ≠ 0 := fun h0 => by rw [h0, hk.depth_zero] at h₂; omega
    rw [job_parent hk (Nat.pos_of_ne_zero hne) h₁] at hx
    cases hy : ts.job k (ts.parent (ts.anc m d)) with
    | none => rw [hy] at hx; exact absurd hx (by simp)
    | some y => exact ⟨y, hy⟩

/-- **The path facts the joint theorem reads** (`CoreTrees.Facts.path`), for
member `m`'s job of chain `k`. -/
theorem path_facts (hk : ts.Keeps r) {m k j : Nat} (hM : m < ts.M) (hj : ts.job k m = some j) :
    ∃ q e d : Nat → Nat,
      ts.pathMem m (ts.depth m) = m ∧ q (ts.depth m) = j ∧
      ts.pathMem m 0 = 0 ∧ q 0 = k ∧
      (∀ i ≤ ts.depth m, ts.pathMem m i < ts.M ∧ ts.job k (ts.pathMem m i) = some (q i)) ∧
      (∀ i < ts.depth m, ∀ u,
        r.schedule.completed_by ⟨ts.task (ts.pathMem m i), q i⟩ u → e (i + 1) ≤ u) ∧
      (∀ i < ts.depth m, r.release (ts.task (ts.pathMem m (i + 1))) (q (i + 1)) =
        e (i + 1) + d (i + 1)) ∧
      sumTo (fun i => d (i + 1)) (ts.depth m) ≤ ts.pathD m := by
  let q : Nat → Nat := fun i => (ts.job k (ts.pathMem m i)).getD 0
  have hq : ∀ i ≤ ts.depth m, ts.job k (ts.pathMem m i) = some (q i) := fun i hi => by
    obtain ⟨x, hx⟩ := job_path hk hM hj (ts.depth m - i) (by omega)
    show ts.job k (ts.anc m (ts.depth m - i)) = some ((ts.job k (ts.anc m (ts.depth m - i))).getD 0)
    rw [hx]; rfl
  -- consecutive jobs are linked
  have hlink : ∀ i < ts.depth m, ts.σ (ts.pathMem m (i + 1)) (q (i + 1)) = q i := fun i hi => by
    have hc := hq (i + 1) hi
    have hp := hq i (by omega)
    rw [job_parent hk (pathMem_pos hk hM hi) (pathMem_lt hk hM _), pathMem_parent hi, hp] at hc
    exact inv_spec hc
  refine ⟨q, fun i => ts.e (ts.pathMem m i) (q i), fun i => ts.d (ts.pathMem m i) (q i),
    pathMem_last m, ?_, pathMem_zero hk hM, ?_, fun i hi => ⟨pathMem_lt hk hM i, hq i hi⟩,
    fun i hi u hu => ?_, fun i hi => ?_, ?_⟩
  · have := hq (ts.depth m) (Nat.le_refl _)
    rw [pathMem_last, hj] at this
    exact (Option.some.inj this).symm
  · have := hq 0 (Nat.zero_le _)
    rw [pathMem_zero hk hM, job_zero] at this
    exact (Option.some.inj this).symm
  · have he := hk.emits _ (pathMem_pos hk hM hi) (pathMem_lt hk hM _) (q (i + 1)) u
    rw [pathMem_parent hi, hlink i hi] at he
    exact he hu
  · exact hk.released _ (pathMem_pos hk hM hi) (pathMem_lt hk hM _) (q (i + 1))
  · exact sumTo_le_pt _ fun i hi => hk.dmax _ (pathMem_pos hk hM hi) (pathMem_lt hk hM _) _

end TreeShape

/-! ## A core's trees and charged tasks, as `CoreTrees` -/

/-- **A core's stream trees and the tasks outside them it charges** (rlm
#230): `T` trees (`TreeShape`s with their links), `S'` tasks `τ i` outside the
trees, and the check's numbers: each member's bound `Rm`, each tree's `R` and
lowest member level, each charged task's own bound `Rτ`. -/
structure Shapes (n : Nat) where
  T : Nat
  ts : Nat → TreeShape n
  nomT : Nat → Nat → Nat
  RT : Nat → Nat
  Rm : Nat → Nat → Nat
  low : Nat → Nat
  S' : Nat
  τ : Nat → Fin n
  nomS : Nat → Nat → Nat
  Rτ : Nat → Nat

namespace Shapes

variable (sh : Shapes n)

/-- The sources tree `s` charges: the other trees, then the tasks outside the
trees on its lowest member level or a more urgent one. -/
def otherList (c : Core n) (s : Nat) : List Nat :=
  ((List.range sh.T).filter (· ≠ s)) ++
    ((List.range sh.S').filter (fun i => decide ((c.task (sh.τ i)).level ≤ sh.low s))).map (sh.T + ·)

/-- The sources, as the joint theorem reads them. -/
noncomputable def core (c : Core n) : CoreTrees n where
  S := sh.T + sh.S'
  src s := if s < sh.T then (sh.ts s).onRun else TreeOnRun.single (sh.τ (s - sh.T))
  R s := if s < sh.T then sh.RT s else sh.Rτ (s - sh.T)
  nominal s := if s < sh.T then sh.nomT s else sh.nomS (s - sh.T)
  isTree s := decide (s < sh.T)
  Rm := sh.Rm
  low := sh.low
  nO s := (sh.otherList c s).length
  other s i := (sh.otherList c s).getD i 0
  hops s m := (sh.ts s).depth m
  pathMem s m i := (sh.ts s).pathMem m i
  D s m := (sh.ts s).pathD m

variable {sh} {c : Core n}

theorem src_tree {s : Nat} (hs : s < sh.T) : (sh.core c).src s = (sh.ts s).onRun := by
  simp [core, hs]
theorem src_single {s : Nat} (hs : ¬ s < sh.T) :
    (sh.core c).src s = TreeOnRun.single (sh.τ (s - sh.T)) := by
  simp [core, hs]
theorem R_tree {s : Nat} (hs : s < sh.T) : (sh.core c).R s = sh.RT s := by simp [core, hs]
theorem R_single {s : Nat} (hs : ¬ s < sh.T) : (sh.core c).R s = sh.Rτ (s - sh.T) := by
  simp [core, hs]
theorem nominal_tree {s : Nat} (hs : s < sh.T) : (sh.core c).nominal s = sh.nomT s := by
  simp [core, hs]
theorem nominal_single {s : Nat} (hs : ¬ s < sh.T) :
    (sh.core c).nominal s = sh.nomS (s - sh.T) := by simp [core, hs]

/-- What the run keeps of the trees' links and of the charged tasks. -/
structure Keeps (sh : Shapes n) (c : Core n) (r : CoreRun n) : Prop where
  trees : ∀ s < sh.T, (sh.ts s).Keeps r
  relT : ∀ s < sh.T, Releases (c.task ((sh.ts s).task 0)).period (c.task ((sh.ts s).task 0)).jitter
    (sh.nomT s) (r.release ((sh.ts s).task 0))
  relS : ∀ i < sh.S', Releases (c.task (sh.τ i)).period (c.task (sh.τ i)).jitter (sh.nomS i)
    (r.release (sh.τ i))
  /-- A charged task's job is done within its own bound of its release. -/
  endsS : ∀ i < sh.S', ∀ j, r.schedule.completed_by ⟨sh.τ i, j⟩ (r.release (sh.τ i) j + sh.Rτ i)

theorem facts (h : ObeysCutBy c r U H) (hk : sh.Keeps c r) : (sh.core c).Facts c r where
  releases s hs := by
    by_cases ht : s < sh.T
    · rw [src_tree ht, nominal_tree ht]; exact hk.relT s ht
    · rw [src_single ht, nominal_single ht]
      exact hk.relS (s - sh.T) (by simp [core] at hs; omega)
  after_root s hs k mem j hmem hj := by
    by_cases ht : s < sh.T
    · rw [src_tree ht] at hmem hj ⊢
      exact TreeShape.job_after_root (hk.trees s ht) _ mem (Nat.le_refl _) hmem k j hj
    · rw [src_single ht] at hmem hj ⊢
      simp only [TreeOnRun.single] at hj
      rw [← Option.some.inj hj]
      exact Nat.le_refl _
  single_ends s hs htree k t hw := by
    have ht : ¬ s < sh.T := by simpa [core] using htree
    rw [src_single ht] at hw ⊢
    rw [R_single ht]
    obtain ⟨x, hx, mem, hmem, htask, hjob⟩ := CoreTrees.w_ne_zero_iff.mp hw
    simp only [TreeOnRun.single] at hmem htask hjob
    have hpend := h.only_pending x t hx
    have hidx : x.index = k := (Option.some.inj hjob).symm
    have hc := hk.endsS (s - sh.T) (by simp [core] at hs; omega) k
    apply Nat.lt_of_not_le
    intro hle
    apply hpend.2
    have hx' : x = ⟨sh.τ (s - sh.T), k⟩ := by cases x; simp_all
    rw [hx']
    exact completed_mono hle hc
  path s hs htree mem hmem k j hj := by
    have ht : s < sh.T := by simpa [core] using htree
    rw [src_tree ht] at hmem hj ⊢
    exact TreeShape.path_facts (hk.trees s ht) hmem hj

theorem exists_getD_of_mem {a : Nat} : ∀ {l : List Nat}, a ∈ l → ∃ i < l.length, l.getD i 0 = a
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, he⟩ := exists_getD_of_mem h
      exact ⟨i + 1, by simp; omega, by simpa using he⟩

theorem getD_mem : ∀ {l : List Nat} {i : Nat}, i < l.length → l.getD i 0 ∈ l
  | x :: l, 0, _ => List.mem_cons_self
  | x :: l, i + 1, hi => List.mem_cons_of_mem x (getD_mem (l := l) (by simp at hi; omega))

theorem otherList_lt {s x : Nat} (hx : x ∈ sh.otherList c s) : x < sh.T + sh.S' := by
  simp only [otherList, List.mem_append, List.mem_filter, List.mem_range, List.mem_map] at hx
  rcases hx with ⟨h₁, _⟩ | ⟨i', ⟨h₁, _⟩, h₂⟩ <;> omega

/-- What the check states of the trees and the charged tasks, besides the
equation. -/
structure Checks (sh : Shapes n) (c : Core n) : Prop where
  posT : ∀ s < sh.T, 0 < (c.task ((sh.ts s).task 0)).period
  posS : ∀ i < sh.S', 0 < (c.task (sh.τ i)).period
  low_le : ∀ s < sh.T, ∀ mem < (sh.ts s).M, (c.task ((sh.ts s).task mem)).level ≤ sh.low s
  Rm_pos : ∀ s < sh.T, ∀ mem < (sh.ts s).M, 0 < sh.Rm s mem
  Rm_le : ∀ s < sh.T, ∀ mem < (sh.ts s).M, sh.Rm s mem ≤ sh.RT s
  /-- Every task in no tree, of a tree's lowest member level or a more urgent
  one, is charged. -/
  coverS : ∀ s < sh.T, ∀ t : Fin n, (∀ j < sh.T, ∀ mem < (sh.ts j).M, (sh.ts j).task mem ≠ t) →
    (c.task t).level ≤ sh.low s → ∃ i < sh.S', sh.τ i = t

theorem checked (hk : sh.Keeps c r) (hc : sh.Checks c) (heq : ∀ s < sh.T, ∀ mem < (sh.ts s).M,
      (sh.core c).D s mem +
        sumTo (fun i => RlmProofs.Twca.blockingOf c ((sh.ts s).task ((sh.ts s).pathMem mem i)))
          ((sh.ts s).depth mem + 1) +
        eta (c.task ((sh.ts s).task 0)).period (c.task ((sh.ts s).task 0)).jitter
          (sh.Rm s mem + sh.RT s) * (sh.ts s).onRun.cost c +
        sumTo (fun i => eta (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).period
          (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).jitter
          (sh.Rm s mem + (sh.core c).R ((sh.core c).other s i)) *
            ((sh.core c).src ((sh.core c).other s i)).cost c) ((sh.core c).nO s) ≤ sh.Rm s mem) :
    (sh.core c).Checked c where
  pos s hs := by
    by_cases ht : s < sh.T
    · rw [src_tree ht]; exact hc.posT s ht
    · rw [src_single ht]; exact hc.posS (s - sh.T) (by simp [core] at hs; omega)
  low_le s hs htree mem hmem := by
    have ht : s < sh.T := by simpa [core] using htree
    rw [src_tree ht] at hmem ⊢
    exact hc.low_le s ht mem hmem
  other_lt s hs htree i hi := otherList_lt (getD_mem hi)
  cover s hs htree x hl hnin := by
    have ht : s < sh.T := by simpa [core] using htree
    have hl : (c.task x.task).level ≤ sh.low s := hl
    rw [src_tree ht] at hnin
    by_cases hex : ∃ j < sh.T, ∃ mem < (sh.ts j).M, (sh.ts j).task mem = x.task
    · obtain ⟨j, hj, mem, hmem, htask⟩ := hex
      obtain ⟨k, hkj⟩ := TreeShape.job_cover (hk.trees j hj) _ mem (Nat.le_refl _) hmem x.index
      have hin : (sh.ts j).onRun.InTree x := ⟨k, mem, hmem, htask.symm, hkj⟩
      have hjs : j ≠ s := fun h => by subst h; exact hnin hin
      have hmemL : j ∈ sh.otherList c s := by
        simp only [otherList, List.mem_append, List.mem_filter, List.mem_range]
        exact Or.inl ⟨hj, by simpa using hjs⟩
      obtain ⟨i, hi, hgi⟩ := exists_getD_of_mem hmemL
      refine ⟨i, hi, ?_⟩
      show ((sh.core c).src ((sh.otherList c s).getD i 0)).InTree x
      rw [hgi, src_tree hj]
      exact hin
    · have hno : ∀ j < sh.T, ∀ mem < (sh.ts j).M, (sh.ts j).task mem ≠ x.task :=
        fun j hj mem hmem he => hex ⟨j, hj, mem, hmem, he⟩
      obtain ⟨i, hi, hτ⟩ := hc.coverS s ht x.task hno hl
      have hmemL : sh.T + i ∈ sh.otherList c s := by
        simp only [otherList, List.mem_append, List.mem_filter, List.mem_range, List.mem_map]
        exact Or.inr ⟨i, ⟨hi, by rw [hτ]; simpa using hl⟩, rfl⟩
      obtain ⟨i', hi', hgi⟩ := exists_getD_of_mem hmemL
      refine ⟨i', hi', ?_⟩
      show ((sh.core c).src ((sh.otherList c s).getD i' 0)).InTree x
      rw [hgi, src_single (by omega), show sh.T + i - sh.T = i by omega]
      exact ⟨x.index, 0, Nat.zero_lt_one, by simp [TreeOnRun.single, hτ], rfl⟩
  Rm_pos s hs htree mem hmem := by
    have ht : s < sh.T := by simpa [core] using htree
    rw [src_tree ht] at hmem
    exact hc.Rm_pos s ht mem hmem
  Rm_le s hs htree mem hmem := by
    have ht : s < sh.T := by simpa [core] using htree
    rw [src_tree ht] at hmem
    rw [R_tree ht]
    exact hc.Rm_le s ht mem hmem
  eq s hs htree mem hmem := by
    have ht : s < sh.T := by simpa [core] using htree
    rw [src_tree ht] at hmem
    have := heq s ht mem hmem
    rw [src_tree ht, R_tree ht]
    exact this

/-- **Every job of a tree member is done within its `R_m` of its own
release** (rlm #230): in a run that keeps the executor's rules, the trees'
links and the charged tasks' bounds, when the check's numbers solve the
format-21 equation. -/
theorem member_response (h : ObeysCutBy c r U H) (hinh : c.inherit = false)
    (hk : sh.Keeps c r) (hc : sh.Checks c) (heq : ∀ s < sh.T, ∀ mem < (sh.ts s).M,
      (sh.core c).D s mem +
        sumTo (fun i => RlmProofs.Twca.blockingOf c ((sh.ts s).task ((sh.ts s).pathMem mem i)))
          ((sh.ts s).depth mem + 1) +
        eta (c.task ((sh.ts s).task 0)).period (c.task ((sh.ts s).task 0)).jitter
          (sh.Rm s mem + sh.RT s) * (sh.ts s).onRun.cost c +
        sumTo (fun i => eta (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).period
          (c.task (((sh.core c).src ((sh.core c).other s i)).task 0)).jitter
          (sh.Rm s mem + (sh.core c).R ((sh.core c).other s i)) *
            ((sh.core c).src ((sh.core c).other s i)).cost c) ((sh.core c).nO s) ≤ sh.Rm s mem)
    {s : Nat} (hs : s < sh.T) {mem : Nat} (hmem : mem < (sh.ts s).M) (j : Nat) :
    r.schedule.completed_by ⟨(sh.ts s).task mem, j⟩
      (r.release ((sh.ts s).task mem) j + sh.Rm s mem) := by
  have hts := hk.trees s hs
  obtain ⟨k, hkj⟩ := TreeShape.job_cover hts _ mem (Nat.le_refl _) hmem j
  have hS : s < (sh.core c).S := by simp [core]; omega
  have htree : (sh.core c).isTree s = true := by simp [core, hs]
  have hmem' : mem < ((sh.core c).src s).M := by rw [src_tree hs]; exact hmem
  have hjob : ((sh.core c).src s).job k mem = some j := by rw [src_tree hs]; exact hkj
  have hd := CoreTrees.member_done h hinh (facts h hk) (checked hk hc heq) hS htree k mem hmem' j hjob
  rw [src_tree hs] at hd
  have ha := TreeShape.job_after_root hts _ mem (Nat.le_refl _) hmem k j hkj
  exact completed_mono (by
    show r.release ((sh.ts s).task 0) k + (sh.core c).Rm s mem ≤ _
    simp only [core]; omega) hd

end Shapes

end RlmProofs.Rta
