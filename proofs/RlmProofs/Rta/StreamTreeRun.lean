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

end RlmProofs.Rta
