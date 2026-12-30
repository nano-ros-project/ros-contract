import RlmProofs.Check.Response

/-!
# Fact monotonicity: easier facts never give a weaker answer

A check is **sustainable** in a parameter when a claim it accepts stays
accepted after that parameter becomes easier: a shorter cost, a longer period,
a smaller jitter, a shorter critical section. This follows the definitions of
Cerqueira, Nelissen and Brandenburg (ECRTS 2018), applied to the *analysis*
rather than to a scheduling policy: the order is on what a case states, and
the claim is that `Check.answer` and `Check.answerAll` are monotone in it.

**Which numbers pass under the easier facts.** The check is given numbers: a
busy-period length, a blocking term, and the start and end of each job. The
ones found under the harder facts pass under the easier ones with the same
length, blocking and ends, and each start moved to the fixed point of its own
inequality reached down from the start found (`easierFound`). The starts have
to move: with the same start, a longer period can put a release of a
preempting task inside the window and fail numbers that passed
(`same_start_not_sustainable`). The new starts are computed, not searched for,
so one set of numbers serves every claim of a core (`easierWitnessAll`).

**What is not in the order, and why.**
* Levels, ranks and thresholds are kept equal: they decide which task is ahead
  of which, and moving one changes the scheduling, not only how hard it is.
* A critical section is easier only when it is stated under both facts. Where
  a core states that it has no lock, `Check.criticalOf` still reads the
  sections listed and counts an unstated one as 0, so stating one can make a
  passing claim fail (`stating_a_section_is_not_easier`).
-/

namespace RlmProofs.Check

open RlmProofs.Rta

variable {n : Nat}

/-! ## The arithmetic -/

/-- A longer period releases no more jobs in a window. -/
theorem eta_anti_period {T T' : Nat} (hT : 0 < T) (h : T ≤ T') (J Δ : Nat) :
    eta T' J Δ ≤ eta T J Δ := by
  unfold eta
  -- ⌈x / T'⌉ ≤ ⌈x / T⌉, with x = Δ + J
  have hT' : 0 < T' := Nat.lt_of_lt_of_le hT h
  refine (Nat.div_le_iff_le_mul_add_pred hT').mpr ?_
  have key : Δ + J ≤ (Δ + J + (T - 1)) / T * T := by
    have := Nat.lt_div_mul_add (a := Δ + J + (T - 1)) hT
    omega
  have : (Δ + J + (T - 1)) / T * T ≤ (Δ + J + (T - 1)) / T * T' := Nat.mul_le_mul_left _ h
  have hc : T' * ((Δ + J + (T - 1)) / T) = (Δ + J + (T - 1)) / T * T' := Nat.mul_comm _ _
  omega

/-- A smaller jitter releases no more jobs in a window. -/
theorem eta_mono_jitter (T : Nat) {J J' : Nat} (h : J' ≤ J) (Δ : Nat) : eta T J' Δ ≤ eta T J Δ :=
  Nat.div_le_div_right (by omega)

theorem sumOver_mono_fn (K : Fin n → Bool) {g g' : Fin n → Nat} (h : ∀ m, K m = true → g' m ≤ g m) :
    sumOver n K g' ≤ sumOver n K g := by
  unfold sumOver
  induction (List.finRange n) with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases hk : K m
    · simp
    · simpa using h m hk

theorem total_mono {X X' : Fin n → Nat} (h : ∀ m, X' m ≤ X m) : total X' ≤ total X := by
  unfold total
  induction (List.finRange n) with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h m) ih

/-! ## The order on a task and on a core -/

/-- **Task `t'` is at least as easy as `t`**: the same level, rank and
threshold; a cost no longer; a period no shorter; a jitter no larger. -/
structure Task.Easier (t' t : Task) : Prop where
  level : t'.level = t.level
  rank : t'.rank = t.rank
  threshold : t'.threshold = t.threshold
  cost : t'.cost ≤ t.cost
  period : t.period ≤ t'.period
  jitter : t'.jitter ≤ t.jitter
  /-- The same curve (ros-contract #208). -/
  curve : t'.curve = t.curve

theorem Task.Easier.refl (t : Task) : Task.Easier t t :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩

/-- **Core `c'` is at least as easy as `c`**: each task at least as easy,
every critical section no longer, and the same protocol family. -/
structure Core.Easier (c' c : Core n) : Prop where
  task : ∀ m, Task.Easier (c'.task m) (c.task m)
  critical : ∀ m l, c'.critical m l ≤ c.critical m l
  inherit : c'.inherit = c.inherit

section Core

variable {c c' : Core n} (h : Core.Easier c' c)
include h

theorem Core.Easier.eta_le (m : Fin n) (Δ : Nat) :
    eta (c'.task m).period (c'.task m).jitter Δ ≤ eta (c.task m).period (c.task m).jitter Δ :=
  Nat.le_trans (eta_anti_period (c.period_pos m) (h.task m).period _ _)
    (eta_mono_jitter _ (h.task m).jitter _)

theorem Core.Easier.demand_le (m : Fin n) (Δ : Nat) : demand c' m Δ ≤ demand c m Δ := by
  cases hc : (c.task m).curve with
  | none =>
    rw [demand_of_none ((h.task m).curve ▸ hc), demand_of_none hc]
    exact Nat.mul_le_mul (h.eta_le m Δ) (h.task m).cost
  | some I => rw [demand_of_some ((h.task m).curve ▸ hc), demand_of_some hc]; exact Nat.le_refl _

theorem Core.Easier.before_eq (i m : Fin n) : before c' i m = before c i m := by
  simp only [Rta.before, (h.task m).level, (h.task i).level, (h.task m).rank, (h.task i).rank]

theorem Core.Easier.preempts_eq (i m : Fin n) : preempts c' i m = preempts c i m := by
  simp only [Rta.preempts, (h.task m).level, (h.task i).threshold]

theorem Core.Easier.competes_eq (i m : Fin n) : competes c' i m = competes c i m := by
  simp only [Rta.competes, h.before_eq]

theorem Core.Easier.behindTask_eq (i m : Fin n) : behindTask c' i m = behindTask c i m := by
  simp only [Rta.behindTask, (h.task m).level, (h.task i).level, (h.task m).rank, (h.task i).rank]

theorem Core.Easier.sameComp_eq (i m : Fin n) : sameComp c' i m = sameComp c i m := by
  simp only [Rta.sameComp, h.competes_eq, (h.task m).level, (h.task i).level]

theorem Core.Easier.share_le (i m : Fin n) : share c' i m ≤ share c i m := by
  unfold Rta.share
  rw [(h.task m).threshold, (h.task i).level]
  split
  · exact (h.task m).cost
  · exact h.critical _ _

theorem Core.Easier.passCount_le (i : Fin n) (L : Nat) (m : Fin n) :
    Rta.passCount c' i L m ≤ Rta.passCount c i L m := by
  unfold Rta.passCount
  rw [(h.task m).level, (h.task i).level, (h.task m).rank, (h.task i).rank]
  split
  · refine Nat.mul_le_mul (Nat.add_le_add_left ?_ _) (h.task m).cost
    rw [show (competes c' i) = competes c i from funext (h.competes_eq i)]
    exact sumOver_mono_fn _ fun p _ => h.eta_le p L
  · exact Nat.le_refl _

theorem Core.Easier.passCountLevel_le (i : Fin n) (L : Nat) (m : Fin n) :
    passCountLevel c' i L m ≤ passCountLevel c i L m := by
  unfold Rta.passCountLevel
  rw [(h.task m).level, (h.task i).level, (h.task m).rank, (h.task i).rank]
  split
  · refine Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) (h.task m).cost
    rw [show (sameComp c' i) = sameComp c i from funext (h.sameComp_eq i)]
    exact sumOver_mono_fn _ fun p _ => h.eta_le p L
  · exact Nat.le_refl _

theorem Core.Easier.passCountMin_le (i : Fin n) (L : Nat) (m : Fin n) :
    passCountMin c' i L m ≤ passCountMin c i L m :=
  Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (h.passCount_le i L m),
    Nat.le_trans (Nat.min_le_right _ _) (h.passCountLevel_le i L m)⟩

end Core


/-! ## Sums -/

theorem sumOver_add (K : Fin n → Bool) (a b : Fin n → Nat) :
    sumOver n K (fun m => a m + b m) = sumOver n K a + sumOver n K b := by
  unfold sumOver
  induction (List.finRange n) with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases K m <;> simp <;> omega

theorem list_sum_map_add {α : Type} (l : List α) {a b d : α → Nat} (h : ∀ x, a x = b x + d x) :
    (l.map a).sum = (l.map b).sum + (l.map d).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, h x]; omega

theorem sumOver_split {K P : Fin n → Bool} (hP : ∀ m, P m = true → K m = true) (g : Fin n → Nat) :
    sumOver n K g = sumOver n (fun m => K m && !P m) g + sumOver n P g := by
  unfold sumOver
  refine list_sum_map_add _ fun m => ?_
  have := hP m
  cases hk : K m <;> cases hp : P m <;> simp_all

theorem sumOver_zero (K : Fin n → Bool) {g : Fin n → Nat} (h : ∀ m, K m = true → g m = 0) :
    sumOver n K g = 0 := by
  have z : sumOver n K (fun _ => 0) = 0 := by
    unfold sumOver
    induction (List.finRange n) with
    | nil => rfl
    | cons m ms ih => simp only [List.map_cons, List.sum_cons, ih]; split <;> rfl
  exact Nat.le_zero.mp (z ▸ sumOver_mono_fn K fun m hm => Nat.le_of_eq (h m hm))

/-- `Σ a ≤ Σ (a - b) + Σ b`, and equal where `b ≤ a`. -/
theorem sumOver_le_sub_add (K : Fin n → Bool) (a b : Fin n → Nat) :
    sumOver n K a ≤ sumOver n K (fun m => a m - b m) + sumOver n K b := by
  rw [← sumOver_add]
  exact sumOver_mono_fn K fun m _ => by omega

theorem sumOver_sub_add {K : Fin n → Bool} {a b : Fin n → Nat} (h : ∀ m, K m = true → b m ≤ a m) :
    sumOver n K (fun m => a m - b m) + sumOver n K b = sumOver n K a := by
  rw [← sumOver_add]
  exact Nat.le_antisymm (sumOver_mono_fn K fun m hm => by have := h m hm; omega)
    (sumOver_mono_fn K fun m _ => by omega)

/-! ## The test, one inequality at a time -/

/-- What must be done before job `q` of `i` can start: the left side of the
start inequality of `solves`. -/
def startOp (c : Core n) (i : Fin n) (X : Fin n → Nat) (B q s : Nat) : Nat :=
  B + total X + q * (c.task i).cost + sumOver n (before c i) (fun m => demand c m (s + 1))

/-- What must be done before a job of `i` started at `s` ends: the left side of
the finish inequality of `solves`. -/
def finishOp (c : Core n) (i : Fin n) (s f : Nat) : Nat :=
  s + (c.task i).cost + sumOver n (preempts c i) (fun m => demand c m f - demand c m (s + 1))

/-- `solves`, as a proposition. -/
structure Pass (c : Core n) (i : Fin n) (X : Fin n → Nat) (w : Found) (o : Origin) (R : Nat) :
    Prop where
  length_pos : 0 < w.length
  blockCost : ∀ m, (c.task m).threshold ≤ (c.task i).level ∧
    ((c.task i).level < (c.task m).level ∨
      (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank) →
    (c.task m).cost ≤ w.blocking
  blockSection : ∀ m, (c.task i).level < (c.task m).threshold ∧
    ((c.task i).level < (c.task m).level ∨
      (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank) →
    c.critical m (c.task i).level ≤ w.blocking
  inherit : c.inherit = true → sumOver n (behindTask c i) (share c i) ≤ w.blocking
  busy : w.blocking + total X + sumOver n (competes c i) (fun m => demand c m w.length) ≤ w.length
  start : ∀ q < eta (c.task i).period (c.task i).jitter w.length,
    startOp c i X w.blocking q (w.starts.getD q 0) ≤ w.starts.getD q 0
  finish : ∀ q < eta (c.task i).period (c.task i).jitter w.length,
    finishOp c i (w.starts.getD q 0) (w.ends.getD q 0) ≤ w.ends.getD q 0
  covers : ∀ q < eta (c.task i).period (c.task i).jitter w.length,
    covers o (c.task i) R q (w.ends.getD q 0)

theorem solves_iff_pass {c : Core n} {i : Fin n} {X : Fin n → Nat} {w : Found} {o : Origin}
    {R : Nat} : solves c i X w o R = true ↔ Pass c i X w o R := by
  simp only [solves, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.mem_finRange, forall_const, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₂'⟩, h₂''⟩, h₃⟩, h₄⟩
    exact ⟨h₁, fun m hm => (h₂ m).resolve_left fun hn => hn hm,
      fun m hm => (h₂' m).resolve_left fun hn => hn hm,
      fun hc => h₂''.resolve_left fun hn => by rw [hc] at hn; exact absurd hn (by decide), h₃,
      fun q hq => (h₄ q hq).1.1, fun q hq => (h₄ q hq).1.2, fun q hq => (h₄ q hq).2⟩
  · intro p
    refine ⟨⟨⟨⟨⟨p.length_pos, fun m => ?_⟩, fun m => ?_⟩, ?_⟩, p.busy⟩,
      fun q hq => ⟨⟨p.start q hq, p.finish q hq⟩, p.covers q hq⟩⟩
    · by_cases hm : (c.task m).threshold ≤ (c.task i).level ∧
        ((c.task i).level < (c.task m).level ∨
          (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank)
      · exact Or.inr (p.blockCost m hm)
      · exact Or.inl hm
    · by_cases hm : (c.task i).level < (c.task m).threshold ∧
        ((c.task i).level < (c.task m).level ∨
          (c.task i).level = (c.task m).level ∧ (c.task i).rank < (c.task m).rank)
      · exact Or.inr (p.blockSection m hm)
      · exact Or.inl hm
    · cases hc : c.inherit
      · exact Or.inl rfl
      · exact Or.inr (p.inherit hc)

/-! ## A start the easier core allows -/

/-- From `s`, step down to `op s` while that is smaller. Where `op s ≤ s` and
`op` is monotone, this ends at a fixed point of `op` no later than `s`
(`descend_spec`): Knaster and Tarski's least fixed point, searched from above. -/
def descend (op : Nat → Nat) (s : Nat) : Nat :=
  if op s < s then descend op (op s) else s
termination_by s

theorem descend_spec {op : Nat → Nat} (hm : ∀ a b, a ≤ b → op a ≤ op b) :
    ∀ s, op s ≤ s → op (descend op s) = descend op s ∧ descend op s ≤ s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    rw [descend]
    split
    · next hlt =>
      obtain ⟨h₁, h₂⟩ := ih (op s) hlt (hm _ _ hs)
      exact ⟨h₁, Nat.le_trans h₂ (Nat.le_of_lt hlt)⟩
    · next hge => exact ⟨Nat.le_antisymm hs (Nat.not_lt.mp hge), Nat.le_refl _⟩

theorem startOp_mono (c : Core n) (i : Fin n) (X : Fin n → Nat) (B q : Nat) :
    ∀ a b, a ≤ b → startOp c i X B q a ≤ startOp c i X B q b := by
  intro a b hab
  unfold startOp
  exact Nat.add_le_add_left (sumOver_mono_fn _ fun m _ => demand_mono m (by omega)) _

/-- A task that preempts a started job of `i` may also start before it. -/
theorem before_of_preempts (c : Core n) {i m : Fin n} (h : preempts c i m = true) :
    before c i m = true := by
  unfold preempts at h
  unfold before
  have := c.threshold_le i
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Or.inl (by omega)⟩

/-- The start the easier core gives job `q`: the fixed point of its start
inequality reached down from the start found under the harder one. -/
def easierStart (c' : Core n) (i : Fin n) (X' : Fin n → Nat) (B q s : Nat) : Nat :=
  descend (startOp c' i X' B q) s

/-- **One job under an easier core**: the start it gives passes, no later than
the one found, and the job still ends by the same time.

The end needs the start to move, not only the costs to fall: with the same
start, a longer period can put a release of a preempting task inside the
window (`same_start_not_sustainable`). The start moves to a fixed point of its
own inequality, and every preempting task is one that may also start before
the job, so what it gains in the window it gave up before the start. -/
theorem job_easier {c c' : Core n} (h : Core.Easier c' c) {i : Fin n} {X X' : Fin n → Nat}
    (hX : ∀ m, X' m ≤ X m) {B q s f : Nat} (hs : startOp c i X B q s ≤ s)
    (hf : finishOp c i s f ≤ f) :
    startOp c' i X' B q (easierStart c' i X' B q s) ≤ easierStart c' i X' B q s ∧
    easierStart c' i X' B q s ≤ s ∧ finishOp c' i (easierStart c' i X' B q s) f ≤ f := by
  have hop : startOp c' i X' B q s ≤ s := by
    refine Nat.le_trans ?_ hs
    unfold startOp
    rw [show before c' i = before c i from funext (h.before_eq i)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (total_mono hX) _)
      (Nat.mul_le_mul_left _ (h.task i).cost)) (sumOver_mono_fn _ fun m _ => h.demand_le m _)
  obtain ⟨hfix, hle⟩ := descend_spec (startOp_mono c' i X' B q) s hop
  unfold easierStart
  refine ⟨Nat.le_of_eq hfix, hle, ?_⟩
  generalize descend (startOp c' i X' B q) s = s' at hfix hle
  -- name the pieces
  have hpb := fun m => before_of_preempts c (i := i) (m := m)
  unfold startOp at hfix hs
  unfold finishOp at hf ⊢
  rw [show preempts c' i = preempts c i from funext (h.preempts_eq i)]
  rw [show before c' i = before c i from funext (h.before_eq i)] at hfix
  rw [sumOver_split hpb] at hfix hs
  have hC := (h.task i).cost
  have hXt := total_mono hX
  have hq : q * (c'.task i).cost ≤ q * (c.task i).cost := Nat.mul_le_mul_left _ hC
  have hrest : sumOver n (fun m => before c i m && !preempts c i m) (fun m => demand c' m (s' + 1)) ≤
      sumOver n (fun m => before c i m && !preempts c i m) (fun m => demand c m (s + 1)) :=
    sumOver_mono_fn _ fun m _ => Nat.le_trans (h.demand_le m _) (demand_mono m (by omega))
  have hpf : sumOver n (preempts c i) (fun m => demand c' m f) ≤
      sumOver n (preempts c i) (fun m => demand c m f) :=
    sumOver_mono_fn _ fun m _ => h.demand_le m _
  have hgap := sumOver_le_sub_add (preempts c i) (fun m => demand c m f) (fun m => demand c m (s + 1))
  by_cases hsf : s' + 1 ≤ f
  · have heq := sumOver_sub_add (K := preempts c i) (a := fun m => demand c' m f)
      (b := fun m => demand c' m (s' + 1)) fun m _ => demand_mono m hsf
    omega
  · have hz : sumOver n (preempts c i) (fun m => demand c' m f - demand c' m (s' + 1)) = 0 :=
      sumOver_zero _ fun m _ => Nat.sub_eq_zero_of_le (demand_mono m (by omega))
    omega

/-- **The numbers the easier core is checked with**: the same blocking, busy
period and ends, and each start moved to the fixed point of its inequality
under the easier core (`easierStart`). -/
def easierFound (c' : Core n) (i : Fin n) (X' : Fin n → Nat) (w : Found) : Found where
  blocking := w.blocking
  length := w.length
  ends := w.ends
  starts := List.map (fun q => easierStart c' i X' w.blocking q (w.starts.getD q 0))
    (List.range (eta (c'.task i).period (c'.task i).jitter w.length))

@[simp] theorem easierFound_blocking (c' : Core n) (i : Fin n) (X' : Fin n → Nat) (w : Found) :
    (easierFound c' i X' w).blocking = w.blocking := rfl
@[simp] theorem easierFound_length (c' : Core n) (i : Fin n) (X' : Fin n → Nat) (w : Found) :
    (easierFound c' i X' w).length = w.length := rfl
@[simp] theorem easierFound_ends (c' : Core n) (i : Fin n) (X' : Fin n → Nat) (w : Found) :
    (easierFound c' i X' w).ends = w.ends := rfl

theorem easierFound_start {c' : Core n} {i : Fin n} {X' : Fin n → Nat} {w : Found} {q : Nat}
    (hq : q < eta (c'.task i).period (c'.task i).jitter w.length) :
    (easierFound c' i X' w).starts.getD q 0 = easierStart c' i X' w.blocking q (w.starts.getD q 0) := by
  simp [easierFound, List.getElem?_map, List.getElem?_range hq]

/-- A bound from the nominal release bounds the actual one. -/
theorem covers_actual_of_nominal {t : Task} {R q f : Nat} (h : covers .nominal t R q f) :
    covers .actual t R q f := by
  unfold covers at *
  omega

theorem covers_easier {o : Origin} {t t' : Task} (ht : Task.Easier t' t) {R q f : Nat}
    (h : covers o t R q f) : covers o t' R q f := by
  have hp : q * t.period ≤ q * t'.period := Nat.mul_le_mul_left _ ht.period
  have hj := ht.jitter
  cases o <;> unfold covers at * <;> omega

/-- The origin `o'` is `o`, or `o` is the nominal release, which bounds both. -/
def Origin.Weaker (o' o : Origin) : Prop := o' = o ∨ o = .nominal

theorem covers_weaker {o o' : Origin} (ho : o'.Weaker o) {t : Task} {R q f : Nat}
    (h : covers o t R q f) : covers o' t R q f := by
  rcases ho with rfl | rfl
  · exact h
  · cases o'
    · exact h
    · exact covers_actual_of_nominal h

/-- **The test is sustainable** (weakly, in Cerqueira, Nelissen and
Brandenburg's sense, ECRTS 2018): numbers that pass under core `c` and count
`X` give numbers that pass under an easier core and a count no larger, for the
same bound `R`. They are `easierFound`: the same busy period, blocking and
ends, with the starts re-solved. -/
theorem solves_easier {c c' : Core n} (h : Core.Easier c' c) {i : Fin n} {X X' : Fin n → Nat}
    (hX : ∀ m, X' m ≤ X m) {w : Found} {o o' : Origin} (ho : o'.Weaker o) {R : Nat}
    (hs : solves c i X w o R = true) : solves c' i X' (easierFound c' i X' w) o' R = true := by
  rw [solves_iff_pass] at hs ⊢
  have ht := h.task i
  refine ⟨hs.length_pos, fun m hm => ?_, fun m hm => ?_, fun hc => ?_, ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [(h.task m).threshold, ht.level, (h.task m).level, ht.rank, (h.task m).rank] at hm
    exact Nat.le_trans (h.task m).cost (hs.blockCost m hm)
  · rw [(h.task m).threshold, ht.level, (h.task m).level, ht.rank, (h.task m).rank] at hm
    rw [ht.level]
    exact Nat.le_trans (h.critical m _) (hs.blockSection m hm)
  · rw [h.inherit] at hc
    refine Nat.le_trans ?_ (hs.inherit hc)
    rw [show behindTask c' i = behindTask c i from funext (h.behindTask_eq i)]
    exact sumOver_mono_fn _ fun m _ => h.share_le i m
  · refine Nat.le_trans ?_ hs.busy
    show w.blocking + total X' + _ ≤ _
    rw [show competes c' i = competes c i from funext (h.competes_eq i)]
    exact Nat.add_le_add (Nat.add_le_add_left (total_mono hX) _)
      (sumOver_mono_fn _ fun m _ => h.demand_le m _)
  all_goals
    simp only [easierFound_length, easierFound_blocking, easierFound_ends] at hq ⊢
    have hq' : q < eta (c.task i).period (c.task i).jitter w.length :=
      Nat.lt_of_lt_of_le hq (h.eta_le i _)
    have J := job_easier h hX (hs.start q hq') (hs.finish q hq')
  · rw [easierFound_start (X' := X') hq]
    exact J.1
  · rw [easierFound_start (X' := X') hq]
    exact J.2.2
  · exact covers_weaker ho (covers_easier ht (hs.covers q hq'))

/-! ## Lists that match element by element -/

/-- Two lists of the same length whose elements are related in order. -/
inductive Pw {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Pw r [] []
  | cons {a b as bs} : r a b → Pw r as bs → Pw r (a :: as) (b :: bs)

namespace Pw

variable {α β γ δ : Type} {r : α → β → Prop}

theorem isEmpty_eq {l' : List α} {l : List β} (h : Pw r l' l) : l'.isEmpty = l.isEmpty := by
  cases h <;> rfl

theorem filter {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) {l' : List α}
    {l : List β} (h : Pw r l' l) : Pw r (l'.filter p) (l.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hpq _ _ hab]
    split
    · exact .cons hab ih
    · exact ih

theorem map {s : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r a b → s (f a) (g b))
    {l' : List α} {l : List β} (h : Pw r l' l) : Pw s (l'.map f) (l.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

theorem append {s : γ → δ → Prop} {a' b' : List γ} {a b : List δ} (h₁ : Pw s a' a) (h₂ : Pw s b' b) :
    Pw s (a' ++ b') (a ++ b) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

theorem flatMap {s : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (hfg : ∀ a b, r a b → Pw s (f a) (g b)) {l' : List α} {l : List β} (h : Pw r l' l) :
    Pw s (l'.flatMap f) (l.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact append (hfg _ _ hab) ih

theorem all_of {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → q b = true → p a = true)
    {l' : List α} {l : List β} (h : Pw r l' l) (hq : l.all q = true) : l'.all p = true := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hq ⊢
    exact ⟨hpq _ _ hab hq.1, ih hq.2⟩

theorem all_eq {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b)
    {l' : List α} {l : List β} (h : Pw r l' l) : l'.all p = l.all q := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.all_cons, hpq _ _ hab, ih]

theorem any_eq {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b)
    {l' : List α} {l : List β} (h : Pw r l' l) : l'.any p = l.any q := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.any_cons, hpq _ _ hab, ih]

end Pw

theorem foldl_max_mono {l' l : List Nat} (h : Pw (· ≤ ·) l' l) :
    ∀ {x' x : Nat}, x' ≤ x → l'.foldl max x' ≤ l.foldl max x := by
  induction h with
  | nil => exact fun hx => hx
  | cons hab _ ih =>
    intro x' x hx
    simp only [List.foldl_cons]
    exact ih (by simp only [Nat.max_def]; split <;> split <;> omega)

/-! ## The order on what a core states -/

/-- **A flag at least as easy**: the same, or stated false. Every flag of
`CoreFacts` names something that makes a core harder to judge (a budget, a
wait, a burst, a lock, a tail, a nested section), so stating it absent is the
easiest it can be. -/
def FlagEasier (a' a : Option Bool) : Prop := a' = a ∨ a' = some false

/-- **A section at least as easy**: stated under both, and no longer. An
unstated section is not easier than a stated one, and the reverse is not
asked: see `stating_a_section_is_not_easier`. -/
def SectionEasier : Option Nat → Option Nat → Prop
  | some y, some x => y ≤ x
  | none, none => True
  | _, _ => False

/-- **Lock `L'` at least as easy as `L`**: the same protocol, ceiling and
takers in the same order, each section at least as easy. -/
structure LockFacts.Easier (L' L : LockFacts n) : Prop where
  protocol : L'.protocol = L.protocol
  ceiling : L'.ceiling = L.ceiling
  takers : Pw (fun a' a => a'.1 = a.1 ∧ SectionEasier a'.2 a.2) L'.takers L.takers

/-- **What core `f'` states is at least as easy as what `f` states** (the
order on facts): each task at least as easy (`Task.Easier`), each flag stated
false or kept, tasks that share a queue under `f'` share one under `f` too and
a stated queue map stays stated, and each lock at least as easy. -/
structure CoreFacts.Easier (f' f : CoreFacts n) : Prop where
  task : ∀ m, Task.Easier (f'.task m) (f.task m)
  budgeted : ∀ m, FlagEasier (f'.budgeted m) (f.budgeted m)
  suspends : ∀ m, FlagEasier (f'.suspends m) (f.suspends m)
  waits : ∀ m, FlagEasier (f'.waits m) (f.waits m)
  bursts : ∀ m, FlagEasier (f'.bursts m) (f.bursts m)
  locks : FlagEasier f'.locks f.locks
  tail : FlagEasier f'.tail f.tail
  nested : FlagEasier f'.nested f.nested
  slotRefines : ∀ p q, f'.slotFn p = f'.slotFn q → f.slotFn p = f.slotFn q
  slotStated : f.slot.isSome = true → f'.slot.isSome = true
  lockFacts : Pw LockFacts.Easier f'.lockFacts f.lockFacts

theorem CoreFacts.Easier.refl (f : CoreFacts n) : f.Easier f where
  task m := Task.Easier.refl _
  budgeted _ := .inl rfl
  suspends _ := .inl rfl
  waits _ := .inl rfl
  bursts _ := .inl rfl
  locks := .inl rfl
  tail := .inl rfl
  nested := .inl rfl
  slotRefines _ _ h := h
  slotStated h := h
  lockFacts := by
    suffices ∀ l : List (LockFacts n), Pw LockFacts.Easier l l from this _
    intro l
    induction l with
    | nil => exact .nil
    | cons L ls ih =>
      refine .cons ⟨rfl, rfl, ?_⟩ ih
      suffices ∀ t : List (Fin n × Option Nat), Pw (fun a' a => a'.1 = a.1 ∧ SectionEasier a'.2 a.2) t t
        from this _
      intro t
      induction t with
      | nil => exact .nil
      | cons a as ih' =>
        refine .cons ⟨rfl, ?_⟩ ih'
        rcases a with ⟨_, _ | _⟩ <;> simp [SectionEasier]

theorem FlagEasier.some_false {a' a : Option Bool} (h : FlagEasier a' a) (ha : a = some false) :
    a' = some false := by
  rcases h with rfl | h <;> assumption

section Facts

variable {f f' : CoreFacts n} (hf : f'.Easier f)
include hf

theorem CoreFacts.Easier.level (m : Fin n) : (f'.task m).level = (f.task m).level :=
  (hf.task m).level

theorem CoreFacts.Easier.shares_eq (i : Fin n) : Check.shares f'.task i = Check.shares f.task i := by
  simp only [Check.shares, hf.level]

theorem CoreFacts.Easier.noneOn {p' p : Fin n → Option Bool} (hp : ∀ m, FlagEasier (p' m) (p m))
    {l : Nat} (h : Check.noneOn f.task p l = true) : Check.noneOn f'.task p' l = true := by
  simp only [Check.noneOn, decide_eq_true_eq] at h ⊢
  intro m hm
  rw [hf.level] at hm
  rcases h m hm with h₁ | h₁
  · exact .inl ((hp m).some_false h₁)
  · exact .inr (by rw [hf.shares_eq]; exact h₁)

theorem CoreFacts.Easier.sharedSlotOn {l : Nat} (h : Check.sharedSlotOn f' l = true) :
    Check.sharedSlotOn f l = true := by
  simp only [Check.sharedSlotOn, decide_eq_true_eq] at h ⊢
  obtain ⟨p, q, hpq, hp, hq, hs⟩ := h
  exact ⟨p, q, hpq, by rw [← hf.level]; exact hp, by rw [← hf.level]; exact hq, hf.slotRefines p q hs⟩

theorem CoreFacts.Easier.calm {l : Nat} (h : Check.calm f l = true) : Check.calm f' l = true := by
  simp only [Check.calm, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨hf.noneOn hf.waits h.1, ?_⟩
  cases hs : Check.sharedSlotOn f' l
  · rfl
  · have := hf.sharedSlotOn hs
    rw [h.2] at this
    exact absurd this (by decide)

theorem CoreFacts.Easier.orderly {l : Nat} (h : Check.orderly f l = true) : Check.orderly f' l = true := by
  simp only [Check.orderly, Bool.and_eq_true] at h ⊢
  exact ⟨hf.noneOn hf.bursts h.1, hf.calm h.2⟩

theorem CoreFacts.Easier.slotsValid (h : Check.slotsValid f = true) : Check.slotsValid f' = true := by
  simp only [Check.slotsValid, decide_eq_true_eq] at h ⊢
  intro p q hpq
  obtain ⟨h₁, h₂⟩ := h p q (hf.slotRefines p q hpq)
  exact ⟨by rw [hf.level, hf.level]; exact h₁,
    by rw [(hf.task p).rank, (hf.task q).rank]; exact h₂⟩

theorem CoreFacts.Easier.maybeBursts {m : Fin n} (h : Check.maybeBursts f' m = true) :
    Check.maybeBursts f m = true := by
  simp only [Check.maybeBursts, bne_iff_ne, ne_eq] at h ⊢
  intro hm
  exact h ((hf.bursts m).some_false hm)

end Facts

/-! ## Locks -/

section Locks

variable {f f' : CoreFacts n} (hf : f'.Easier f)

theorem LockFacts.Easier.oneLevel (hf : f'.Easier f) {L' L : LockFacts n} (hL : L'.Easier L) :
    L'.oneLevel f'.task = L.oneLevel f.task := by
  unfold LockFacts.oneLevel
  rcases hL with ⟨_, _, ht⟩
  revert ht
  generalize L'.takers = t'
  generalize L.takers = t
  intro ht
  cases ht with
  | nil => rfl
  | cons hab hrest =>
    rename_i a' a _ _
    have hall := Pw.all_eq (p := fun x : Fin n × Option Nat => decide ((f'.task x.1).level = (f'.task a'.1).level))
      (q := fun x : Fin n × Option Nat => decide ((f.task x.1).level = (f.task a.1).level))
      (fun (x y : Fin n × Option Nat) (hxy : x.1 = y.1 ∧ SectionEasier x.2 y.2) => by
        simp only [hxy.1, hab.1, hf.level])
      (Pw.cons (r := fun (a' a : Fin n × Option Nat) => a'.1 = a.1 ∧ SectionEasier a'.2 a.2) hab hrest)
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hall]
    simp only [hab.1, hf.level]

theorem LockFacts.Easier.ceilingIn (hf : f'.Easier f) {L' L : LockFacts n} (hL : L'.Easier L) :
    L'.ceilingIn f'.task = L.ceilingIn f.task := by
  unfold LockFacts.ceilingIn
  rw [hL.protocol, hL.oneLevel hf, hL.ceiling]

theorem CoreFacts.Easier.allPlainOneLevel (hf : f'.Easier f) (h : Check.allPlainOneLevel f = true) :
    Check.allPlainOneLevel f' = true := by
  unfold Check.allPlainOneLevel at h ⊢
  refine Pw.all_of (fun L' L hL hq => ?_) hf.lockFacts h
  rw [hL.protocol, hL.oneLevel hf]
  exact hq

theorem CoreFacts.Easier.nestedOk (hf : f'.Easier f)
    (h : f.nested = some false ∨ f.nested = some true ∧ Check.allPlainOneLevel f = true) :
    f'.nested = some false ∨ f'.nested = some true ∧ Check.allPlainOneLevel f' = true := by
  rcases hf.nested with he | he
  · rw [he]
    rcases h with h | ⟨h, hp⟩
    · exact .inl h
    · exact .inr ⟨h, hf.allPlainOneLevel hp⟩
  · exact .inl he

include hf

theorem CoreFacts.Easier.locksOk (h : Check.locksOk f = true) : Check.locksOk f' = true := by
  simp only [Check.locksOk, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · exact .inl (hf.locks.some_false h)
  · rcases hf.locks with hl | hl
    · right
      simp only [Check.locksJudged, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
      refine ⟨⟨⟨by rw [hl]; exact h₁, by rw [hf.lockFacts.isEmpty_eq]; exact h₂⟩,
        by simpa using hf.nestedOk (by simpa using h₃)⟩, ?_⟩
      refine Pw.all_of (fun L' L hL hq => ?_) hf.lockFacts h₄
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hq ⊢
      obtain ⟨hp, hq⟩ := hq
      refine ⟨by rw [hL.protocol, hL.oneLevel hf]; exact hp, ?_⟩
      intro x hx
      -- each taker of `L'` is matched by one of `L`
      have hall := Pw.all_of (p := fun p : Fin n × Option Nat =>
          p.2.isSome && decide (L'.ceilingIn f'.task ≤ (f'.task p.1).level))
        (q := fun p : Fin n × Option Nat =>
          p.2.isSome && decide (L.ceilingIn f.task ≤ (f.task p.1).level))
        (fun a' a hr hb => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
          refine ⟨?_, by rw [hL.ceilingIn hf, hr.1, hf.level]; exact hb.2⟩
          rcases hr with ⟨_, hs⟩
          revert hs hb
          cases a'.2 <;> cases a.2 <;> simp [SectionEasier])
        hL.takers (List.all_eq_true.mpr fun y hy => by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hq y hy)
      simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hall x hx
    · exact .inl hl

theorem CoreFacts.Easier.inheritOf : Check.inheritOf f' = Check.inheritOf f := by
  unfold Check.inheritOf
  exact Pw.any_eq (fun L' L hL => by rw [hL.protocol]) hf.lockFacts

theorem CoreFacts.Easier.criticalOf (m : Fin n) (l : Nat) : Check.criticalOf f' m l ≤ Check.criticalOf f m l := by
  unfold Check.criticalOf
  refine foldl_max_mono ?_ (Nat.le_refl 0)
  refine Pw.flatMap (r := LockFacts.Easier) (fun L' L hL => ?_)
    (Pw.filter (fun L' L hL => by rw [hL.ceilingIn hf]) hf.lockFacts)
  refine Pw.map (fun a' a hr => ?_) (Pw.filter (fun a' a hr => by rw [hr.1]) hL.takers)
  rcases hr with ⟨_, hs⟩
  revert hs
  cases a'.2 <;> cases a.2 <;> simp [SectionEasier]

/-! ## The answer -/

omit hf in
theorem excluded_eq_none {g : CoreFacts n} {i : Fin n} :
    Check.excluded g i = none ↔ (∀ m, g.budgeted m = some false) ∧ (∀ m, g.suspends m = some false) ∧
      Check.locksOk g = true ∧ g.tail = some false ∧ ¬ (g.slot = none ∧ Check.shares g.task i = true) ∧
      Check.slotsValid g = true ∧ Check.noneOn g.task g.bursts (g.task i).level = true := by
  unfold Check.excluded
  repeat' split
  all_goals
    constructor
    · intro hh
      simp_all
    · intro hh
      simp_all

omit hf in
theorem excludedAll_eq_none {g : CoreFacts n} {i : Fin n} :
    Check.excludedAll g i = none ↔ (∀ m, g.budgeted m = some false) ∧ (∀ m, g.suspends m = some false) ∧
      Check.locksOk g = true ∧ g.tail = some false ∧ ¬ (g.slot = none ∧ Check.shares g.task i = true) ∧
      Check.slotsValid g = true := by
  unfold Check.excludedAll
  repeat' split
  all_goals
    constructor
    · intro hh
      simp_all
    · intro hh
      simp_all

/-- The part both exclusions share. -/
theorem CoreFacts.Easier.common {i : Fin n}
    (h : (∀ m, f.budgeted m = some false) ∧ (∀ m, f.suspends m = some false) ∧
      Check.locksOk f = true ∧ f.tail = some false ∧ ¬ (f.slot = none ∧ Check.shares f.task i = true) ∧
      Check.slotsValid f = true) :
    (∀ m, f'.budgeted m = some false) ∧ (∀ m, f'.suspends m = some false) ∧
      Check.locksOk f' = true ∧ f'.tail = some false ∧ ¬ (f'.slot = none ∧ Check.shares f'.task i = true) ∧
      Check.slotsValid f' = true := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨fun m => (hf.budgeted m).some_false (h₁ m), fun m => (hf.suspends m).some_false (h₂ m),
    hf.locksOk h₃, hf.tail.some_false h₄, fun ⟨hs, hsh⟩ => h₅ ⟨?_, by rw [← hf.shares_eq]; exact hsh⟩,
    hf.slotsValid h₆⟩
  cases hfs : f.slot
  · rfl
  · have := hf.slotStated (by rw [hfs]; rfl)
    simp [hs] at this

theorem CoreFacts.Easier.excluded {i : Fin n} (h : Check.excluded f i = none) : Check.excluded f' i = none := by
  rw [excluded_eq_none] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  have := hf.common ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2,
    by rw [hf.level]; exact hf.noneOn hf.bursts h₇⟩

theorem CoreFacts.Easier.excludedAll {i : Fin n} (h : Check.excludedAll f i = none) :
    Check.excludedAll f' i = none := by
  rw [excludedAll_eq_none] at h ⊢
  exact hf.common h

theorem CoreFacts.Easier.core? {c : Core n} (hc : f.core? = some c) :
    ∃ c', f'.core? = some c' ∧ Core.Easier c' c ∧ c'.task = f'.task ∧ c.task = f.task := by
  unfold CoreFacts.core? at hc ⊢
  split at hc
  · next hh =>
    cases hc
    have hh' : (∀ m, 0 < (f'.task m).period) ∧ ∀ m, (f'.task m).threshold ≤ (f'.task m).level :=
      ⟨fun m => Nat.lt_of_lt_of_le (hh.1 m) (hf.task m).period,
        fun m => by rw [(hf.task m).threshold, hf.level]; exact hh.2 m⟩
    exact ⟨⟨f'.task, hh'.1, hh'.2, Check.criticalOf f', Check.inheritOf f'⟩, by simp [hh'],
      ⟨hf.task, hf.criticalOf, hf.inheritOf⟩, rfl, rfl⟩
  · cases hc

end Locks

/-! ## The counts of what starts behind a job -/

section Counts

variable {f f' : CoreFacts n} (hf : f'.Easier f) {c c' : Core n} (hc : Core.Easier c' c)
  (ht' : c'.task = f'.task) (ht : c.task = f.task)
include hf hc ht' ht

theorem behindCount_easier (i : Fin n) (L : Nat) (m : Fin n) :
    behindCount f' c' i L m ≤ behindCount f c i L m := by
  unfold behindCount
  rw [ht', ht, hf.level]
  cases ho : orderly f (f.task i).level
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · exact hc.passCountMin_le i L m
  · simp only [hf.orderly ho, ↓reduceIte, Nat.le_refl]

theorem burstCount_easier (i : Fin n) (L : Nat) (m : Fin n) :
    burstCount f' c' i L m ≤ burstCount f c i L m := by
  unfold burstCount
  rw [ht', ht, hf.level]
  cases hk : calm f (f.task i).level
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · exact hc.passCountMin_le i L m
  · simp only [hf.calm hk, ↓reduceIte, Nat.le_refl]

/-- Where the easier facts state that no callback of `i`'s level bursts, the
count `answer` uses is no larger than the one the harder facts' burst check
used. -/
theorem behindCount_le_burstCount {i : Fin n}
    (hb : noneOn f'.task f'.bursts (f'.task i).level = true) (L : Nat) (m : Fin n) :
    behindCount f' c' i L m ≤ burstCount f c i L m := by
  unfold behindCount burstCount
  rw [ht', ht, hf.level]
  rw [hf.level] at hb
  cases hk : calm f (f.task i).level
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · exact hc.passCountMin_le i L m
  · have : orderly f' (f.task i).level = true := by
      simp only [orderly, Bool.and_eq_true]
      exact ⟨hb, hf.calm hk⟩
    simp only [this, ↓reduceIte, Nat.le_refl]

end Counts

/-! ## The answers are monotone in the facts -/

/-- **The numbers `answer` is given under easier facts**: those found under the
harder ones, with each start re-solved for the easier core (`easierFound`). -/
def easierWitness (f' : CoreFacts n) (i : Fin n) (w : Found) : Found :=
  match f'.core? with
  | some c' => easierFound c' i (behindCount f' c' i w.length) w
  | none => w

/-- **Fact monotonicity of `answer`** (sustainability of the check): a claim
`answer` accepts under facts `f` it accepts under any facts at least as easy,
for the same bound `R`, from the same release or, where the claim was from the
nominal one, from the actual one too. So a refusal under the easier facts is a
refusal under the harder ones: removing a fact, or making one harder, never
turns a refusal into a bound. -/
theorem answer_easier {f f' : CoreFacts n} (hf : f'.Easier f) {i : Fin n} {w : Found}
    {o o' : Origin} (ho : o'.Weaker o) {R : Nat} (h : answer f i w o R = .bounded) :
    answer f' i (easierWitness f' i w) o' R = .bounded := by
  unfold answer at h ⊢
  cases he : excluded f i with
  | some why => rw [he] at h; cases h
  | none =>
    rw [he] at h
    cases hc : f.core? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      have hs : solves c i (behindCount f c i w.length) w o R = true := by
        dsimp only at h
        split at h
        · assumption
        · cases h
      obtain ⟨c', hc', hce, ht', ht⟩ := hf.core? hc
      rw [hf.excluded he, hc']
      dsimp only
      simp only [easierWitness, hc', easierFound_length,
        solves_easier hce (behindCount_easier hf hce ht' ht i _) ho hs, ↓reduceIte]

/-- **The numbers `answerAll` is given under easier facts**, for every task at
once: each task's found numbers with its starts re-solved for the easier core,
under the count the easier facts check it with. -/
def easierWitnessAll (f' : CoreFacts n) (w : Fin n → Found) (m : Fin n) : Found :=
  match f'.core? with
  | some c' => easierFound c' m
      (if noneOn f'.task f'.bursts (f'.task m).level then behindCount f' c' m (w m).length
        else burstCount f' c' m (w m).length) (w m)
  | none => w m

theorem burstLevelPasses_iff {c : Core n} {f : CoreFacts n} {w : Fin n → Found}
    {R : Fin n → Nat} {l : Nat} :
    burstLevelPasses c f w R l = true ↔ ∀ m, (c.task m).level = l →
      solves c m (burstCount f c m (w m).length) (w m) .nominal (R m) = true ∧
      (maybeBursts f m = true → R m < (c.task m).period) := by
  simp only [burstLevelPasses, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h m hm
    rcases h m with h | h
    · exact absurd hm h
    · exact ⟨h.1, fun hb => by rcases h.2 with h' | h' <;> simp_all⟩
  · intro h m
    by_cases hm : (c.task m).level = l
    · obtain ⟨h₁, h₂⟩ := h m hm
      refine .inr ⟨h₁, ?_⟩
      cases hb : maybeBursts f m
      · exact .inl rfl
      · exact .inr (h₂ hb)
    · exact .inl hm

/-- **Fact monotonicity of `answerAll`**: every claim it accepts under facts
`f` it accepts under facts at least as easy, all of them with one set of
numbers (`easierWitnessAll`). A level the harder facts judged as one with a
burst may be judged under the easier facts as one without; its claims, checked
from the nominal release, then hold from either release. -/
theorem answerAll_easier {f f' : CoreFacts n} (hf : f'.Easier f) {w : Fin n → Found}
    {o o' : Origin} (ho : o'.Weaker o) {R : Fin n → Nat} {i : Fin n}
    (h : answerAll f w o R i = .bounded) : answerAll f' (easierWitnessAll f' w) o' R i = .bounded := by
  unfold answerAll at h ⊢
  cases he : excludedAll f i with
  | some why => rw [he] at h; cases h
  | none =>
    rw [he] at h
    cases hc : f.core? with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨c', hc', hce, ht', ht⟩ := hf.core? hc
      rw [hf.excludedAll he, hc']
      dsimp only
      have hw : ∀ m, easierWitnessAll f' w m = easierFound c' m
          (if noneOn f'.task f'.bursts (f'.task m).level then behindCount f' c' m (w m).length
            else burstCount f' c' m (w m).length) (w m) := by
        intro m
        simp only [easierWitnessAll, hc']
      by_cases hb' : noneOn f'.task f'.bursts (f'.task i).level = true
      · simp only [hb', ↓reduceIte]
        rw [hw i]
        simp only [hb', ↓reduceIte, easierFound_length]
        by_cases hb : noneOn f.task f.bursts (f.task i).level = true
        · simp only [hb, ↓reduceIte] at h
          split at h
          · next hs => simp only [solves_easier hce (behindCount_easier hf hce ht' ht i _) ho hs, ↓reduceIte]
          · cases h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · next hp =>
            have := (burstLevelPasses_iff.mp hp i (by rw [ht])).1
            simp only [solves_easier hce (behindCount_le_burstCount hf hce ht' ht hb' _)
              (o' := o') (.inr rfl) this, ↓reduceIte]
          · cases h
      · have hb : ¬ noneOn f.task f.bursts (f.task i).level = true := fun hb =>
          hb' (by rw [hf.level]; exact hf.noneOn hf.bursts hb)
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        split at h
        · next hp =>
          suffices hP : burstLevelPasses c' f' (easierWitnessAll f' w) R (f'.task i).level = true by
            simp only [hP, ↓reduceIte]
          refine burstLevelPasses_iff.mpr fun m hm => ?_
          rw [ht', hf.level m] at hm
          obtain ⟨hs, hr⟩ := burstLevelPasses_iff.mp hp m (by rw [ht, hm, hf.level])
          have hbm : ¬ noneOn f'.task f'.bursts (f'.task m).level = true := by
            rw [hf.level m, hm]; exact hb'
          refine ⟨?_, fun hmb => ?_⟩
          · rw [hw m]
            simp only [hbm, Bool.false_eq_true, ↓reduceIte, easierFound_length]
            exact solves_easier hce (burstCount_easier hf hce ht' ht m _) (.inl rfl) hs
          · rw [ht']
            exact Nat.lt_of_lt_of_le (hr (hf.maybeBursts hmb))
              (by rw [← ht']; exact (hce.task m).period)
        · cases h

/-! ## What is not sustainable -/

/-- **With the same start, a longer period can make a passing job fail.** Task
0 (cost 2) is preempted by task 1 (cost 1). With task 1's period 2, the job
starts at 2 and ends by 4; with period 3, task 1 releases at 3, inside
`[3, 4)`, which it did not with period 2, so the same start and end fail. The
start has to move (`easierFound`); from 1 the job ends by 4 again. -/
def sameStartCore (T : Nat) (hT : 0 < T) : Core 2 where
  task := fun m => if m = 0 then ⟨1, 0, 1, 2, 10, 0, none⟩ else ⟨0, 0, 0, 1, T, 0, none⟩
  period_pos := fun m => by by_cases hm : m = 0 <;> simp [hm, hT]
  threshold_le := fun m => by by_cases hm : m = 0 <;> simp [hm]

theorem sameStartCore_easier : Core.Easier (sameStartCore 3 (by decide)) (sameStartCore 2 (by decide)) :=
  ⟨fun m => by
    by_cases hm : m = 0
    · simp only [sameStartCore, hm, ↓reduceIte]; exact Task.Easier.refl _
    · simp only [sameStartCore, hm, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, by decide, Nat.le_refl _, rfl⟩,
    fun _ _ => Nat.le_refl _, rfl⟩

theorem same_start_not_sustainable :
    solves (sameStartCore 2 (by decide)) 0 (fun _ => 0) ⟨0, 4, [2], [4]⟩ .nominal 4 = true ∧
    solves (sameStartCore 3 (by decide)) 0 (fun _ => 0) ⟨0, 4, [2], [4]⟩ .nominal 4 = false ∧
    solves (sameStartCore 3 (by decide)) 0 (fun _ => 0) ⟨0, 4, [1], [4]⟩ .nominal 4 = true := by
  decide

/-- **An unstated section is not easier, and not harder either.** Where a core
states that it has no lock (`locks = some false`) but lists one, `criticalOf`
counts an unstated section as 0, so stating it, here as 5, refuses a claim the
unstated one passed: no numbers pass the claim `R = 1` under the stated
section. The order on facts therefore leaves an unstated section unrelated to
a stated one (`SectionEasier`), and a check that ignored the lock list of a
core that states it has no lock would not need to. -/
def sectionFacts (sec : Option Nat) : CoreFacts 2 where
  task := fun m => if m = 0 then ⟨1, 0, 1, 1, 10, 0, none⟩ else ⟨2, 0, 2, 1, 10, 0, none⟩
  budgeted := fun _ => some false
  suspends := fun _ => some false
  waits := fun _ => some false
  bursts := fun _ => some false
  locks := some false
  tail := some false
  slot := some fun m => m.val
  lockFacts := [⟨.ceiling, 0, [(1, sec)]⟩]
  nested := some false

theorem unstated_section_passes :
    answer (sectionFacts none) 0 ⟨0, 1, [0], [1]⟩ .nominal 1 = .bounded := by
  decide

theorem stating_a_section_is_not_easier (w : Found) :
    answer (sectionFacts (some 5)) 0 w .nominal 1 ≠ .bounded := by
  intro h
  unfold answer at h
  have he : excluded (sectionFacts (some 5)) 0 = none := by decide
  rw [he] at h
  cases hc : (sectionFacts (some 5)).core? with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    dsimp only at h
    split at h
    · next hs =>
      have hc' := hc
      unfold CoreFacts.core? at hc'
      split at hc'
      · cases hc'
        have p := solves_iff_pass.mp hs
        have hsec := p.blockSection 1 (by simp [sectionFacts])
        have hcrit : criticalOf (sectionFacts (some 5)) 1 ((sectionFacts (some 5)).task 0).level = 5 := by
          decide
        simp only [hcrit] at hsec
        have hq : 0 < eta 10 0 w.length := by
          have := p.length_pos
          unfold eta
          exact Nat.div_pos (by omega) (by decide)
        have hs₀ := p.start 0 hq
        have hf₀ := p.finish 0 hq
        have hcv := p.covers 0 hq
        simp only [startOp, finishOp, covers] at hs₀ hf₀ hcv
        dsimp only [sectionFacts] at hs₀ hf₀ hcv
        simp at hs₀ hf₀ hcv
        omega
      · cases hc'
    · cases h

/-! ## The theorems apply -/

/-- The two tasks of `sameStartCore`, with every flag stated false. -/
def periodFacts (T : Nat) : CoreFacts 2 where
  task := fun m => if m = 0 then ⟨1, 0, 1, 2, 10, 0, none⟩ else ⟨0, 0, 0, 1, T, 0, none⟩
  budgeted := fun _ => some false
  suspends := fun _ => some false
  waits := fun _ => some false
  bursts := fun _ => some false
  locks := some false
  tail := some false
  slot := some fun m => m.val
  nested := some false

theorem periodFacts_easier : (periodFacts 3).Easier (periodFacts 2) where
  task m := by
    by_cases hm : m = 0
    · simp only [periodFacts, hm, ↓reduceIte]; exact Task.Easier.refl _
    · simp only [periodFacts, hm, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, Nat.le_refl _, by decide, Nat.le_refl _, rfl⟩
  budgeted _ := .inl rfl
  suspends _ := .inl rfl
  waits _ := .inl rfl
  bursts _ := .inl rfl
  locks := .inl rfl
  tail := .inl rfl
  nested := .inl rfl
  slotRefines _ _ h := h
  slotStated h := h
  lockFacts := .nil

/-- **Not vacuous**: a claim both checks accept under period 2, so the
theorems give it under period 3, where the numbers that passed under period 2
do not (`same_start_not_sustainable`). -/
theorem periodFacts_bounded :
    answer (periodFacts 2) 0 ⟨0, 4, [2], [4]⟩ .nominal 4 = .bounded ∧
    answerAll (periodFacts 2) (fun _ => ⟨0, 4, [2], [4]⟩) .nominal (fun _ => 4) 0 = .bounded := by
  decide

example : answer (periodFacts 3) 0 (easierWitness (periodFacts 3) 0 ⟨0, 4, [2], [4]⟩) .actual 4 =
    .bounded :=
  answer_easier periodFacts_easier (.inr rfl) periodFacts_bounded.1

example : answerAll (periodFacts 3) (easierWitnessAll (periodFacts 3) fun _ => ⟨0, 4, [2], [4]⟩)
    .nominal (fun _ => 4) 0 = .bounded :=
  answerAll_easier periodFacts_easier (.inl rfl) periodFacts_bounded.2

end RlmProofs.Check
