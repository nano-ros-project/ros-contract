import RlmProofs.Check.Releases

/-!
# The checks' soundness, naming the core

`answer_sound_cut` and the theorems built on it state `∃ c, c.task = f.task ∧ …`:
some core with the facts' tasks. The core is the facts' own, `f.core?`, whose
critical sections and protocol are `criticalOf f` and `inheritOf f`, but the
statements do not say so. These theorems say it (`f.core? = some c`). Their
proofs are those of the existing theorems, which are left as they are.
`Rta/Supply/AsTask.lean` needs the core named: a run of the core extended
with a handler keeps the rules of that core, so it has to be the one the
check's answer is about (`handler_run_bounded` there).
-/

namespace RlmProofs.Check

open RlmProofs.Rta

variable {n : Nat}

theorem answer_sound_core {f : CoreFacts n} {i : Fin n} {w : Found} {o : Origin} {R : Nat}
    (ha : answer f i w o R = .bounded) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsCut f c r (c.task i).level → ∀ k,
      r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) := by
  unfold answer at ha
  split at ha
  · exact absurd ha (by simp)
  · next hex =>
    split at ha
    · exact absurd ha (by simp)
    · next c hc =>
      split at ha
      · next hs =>
        have htask : c.task = f.task := by
          unfold CoreFacts.core? at hc
          split at hc
          · rw [← Option.some.inj hc]
          · exact absurd hc (by simp)
        obtain ⟨hsol, hR⟩ := solves_iff hs
        unfold excluded at hex
        (repeat' split at hex) <;> first | (cases hex; done) | skip
        next h₁ h₂ h₃ h₄ _ _ h₅ =>
        refine ⟨c, hc, htask, fun r hr k => ?_⟩
        have hrun := hr.rules (Classical.not_not.mp h₁) (Classical.not_not.mp h₂)
          (by simpa using h₃) (Classical.not_not.mp h₄)
        have hnb : noneOn f.task f.bursts (c.task i).level = true := by
          rw [htask]
          simpa using h₅
        cases hor : orderly f (c.task i).level with
        | true =>
          have hX : behindCount f c i w.length = fun _ => 0 := by
            unfold behindCount
            rw [hor]
            rfl
          rw [hX] at hsol
          have ho := fun T => order_of_rank (L := w.length) (T := T) hrun ((hr.in_order _ hor).before T)
          cases o with
          | nominal => exact response_from_nominal_shared hrun (ho _) hsol hR
          | actual => exact response_from_release_shared hrun (ho _) hsol hR
        | false =>
          have hX : behindCount f c i w.length = passCountMin c i w.length := by
            unfold behindCount
            rw [hor]
            rfl
          rw [hX] at hsol
          cases o with
          | nominal =>
            obtain ⟨P⟩ := hr.in_passes _ hnb hor (r.nominal i k + R)
            exact response_from_nominal_passes_min hrun P hsol hR
          | actual =>
            obtain ⟨P⟩ := hr.in_passes _ hnb hor (r.release i k + R)
            exact response_from_release_passes_min hrun P hsol hR
      · exact absurd ha (by simp)


theorem answerAll_sound_core {f : CoreFacts n} {w : Fin n → Found} {o : Origin} {R : Fin n → Nat}
    {i : Fin n} (ha : answerAll f w o R i = .bounded) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsAllCut f c r (c.task i).level → ∀ k,
      r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R i) := by
  unfold answerAll at ha
  split at ha
  · exact absurd ha (by simp)
  · next hex =>
    split at ha
    · exact absurd ha (by simp)
    · next c hc =>
      have htask : c.task = f.task := by
        unfold CoreFacts.core? at hc
        split at hc
        · rw [← Option.some.inj hc]
        · exact absurd hc (by simp)
      split at ha
      · -- no burst on the level: `answer`'s own argument
        next hnb =>
        have hans : answer f i (w i) o (R i) = .bounded := by
          unfold answer
          rw [excluded_of_all hex hnb]
          simp only [hc]
          exact ha
        obtain ⟨c', hcore, ht, hall⟩ := answer_sound_core hans
        exact ⟨c', hcore, ht, fun r hr => hall r hr.toRunsCut⟩
      · next hnb =>
        split at ha
        · next hpass =>
          refine ⟨c, hc, htask, fun r hr k => ?_⟩
          -- the executor's rules, from what `excludedAll` let through
          have hrun : ObeysCut c r (c.task i).level := by
            unfold excludedAll at hex
            (repeat' split at hex) <;> first | (cases hex; done) | skip
            next h₁ h₂ h₃ h₄ _ _ =>
            exact hr.rules (Classical.not_not.mp h₁) (Classical.not_not.mp h₂)
              (by simpa using h₃) (Classical.not_not.mp h₄)
          have hlev : ∀ m, (c.task m).level = (c.task i).level →
              solves c m (burstCount f c m (w m).length) (w m) .nominal (R m) = true ∧
                (maybeBursts f m = true → R m < (c.task m).period) := fun m hm => by
            unfold burstLevelPasses at hpass
            have := List.all_eq_true.mp hpass m (List.mem_finRange m)
            rw [htask] at hm
            simp only [htask, hm, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
            refine ⟨by simpa [htask] using this.1, fun hb => ?_⟩
            rcases this.2 with h | h
            · rw [hb] at h
              exact absurd h (by decide)
            · simpa [htask] using h
          have hbelow : ∀ m, (c.task m).level = (c.task i).level → maybeBursts f m = true →
              R m < (c.task m).period := fun m hm hb => (hlev m hm).2 hb
          have hbl : noneOn f.task f.bursts (c.task i).level = false := by
            rw [htask]
            simpa using hnb
          have hall : r.schedule.completed_by ⟨i, k⟩ (r.nominal i k + R i) := by
            by_cases hwaits : calm f (c.task i).level = true
            · have hcount : ∀ m, (c.task m).level = (c.task i).level →
                  burstCount f c m (w m).length = fun _ => 0 := fun m hm => by
                unfold burstCount
                rw [hm]
                simp [hwaits]
              have hrub := hr.in_bursts (c.task i).level hbl hwaits
              exact Rta.response_from_nominal_bursts hrun hrub
                (B := fun m => (w m).blocking) (L := fun m => (w m).length)
                (s := fun m q => (w m).starts.getD q 0) (f := fun m q => (w m).ends.getD q 0)
                (fun m hm => hcount m hm ▸ (solves_iff (hlev m hm).1).1)
                (fun m hm q hq => (solves_iff (hlev m hm).1).2 q hq)
                hbelow i k rfl
            · have hcount : ∀ m, (c.task m).level = (c.task i).level →
                  burstCount f c m (w m).length = passCountMin c m (w m).length := fun m hm => by
                unfold burstCount
                rw [hm]
                simp [hwaits]
              have hP := hr.in_burst_passes (c.task i).level hbl (by simpa using hwaits)
              exact Rta.response_from_nominal_passes_bursts hrun (fun T => Classical.choice (hP T))
                (B := fun m => (w m).blocking) (L := fun m => (w m).length)
                (s := fun m q => (w m).starts.getD q 0) (f := fun m q => (w m).ends.getD q 0)
                (fun m hm => hcount m hm ▸ (solves_iff (hlev m hm).1).1)
                (fun m hm q hq => (solves_iff (hlev m hm).1).2 q hq)
                hbelow i k rfl
          cases o with
          | nominal => exact hall
          | actual =>
            exact completed_mono
              (Nat.add_le_add_right ((hrun.releases i (Nat.le_refl _)).not_early k) _) hall
        · exact absurd ha (by simp)


theorem answerUpTo_sound_core {f : CoreFacts n} {i : Fin n} {w : Found} {o : Origin} {R p : Nat}
    (ha : answerUpTo f i w o R p = .bounded) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsCut f c r (c.task i).level → ∀ k,
      r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R) ∨
        p ≤ r.schedule.service ⟨i, k⟩ (o.of r i k + R) := by
  unfold answerUpTo at ha
  split at ha
  · exact absurd ha (by simp)
  · next hex =>
    split at ha
    · exact absurd ha (by simp)
    · next c hc =>
      split at ha
      · next hs =>
        have htask : c.task = f.task := by
          unfold CoreFacts.core? at hc
          split at hc
          · rw [← Option.some.inj hc]
          · exact absurd hc (by simp)
        obtain ⟨hsol, hR⟩ := solvesUpTo_iff hs
        unfold excluded at hex
        (repeat' split at hex) <;> first | (cases hex; done) | skip
        next h₁ h₂ h₃ h₄ _ _ h₅ =>
        refine ⟨c, hc, htask, fun r hr k => ?_⟩
        have hrun := hr.rules (Classical.not_not.mp h₁) (Classical.not_not.mp h₂)
          (by simpa using h₃) (Classical.not_not.mp h₄)
        have hnb : noneOn f.task f.bursts (c.task i).level = true := by
          rw [htask]
          simpa using h₅
        cases hor : orderly f (c.task i).level with
        | true =>
          have hX : behindCount f c i w.length = fun _ => 0 := by
            unfold behindCount
            rw [hor]
            rfl
          rw [hX] at hsol
          have ho := fun T => order_of_rank (L := w.length) (T := T) hrun ((hr.in_order _ hor).before T)
          cases o with
          | nominal => exact response_from_nominal_upto hrun (ho _) hsol hR
          | actual => exact response_from_release_upto hrun (ho _) hsol hR
        | false =>
          have hX : behindCount f c i w.length = passCountMin c i w.length := by
            unfold behindCount
            rw [hor]
            rfl
          rw [hX] at hsol
          cases o with
          | nominal =>
            obtain ⟨P⟩ := hr.in_passes _ hnb hor (r.nominal i k + R)
            exact response_from_nominal_upto hrun (order_of_passes_min hrun (Nat.le_refl _) P _) hsol hR
          | actual =>
            obtain ⟨P⟩ := hr.in_passes _ hnb hor (r.release i k + R)
            exact response_from_release_upto hrun (order_of_passes_min hrun (Nat.le_refl _) P _) hsol hR
      · exact absurd ha (by simp)


theorem answerAllUpTo_sound_core {f : CoreFacts n} {w : Fin n → Found} {o : Origin}
    {R : Fin n → Nat} {p : Nat} {i : Fin n} (ha : answerAllUpTo f w o R p i = .bounded) :
    ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧ ∀ r, RunsAllCut f c r (c.task i).level → ∀ k,
      r.schedule.completed_by ⟨i, k⟩ (o.of r i k + R i) ∨
        p ≤ r.schedule.service ⟨i, k⟩ (o.of r i k + R i) := by
  by_cases hnb : noneOn f.task f.bursts (f.task i).level = true
  · rw [answerAllUpTo_of_noneOn hnb] at ha
    obtain ⟨c, hcore, hc, hall⟩ := answerUpTo_sound_core ha
    exact ⟨c, hcore, hc, fun r hr => hall r hr.toRunsCut⟩
  unfold answerAllUpTo at ha
  split at ha
  · exact absurd ha (by simp)
  · next hex =>
    split at ha
    · exact absurd ha (by simp)
    · next c hc =>
      have htask : c.task = f.task := by
        unfold CoreFacts.core? at hc
        split at hc
        · rw [← Option.some.inj hc]
        · exact absurd hc (by simp)
      have hnb' : noneOn f.task f.bursts (f.task i).level = false := by simpa using hnb
      simp only [hnb', Bool.false_eq_true, ↓reduceIte] at ha
      split at ha
      · next hpass =>
        rw [Bool.and_eq_true] at hpass
        obtain ⟨hbd, hsolb⟩ := hpass
        refine ⟨c, hc, htask, fun r hr k => ?_⟩
        have hrun : ObeysCut c r (c.task i).level := by
          unfold excludedAll at hex
          (repeat' split at hex) <;> first | (cases hex; done) | skip
          next h₁ h₂ h₃ h₄ _ _ =>
          exact hr.rules (Classical.not_not.mp h₁) (Classical.not_not.mp h₂)
            (by simpa using h₃) (Classical.not_not.mp h₄)
        have hlev : ∀ m, (c.task m).level = (c.task i).level → maybeBursts f m = true →
            solves c m (burstCount f c m (w m).length) (tailFound c m (w m)) .nominal
              (tailBound c m (w m)) = true ∧ tailBound c m (w m) < (c.task m).period :=
          fun m hm hb => by
            have := List.all_eq_true.mp hbd m (List.mem_finRange m)
            simp only [hm, hb, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
              Bool.and_eq_true, decide_eq_true_eq] at this
            exact this
        have hbelow : ∀ m, (c.task m).level = (c.task i).level → maybeBursts f m = true →
            tailBound c m (w m) < (c.task m).period := fun m hm hb => (hlev m hm hb).2
        have hD : ∀ m, (c.task m).level = (c.task i).level → maybeBursts f m = true →
            ∀ q < eta (c.task m).period (c.task m).jitter (tailFound c m (w m)).length,
              (tailFound c m (w m)).ends.getD q 0 + (c.task m).jitter ≤
                tailBound c m (w m) + q * (c.task m).period :=
          fun m hm hb q hq => (solves_iff (hlev m hm hb).1).2 q hq
        have hbl : noneOn f.task f.bursts (c.task i).level = false := by
          rw [htask]
          simpa using hnb
        by_cases hwaits : calm f (c.task i).level = true
        · have hcount : ∀ m, (c.task m).level = (c.task i).level →
              burstCount f c m (w m).length = fun _ => 0 := fun m hm => by
            unfold burstCount
            rw [hm]
            simp [hwaits]
          obtain ⟨_, ho⟩ := bursters_rank_order hrun (hr.in_bursts (c.task i).level hbl hwaits)
            (B := fun m => (tailFound c m (w m)).blocking) (L := fun m => (tailFound c m (w m)).length)
            (s := fun m q => (tailFound c m (w m)).starts.getD q 0)
            (f := fun m q => (tailFound c m (w m)).ends.getD q 0)
            (fun m hm hb => hcount m hm ▸ (solves_iff (hlev m hm hb).1).1) hD hbelow
          obtain ⟨hsol, hR⟩ := solvesUpTo_iff hsolb
          rw [hcount i rfl] at hsol
          cases o with
          | nominal => exact response_from_nominal_upto hrun (order_of_rank hrun (ho _)) hsol hR
          | actual => exact response_from_release_upto hrun (order_of_rank hrun (ho _)) hsol hR
        · have hcount : ∀ m, (c.task m).level = (c.task i).level →
              burstCount f c m (w m).length = passCountMin c m (w m).length := fun m hm => by
            unfold burstCount
            rw [hm]
            simp [hwaits]
          have hP := hr.in_burst_passes (c.task i).level hbl (by simpa using hwaits)
          obtain ⟨_, hQ⟩ := bursters_passes hrun (fun T => Classical.choice (hP T))
            (B := fun m => (tailFound c m (w m)).blocking) (L := fun m => (tailFound c m (w m)).length)
            (s := fun m q => (tailFound c m (w m)).starts.getD q 0)
            (f := fun m q => (tailFound c m (w m)).ends.getD q 0)
            (fun m hm hb => hcount m hm ▸ (solves_iff (hlev m hm hb).1).1) hD hbelow
          obtain ⟨hsol, hR⟩ := solvesUpTo_iff hsolb
          rw [hcount i rfl] at hsol
          cases o with
          | nominal =>
            exact response_from_nominal_upto hrun
              (order_of_passes_min hrun (Nat.le_refl _) (Classical.choice (hQ _)) _) hsol hR
          | actual =>
            exact response_from_release_upto hrun
              (order_of_passes_min hrun (Nat.le_refl _) (Classical.choice (hQ _)) _) hsol hR
      · exact absurd ha (by simp)


theorem answerAllOwnTail_sound_core {f : CoreFacts n} {tc : Option (Fin n → Nat)}
    {tl : Option (TailLock n)} {w : Fin n → Found} {o : Origin} {R : Fin n → Nat} {i : Fin n}
    (ha : answerAllOwnTail f tc tl w o R i = .bounded) :
    ∃ c : Core n, (effectiveTask f tc).core? = some c ∧ c.task = (effectiveTask f tc).task ∧
      ∀ r, RunsAllCut (effectiveTask f tc) c r (c.task i).level →
        ∀ S : TailSplit f (tc.getD fun _ => 0) r, ∀ k, S.callbackDone ⟨i, k⟩ (o.of r i k + R i) := by
  unfold answerAllOwnTail at ha
  unfold effectiveTask
  revert ha
  generalize f.tail = x
  intro ha
  have plain : answerAll f w o R i = .bounded → ∃ c : Core n, f.core? = some c ∧ c.task = f.task ∧
      ∀ r, RunsAllCut f c r (c.task i).level →
        ∀ S : TailSplit f (tc.getD fun _ => 0) r, ∀ k, S.callbackDone ⟨i, k⟩ (o.of r i k + R i) :=
    fun h => by
      obtain ⟨c, hcore, hc, hall⟩ := answerAll_sound_core h
      exact ⟨c, hcore, hc, fun r hr S k => S.done_of (Or.inl (hall r hr k))⟩
  rcases x with _ | _ | _ <;> rcases tc with _ | t <;> simp only at ha ⊢ <;> try exact plain ha
  split at ha
  · obtain ⟨c, hcore, hc, hall⟩ := answerAllUpTo_sound_core ha
    exact ⟨c, hcore, hc, fun r hr S k => S.done_of (hall r hr k)⟩
  · exact absurd ha (by simp)

/-- **`answerAllOwnTailRel_sound`, naming the core.** -/
theorem answerAllOwnTailRel_sound_core {f : CoreFacts n} {rel : Fin n → Bool}
    {tc : Option (Fin n → Nat)} {tl : Option (TailLock n)} {w : Fin n → Found} {o : Origin}
    {R : Fin n → Nat} {i : Fin n} (ha : answerAllOwnTailRel f rel tc tl w o R i = .bounded) :
    (∀ m, (f.task m).level ≤ (f.task i).level → rel m = true) ∧
    ∃ c : Core n, (effectiveTask f tc).core? = some c ∧ c.task = (effectiveTask f tc).task ∧
      ∀ r, RunsAllCut (effectiveTask f tc) c r (c.task i).level →
        ∀ S : TailSplit f (tc.getD fun _ => 0) r, ∀ k, S.callbackDone ⟨i, k⟩ (o.of r i k + R i) :=
  let ⟨h, hrel⟩ := withReleases_bounded ha
  ⟨hrel, answerAllOwnTail_sound_core h⟩

end RlmProofs.Check
