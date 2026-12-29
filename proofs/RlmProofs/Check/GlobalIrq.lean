import RlmProofs.Check.Global
import RlmProofs.Rta.GlobalIrq

/-!
# The check of a cluster's claims with interrupt sources (#151, format 12)

`answerIrq` is `answerGlobal` with the cluster's interrupt sources charged by
`Rta.Global.claimTestIrq`. A claim that the sources' held charge alone takes
past its bound, its cost and lag events still fitting, is answered
`irq_exceeds`. Format 9 is released and never changes meaning, so this is a
new check: with no sources it answers exactly as `answerGlobal`
([`answerIrq_nil`]). `answer_irq_sound`: a `bounded` answer holds of every
run of the cluster that keeps `Rta.Global.ObeysIrq` with its lag and
sources.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

/-- An answer with interrupt sources: a format-9 answer, or the refusal that
the sources' held charge overruns a claim. -/
inductive IrqAnswer (n : Nat) where
  | answer (a : GlobalAnswer n)
  /-- The claim covers its cost and lag events, not the sources' held charge. -/
  | irq_exceeds (claim : Fin n)
  deriving DecidableEq, Repr

variable {n : Nat}

def firstBadIrq (f : GFacts n) (srcs : List IrqSrc) (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadIrq f srcs claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        if claimTestIrq f.lag f.task f.cpus srcs (claimR claims) k then firstBadIrq f srcs claims ks
        else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
          then .answer (.lag_exceeds k)
        else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
              claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
              heldCharge srcs (claimR claims k) ≤ claimR claims k)
          then .irq_exceeds k
        else .answer (.not_shown k)

def answerIrq (f : GFacts n) (srcs : List IrqSrc) (claims : Fin n → Option Nat) : IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadIrq f srcs claims (List.finRange n)

theorem firstBadIrq_nil (f : GFacts n) (claims : Fin n → Option Nat) :
    ∀ ks, firstBadIrq f [] claims ks = .answer (firstBad f claims ks)
  | [] => rfl
  | k :: ks => by
    simp only [firstBadIrq, firstBad, claimTestIrq_nil]
    cases hc : claims k with
    | none => exact firstBadIrq_nil f claims ks
    | some _ =>
      simp only
      cases hm : missingAbove f claims k with
      | some i => rfl
      | none =>
        simp only
        by_cases ht : claimTestLag f.lag f.task f.cpus (claimR claims) k = true
        · simp only [ht, ↓reduceIte]
          exact firstBadIrq_nil f claims ks
        · simp only [ht, Bool.false_eq_true, ↓reduceIte]
          split <;> simp [heldCharge]

/-- **With no sources the check answers exactly as format 9's.** -/
theorem answerIrq_nil (f : GFacts n) (claims : Fin n → Option Nat) :
    answerIrq f [] claims = .answer (answerGlobal f claims) := by
  unfold answerIrq answerGlobal
  split
  · rfl
  · exact firstBadIrq_nil f claims _

theorem firstBadIrq_ok {f : GFacts n} {srcs : List IrqSrc} {claims : Fin n → Option Nat} :
    ∀ ks, firstBadIrq f srcs claims ks = .answer .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTestIrq f.lag f.task f.cpus srcs (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadIrq] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadIrq_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · next ht =>
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact ⟨hm, ht⟩
          · exact firstBadIrq_ok ks h k' hk' hs
        · split at h
          · cases h
          · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster
that keeps the rules with the cluster's lag and interrupt sources, each job of
a claimed task is done, its actual cost served, within its claim of its
release. -/
theorem answer_irq_sound {f : GFacts n} {srcs : List IrqSrc} {claims : Fin n → Option Nat}
    (ha : answerIrq f srcs claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    (h : ObeysIrq f.lag f.task srcs g) {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerIrq at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadIrq_ok _ ha
    have hc : ClaimsIrq f.lag f.task f.cpus srcs (fun i => (claims i).isSome) (claimR claims) :=
      { cpus := Nat.pos_of_ne_zero hcpu
        test := fun k hk => (hok k (List.mem_finRange _) hk).2
        closed := fun i k hk hp => by
          have hm := (hok k (List.mem_finRange _) hk).1
          unfold missingAbove at hm
          have := List.find?_eq_none.mp hm i (List.mem_finRange _)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at this
          cases hc : claims i with
          | none => exact absurd hp (this (by simp [hc]))
          | some _ => rfl }
    have := global_irq_sound h hc (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
