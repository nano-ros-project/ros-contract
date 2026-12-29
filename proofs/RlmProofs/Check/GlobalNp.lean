import RlmProofs.Check.GlobalIrqMoves
import RlmProofs.Rta.GlobalNp

/-!
# Format 15: format 12 with non-preemptible sections and spin locks (#151, scope note v1.5)

`answerNp` is `answerIrqMoves` with each claim's held charge widened by the
blocking from sections: `H_k + B_k · (E_k + [holds] · H_k)`, where `H_k` is
format 12's held charge, `B_k` the longest non-preemptible section of a task
less urgent than `k` (a spin and its hold included, from the decoder), and
`E_k = lagEvents τ B_k k R_k`. `holds` is true unless the cluster states
`hold_resumes_on_event` (which needs `no_midrun_migration`). Task costs are the
decoder's, each job's spinning included. With every `B_k = 0` the check is
`answerIrqMoves` (`answerNp_nil`). A claim whose blocking overruns it answers
`irq_exceeds`, as the widened held charge does.

`answer_np_sound`: a `bounded` answer holds of every run of the cluster that
keeps the rule with sections (`ObeysNp`, its held escape the job's home CPU)
and the premises of `answer_irq_moves_sound`.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

variable {n : Nat}

/-- A claim's held charge, sections included. -/
def heldOfNp {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der holds : Bool) (B : Fin n → Nat) (claims : Fin n → Option Nat)
    (k : Fin n) : Nat :=
  heldOfD f srcs aff mig der claims k +
    B k * (lagEvents f.task (B k) k (claimR claims k) + if holds then heldOfD f srcs aff mig der claims k else 0)

def firstBadNp (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der holds : Bool) (B : Fin n → Nat)
    (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadNp f srcs aff mig der holds B claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        if claimTestIrqBy f.lag f.task f.cpus srcs (heldOfNp f srcs aff mig der holds B claims) (claimR claims) k then firstBadNp f srcs aff mig der holds B claims ks
        else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
          then .answer (.lag_exceeds k)
        else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
              claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
              heldOfNp f srcs aff mig der holds B claims k ≤ claimR claims k)
          then .irq_exceeds k
        else .answer (.not_shown k)

def answerNp (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der holds : Bool) (B : Fin n → Nat) (claims : Fin n → Option Nat) :
    IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadNp f srcs aff mig der holds B claims (List.finRange n)

theorem firstBadNp_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der holds : Bool) (claims : Fin n → Option Nat) :
    ∀ ks, firstBadNp f srcs aff mig der holds (fun _ => 0) claims ks = firstBadIrqMoves f srcs aff mig der claims ks
  | [] => rfl
  | k :: ks => by
    have e : heldOfNp f srcs aff mig der holds (fun _ => 0) claims = heldOfD f srcs aff mig der claims := by
      funext k; simp [heldOfNp]
    simp only [firstBadNp, firstBadIrqMoves, e, firstBadNp_nil f srcs aff mig der holds claims ks]
    rfl

/-- **With no sections and no spin locks the check is format 12's.** -/
theorem answerNp_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der holds : Bool) (claims : Fin n → Option Nat) :
    answerNp f srcs aff mig der holds (fun _ => 0) claims = answerIrqMoves f srcs aff mig der claims := by
  unfold answerNp answerIrqMoves
  rw [firstBadNp_nil]

theorem firstBadNp_ok {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der holds : Bool} {B : Fin n → Nat}
    {claims : Fin n → Option Nat} :
    ∀ ks, firstBadNp f srcs aff mig der holds B claims ks = .answer .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTestIrqBy f.lag f.task f.cpus srcs (heldOfNp f srcs aff mig der holds B claims) (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadNp] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadNp_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · next ht =>
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact ⟨hm, ht⟩
          · exact firstBadNp_ok ks h k' hk' hs
        · split at h
          · cases h
          · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster that
keeps the rule with sections, its lag, interrupt sources and blocking anchors
(`holds`), a job held only on its home CPU, each source within its affinity,
each job of a claim that states `M` at home on at most `M + 1` CPUs in its
window, and, with `der`, each job's moves following events, each job of a
claimed task is done, its actual cost served, within its claim of its release. -/
theorem answer_np_sound {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der holds : Bool} {B : Fin n → Nat} {claims : Fin n → Option Nat}
    (ha : answerNp f srcs aff mig der holds B claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    {home : Job n → Nat → Option (Fin f.cpus)} {np : Job n → Nat → Bool}
    (h : ObeysNp f.lag f.task srcs g (g.heldOn home) np B holds)
    (haff : AffOk g aff)
    (hv : ∀ k M, mig k = some M → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M)
    (hmv : der = true → ∀ k idx, MovesOnEvents g.toGRun home ⟨k, idx⟩ (g.release k idx) (claimR claims k))
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerNp at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadNp_ok _ ha
    have hc : ClaimsIrqBy f.lag f.task f.cpus srcs (fun k => heldOfD f srcs aff mig der claims k +
        B k * (lagEvents f.task (B k) k (claimR claims k) +
          if holds then heldOfD f srcs aff mig der claims k else 0))
        (fun i => (claims i).isSome) (claimR claims) :=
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
    have hH : ∀ k, (claims k).isSome = true → ∀ idx,
        DoneBefore g.toGRun (fun i => (claims i).isSome) (claimR claims) (g.release k idx + claimR claims k) →
        cnt (g.heldOn home ⟨k, idx⟩) (g.release k idx) (claimR claims k) ≤ heldOfD f srcs aff mig der claims k := by
      intro k hk idx hd
      have hsok := ((ClaimsIrqBy.facts hc hk).1)
      unfold heldOfD heldOf
      have hvis : ∀ M, migOf f mig der claims k = some M →
          Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M := by
        intro M hM
        unfold migOf at hM
        split at hM
        · next hd' =>
          simp only [Bool.and_eq_true] at hd'
          have hder := moves_visits h.toBasic hc.shape (allClaimed_spec hd'.2) hd (hmv hd'.1 k idx)
          cases hmk : mig k with
          | none => rw [hmk] at hM; cases hM; exact hder
          | some M' =>
            rw [hmk] at hM
            cases hM
            show Visits home _ _ _ (min M' (evAll f.task (claimR claims k)))
            rcases Nat.le_total M' (evAll f.task (claimR claims k)) with hle | hle
            · rw [Nat.min_eq_left hle]; exact hv k M' hmk idx
            · rw [Nat.min_eq_right hle]; exact hder
        · exact hv k M hM idx
      cases hm : migOf f mig der claims k with
      | none => exact held_le_np h hsok _ _ _
      | some M => exact held_by_le_np h hsok haff (hvis M hm)
    have := global_np_sound h hc hH (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
