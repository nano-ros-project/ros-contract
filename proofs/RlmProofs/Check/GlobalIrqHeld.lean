import RlmProofs.Check.GlobalIrq
import RlmProofs.Rta.GlobalIrqBy

/-!
# Format 12's claims with a held charge by the CPUs visited (#151, scope note v1.3)

`answerIrqHeld` is `answerIrq` with an optional per-claim migration bound
(`migrations: M`, since v0.3.87) and each source's affinity (`cpus`). A claim
with `M` is charged `Rta.Global.heldChargeBy` for its held instants, the
smaller of today's `heldCharge` and the charge by the at most `M + 1` CPUs its
job is at home on; a claim without one keeps `heldCharge`. With no claim
stating `M` it answers exactly as `answerIrq` ([`answerIrqHeld_none`]).

`answer_irq_held_sound`: a `bounded` answer holds of every run of the cluster
whose held escape is the job's home CPU (`ObeysIrqBy … (g.heldOn home)`),
whose sources keep their affinity (`AffOk`), and in which each job of a claim
that states `M` is at home on at most `M + 1` CPUs in its window (`Visits`).
The realizer premise for `M` (cluster key `no_midrun_migration`): a running
job is never moved while it runs, so `M` counts its migrations.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

variable {n : Nat}

/-- A claim's held charge: by the CPUs visited where it states `M`. -/
def heldOf {m : Nat} (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m)) (mig : Fin n → Option Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  match mig k with
  | none => heldCharge srcs (claimR claims k)
  | some M => heldChargeBy srcs aff M (claimR claims k)

def firstBadIrqHeld (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadIrqHeld f srcs aff mig claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        if claimTestIrqBy f.lag f.task f.cpus srcs (heldOf srcs aff mig claims) (claimR claims) k then firstBadIrqHeld f srcs aff mig claims ks
        else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
          then .answer (.lag_exceeds k)
        else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
              claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
              heldOf srcs aff mig claims k ≤ claimR claims k)
          then .irq_exceeds k
        else .answer (.not_shown k)

def answerIrqHeld (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (claims : Fin n → Option Nat) : IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadIrqHeld f srcs aff mig claims (List.finRange n)

theorem firstBadIrqHeld_none (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (claims : Fin n → Option Nat) :
    ∀ ks, firstBadIrqHeld f srcs aff (fun _ => none) claims ks = firstBadIrq f srcs claims ks
  | [] => rfl
  | k :: ks => by
    have e : heldOf srcs aff (fun _ : Fin n => (none : Option Nat)) claims =
        fun k => heldCharge srcs (claimR claims k) := rfl
    simp only [firstBadIrqHeld, firstBadIrq, e, claimTestIrqBy_held, firstBadIrqHeld_none f srcs aff claims ks]
    rfl

/-- **With no claim stating `M` the check answers exactly as `answerIrq`.** -/
theorem answerIrqHeld_none (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (claims : Fin n → Option Nat) :
    answerIrqHeld f srcs aff (fun _ => none) claims = answerIrq f srcs claims := by
  unfold answerIrqHeld answerIrq
  rw [firstBadIrqHeld_none]

theorem firstBadIrqHeld_ok {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {claims : Fin n → Option Nat} :
    ∀ ks, firstBadIrqHeld f srcs aff mig claims ks = .answer .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTestIrqBy f.lag f.task f.cpus srcs (heldOf srcs aff mig claims) (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadIrqHeld] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadIrqHeld_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · next ht =>
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact ⟨hm, ht⟩
          · exact firstBadIrqHeld_ok ks h k' hk' hs
        · split at h
          · cases h
          · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster
that keeps the rules with the cluster's lag and interrupt sources, a job held
only on its home CPU, each source within its affinity, and each job of a
claim that states `M` at home on at most `M + 1` CPUs in its window, each job
of a claimed task is done, its actual cost served, within its claim of its
release. -/
theorem answer_irq_held_sound {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {claims : Fin n → Option Nat}
    (ha : answerIrqHeld f srcs aff mig claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    {home : Job n → Nat → Option (Fin f.cpus)} (h : ObeysIrqBy f.lag f.task srcs g (g.heldOn home))
    (haff : AffOk g aff)
    (hv : ∀ k M, mig k = some M → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M)
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerIrqHeld at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadIrqHeld_ok _ ha
    have hc : ClaimsIrqBy f.lag f.task f.cpus srcs (heldOf srcs aff mig claims) (fun i => (claims i).isSome)
        (claimR claims) :=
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
        cnt (g.heldOn home ⟨k, idx⟩) (g.release k idx) (claimR claims k) ≤ heldOf srcs aff mig claims k := by
      intro k hk idx
      have hsok := ((ClaimsIrqBy.facts hc hk).1)
      unfold heldOf
      cases hm : mig k with
      | none =>
        exact Nat.le_trans (cnt_mono _ fun _ _ hq => heldOn_inHandler g home hq)
          (held_le (h.wide fun _ _ hq => heldOn_inHandler g home hq) hsok _ _)
      | some M => exact held_by_le h hsok haff (hv k M hm idx)
    have := global_irq_by_sound h hc hH (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
