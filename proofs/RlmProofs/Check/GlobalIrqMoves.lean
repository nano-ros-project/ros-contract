import RlmProofs.Check.GlobalIrqHeld
import RlmProofs.Rta.GlobalIrqMoves

/-!
# Format 12's claims with the migration bound derived (#151, scope note v1.4, B2)

`answerIrqMoves` is `answerIrqHeld` with a cluster flag `der`, set when the
case states both `no_midrun_migration` and `moves_on_events`. With it, and
every task of the cluster claimed, a claim's migration bound is
`Rta.Global.evAll` over its window: derived when no `migrations` is stated,
and the smaller of the two when one is. Without it, or with a task unclaimed,
the check is `answerIrqHeld` (`answerIrqMoves_off`).

`answer_irq_moves_sound`: a `bounded` answer holds of every run of the cluster
that keeps the premises of `answer_irq_held_sound` and, with `der`, whose
moves follow events (`MovesOnEvents`) for every job of a claimed task.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

variable {n : Nat}

/-- Every task of the cluster has a claim. -/
def allClaimed (claims : Fin n → Option Nat) : Bool := (List.finRange n).all fun i => (claims i).isSome

/-- The migration bound used for claim `k`, if any. -/
def migOf (f : GFacts n) (mig : Fin n → Option Nat) (der : Bool) (claims : Fin n → Option Nat) (k : Fin n) :
    Option Nat :=
  if der && allClaimed claims then
    some (match mig k with
      | none => evAll f.task (claimR claims k)
      | some M => min M (evAll f.task (claimR claims k)))
  else mig k

/-- A claim's held charge. -/
def heldOfD {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der : Bool) (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  heldOf srcs aff (migOf f mig der claims) claims k

def firstBadIrqMoves (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadIrqMoves f srcs aff mig der claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        if claimTestIrqBy f.lag f.task f.cpus srcs (heldOfD f srcs aff mig der claims) (claimR claims) k then firstBadIrqMoves f srcs aff mig der claims ks
        else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
          then .answer (.lag_exceeds k)
        else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
              claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
              heldOfD f srcs aff mig der claims k ≤ claimR claims k)
          then .irq_exceeds k
        else .answer (.not_shown k)

def answerIrqMoves (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (claims : Fin n → Option Nat) : IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadIrqMoves f srcs aff mig der claims (List.finRange n)

theorem firstBadIrqMoves_off (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (claims : Fin n → Option Nat) :
    ∀ ks, firstBadIrqMoves f srcs aff mig false claims ks = firstBadIrqHeld f srcs aff mig claims ks
  | [] => rfl
  | k :: ks => by
    have em : migOf f mig false claims = mig := by funext k; simp [migOf]
    have e : heldOfD f srcs aff mig false claims = heldOf srcs aff mig claims := by
      funext k; simp only [heldOfD, em]
    simp only [firstBadIrqMoves, firstBadIrqHeld, e, firstBadIrqMoves_off f srcs aff mig claims ks]
    rfl

/-- **Without the derivation the check is `answerIrqHeld`.** -/
theorem answerIrqMoves_off (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (claims : Fin n → Option Nat) :
    answerIrqMoves f srcs aff mig false claims = answerIrqHeld f srcs aff mig claims := by
  unfold answerIrqMoves answerIrqHeld
  rw [firstBadIrqMoves_off]

theorem firstBadIrqMoves_ok {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {claims : Fin n → Option Nat} :
    ∀ ks, firstBadIrqMoves f srcs aff mig der claims ks = .answer .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTestIrqBy f.lag f.task f.cpus srcs (heldOfD f srcs aff mig der claims) (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadIrqMoves] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadIrqMoves_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · next ht =>
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact ⟨hm, ht⟩
          · exact firstBadIrqMoves_ok ks h k' hk' hs
        · split at h
          · cases h
          · split at h <;> cases h

theorem allClaimed_spec {claims : Fin n → Option Nat} (h : allClaimed claims = true) (i : Fin n) :
    (claims i).isSome = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

/-- **The check is sound.** A `bounded` answer: on every run of the cluster that
keeps the rules with its lag and interrupt sources, a job held only on its home
CPU, each source within its affinity, each job of a claim that states `M` at
home on at most `M + 1` CPUs in its window, and, with `der`, each job's moves
following events, each job of a claimed task is done, its actual cost served,
within its claim of its release. -/
theorem answer_irq_moves_sound {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {claims : Fin n → Option Nat}
    (ha : answerIrqMoves f srcs aff mig der claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    {home : Job n → Nat → Option (Fin f.cpus)} (h : ObeysIrqBy f.lag f.task srcs g (g.heldOn home))
    (haff : AffOk g aff)
    (hv : ∀ k M, mig k = some M → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M)
    (hmv : der = true → ∀ k idx, MovesOnEvents g.toGRun home ⟨k, idx⟩ (g.release k idx) (claimR claims k))
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerIrqMoves at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadIrqMoves_ok _ ha
    have hc : ClaimsIrqBy f.lag f.task f.cpus srcs (heldOfD f srcs aff mig der claims)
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
      | none =>
        exact Nat.le_trans (cnt_mono _ fun _ _ hq => heldOn_inHandler g home hq)
          (held_le (h.wide fun _ _ hq => heldOn_inHandler g home hq) hsok _ _)
      | some M => exact held_by_le h hsok haff (hvis M hm)
    have := global_irq_by_d_sound h hc hH (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
