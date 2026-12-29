import RlmProofs.Rta.Global

/-!
# The check of a cluster's claims under global fixed priority (#151)

`answerGlobal` reads a cluster of `cpus` identical CPUs, its tasks and a claim
`R` for some of them, and answers `bounded` only if every claim passes
Bertogna and Cirinei's test (`Rta.Global.claimTest`): one inequality for each
claim, no search. A claim reads the claims of every task at least as urgent
as it, so a claim with an unclaimed task at or above it is answered
`unclaimed`. `answer_global_sound`: a `bounded` answer holds of every run of
the cluster under work-conserving global fixed priority (`Rta.Global.Obeys`).
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

/-- A cluster: its number of CPUs and its tasks. -/
structure GFacts (n : Nat) where
  cpus : Nat
  task : Fin n → GTask

inductive GlobalAnswer (n : Nat) where
  | bounded
  | no_cpus
  /-- `above` is at least as urgent as the claimed task `claim` and has no claim. -/
  | unclaimed (above claim : Fin n)
  | not_shown (claim : Fin n)
  deriving DecidableEq, Repr

variable {n : Nat}

def claimR (claims : Fin n → Option Nat) (i : Fin n) : Nat := (claims i).getD 0

/-- A task at least as urgent as `k` with no claim. -/
def missingAbove (f : GFacts n) (claims : Fin n → Option Nat) (k : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun i => (claims i).isNone && decide ((f.task i).prio ≤ (f.task k).prio)

def firstBad (f : GFacts n) (claims : Fin n → Option Nat) : List (Fin n) → GlobalAnswer n
  | [] => .bounded
  | k :: ks =>
    match claims k with
    | none => firstBad f claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .unclaimed i k
      | none => if claimTest f.task f.cpus (claimR claims) k then firstBad f claims ks else .not_shown k

def answerGlobal (f : GFacts n) (claims : Fin n → Option Nat) : GlobalAnswer n :=
  if f.cpus = 0 then .no_cpus else firstBad f claims (List.finRange n)

theorem firstBad_ok {f : GFacts n} {claims : Fin n → Option Nat} :
    ∀ ks, firstBad f claims ks = .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTest f.task f.cpus (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBad] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBad_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · next ht =>
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact ⟨hm, ht⟩
          · exact firstBad_ok ks h k' hk' hs
        · cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster
that keeps the rules, each job of a claimed task is done, its actual cost
served, within its claim of its release. -/
theorem answer_global_sound {f : GFacts n} {claims : Fin n → Option Nat}
    (ha : answerGlobal f claims = .bounded) (g : GRun n f.cpus) (h : Obeys f.task g)
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerGlobal at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBad_ok _ ha
    have hc : Claims f.task f.cpus (fun i => (claims i).isSome) (claimR claims) :=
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
    have := global_sound h hc (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
