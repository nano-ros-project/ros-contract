import RlmProofs.Rta.GlobalLag

/-!
# The check of a cluster's claims under global fixed priority (#151)

`answerGlobal` reads a cluster of `cpus` identical CPUs, its tasks and a claim
`R` for some of them, and answers `bounded` only if every claim passes
Bertogna and Cirinei's test (`Rta.Global.claimTest`): one inequality for each
claim, no search. A claim reads the claims of every task at least as urgent
as it, so a claim with an unclaimed task at or above it is answered
`unclaimed`. The cluster's dispatch lag `lag` (0 unless stated) is charged by
`Rta.Global.claimTestLag`; a claim that its lag events alone overrun is
answered `lag_exceeds`. `answer_global_sound`: a `bounded` answer holds of
every run of the cluster under global fixed priority with that lag
(`Rta.Global.ObeysLag`); at lag 0, of every work-conserving run
(`answer_global_sound_wc`).
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

/-- A cluster: its number of CPUs and its tasks. -/
structure GFacts (n : Nat) where
  cpus : Nat
  task : Fin n → GTask
  /-- The dispatch lag `Δ`, a platform fact; 0 is an ideal scheduler. -/
  lag : Nat := 0

inductive GlobalAnswer (n : Nat) where
  | bounded
  | no_cpus
  /-- `above` is at least as urgent as the claimed task `claim` and has no claim. -/
  | unclaimed (above claim : Fin n)
  | not_shown (claim : Fin n)
  /-- The claim does not cover its cost and the lag its events may open. -/
  | lag_exceeds (claim : Fin n)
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
      | none =>
        if claimTestLag f.lag f.task f.cpus (claimR claims) k then firstBad f claims ks
        else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
            !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
          then .lag_exceeds k
        else .not_shown k

def answerGlobal (f : GFacts n) (claims : Fin n → Option Nat) : GlobalAnswer n :=
  if f.cpus = 0 then .no_cpus else firstBad f claims (List.finRange n)

theorem firstBad_ok {f : GFacts n} {claims : Fin n → Option Nat} :
    ∀ ks, firstBad f claims ks = .bounded → ∀ k ∈ ks, (claims k).isSome = true →
      missingAbove f claims k = none ∧ claimTestLag f.lag f.task f.cpus (claimR claims) k = true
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
        · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster
that keeps the rules with the cluster's lag, each job of a claimed task is done, its actual cost
served, within its claim of its release. -/
theorem answer_global_sound {f : GFacts n} {claims : Fin n → Option Nat}
    (ha : answerGlobal f claims = .bounded) (g : GRun n f.cpus) (h : ObeysLag f.lag f.task g)
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerGlobal at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBad_ok _ ha
    have hc : ClaimsLag f.lag f.task f.cpus (fun i => (claims i).isSome) (claimR claims) :=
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
    have := global_lag_sound h hc (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

/-- **At lag 0, every work-conserving run.** -/
theorem answer_global_sound_wc {f : GFacts n} {claims : Fin n → Option Nat}
    (ha : answerGlobal f claims = .bounded) (hl : f.lag = 0) (g : GRun n f.cpus) (h : Obeys f.task g)
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) :=
  answer_global_sound ha g (hl ▸ obeys_iff_lag_zero.mp h) hk idx

end RlmProofs.Check.Global
