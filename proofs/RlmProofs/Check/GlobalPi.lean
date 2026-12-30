import RlmProofs.Check.GlobalLock
import RlmProofs.Rta.GlobalPi

/-!
# Format 17: format 16 with priority-inheritance mutexes (#151, scope note v1.7, P2)

`answerPi` is `answerNp` with the section anchors always including held
instants (`hold_resumes_on_event` is refused with a `pi` lock in the cluster)
and each claim's base held charge `H_k` widened to `H_k + piCharge_k`. That is
`2·Δ·N_k + DB_k + dsr_k + Ilp'_k`:
- `N_k = Σ_ℓ nreq k ℓ`, the instants within the dispatch lag `Δ` after each
  issue and grant of a request;
- `DB_k = Σ_ℓ nreq k ℓ · max over less urgent users of Cs`;
- `dsr_k` the holds of tasks at least as urgent on locks `k` uses;
- `Ilp'_k` the holds of less urgent tasks on locks whose ceiling is above `k`,
  each over `η_i(R_k + R_i − 1)` jobs, undivided.

Here `nreq i ℓ` is task `i`'s stated request count on lock `ℓ` and `Cs i ℓ` its
stated service in one hold of `ℓ`, from the decoder. A claim with a less urgent
task whose holds may inherit above it and that has no claim is refused, naming
it (`lowerUnclaimedPi`). Tasks at least as urgent are already required to be
claimed (`missingAbove`). With no locks the check is `answerNp` with `holds`
(`answerPi_nil`).

`answer_pi_sound`: a `bounded` answer holds of every run of the cluster that
keeps the rule with inheritance (`ObeysPi`, its held escape the job's home CPU),
whose requests keep `PiRules`, and the premises of `answer_np_sound`.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

variable {n : Nat}

/-- A less urgent task whose holds may inherit above `k`, with no claim. -/
def lowerUnclaimedPi (f : GFacts n) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun i =>
    decide ((f.task k).prio < (f.task i).prio) &&
      decide (0 < pieceWeight nl nreq Cs (ceilAbove f.task nreq k) i) && (claims i).isNone

/-- A claim's base held charge with inheritance: `H_k + piCharge_k`. -/
def piBase {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der : Bool) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  heldOfD f srcs aff mig der claims k + piCharge f.lag f.task (claimR claims) nl nreq Cs k

/-- A claim's held charge with inheritance and sections. -/
def heldOfPi {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  piBase f srcs aff mig der nl nreq Cs claims k +
    B k * (lagEvents f.task (B k) k (claimR claims k) + piBase f srcs aff mig der nl nreq Cs claims k)

def firstBadPi (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadPi f srcs aff mig der B nl nreq Cs claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        match lowerUnclaimedPi f nl nreq Cs claims k with
        | some i => .answer (.unclaimed i k)
        | none =>
          if claimTestIrqBy f.lag f.task f.cpus srcs (heldOfPi f srcs aff mig der B nl nreq Cs claims)
              (claimR claims) k then firstBadPi f srcs aff mig der B nl nreq Cs claims ks
          else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
              !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
            then .answer (.lag_exceeds k)
          else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
                claimR claims k) &&
              !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
                heldOfPi f srcs aff mig der B nl nreq Cs claims k ≤ claimR claims k)
            then .irq_exceeds k
          else .answer (.not_shown k)

def answerPi (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) : IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadPi f srcs aff mig der B nl nreq Cs claims (List.finRange n)

theorem lowerUnclaimedPi_nil (f : GFacts n) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : lowerUnclaimedPi f 0 nreq Cs claims k = none := by
  unfold lowerUnclaimedPi
  refine List.find?_eq_none.mpr fun i _ => ?_
  simp [pieceWeight]

theorem piCharge_nil (Δ : Nat) (τ : Fin n → GTask) (R : Fin n → Nat) (nreq Cs : Fin n → Nat → Nat)
    (k : Fin n) : piCharge Δ τ R 0 nreq Cs k = 0 := by
  have hr : ∀ (sel : Fin n → Bool) (lk : Nat → Bool), runCharge τ R 0 nreq Cs sel lk k = 0 := fun sel lk =>
    sum_zero fun i _ => by split <;> simp [pieceWeight]
  simp [piCharge, reqCharge, dbCharge, dsrCharge, ilpCharge, hr]

theorem firstBadPi_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) :
    ∀ ks, firstBadPi f srcs aff mig der B 0 nreq Cs claims ks = firstBadNp f srcs aff mig der true B claims ks
  | [] => rfl
  | k :: ks => by
    have e : heldOfPi f srcs aff mig der B 0 nreq Cs claims = heldOfNp f srcs aff mig der true B claims := by
      funext k
      simp [heldOfPi, heldOfNp, piBase, piCharge_nil]
    simp only [firstBadPi, firstBadNp, e, lowerUnclaimedPi_nil, firstBadPi_nil f srcs aff mig der B nreq Cs claims ks]
    rfl

/-- **With no locks the check is format 15's, its anchors including held
instants.** -/
theorem answerPi_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nreq Cs : Fin n → Nat → Nat)
    (claims : Fin n → Option Nat) :
    answerPi f srcs aff mig der B 0 nreq Cs claims = answerNp f srcs aff mig der true B claims := by
  unfold answerPi answerNp
  rw [firstBadPi_nil]

theorem firstBadPi_ok {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {B : Fin n → Nat} {nl : Nat} {nreq Cs : Fin n → Nat → Nat}
    {claims : Fin n → Option Nat} :
    ∀ ks, firstBadPi f srcs aff mig der B nl nreq Cs claims ks = .answer .bounded → ∀ k ∈ ks,
      (claims k).isSome = true → missingAbove f claims k = none ∧ lowerUnclaimedPi f nl nreq Cs claims k = none ∧
        claimTestIrqBy f.lag f.task f.cpus srcs (heldOfPi f srcs aff mig der B nl nreq Cs claims)
          (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadPi] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadPi_ok ks h k' hk' hs
    · split at h
      · cases h
      · next hm =>
        split at h
        · cases h
        · next hlu =>
          split at h
          · next ht =>
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exact ⟨hm, hlu, ht⟩
            · exact firstBadPi_ok ks h k' hk' hs
          · split at h
            · cases h
            · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster that
keeps the rule with sections and priority-inheritance mutexes, the section
anchors including held instants, whose requests keep `PiRules` with the stated
counts and per-hold service, a job held only on its home CPU, each source
within its affinity, each job of a claim that states `M` at home on at most
`M + 1` CPUs in its window, and, with `der`, each job's moves following events,
each job of a claimed task is done, its actual cost served, within its claim of
its release. -/
theorem answer_pi_sound {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {B : Fin n → Nat} {nl : Nat} {nreq Cs : Fin n → Nat → Nat}
    {claims : Fin n → Option Nat}
    (ha : answerPi f srcs aff mig der B nl nreq Cs claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    {home : Job n → Nat → Option (Fin f.cpus)} {np : Job n → Nat → Bool} {reqs : Job n → List Req}
    (h : ObeysPi f.lag f.task srcs g (g.heldOn home) np B true nreq reqs)
    (hl : PiRules f.task g.toGRun reqs nl nreq Cs)
    (haff : AffOk g aff)
    (hv : ∀ k M, mig k = some M → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M)
    (hmv : der = true → ∀ k idx, MovesOnEvents g.toGRun home ⟨k, idx⟩ (g.release k idx) (claimR claims k))
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerPi at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadPi_ok _ ha
    have hc : ClaimsIrqBy f.lag f.task f.cpus srcs (fun k =>
        (heldOfD f srcs aff mig der claims k + piCharge f.lag f.task (claimR claims) nl nreq Cs k) +
        B k * (lagEvents f.task (B k) k (claimR claims k) + (heldOfD f srcs aff mig der claims k +
          piCharge f.lag f.task (claimR claims) nl nreq Cs k)))
        (fun i => (claims i).isSome) (claimR claims) :=
      { cpus := Nat.pos_of_ne_zero hcpu
        test := fun k hk => (hok k (List.mem_finRange _) hk).2.2
        closed := fun i k hk hp => by
          have hm := (hok k (List.mem_finRange _) hk).1
          unfold missingAbove at hm
          have := List.find?_eq_none.mp hm i (List.mem_finRange _)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at this
          cases hc : claims i with
          | none => exact absurd hp (this (by simp [hc]))
          | some _ => rfl }
    have hlow : ∀ k i, (claims k).isSome = true → (f.task k).prio < (f.task i).prio →
        0 < pieceWeight nl nreq Cs (ceilAbove f.task nreq k) i → (claims i).isSome = true := by
      intro k i hk hp hw
      have hlu := (hok k (List.mem_finRange _) hk).2.1
      unfold lowerUnclaimedPi at hlu
      have := List.find?_eq_none.mp hlu i (List.mem_finRange _)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, not_and] at this
      cases hc : claims i with
      | none => exact absurd hc (this ⟨hp, hw⟩)
      | some _ => rfl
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
      have hnp := h.toNp
      cases hm : migOf f mig der claims k with
      | none =>
        exact Nat.le_trans (cnt_mono _ fun _ _ hq => heldOn_inHandler g home hq)
          (held_le_by hnp.loose hsok _ _)
      | some M =>
        exact Nat.le_min.mpr ⟨Nat.le_trans (cnt_mono _ fun _ _ hq => heldOn_inHandler g home hq)
          (held_le_by hnp.loose hsok _ _), held_on_le hnp.loose hsok haff (hvis M hm)⟩
    have := global_pi_sound h hl hc hlow hH (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
