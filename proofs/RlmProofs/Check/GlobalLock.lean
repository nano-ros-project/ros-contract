import RlmProofs.Check.GlobalNp
import RlmProofs.Rta.GlobalLock

/-!
# Format 16: format 15 with FIFO suspension locks (#151, scope note v1.6, P1)

`answerLock` is `answerNp` with the section anchors always including held
instants (`hold_resumes_on_event` is refused with a suspension lock in the
cluster) and each claim's base held charge `H_k` widened to
`H_k + S_k + P_k`: the job's own waits, `S_k = Σ_ℓ nreq k ℓ · (q_ℓ − 1) · Lw ℓ`,
and the holds of less urgent jobs, `P_k = Σ over less urgent i of
η_i(R_k + R_i − 1) · Σ_ℓ nreq i ℓ · Lw ℓ`. Here `nreq i ℓ` is task `i`'s stated
request count on lock `ℓ` and `Lw ℓ` the lock's stated hold plus the cluster's
longest non-preemptible section, from the decoder. A claim with a less urgent
task that takes a lock and has no claim is refused, naming it
(`lowerUnclaimed`). With no locks the check is `answerNp` with `holds`
(`answerLock_nil`).

`answer_lock_sound`: a `bounded` answer holds of every run of the cluster that
keeps the rule with locks (`ObeysLock`, its held escape the job's home CPU),
whose requests keep `LockRules`, and the premises of `answer_np_sound`.
-/

namespace RlmProofs.Check.Global

open RlmProofs.Rta RlmProofs.Rta.Global

variable {n : Nat}

/-- A less urgent task that takes a lock and has no claim. -/
def lowerUnclaimed (f : GFacts n) (nl : Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun i =>
    decide ((f.task k).prio < (f.task i).prio) && decide (0 < holdWeight nl nreq Lw i) && (claims i).isNone

/-- A claim's base held charge with locks: `H_k + S_k + P_k`. -/
def lockBase {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der : Bool) (nl : Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  heldOfD f srcs aff mig der claims k + waitCharge nl nreq Lw k + lowerCharge f.task (claimR claims) nl nreq Lw k

/-- A claim's held charge with locks and sections. -/
def heldOfLock {m : Nat} (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin m))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq : Fin n → Nat → Nat)
    (Lw : Nat → Nat) (claims : Fin n → Option Nat) (k : Fin n) : Nat :=
  lockBase f srcs aff mig der nl nreq Lw claims k +
    B k * (lagEvents f.task (B k) k (claimR claims k) + lockBase f srcs aff mig der nl nreq Lw claims k)

def firstBadLock (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq : Fin n → Nat → Nat)
    (Lw : Nat → Nat) (claims : Fin n → Option Nat) :
    List (Fin n) → IrqAnswer n
  | [] => .answer .bounded
  | k :: ks =>
    match claims k with
    | none => firstBadLock f srcs aff mig der B nl nreq Lw claims ks
    | some _ =>
      match missingAbove f claims k with
      | some i => .answer (.unclaimed i k)
      | none =>
        match lowerUnclaimed f nl nreq Lw claims k with
        | some i => .answer (.unclaimed i k)
        | none =>
          if claimTestIrqBy f.lag f.task f.cpus srcs (heldOfLock f srcs aff mig der B nl nreq Lw claims) (claimR claims) k then firstBadLock f srcs aff mig der B nl nreq Lw claims ks
          else if 0 < f.lag && decide ((f.task k).cost ≤ claimR claims k) &&
              !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤ claimR claims k)
            then .answer (.lag_exceeds k)
          else if decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) ≤
                claimR claims k) &&
              !decide ((f.task k).cost + f.lag * lagEvents f.task f.lag k (claimR claims k) +
                heldOfLock f srcs aff mig der B nl nreq Lw claims k ≤ claimR claims k)
            then .irq_exceeds k
          else .answer (.not_shown k)

def answerLock (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nl : Nat) (nreq : Fin n → Nat → Nat)
    (Lw : Nat → Nat) (claims : Fin n → Option Nat) : IrqAnswer n :=
  if f.cpus = 0 then .answer .no_cpus else firstBadLock f srcs aff mig der B nl nreq Lw claims (List.finRange n)

theorem lowerUnclaimed_nil (f : GFacts n) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat)
    (claims : Fin n → Option Nat) (k : Fin n) : lowerUnclaimed f 0 nreq Lw claims k = none := by
  unfold lowerUnclaimed
  refine List.find?_eq_none.mpr fun i _ => ?_
  simp [holdWeight]

theorem firstBadLock_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat)
    (claims : Fin n → Option Nat) :
    ∀ ks, firstBadLock f srcs aff mig der B 0 nreq Lw claims ks = firstBadNp f srcs aff mig der true B claims ks
  | [] => rfl
  | k :: ks => by
    have e : heldOfLock f srcs aff mig der B 0 nreq Lw claims = heldOfNp f srcs aff mig der true B claims := by
      funext k
      have hw : waitCharge 0 nreq Lw k = 0 := rfl
      have hp : lowerCharge f.task (claimR claims) 0 nreq Lw k = 0 :=
        sum_zero fun i _ => by split <;> simp [holdWeight]
      simp [heldOfLock, heldOfNp, lockBase, hw, hp]
    simp only [firstBadLock, firstBadNp, e, lowerUnclaimed_nil, firstBadLock_nil f srcs aff mig der B nreq Lw claims ks]
    rfl

/-- **With no locks the check is format 15's, its anchors including held
instants.** -/
theorem answerLock_nil (f : GFacts n) (srcs : List IrqSrc) (aff : Fin srcs.length → List (Fin f.cpus))
    (mig : Fin n → Option Nat) (der : Bool) (B : Fin n → Nat) (nreq : Fin n → Nat → Nat) (Lw : Nat → Nat)
    (claims : Fin n → Option Nat) :
    answerLock f srcs aff mig der B 0 nreq Lw claims = answerNp f srcs aff mig der true B claims := by
  unfold answerLock answerNp
  rw [firstBadLock_nil]

theorem firstBadLock_ok {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {B : Fin n → Nat} {nl : Nat} {nreq : Fin n → Nat → Nat}
    {Lw : Nat → Nat} {claims : Fin n → Option Nat} :
    ∀ ks, firstBadLock f srcs aff mig der B nl nreq Lw claims ks = .answer .bounded → ∀ k ∈ ks,
      (claims k).isSome = true → missingAbove f claims k = none ∧ lowerUnclaimed f nl nreq Lw claims k = none ∧
        claimTestIrqBy f.lag f.task f.cpus srcs (heldOfLock f srcs aff mig der B nl nreq Lw claims)
          (claimR claims) k = true
  | [], _, _, hk, _ => by cases hk
  | k :: ks, h, k', hk', hs => by
    simp only [firstBadLock] at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hn] at hs
      · exact firstBadLock_ok ks h k' hk' hs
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
            · exact firstBadLock_ok ks h k' hk' hs
          · split at h
            · cases h
            · split at h <;> cases h

/-- **The check is sound.** A `bounded` answer: on every run of the cluster that
keeps the rule with sections and FIFO suspension locks, the section anchors
including held instants, whose requests keep `LockRules` with the stated counts
and holds, a job held only on its home CPU, each source within its affinity,
each job of a claim that states `M` at home on at most `M + 1` CPUs in its
window, and, with `der`, each job's moves following events, each job of a
claimed task is done, its actual cost served, within its claim of its release. -/
theorem answer_lock_sound {f : GFacts n} {srcs : List IrqSrc} {aff : Fin srcs.length → List (Fin f.cpus)}
    {mig : Fin n → Option Nat} {der : Bool} {B : Fin n → Nat} {nl : Nat} {nreq : Fin n → Nat → Nat}
    {Lw : Nat → Nat} {claims : Fin n → Option Nat}
    (ha : answerLock f srcs aff mig der B nl nreq Lw claims = .answer .bounded) (g : IRun n f.cpus srcs.length)
    {home : Job n → Nat → Option (Fin f.cpus)} {np : Job n → Nat → Bool} {reqs : Job n → List Req}
    (h : ObeysLock f.lag f.task srcs g (g.heldOn home) np B true reqs)
    (hl : LockRules g.toGRun reqs nl nreq Lw)
    (haff : AffOk g aff)
    (hv : ∀ k M, mig k = some M → ∀ idx, Visits home ⟨k, idx⟩ (g.release k idx) (claimR claims k) M)
    (hmv : der = true → ∀ k idx, MovesOnEvents g.toGRun home ⟨k, idx⟩ (g.release k idx) (claimR claims k))
    {k : Fin n} {Rk : Nat} (hk : claims k = some Rk) (idx : Nat) :
    g.cost ⟨k, idx⟩ ≤ g.service ⟨k, idx⟩ (g.release k idx + Rk) := by
  unfold answerLock at ha
  split at ha
  · cases ha
  · next hcpu =>
    have hok := firstBadLock_ok _ ha
    have hc : ClaimsIrqBy f.lag f.task f.cpus srcs (fun k =>
        (heldOfD f srcs aff mig der claims k + waitCharge nl nreq Lw k +
          lowerCharge f.task (claimR claims) nl nreq Lw k) +
        B k * (lagEvents f.task (B k) k (claimR claims k) + (heldOfD f srcs aff mig der claims k +
          waitCharge nl nreq Lw k + lowerCharge f.task (claimR claims) nl nreq Lw k)))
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
        0 < holdWeight nl nreq Lw i → (claims i).isSome = true := by
      intro k i hk hp hw
      have hlu := (hok k (List.mem_finRange _) hk).2.1
      unfold lowerUnclaimed at hlu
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
    have := global_lock_sound h hl hc hlow hH (k := k) (by simp [hk]) idx
    simpa [claimR, hk] using this

end RlmProofs.Check.Global
