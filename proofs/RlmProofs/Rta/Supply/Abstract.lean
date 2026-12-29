import RlmProofs.Rta.Abstract

/-!
# Abstract response-time analysis under restricted supply (stage 1 of #32)

A port of Prosa's restricted-supply abstract RTA (aRSA; Bedarkar, Lisowski,
Bozhko and Brandenburg), `prosa.analysis.abstract.restricted_supply.abstract_rta`
and `prosa.analysis.definitions.sbf.{sbf, pred}`, as published on Prosa's
master branch pages (Prosa 0.7, 2026-12-10) at prosa.mpi-sws.org. Names are
Prosa's where they exist. The proof is written anew on `Rta/Abstract.lean`.
Prosa is under the BSD 2-Clause License, kept in `Rta/LICENSE.prosa`.

The processor gives a unit of supply at an instant or none (`supplied`). An
instant without supply is a **blackout**. A **supply-bound function** `SBF`
bounds the supply from below over every stretch of a busy interval of the
task (`ValidBusySBF`, Prosa's `valid_busy_sbf`), and grows by at most one a
step (`UnitSBF`, Prosa's `unit_supply_bound_function`).

The interference a job suffers splits into blackout and **intra-supply
interference**: delay while the processor supplies (`intra`). aRSA asks a
bound only on the latter (`intra_interference_is_bounded_by`) and charges the
former as `Δ − SBF Δ`:

* `IBF_P A Δ = (Δ − SBF Δ) + intra_IBF A Δ`, the first stage;
* `IBF_NP F Δ = (F − rtct) + ((Δ − SBF Δ) − (F − SBF F))`, the second, once
  the job has had `rtct` units of service by `F`.

**What differs from Prosa.**
* No fully-consuming processor model is needed: the split above holds
  pointwise. Instead the second stage takes `NoIntraAfterRtct`: once a job
  has `rtct` units of service, it suffers no intra-supply interference (what
  Prosa derives from its preemption model and run-to-completion threshold).
* `IBF_NP F Δ` bounds the interference only for `Δ ≥ F`; the bound passed to
  the abstract theorem is `IBF_NP F Δ` there and the trivial `Δ` below.
* The fixed point ranges over every `A < L`, as `Rta/Abstract.lean`'s does.

`response_time_bound_restricted_supply`: with
`∀ A < L, ∃ F ≤ A + R, rtct + intra_IBF A F ≤ SBF F ∧ SBF F + (cost − rtct) ≤ SBF (A + R)`
(Prosa's `H_R_is_maximum_rs`), every job of the task is done within `R` of
its arrival.
-/

namespace RlmProofs.Rta.Supply

open RlmProofs.Rta

variable {Job : Type}

/-! ## Counting -/

theorem countTo_mono (p : Nat → Bool) {a b : Nat} (h : a ≤ b) : countTo p a ≤ countTo p b :=
  sumTo_mono _ h

/-- A count over `[a, c)` is the counts over `[a, b)` and `[b, c)`. -/
theorem countIn_split (p : Nat → Bool) {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    countIn p a c = countIn p a b + countIn p b c := by
  unfold countIn
  have := countTo_mono p h₁
  have := countTo_mono p h₂
  omega

/-- Where `p` implies `q` or `r`, its count is at most theirs. -/
theorem countIn_le_or {p q r : Nat → Bool} (h : ∀ t, p t = true → q t = true ∨ r t = true) (a : Nat) :
    ∀ Δ, countIn p a (a + Δ) ≤ countIn q a (a + Δ) + countIn r a (a + Δ)
  | 0 => by simp [countIn]
  | Δ + 1 => by
    have ih := countIn_le_or h a Δ
    have e : ∀ s : Nat → Bool, countIn s a (a + (Δ + 1)) = countIn s a (a + Δ) + (s (a + Δ)).toNat := by
      intro s
      unfold countIn
      rw [show a + (Δ + 1) = (a + Δ) + 1 by omega]
      have := countTo_mono s (Nat.le_add_right a Δ)
      simp only [countTo, sumTo] at this ⊢
      omega
    rw [e p, e q, e r]
    cases hp : p (a + Δ)
    · simp only [Bool.toNat_false]; omega
    · rcases h _ hp with hq | hr
      · rw [hq]; simp only [Bool.toNat_true]; omega
      · rw [hr]; simp only [Bool.toNat_true]; omega

/-- A count over `Δ` instants is at most `Δ`. -/
theorem countIn_le_len (p : Nat → Bool) (a : Nat) : ∀ Δ, countIn p a (a + Δ) ≤ Δ
  | 0 => by simp [countIn]
  | Δ + 1 => by
    have ih := countIn_le_len p a Δ
    unfold countIn at ih ⊢
    rw [show a + (Δ + 1) = (a + Δ) + 1 by omega]
    have := countTo_mono p (Nat.le_add_right a Δ)
    have := Bool.toNat_le (p (a + Δ))
    simp only [countTo, sumTo] at this ih ⊢
    omega

/-- A count is zero where its predicate never holds. -/
theorem countIn_none {p : Nat → Bool} {a : Nat} :
    ∀ Δ, (∀ t, a ≤ t → t < a + Δ → p t = false) → countIn p a (a + Δ) = 0
  | 0, _ => by simp [countIn]
  | Δ + 1, h => by
    have ih := countIn_none Δ fun t h₁ h₂ => h t h₁ (by omega)
    have hl := h (a + Δ) (Nat.le_add_right _ _) (by omega)
    unfold countIn at ih ⊢
    rw [show a + (Δ + 1) = (a + Δ) + 1 by omega]
    have := countTo_mono p (Nat.le_add_right a Δ)
    simp only [countTo, sumTo, hl, Bool.toNat_false] at this ih ⊢
    omega

/-! ## Supply and supply-bound functions -/

section Definitions

variable (s : Schedule Job) (d : Delays Job) (supplied : Nat → Bool)

/-- Prosa's `is_blackout`. -/
def blackout (t : Nat) : Bool := !supplied t

/-- **Intra-supply interference**: the job is delayed while the processor
supplies. -/
def intra (j : Job) (t : Nat) : Bool := d.interference j t && supplied t

/-- **A supply-bound function valid in busy intervals** (Prosa's
`valid_busy_sbf`): `SBF 0 = 0`, and over every stretch `[t₁, t]` of a busy
interval prefix of a job of the task, the supply is at least `SBF (t − t₁)`. -/
def ValidBusySBF (ofTask : Job → Prop) (SBF : Nat → Nat) : Prop :=
  SBF 0 = 0 ∧ ∀ j t₁ t₂, ofTask j → busy_interval_prefix s d j t₁ t₂ →
    ∀ t, t₁ ≤ t → t ≤ t₂ → SBF (t - t₁) ≤ countIn supplied t₁ t

/-- **A unit supply-bound function** (Prosa's `unit_supply_bound_function`). -/
def UnitSBF (SBF : Nat → Nat) : Prop := ∀ Δ, SBF (Δ + 1) ≤ SBF Δ + 1

/-- **The intra-supply interference is bounded** by `intraIBF A Δ` in the
first `Δ` of the busy interval of a job arriving `A` after it starts, while
the job is not done (Prosa's `intra_interference_is_bounded_by`). -/
def intra_interference_is_bounded_by (ofTask : Job → Prop) (intraIBF : Nat → Nat → Nat) : Prop :=
  ∀ t₁ t₂ Δ j, ofTask j → busy_interval s d j t₁ t₂ → t₁ + Δ < t₂ → ¬ s.completed_by j (t₁ + Δ) →
    countIn (intra d supplied j) t₁ (t₁ + Δ) ≤ intraIBF (s.arrival j - t₁) Δ

/-- **No intra-supply interference after the run-to-completion threshold**:
in its busy interval, a job that has had `rtct` units of service and is not
done is delayed only by blackouts. -/
def NoIntraAfterRtct (ofTask : Job → Prop) (rtct : Nat) : Prop :=
  ∀ j t₁ t₂ t, ofTask j → busy_interval_prefix s d j t₁ t₂ → t₁ ≤ t → t < t₂ →
    rtct ≤ s.service j t → ¬ s.completed_by j t → intra d supplied j t = false

end Definitions

/-! ## Facts about supply-bound functions -/

/-- A valid unit SBF never exceeds the length (Prosa's `sbf_bounded_by_duration`). -/
theorem sbf_le {SBF : Nat → Nat} (h0 : SBF 0 = 0) (hu : UnitSBF SBF) : ∀ Δ, SBF Δ ≤ Δ
  | 0 => by rw [h0]; exact Nat.le_refl _
  | Δ + 1 => Nat.le_trans (hu Δ) (Nat.succ_le_succ (sbf_le h0 hu Δ))

/-- Its complement grows (Prosa's `complement_SBF_monotone`). -/
theorem complement_mono {SBF : Nat → Nat} (h0 : SBF 0 = 0) (hu : UnitSBF SBF) {a b : Nat}
    (h : a ≤ b) : a - SBF a ≤ b - SBF b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := hu (a + d)
    have := sbf_le h0 hu (a + d)
    have := sbf_le h0 hu (a + d + 1)
    rw [show a + (d + 1) = a + d + 1 by omega]
    omega

/-- **The blackouts of a busy stretch** are at most `Δ − SBF Δ` (Prosa's
`blackout_during_bound_SBF`). -/
theorem blackout_bound {s : Schedule Job} {d : Delays Job} {supplied : Nat → Bool}
    {ofTask : Job → Prop} {SBF : Nat → Nat} (hv : ValidBusySBF s d supplied ofTask SBF) {j : Job}
    (hj : ofTask j) {t₁ t₂ Δ : Nat} (hb : busy_interval_prefix s d j t₁ t₂) (hΔ : t₁ + Δ ≤ t₂) :
    countIn (blackout supplied) t₁ (t₁ + Δ) ≤ Δ - SBF Δ := by
  have hadd := countIn_add (p := blackout supplied) (q := supplied) (a := t₁) Δ
    fun t _ _ => by simp [blackout]
  have hs := hv.2 j t₁ t₂ hj hb (t₁ + Δ) (Nat.le_add_right _ _) hΔ
  rw [show t₁ + Δ - t₁ = Δ by omega] at hs
  omega

/-- **The interference is blackout plus intra-supply interference**
(Prosa's `cumulative_job_interference_bound`, without a fully-consuming
processor). -/
theorem interference_split (d : Delays Job) (supplied : Nat → Bool) (j : Job) (a Δ : Nat) :
    cumulative_interference d j a (a + Δ) ≤
      countIn (blackout supplied) a (a + Δ) + countIn (intra d supplied j) a (a + Δ) :=
  countIn_le_or (fun t h => by
    cases hs : supplied t
    · exact Or.inl (by simp [blackout, hs])
    · exact Or.inr (by simp [intra, h, hs])) a Δ

/-! ## The bound -/

/-- **aRSA** (Prosa's `uniprocessor_response_time_bound_restricted_supply`). -/
theorem response_time_bound_restricted_supply {s : Schedule Job} {d : Delays Job}
    {arrives ofTask : Job → Prop} {supplied : Nat → Bool} {SBF : Nat → Nat}
    {intraIBF : Nat → Nat → Nat} {task_cost task_rtct L R : Nat}
    (H_arrives : ∀ j, ofTask j → arrives j)
    (H_valid_job_cost : ∀ j, ofTask j → s.cost j ≤ task_cost)
    (H_work_conserving : work_conserving s d arrives)
    (H_busy_interval_exists : busy_intervals_are_bounded_by s d ofTask L)
    (H_valid_SBF : ValidBusySBF s d supplied ofTask SBF)
    (H_unit_SBF : UnitSBF SBF)
    (H_intra_supply_interference_is_bounded :
      intra_interference_is_bounded_by s d supplied ofTask intraIBF)
    (H_no_intra_after_rtct : NoIntraAfterRtct s d supplied ofTask task_rtct)
    (H_R_is_maximum_rs : ∀ A < L, ∃ F ≤ A + R,
      task_rtct + intraIBF A F ≤ SBF F ∧ SBF F + (task_cost - task_rtct) ≤ SBF (A + R)) :
    ∀ j, ofTask j → s.completed_by j (s.arrival j + R) := by
  intro j hj
  rcases Nat.eq_zero_or_pos (s.cost j) with hzero | hpos
  · show s.cost j ≤ _
    rw [hzero]
    exact Nat.zero_le _
  have h0 := H_valid_SBF.1
  obtain ⟨t₁, t₂, ⟨h₁, h₂⟩, hL, hbusy⟩ := H_busy_interval_exists j hj hpos
  obtain ⟨A, hA⟩ : ∃ A, s.arrival j - t₁ = A := ⟨_, rfl⟩
  obtain ⟨F, hFR, hfix, hfix'⟩ := H_R_is_maximum_rs A (by omega)
  have hSF := sbf_le h0 H_unit_SBF F
  have hcm := complement_mono h0 H_unit_SBF hFR
  refine s.completed_mono (a := t₁ + (A + R)) (by omega) ?_
  refine completed_in_busy_interval H_work_conserving (H_arrives j hj) hpos hbusy
    (H_valid_job_cost j hj) (rtct := task_rtct) (F := F) (X := A + R)
    (ibfP := fun Δ => (Δ - SBF Δ) + intraIBF A Δ)
    (ibfNP := fun Δ => if F ≤ Δ then (F - task_rtct) + ((Δ - SBF Δ) - (F - SBF F)) else Δ)
    (fun Δ hΔ hc => ?_) (fun hserv Δ hΔ hc => ?_) hFR ?_ ?_
  · -- the first stage: blackouts and intra-supply interference
    have hsplit := interference_split d supplied j t₁ Δ
    have hbo := blackout_bound H_valid_SBF hj hbusy.1 (Nat.le_of_lt hΔ)
    have hin := H_intra_supply_interference_is_bounded t₁ t₂ Δ j hj hbusy hΔ hc
    rw [hA] at hin
    show _ ≤ (Δ - SBF Δ) + intraIBF A Δ
    omega
  · -- the second stage
    show _ ≤ if F ≤ Δ then _ else _
    split
    · next hFΔ =>
      have hsplit := interference_split d supplied j t₁ Δ
      have hbo := blackout_bound H_valid_SBF hj hbusy.1 (Nat.le_of_lt hΔ)
      -- intra-supply interference only before `F`
      have hcut := countIn_split (intra d supplied j) (Nat.le_add_right t₁ F)
        (Nat.add_le_add_left hFΔ t₁)
      have hafter : countIn (intra d supplied j) (t₁ + F) (t₁ + Δ) = 0 := by
        rw [show t₁ + Δ = (t₁ + F) + (Δ - F) by omega]
        refine countIn_none _ fun t ht₁ ht₂ => H_no_intra_after_rtct j t₁ t₂ t hj hbusy.1
          (by omega) (by omega) (Nat.le_trans hserv (countTo_mono _ (by omega)))
          (fun hct => hc (s.completed_mono (by omega) hct))
      have hnF : ¬ s.completed_by j (t₁ + F) := fun hc' => hc (s.completed_mono (by omega) hc')
      have hin := H_intra_supply_interference_is_bounded t₁ t₂ F j hj hbusy (by omega) hnF
      rw [hA] at hin
      have hcmΔ := complement_mono h0 H_unit_SBF hFΔ
      have hSF' : task_rtct ≤ SBF F := by omega
      omega
    · exact countIn_le_len _ _ _
  · show task_rtct + ((F - SBF F) + intraIBF A F) ≤ F
    omega
  · show task_cost + (if F ≤ A + R then _ else _) ≤ A + R
    simp only [hFR, ↓reduceIte]
    have hSF' : task_rtct ≤ SBF F := by omega
    have := sbf_le h0 H_unit_SBF (A + R)
    omega

/-! ## The hypotheses can all hold -/

namespace Example

open Rta.Example

/-- `Rta.Abstract`'s example read as restricted supply: the other job's 3
units are a blackout, so the processor supplies from 3 on. -/
def supplied : Nat → Bool := fun t => decide (3 ≤ t)

def sbf : Nat → Nat := fun Δ => Δ - 3

theorem supply_count (t : Nat) : countIn supplied 0 t = t - 3 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [countIn, countTo, sumTo, Nat.sub_zero] at ih ⊢
    rw [ih]
    by_cases h : 3 ≤ t <;> simp [supplied, h] <;> omega

theorem prefix_bounds {t₁ t₂ : Nat} (hb : busy_interval_prefix alone delays () t₁ t₂) :
    t₁ = 0 ∧ t₂ ≤ 5 := by
  obtain ⟨⟨h₁, _⟩, _, hin⟩ := hb
  refine ⟨by simpa [alone] using h₁, ?_⟩
  apply Classical.byContradiction
  intro h
  exact hin 5 (by simp [alone] at h₁; omega) (by omega) ((quiet_iff 5).mpr (Or.inr (Nat.le_refl _)))

/-- **Not vacuous**: aRSA gives the same 5. The job has its first unit by
`F = 4`, when the supply since its busy interval began is 1. -/
example : alone.completed_by () (alone.arrival () + 5) := by
  refine response_time_bound_restricted_supply (d := delays) (arrives := fun _ => True)
    (ofTask := fun _ => True) (supplied := supplied) (SBF := sbf) (intraIBF := fun _ _ => 0)
    (task_cost := 2) (task_rtct := 1) (L := 5)
    (fun _ _ => trivial) (fun _ _ => Nat.le_refl _) (fun j t₁ t₂ t _ _ _ _ _ => ?_)
    (fun _ _ _ => ⟨0, 5, busy.1.1, Nat.le_refl _, busy⟩) ⟨rfl, fun j t₁ t₂ _ hb t h₁ h₂ => ?_⟩
    (fun Δ => by simp only [sbf]; omega) (fun t₁ t₂ Δ j _ hb h _ => ?_)
    (fun j t₁ t₂ t _ hb h₁ h₂ _ _ => ?_) (fun A _ => ⟨4, by omega, by simp [sbf], by simp [sbf]⟩)
    () trivial
  · simp [alone, delays]
  · obtain ⟨rfl, ht₂⟩ := prefix_bounds hb
    rw [supply_count]
    simp only [sbf]
    omega
  · obtain ⟨rfl, rfl⟩ := busy_interval_is_unique busy hb
    refine Nat.le_of_eq (countIn_none Δ fun t _ ht => ?_)
    simp only [intra, delays, supplied]
    by_cases h3 : 3 ≤ t <;> simp [h3] <;> omega
  · obtain ⟨rfl, ht₂⟩ := prefix_bounds hb
    simp only [intra, delays, supplied]
    by_cases h3 : 3 ≤ t <;> simp [h3] <;> omega

end Example

end RlmProofs.Rta.Supply
