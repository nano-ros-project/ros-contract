import RlmProofs.Rta.Arrivals
import RlmProofs.Rta.Levels

/-!
# A token bucket is a period and a jitter

A stream of releases `a 0 ≤ a 1 ≤ …` conforms to a token bucket of burst `b`
and rate `1/T` (`Bucket T b a`) when any `k − i + 1` consecutive releases span
at least `(k − i + 1 − b)·T`, which is `eta(Δ) = b + Δ/T` stated on the
releases, in whole time units:

  `k − i + 1 ≤ b + (a k − a i) / T`  for `i ≤ k`.

Such a stream meets `Releases T J`, the release premise of the proved
response-time analysis, with `J = (b − 1)·T`: no positive minimum distance
between releases is needed, and a burst of `b` at one instant is a period
`T` with jitter `(b − 1)·T` (nano-ros #8080).

The nominal times are `M k = max over i ≤ k of (a i + (k − i)·T)`, less `J`
(`bucketNominal`): each is `T` after the one before, no later than its
release, and at most `J` before it. `M k − J` is in `Nat` only once
`J ≤ a 0` (`bucket_releases`); `bucket_releases_shifted` states it with
every release moved later by `J`, with no such premise.
-/

namespace RlmProofs.Rta

/-- **A token bucket** of burst `b` and rate `1/T`, on a release stream. -/
def Bucket (T b : Nat) (a : Nat → Nat) : Prop :=
  ∀ i k, i ≤ k → k - i + 1 ≤ b + (a k - a i) / T

/-- `M k = max over i ≤ k of (a i + (k − i)·T)`. -/
def bucketMax (T : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | k + 1 => max (bucketMax T a k + T) (a (k + 1))

/-- The nominal releases: `M k − J`. -/
def bucketNominal (T J : Nat) (a : Nat → Nat) (k : Nat) : Nat := bucketMax T a k - J

theorem le_bucketMax (T : Nat) (a : Nat → Nat) : ∀ k, a k ≤ bucketMax T a k
  | 0 => Nat.le_refl _
  | k + 1 => by simp only [bucketMax]; exact Nat.le_max_right _ _

theorem bucketMax_apart (T : Nat) (a : Nat → Nat) (k : Nat) :
    bucketMax T a k + T ≤ bucketMax T a (k + 1) := by
  simp only [bucketMax]; exact Nat.le_max_left _ _

/-- `M k` is one of the terms of its maximum. -/
theorem bucketMax_attained (T : Nat) (a : Nat → Nat) :
    ∀ k, ∃ i, i ≤ k ∧ bucketMax T a k = a i + (k - i) * T
  | 0 => ⟨0, Nat.le_refl _, by simp [bucketMax]⟩
  | k + 1 => by
    obtain ⟨i, hi, he⟩ := bucketMax_attained T a k
    simp only [bucketMax]
    rcases Nat.le_total (bucketMax T a k + T) (a (k + 1)) with h | h
    · exact ⟨k + 1, Nat.le_refl _, by rw [Nat.max_eq_right h]; simp⟩
    · refine ⟨i, by omega, ?_⟩
      rw [Nat.max_eq_left h, he, show k + 1 - i = (k - i) + 1 by omega, Nat.add_mul, Nat.one_mul,
        Nat.add_assoc]

/-- A stream ordered step by step is ordered. -/
theorem mono_of_step {a : Nat → Nat} (hmono : ∀ k, a k ≤ a (k + 1)) {i k : Nat} (h : i ≤ k) :
    a i ≤ a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (hmono _)

/-- The bucket bounds how far ahead of a release any earlier one, run on
at the rate, can reach: `a i + (k − i)·T ≤ a k + (b − 1)·T`. -/
theorem bucket_reach {T b : Nat} {a : Nat → Nat} (hb : 1 ≤ b) (hmono : ∀ k, a k ≤ a (k + 1))
    (hB : Bucket T b a) {i k : Nat} (hik : i ≤ k) : a i + (k - i) * T ≤ a k + (b - 1) * T := by
  have hai : a i ≤ a k := mono_of_step hmono hik
  have h₁ : k - i + 1 - b ≤ (a k - a i) / T := by
    have := hB i k hik
    generalize (a k - a i) / T = q at *
    omega
  have h₂ : (k - i + 1 - b) * T ≤ a k - a i :=
    Nat.le_trans (Nat.mul_le_mul_right T h₁) (Nat.div_mul_le_self _ _)
  have h₃ : (k - i) * T ≤ (k - i + 1 - b) * T + (b - 1) * T := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right T (by omega)
  omega

/-- `M k ≤ a k + (b − 1)·T`. -/
theorem bucketMax_le {T b : Nat} {a : Nat → Nat} (hb : 1 ≤ b) (hmono : ∀ k, a k ≤ a (k + 1))
    (hB : Bucket T b a) (k : Nat) : bucketMax T a k ≤ a k + (b - 1) * T := by
  obtain ⟨i, hi, he⟩ := bucketMax_attained T a k
  rw [he]; exact bucket_reach hb hmono hB hi

/-- **A token-bucket stream meets `Releases`, with every release moved later
by `J = (b − 1)·T`.** -/
theorem bucket_releases_shifted {T b : Nat} {a : Nat → Nat} (hb : 1 ≤ b)
    (hmono : ∀ k, a k ≤ a (k + 1)) (hB : Bucket T b a) :
    Releases T ((b - 1) * T) (bucketMax T a) (fun k => a k + (b - 1) * T) :=
  ⟨bucketMax_apart T a, bucketMax_le hb hmono hB, fun k => Nat.add_le_add_right (le_bucketMax T a k) _⟩

/-- **A token-bucket stream meets `Releases T ((b − 1)·T)`**, with nominal
times `bucketNominal`, once its first release is no earlier than the jitter. -/
theorem bucket_releases {T b : Nat} {a : Nat → Nat} (hb : 1 ≤ b) (hmono : ∀ k, a k ≤ a (k + 1))
    (hB : Bucket T b a) (h0 : (b - 1) * T ≤ a 0) :
    Releases T ((b - 1) * T) (bucketNominal T ((b - 1) * T) a) a := by
  have hge : ∀ k, (b - 1) * T ≤ bucketMax T a k := fun k => by
    have hmono' : a 0 ≤ a k := mono_of_step hmono (Nat.zero_le k)
    exact Nat.le_trans h0 (Nat.le_trans hmono' (le_bucketMax T a k))
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have := bucketMax_apart T a k; have := hge k
    simp only [bucketNominal]; omega
  · have := bucketMax_le hb hmono hB k
    simp only [bucketNominal]; omega
  · have := le_bucketMax T a k
    simp only [bucketNominal]; omega

/-! ## Rule 6, from token buckets -/

/-- **Rule 6's release premise, from token buckets.** Each task of level `U`
or a more urgent one releases a token-bucket stream of burst `b i` at its
period, states its jitter as `(b i − 1)·period`, and its first release is no
earlier than that jitter; its nominal times are `bucketNominal`. Then the
releases meet `Releases period jitter`, which is `ObeysCut.releases`, the
release premise `answer_sound` reads through `Runs`. A run's nominal times
are bookkeeping that no executor observes, so a run that releases these
streams can always be given them. -/
theorem releases_of_buckets {n : Nat} {c : Core n} {r : CoreRun n} {U : Nat} (b : Fin n → Nat)
    (hb : ∀ i, 1 ≤ b i) (hJ : ∀ i, (c.task i).jitter = (b i - 1) * (c.task i).period)
    (hmono : ∀ i k, r.release i k ≤ r.release i (k + 1))
    (hB : ∀ i, (c.task i).level ≤ U → Bucket (c.task i).period (b i) (r.release i))
    (h0 : ∀ i, (c.task i).level ≤ U → (c.task i).jitter ≤ r.release i 0)
    (hnom : ∀ i, (c.task i).level ≤ U →
      r.nominal i = bucketNominal (c.task i).period (c.task i).jitter (r.release i)) :
    ∀ i, (c.task i).level ≤ U →
      Releases (c.task i).period (c.task i).jitter (r.nominal i) (r.release i) := by
  intro i hi
  rw [hnom i hi, hJ i]
  exact bucket_releases (hb i) (hmono i) (hB i hi) (hJ i ▸ h0 i hi)

/-! ## A burst of 3 at one instant -/

namespace Example

/-- Three releases at 20, then one every 10. -/
def burst3 (k : Nat) : Nat := 20 + (k - 2) * 10

theorem burst3_bucket : Bucket 10 3 burst3 := by
  intro i k hik
  have : burst3 k - burst3 i = ((k - 2) - (i - 2)) * 10 := by unfold burst3; omega
  rw [this, Nat.mul_div_cancel _ (by decide)]
  omega

/-- **Not vacuous**: with `T = 10`, `b = 3`, the burst meets `Releases 10 20`. -/
theorem burst3_releases : Releases 10 20 (bucketNominal 10 20 burst3) burst3 :=
  bucket_releases (b := 3) (by decide) (fun k => by unfold burst3; omega) burst3_bucket (by decide)

/-- Its nominal releases are 0, 10, 20, 30, …: the three at 20 are late by
20, 10 and 0. -/
theorem burst3_nominal :
    (List.range 5).map (bucketNominal 10 20 burst3) = [0, 10, 20, 30, 40] := by decide

end Example

end RlmProofs.Rta
