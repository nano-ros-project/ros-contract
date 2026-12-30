import RlmProofs.Link.SystemTrace

/-!
# Sampled hops: the freshness invariant on job indices (#225 (A), format 19)

A route with a **sampled hop** crosses a stream into a **cache**, which a timer
task reads. That task is not released by the stream: it ticks on its own clock
and reads the latest value that has arrived. So the change shows on its output
only when (1) a value that reflects the change has arrived, (2) the reader has
been released after that, and (3) every value arriving later also reflects it.

(3) is not a fact about the stream. Later arrivals come from later producer
jobs, and whether those reflect the change depends on everything upstream. So
this file proves it as a **route-level invariant on job indices**.
- Each task of the route has a **lineage**: the index of the route's first
  input that its job `a` consumed, through the streams it took from.
- The change is that input at index `k0`, and every later one.
- A job is fresh when its lineage is at least `k0`.

Lineages are monotone: a later job consumes a later input. A releasing stream
maps consumer job `j` to producer job `σ j`, increasing. A cache maps reader job
`a` to the latest arrival before its release, increasing when arrivals are in
emission order and releases are in order. So freshness is upward closed, which
is what (3) needs, with no appeal to message identities.

The invariant (`FreshBy`): the lineage is monotone, and some fresh job is
released by `τ`.
- **Releasing stream** (`fresh_release`): consumer job `j` with `σ j` the
  producer's fresh job is released by `τ + R + dmax`.
- **Cache** (`fresh_cache`): that value arrives by `τ + R + dmax`. The reader's
  next nominal release after the arrival comes within `Tmax`, and its release
  within `J` more, so a fresh reader job is released by
  `τ + R + dmax + Tmax + J`.
- **Timer premise** (`next_nominal`): the reader's nominal releases are at most
  `Tmax` apart, the first at most `Tmax` from the start. That is weaker than
  exact periodicity and absorbs clock drift; `Tmax = P` on a clock that does
  not drift.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Rta

/-- `f` is monotone. -/
def Mono (f : Nat → Nat) : Prop := ∀ a b, a ≤ b → f a ≤ f b

theorem mono_of_succ {f : Nat → Nat} (h : ∀ j, f j ≤ f (j + 1)) : Mono f := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h _)

theorem mono_of_strict {f : Nat → Nat} (h : ∀ j, f j < f (j + 1)) : Mono f :=
  mono_of_succ fun j => Nat.le_of_lt (h j)

/-- A strictly increasing map grows at least as fast as the identity. -/
theorem le_of_strict {f : Nat → Nat} (h : ∀ j, f j < f (j + 1)) : ∀ j, j ≤ f j
  | 0 => Nat.zero_le _
  | j + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (le_of_strict h j) (h j))

theorem Mono.comp {f g : Nat → Nat} (hf : Mono f) (hg : Mono g) : Mono (f ∘ g) :=
  fun _ _ h => hf _ _ (hg _ _ h)

/-- **A task's freshness**: its lineage is monotone, and a job whose lineage
reaches `k0` is released by `τ`. -/
def FreshBy (rel lin : Nat → Nat) (k0 τ : Nat) : Prop :=
  Mono lin ∧ ∃ a, rel a ≤ τ ∧ k0 ≤ lin a

/-! ## The timer premise -/

/-- **The next nominal release**: with nominal releases at most `Tmax` apart,
the first at most `Tmax` from the start, and growing without bound, some
nominal release falls in `[t, t + Tmax]`. -/
theorem next_nominal {nom : Nat → Nat} {Tmax : Nat} (h0 : nom 0 ≤ Tmax)
    (hgap : ∀ k, nom (k + 1) ≤ nom k + Tmax) (hup : ∀ t, ∃ k, t ≤ nom k) (t : Nat) :
    ∃ k, t ≤ nom k ∧ nom k ≤ t + Tmax := by
  obtain ⟨k, hk, hmin⟩ := exists_least (hup t)
  refine ⟨k, hk, ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    have hlt : ¬ t ≤ nom k' := fun h => absurd (hmin k' h) (by omega)
    have := hgap k'
    omega

/-- Nominal releases at least `T > 0` apart grow without bound. -/
theorem nominal_unbounded {nom : Nat → Nat} {T : Nat} (hT : 0 < T) (hap : ∀ k, nom k + T ≤ nom (k + 1))
    (t : Nat) : ∃ k, t ≤ nom k :=
  ⟨t, le_of_strict (fun j => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hT) (hap j)) t⟩

/-! ## The latest arrival -/

theorem latest_exists {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) (r : Nat) :
    ∃ j, r < arr (j + 1) ∧ ∀ u, r < arr (u + 1) → j ≤ u :=
  exists_least ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (hgrow _)⟩

/-- The latest arrival at or before `r`: the least `j` whose successor arrives
after `r`. -/
noncomputable def latest (arr : Nat → Nat) (hgrow : ∀ j, j ≤ arr j) (r : Nat) : Nat :=
  Classical.choose (latest_exists hgrow r)

theorem latest_after {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) (r : Nat) :
    r < arr (latest arr hgrow r + 1) :=
  (Classical.choose_spec (latest_exists hgrow r)).1

theorem latest_least {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) {r u : Nat} (hu : r < arr (u + 1)) :
    latest arr hgrow r ≤ u :=
  (Classical.choose_spec (latest_exists hgrow r)).2 u hu

/-- With arrivals in order, every arrival at or before `r` is at or before the
latest. -/
theorem le_latest {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) (hord : Mono arr) {r j : Nat}
    (hj : arr j ≤ r) : j ≤ latest arr hgrow r := by
  apply Nat.not_lt.mp
  intro hlt
  have h1 := latest_after hgrow r
  have h2 : arr (latest arr hgrow r + 1) ≤ arr j := hord _ _ hlt
  omega

/-- The latest arrival grows with `r`. -/
theorem latest_mono {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) : Mono (latest arr hgrow) := by
  intro r r' hr
  exact latest_least hgrow (Nat.lt_of_le_of_lt hr (latest_after hgrow r'))

/-! ## Arrivals in order, from the case facts -/

/-- **The decidable order condition.** Producer job `k` is released in
`[nom k, nom k + J]`, nominal releases at least `P` apart. Its message is
emitted no earlier than `best` after its release and no later than `R` after
it, and arrives `d ∈ [dmin, dmax]` later. If `P + best + dmin ≥ J + R + dmax`,
the arrivals are in emission order. That is
`P - (J + R - best) ≥ dmax - dmin`, which `dmin = dmax` meets whenever
`P + best ≥ J + R`. -/
theorem arrivals_in_order {nom rel σ e d : Nat → Nat} {Donep : Nat → Nat → Prop}
    {P J R best dmin dmax : Nat} (hap : ∀ k, nom k + P ≤ nom (k + 1)) (hearly : ∀ k, nom k ≤ rel k)
    (hlate : ∀ k, rel k ≤ nom k + J) (hσ : ∀ j, σ j < σ (j + 1))
    (hbest : ∀ j, rel (σ j) + best ≤ e j) (hdone : ∀ k, Donep k (rel k + R))
    (hemits : ∀ j t, Donep (σ j) t → e j ≤ t) (hdmin : ∀ j, dmin ≤ d j) (hdmax : ∀ j, d j ≤ dmax)
    (hcond : J + R + dmax ≤ P + best + dmin) : Mono fun j => e j + d j := by
  have hnom : Mono nom := mono_of_succ fun k => Nat.le_trans (Nat.le_add_right _ _) (hap k)
  refine mono_of_succ fun j => ?_
  have h1 := hemits j _ (hdone (σ j))
  have h2 := hlate (σ j)
  have h3 := hdmax j
  have h4 := hbest (j + 1)
  have h5 := hearly (σ (j + 1))
  have h6 := hdmin (j + 1)
  have h7 : nom (σ j) + P ≤ nom (σ (j + 1)) :=
    Nat.le_trans (hap (σ j)) (hnom _ _ (hσ j))
  show e j + d j ≤ e (j + 1) + d (j + 1)
  omega

/-- **Arrivals grow with the index**: nominal releases at least `P > 0` apart,
a message emitted no earlier than its job's release. -/
theorem arrivals_grow {nom rel σ e d : Nat → Nat} {P best : Nat} (hP : 0 < P)
    (hap : ∀ k, nom k + P ≤ nom (k + 1)) (hearly : ∀ k, nom k ≤ rel k) (hσ : ∀ j, σ j < σ (j + 1))
    (hbest : ∀ j, rel (σ j) + best ≤ e j) (j : Nat) : j ≤ e j + d j := by
  have h1 := le_of_strict hσ j
  have h2 := le_of_strict (fun k => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hP) (hap k)) (σ j)
  have h3 := hearly (σ j)
  have h4 := hbest j
  omega

/-- Some arrival at or before `r` makes the latest one so. -/
theorem latest_arrived {arr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) (hord : Mono arr) {r j : Nat}
    (hj : arr j ≤ r) : arr (latest arr hgrow r) ≤ r := by
  have hle := le_latest hgrow hord hj
  cases hl : latest arr hgrow r with
  | zero => rw [hl] at hle; obtain rfl : j = 0 := by omega
            exact hj
  | succ l =>
    apply Nat.not_lt.mp
    intro hlt
    have := latest_least hgrow (u := l) hlt
    omega

/-- **A cache reader's lineage**: the lineage of the producer job whose value
it reads, the latest arrival at its release, or `0` if nothing has arrived. A
fresh lineage is positive, so a job that read nothing is never fresh. -/
noncomputable def cacheLin (linp σ arr : Nat → Nat) (hgrow : ∀ j, j ≤ arr j) (relr : Nat → Nat)
    (a : Nat) : Nat :=
  if arr (latest arr hgrow (relr a)) ≤ relr a then linp (σ (latest arr hgrow (relr a))) else 0

theorem cacheLin_mono {linp σ arr relr : Nat → Nat} (hgrow : ∀ j, j ≤ arr j) (hord : Mono arr)
    (hl : Mono linp) (hσ : Mono σ) (hin : Mono relr) : Mono (cacheLin linp σ arr hgrow relr) := by
  intro a b hab
  unfold cacheLin
  split
  · next ha =>
    have hb : arr (latest arr hgrow (relr a)) ≤ relr b := Nat.le_trans ha (hin _ _ hab)
    simp only [latest_arrived hgrow hord hb, ↓reduceIte]
    exact hl _ _ (hσ _ _ (le_latest hgrow hord hb))
  · exact Nat.zero_le _

/-! ## The two hops -/

/-- **A releasing stream keeps freshness.** The producer's fresh job `p`
emits by its release plus `R`, losing nothing, so the consumer job that takes
it, released at the arrival, is fresh by `τ + R + dmax`. -/
theorem fresh_release {relp relc linp σ e d : Nat → Nat} {Donep : Nat → Nat → Prop}
    {k0 τ R dmax : Nat} (hf : FreshBy relp linp k0 τ)
    (hdone : ∀ j, Donep j (relp j + R)) (hemits : ∀ j t, Donep (σ j) t → e j ≤ t)
    (hdmax : ∀ j, d j ≤ dmax) (hrel : ∀ j, relc j = e j + d j)
    (hloss : ∀ k, ∃ j, σ j = k) (hσ : ∀ j, σ j < σ (j + 1)) :
    FreshBy relc (linp ∘ σ) k0 (τ + R + dmax) := by
  obtain ⟨hmono, p, hp, hk⟩ := hf
  obtain ⟨j, rfl⟩ := hloss p
  refine ⟨hmono.comp (mono_of_strict hσ), j, ?_, hk⟩
  have he := hemits j _ (hdone (σ j))
  rw [hrel j]
  have := hdmax j
  omega

/-- **A cache keeps freshness.** The producer's fresh job's value arrives by
`τ + R + dmax`. The reader's next nominal release after that arrival is within
`Tmax`, its release within `J` more, and it reads the latest arrival, which is
that value or a later one. -/
theorem fresh_cache {relp linp σ e d nom relr : Nat → Nat} {Donep : Nat → Nat → Prop}
    {k0 τ R dmax Tmax J : Nat} (hf : FreshBy relp linp k0 τ)
    (hdone : ∀ j, Donep j (relp j + R)) (hemits : ∀ j t, Donep (σ j) t → e j ≤ t)
    (hdmax : ∀ j, d j ≤ dmax) (hloss : ∀ k, ∃ j, σ j = k) (hσ : ∀ j, σ j < σ (j + 1))
    (hgrow : ∀ j, j ≤ e j + d j) (hord : Mono fun j => e j + d j)
    (h0 : nom 0 ≤ Tmax) (hgap : ∀ k, nom (k + 1) ≤ nom k + Tmax) (hup : ∀ t, ∃ k, t ≤ nom k)
    (hearly : ∀ a, nom a ≤ relr a) (hlate : ∀ a, relr a ≤ nom a + J) (hin : Mono relr) :
    FreshBy relr (cacheLin linp σ (fun j => e j + d j) hgrow relr) k0
      (τ + R + dmax + Tmax + J) := by
  obtain ⟨hmono, p, hp, hk⟩ := hf
  obtain ⟨j, rfl⟩ := hloss p
  have he := hemits j _ (hdone (σ j))
  have harr : e j + d j ≤ τ + R + dmax := by have := hdmax j; omega
  obtain ⟨a, ha₁, ha₂⟩ := next_nominal h0 hgap hup (e j + d j)
  refine ⟨cacheLin_mono hgrow hord hmono (mono_of_strict hσ) hin, a, ?_, ?_⟩
  · have := hlate a
    omega
  · have hread : e j + d j ≤ relr a := Nat.le_trans ha₁ (hearly a)
    have hj := le_latest hgrow hord hread
    unfold cacheLin
    simp only [latest_arrived hgrow hord hread, ↓reduceIte]
    exact Nat.le_trans hk (hmono _ _ (mono_of_strict hσ _ _ hj))

end RlmProofs.Link
