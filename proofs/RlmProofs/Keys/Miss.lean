import RlmProofs.Keys.Paths

/-!
# A path's weakly-hard miss window: `miss { max, in, max_consecutive }`

4.3: in every window of `in` consecutive activations of the path at most
`max` miss their deadline, and no run of misses is longer than
`max_consecutive`. An activation's deadline is the path's `max_latency` `L`,
release to publish, as `PathLatency` judges it: activation `a`, released at
`r`, misses when some output has no emit of it in `[r, r + L]`.

Judged up to `h`: an activation is judged once its deadline `r + L` is
inside the prefix, and a window is judged once every activation in it is.
Activations are numbered by `release`'s count, so `w, w + 1, …` are
consecutive activations.
-/

namespace RlmProofs.Keys

open Trace

/-- Activation `a` is judged up to `h`: released at some `r` with
`r + L ≤ h`. -/
def ActJudged (σ : Trace) (N : NodeName) (P : PathName) (L : Duration) (h : Time) (a : Nat) : Prop :=
  ∃ r, σ.Has (.release N P a) r ∧ r + L ≤ h

/-- Activation `a` misses its deadline, judged up to `h`: released at `r` with
`r + L ≤ h`, and some output has no emit of it in `[r, r + L]`. -/
def ActMissed (σ : Trace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Duration)
    (h : Time) (a : Nat) : Prop :=
  ∃ r, σ.Has (.release N P a) r ∧ r + L ≤ h ∧
    ∃ E ∈ outs, ∀ m t, σ.Has (.emit N P a E m) t → ¬ (r ≤ t ∧ t ≤ r + L)

/-- How many of `w, w + 1, …, w + K - 1` `p` holds of. -/
def countWin (p : Nat → Bool) (w K : Nat) : Nat := ((List.range K).filter fun j => p (w + j)).length

open Classical in
/-- **`miss { max = mx, in = K, max_consecutive = c }`** on a path, judged up
to `h`: every judged window of `K` consecutive activations holds at most
`mx` misses, and every judged run of `c + 1` holds an activation that met
its deadline. -/
def Miss (σ : Trace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Duration)
    (mx K c : Nat) (h : Time) : Prop :=
  (∀ w, (∀ j, j < K → ActJudged σ N P L h (w + j)) →
    countWin (fun a => decide (ActMissed σ N P outs L h a)) w K ≤ mx) ∧
  (∀ w, (∀ j, j < c + 1 → ActJudged σ N P L h (w + j)) →
    ∃ j, j < c + 1 ∧ ¬ ActMissed σ N P outs L h (w + j))

/-! ## Checker -/

def actJudgedB (ft : FTrace) (N : NodeName) (P : PathName) (L : Duration) (h : Time) (a : Nat) : Bool :=
  (releases ft N P).any fun (a', r) => a' == a && decide (r + L ≤ h)

def actMissedB (ft : FTrace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Duration)
    (h : Time) (a : Nat) : Bool :=
  (releases ft N P).any fun (a', r) => a' == a && decide (r + L ≤ h) && outs.any fun E =>
    !((emits ft N P).any fun (a'', E', _, t) => a'' == a && E' == E && decide (r ≤ t) && decide (t ≤ r + L))

/-- A judged window starts at a released activation, so only those starts are
looked at; a window of none is never broken. -/
def missB (ft : FTrace) (N : NodeName) (P : PathName) (outs : List EndpointName) (L : Duration)
    (mx K c : Nat) (h : Time) : Bool :=
  ((releases ft N P).all fun (w, _) =>
    !((List.range K).all fun j => actJudgedB ft N P L h (w + j)) ||
      decide (countWin (actMissedB ft N P outs L h) w K ≤ mx)) &&
  (releases ft N P).all fun (w, _) =>
    !((List.range (c + 1)).all fun j => actJudgedB ft N P L h (w + j)) ||
      (List.range (c + 1)).any fun j => !actMissedB ft N P outs L h (w + j)

theorem actJudgedB_iff (ft : FTrace) (N : NodeName) (P : PathName) (L : Duration) (h : Time) (a : Nat) :
    actJudgedB ft N P L h a = true ↔ ActJudged ft.toTrace N P L h a := by
  simp only [actJudgedB, ActJudged, List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, mem_releases]
  constructor
  · rintro ⟨a', r, hr, rfl, hh⟩; exact ⟨r, hr, hh⟩
  · rintro ⟨r, hr, hh⟩; exact ⟨a, r, hr, rfl, hh⟩

theorem emitWithinB_iff (ft : FTrace) (N : NodeName) (P : PathName) (a : Nat) (E : EndpointName)
    (r : Time) (L : Duration) :
    ((emits ft N P).any fun (a'', E', _, t) =>
      a'' == a && E' == E && decide (r ≤ t) && decide (t ≤ r + L)) = true ↔
    ∃ m t, ft.toTrace.Has (.emit N P a E m) t ∧ r ≤ t ∧ t ≤ r + L := by
  simp only [List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    mem_emits]
  constructor
  · rintro ⟨_, _, m, t, he, ⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩
    exact ⟨m, t, he, h₁, h₂⟩
  · rintro ⟨m, t, he, h₁, h₂⟩
    exact ⟨a, E, m, t, he, ⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩

theorem actMissedB_iff (ft : FTrace) (N : NodeName) (P : PathName) (outs : List EndpointName)
    (L : Duration) (h : Time) (a : Nat) :
    actMissedB ft N P outs L h a = true ↔ ActMissed ft.toTrace N P outs L h a := by
  have hno : ∀ r E, (!((emits ft N P).any fun (a'', E', _, t) =>
      a'' == a && E' == E && decide (r ≤ t) && decide (t ≤ r + L))) = true ↔
      ∀ m t, ft.toTrace.Has (.emit N P a E m) t → ¬ (r ≤ t ∧ t ≤ r + L) := by
    intro r E
    rw [Bool.not_eq_true', ← Bool.not_eq_true, emitWithinB_iff]
    constructor
    · intro hn m t he hw; exact hn ⟨m, t, he, hw⟩
    · rintro hn ⟨m, t, he, hw⟩; exact hn m t he hw
  unfold actMissedB ActMissed
  simp only [List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    mem_releases]
  constructor
  · rintro ⟨a', r, hr, ⟨⟨rfl, hh⟩, E, hE, hn⟩⟩
    exact ⟨r, hr, hh, E, hE, (hno r E).mp hn⟩
  · rintro ⟨r, hr, hh, E, hE, hn⟩
    exact ⟨a, r, hr, ⟨⟨rfl, hh⟩, E, hE, (hno r E).mpr hn⟩⟩

theorem countWin_congr {p q : Nat → Bool} {w K : Nat} (hpq : ∀ j, j < K → p (w + j) = q (w + j)) :
    countWin p w K = countWin q w K := by
  unfold countWin
  congr 1
  apply List.filter_congr
  intro j hj
  exact hpq j (List.mem_range.mp hj)

theorem missB_iff (ft : FTrace) (N : NodeName) (P : PathName) (outs : List EndpointName)
    (L : Duration) (mx K c : Nat) (h : Time) :
    missB ft N P outs L mx K c h = true ↔ Miss ft.toTrace N P outs L mx K c h := by
  classical
  have hcount : ∀ w, countWin (actMissedB ft N P outs L h) w K =
      countWin (fun a => decide (ActMissed ft.toTrace N P outs L h a)) w K := fun w =>
    countWin_congr fun j _ => by
      rw [Bool.eq_iff_iff, actMissedB_iff, decide_eq_true_iff]
  have hjudged : ∀ w n, ((List.range n).all fun j => actJudgedB ft N P L h (w + j)) = true ↔
      ∀ j, j < n → ActJudged ft.toTrace N P L h (w + j) := fun w n => by
    simp only [List.all_eq_true, List.mem_range, actJudgedB_iff]
  simp only [missB, Miss, Bool.and_eq_true, List.all_eq_true, Prod.forall, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, List.mem_range, mem_releases]
  constructor
  · rintro ⟨H₁, H₂⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [countWin]
      · obtain ⟨r, hr, _⟩ := hw 0 hK
        rcases H₁ w r (by simpa using hr) with e | e
        · rw [← Bool.not_eq_true, hjudged] at e; exact absurd hw e
        · rw [← hcount]; exact e
    · obtain ⟨r, hr, _⟩ := hw 0 (Nat.succ_pos _)
      rcases H₂ w r (by simpa using hr) with e | ⟨j, hj, hm⟩
      · rw [← Bool.not_eq_true, hjudged] at e; exact absurd hw e
      · refine ⟨j, hj, fun hx => ?_⟩
        rw [← actMissedB_iff] at hx
        rw [hx] at hm; exact absurd hm (by decide)
  · rintro ⟨H₁, H₂⟩
    refine ⟨fun w _ _ => ?_, fun w _ _ => ?_⟩
    · by_cases hw : ((List.range K).all fun j => actJudgedB ft N P L h (w + j)) = true
      · exact Or.inr (by rw [hcount]; exact H₁ w ((hjudged w K).mp hw))
      · exact Or.inl (by simpa using hw)
    · by_cases hw : ((List.range (c + 1)).all fun j => actJudgedB ft N P L h (w + j)) = true
      · obtain ⟨j, hj, hm⟩ := H₂ w ((hjudged w (c + 1)).mp hw)
        refine Or.inr ⟨j, hj, ?_⟩
        cases hx : actMissedB ft N P outs L h (w + j)
        · rfl
        · exact absurd ((actMissedB_iff ..).mp hx) hm
      · exact Or.inl (by simpa using hw)

end RlmProofs.Keys
