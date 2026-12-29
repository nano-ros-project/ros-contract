import RlmProofs.Check.Chain

/-!
# Fact monotonicity of the chain checks, and where a run breaks it

The chain checks (`seriesCheck`, `latestCheck`, `earliestCheck`,
`graphCheck`) add stated step bounds, so a smaller stated bound never fails a
check that a larger one passed, and an unstated step never passes one that a
stated step failed (`seriesCheck_easier` and its siblings).

That is monotonicity of the *check*. A *run* whose every step is at least as
fast can still bring the change out later, when a hop does not keep the order
of what it delivers: a new value delivered sooner than an old one is then
overwritten by it (`Example.faster_hop_keeps_old`). So the run-level
statement needs the order premises of `Compose/Order.lean` (`InOrder`, and
`PathOrder` for a path): a hop and a path that keep order, as a cache that
keeps the newest value or logical execution time give.
-/

namespace RlmProofs.Check

variable {ι : Type}

/-- **Step bounds at least as easy**: every bound stated under `stated` is
stated under `stated'`, no larger. An unstated bound under `stated` may be
anything under `stated'`, since a stated bound is at least as strong as none. -/
def StatedEasier (stated' stated : ι → Option Nat) : Prop :=
  ∀ i b, stated i = some b → ∃ b', stated' i = some b' ∧ b' ≤ b

theorem total_easier {stated stated' : ι → Option Nat} (h : StatedEasier stated' stated) :
    ∀ {r : List ι} {s : Nat}, total stated r = some s → ∃ s', total stated' r = some s' ∧ s' ≤ s := by
  intro r
  induction r with
  | nil => intro s hs; exact ⟨0, rfl, by simp [total] at hs; omega⟩
  | cons i r ih =>
    intro s hs
    cases hb : stated i with
    | none => simp [total, hb] at hs
    | some b =>
      cases hq : total stated r with
      | none => simp [total, hb, hq] at hs
      | some q =>
        have hs' : b + q = s := by simpa [total, hb, hq] using hs
        obtain ⟨b', hb', hbb⟩ := h i b hb
        obtain ⟨q', hq', hqq⟩ := ih hq
        exact ⟨b' + q', by simp [total, hb', hq'], by omega⟩

theorem seriesCheck_easier {stated stated' : ι → Option Nat} (h : StatedEasier stated' stated)
    {B : Nat} {r : List ι} (hc : seriesCheck stated B r = true) : seriesCheck stated' B r = true := by
  obtain ⟨s, hs, hle⟩ := seriesCheck_iff.mp hc
  obtain ⟨s', hs', hle'⟩ := total_easier h hs
  exact seriesCheck_iff.mpr ⟨s', hs', Nat.le_trans hle' hle⟩

theorem latestCheck_easier {stated stated' : ι → Option Nat} (h : StatedEasier stated' stated)
    {B : Nat} {routes : List (List ι)} (hc : latestCheck stated B routes = true) :
    latestCheck stated' B routes = true :=
  List.all_eq_true.mpr fun r hr => seriesCheck_easier h (List.all_eq_true.mp hc r hr)

theorem countP_mono {α : Type} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p ≤ l.countP q := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · simp only [h a hp, ↓reduceIte]
      exact Nat.add_le_add_right ih 1

theorem earliestCheck_easier {stated stated' : ι → Option Nat} (h : StatedEasier stated' stated)
    {f B : Nat} {routes : List (List ι)} (hc : earliestCheck stated f B routes = true) :
    earliestCheck stated' f B routes = true := by
  unfold earliestCheck at hc ⊢
  simp only [decide_eq_true_eq] at hc ⊢
  exact Nat.lt_of_lt_of_le hc (countP_mono (fun r => seriesCheck_easier h) routes)

theorem graphCheck_easier {stated stated' : ι → Option Nat} (h : StatedEasier stated' stated)
    {edges : List (Edge ι)} {value : Nat → Nat} (hc : graphCheck stated edges value = true) :
    graphCheck stated' edges value = true := by
  unfold graphCheck at hc ⊢
  refine List.all_eq_true.mpr fun e he => ?_
  have := List.all_eq_true.mp hc e he
  cases hb : stated e.step with
  | none => simp [hb] at this
  | some b =>
    simp only [hb, decide_eq_true_eq] at this
    obtain ⟨b', hb', hbb⟩ := h e.step b hb
    simp only [hb', decide_eq_true_eq]
    omega

/-- **Not vacuous**: a route the check accepts at step bounds of 3 it accepts
at 2. -/
example : seriesCheck (fun _ : Nat => some 2) 6 [0, 1] = true :=
  seriesCheck_easier (stated := fun _ : Nat => some 3)
    (fun _ b hb => ⟨2, rfl, by simp at hb; omega⟩) (by decide)

namespace Example

/-- A message on one hop: when it was published, when it arrived, and whether
it reflects the change. -/
structure Msg where
  pub : Nat
  arr : Nat
  new : Bool
  deriving DecidableEq, Repr

/-- What a cache that keeps the last arrival holds at `t`; of two arrivals at
one instant, the later in the list. -/
def cacheAt (ms : List Msg) (t : Nat) : Option Msg :=
  ms.foldl (fun acc m => if m.arr ≤ t ∧ acc.all (fun a => a.arr ≤ m.arr) then some m else acc) none

/-- From `T` to `H`, the cache holds a value that reflects the change. -/
def holdsNewFrom (ms : List Msg) (T H : Nat) : Bool :=
  (List.range' T (H + 1 - T)).all fun t => (cacheAt ms t).any (·.new)

/-- The hop keeps order: what arrives later was published no earlier. -/
def inOrder (ms : List Msg) : Bool :=
  ms.all fun x => ms.all fun y => !(decide (x.arr < y.arr)) || decide (x.pub ≤ y.pub)

/-- Run `ms'` is at least as fast as `ms`: the same messages, each delivered
no slower. -/
def faster (ms' ms : List Msg) : Bool :=
  ms'.length == ms.length && (ms'.zip ms).all fun (a, b) =>
    a.pub == b.pub && a.new == b.new && decide (a.arr - a.pub ≤ b.arr - b.pub)

/-- An old value published at 0 and a new one published at 1, each taking 3. -/
def slowRun : List Msg := [⟨0, 3, false⟩, ⟨1, 4, true⟩]

/-- The same, the new value taking 1: it arrives at 2, before the old one. -/
def fastRun : List Msg := [⟨0, 3, false⟩, ⟨1, 2, true⟩]

/-- **A faster hop can keep the old value.** Every message of `fastRun` is
delivered no slower than in `slowRun`, and `slowRun` holds the new value from
4 on; `fastRun` never does up to 20, because the old value arrives after the
new one and replaces it. `fastRun` breaks the hop's order, `slowRun` keeps
it: the order premise is what makes a faster run no worse. -/
theorem faster_hop_keeps_old :
    faster fastRun slowRun = true ∧ inOrder slowRun = true ∧ inOrder fastRun = false ∧
    holdsNewFrom slowRun 4 20 = true ∧ ∀ T < 21, holdsNewFrom fastRun T 20 = false := by
  decide

end Example

end RlmProofs.Check
