import RlmProofs.Link.RunTrace
import RlmProofs.Check.OwnTailBursts
import RlmProofs.Check.OwnTailExample

/-!
# A run's trace when a path's response ends with its callback

`Link.RunTrace` emits at the instant a job is done (`r_ends: "job"`). A path
whose response ends with its callback (`r_ends: "callback"`), which is what
nano-ros's certificate rows use, emits when the job's callback is done
(`TailSplit.callbackDone`), before the tail it causes.

`traceBy r b done` is the trace with a path's emits at the first instant, at
or after the release, at which `done` holds of the job; `done` only has to be
monotone. `traceTail r b S` is the case `done = S.callbackDone`.

* `pathLatency_of_done`: a bound from the release on `done` is
  `Keys.PathLatency` on `traceBy`;
* `pathLatency_of_answerOwnTail`, `pathLatency_of_answerAllOwnTail`: a
  `bounded` answer from the actual release of the own-tail checks gives it on
  `traceTail`, for every run obeying the checks' rules and every way its
  jobs split into callback and tail.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta

variable {n : Nat}

/-- `done` holds of job `j` first at `t`, at or after its release. -/
def DoneAt (r : CoreRun n) (done : Job n → Nat → Prop) (j : Job n) (t : Nat) : Prop :=
  r.release j.task j.index ≤ t ∧ done j t ∧ ∀ u, r.release j.task j.index ≤ u → u < t → ¬ done j u

/-- **The trace of a run, with emits when `done` first holds.** -/
def traceBy (r : CoreRun n) (b : Binding n) (done : Job n → Nat → Prop) : Trace := fun te =>
  match te.ev with
  | .release N P k => ∃ i, b.node i = N ∧ b.path i = P ∧ te.t = r.release i k
  | .emit N P k E m => ∃ i, b.node i = N ∧ b.path i = P ∧ E ∈ b.outs i ∧ m = b.msg i k E ∧
      DoneAt r done ⟨i, k⟩ te.t
  | _ => False

theorem traceBy_release {r : CoreRun n} {b : Binding n} (hb : b.Injective) {done : Job n → Nat → Prop}
    {i : Fin n} {k t : Nat} :
    (traceBy r b done).Has (.release (b.node i) (b.path i) k) t ↔ t = r.release i k := by
  constructor
  · rintro ⟨i', h₁, h₂, rfl⟩
    rw [hb i' i h₁ h₂]
  · rintro rfl
    exact ⟨i, rfl, rfl, rfl⟩

theorem traceBy_emit {r : CoreRun n} {b : Binding n} (hb : b.Injective) {done : Job n → Nat → Prop}
    {i : Fin n} {k : Nat} {E : EndpointName} {m : MsgId} {t : Nat} :
    (traceBy r b done).Has (.emit (b.node i) (b.path i) k E m) t ↔
      E ∈ b.outs i ∧ m = b.msg i k E ∧ DoneAt r done ⟨i, k⟩ t := by
  constructor
  · rintro ⟨i', h₁, h₂, h₃⟩
    rw [hb i' i h₁ h₂] at h₃
    exact h₃
  · intro h
    exact ⟨i, rfl, rfl, h⟩

theorem doneAt_of {r : CoreRun n} {done : Job n → Nat → Prop} {j : Job n} {u : Nat}
    (hu : r.release j.task j.index ≤ u) (hd : done j u) : ∃ t, DoneAt r done j t ∧ t ≤ u := by
  classical
  obtain ⟨x, hxu, ⟨hax, hx⟩, hmin⟩ := Monitor.exists_least
    (fun x => r.release j.task j.index ≤ x ∧ done j x) u ⟨u, Nat.le_refl _, hu, hd⟩
  exact ⟨x, ⟨hax, hx, fun v hv hvx hdv => hmin v hvx ⟨hv, hdv⟩⟩, hxu⟩

/-- **A bound from the release on `done` is `PathLatency` on the trace.** -/
theorem pathLatency_of_done {r : CoreRun n} {b : Binding n} (hb : b.Injective)
    {done : Job n → Nat → Prop} {i : Fin n} {R : Nat} (hR : ∀ k, done ⟨i, k⟩ (r.release i k + R))
    (h : Nat) : PathLatency (traceBy r b done) (b.node i) (b.path i) (b.outs i) R h := by
  intro a t₀ ht₀ _ E hE
  rw [traceBy_release hb] at ht₀
  subst ht₀
  obtain ⟨t, he, ht⟩ := doneAt_of (j := ⟨i, a⟩) (Nat.le_add_right _ _) (hR a)
  exact ⟨b.msg i a E, t, (traceBy_emit hb).mpr ⟨hE, rfl, he⟩, he.1, ht⟩

/-- `traceOf` is `traceBy` with `done` the job's completion. -/
theorem traceOf_eq_traceBy (r : CoreRun n) (b : Binding n) :
    traceOf r b = traceBy r b (fun j t => r.schedule.completed_by j t) := rfl

/-- **The trace of a run whose paths end with their callback.** -/
def traceTail {f : Check.CoreFacts n} {tc : Fin n → Nat} (r : CoreRun n) (b : Binding n)
    (S : Check.TailSplit f tc r) : Trace :=
  traceBy r b S.callbackDone

/-- **From the own-tail check**: a `bounded` answer from the actual release
gives `PathLatency` on the trace with callback-ending emits, for every run
obeying its rules and every split of its jobs. -/
theorem pathLatency_of_answerOwnTail {f : Check.CoreFacts n} {tc : Option (Fin n → Nat)}
    {tl : Option (Check.TailLock n)} {i : Fin n} {w : Check.Found} {R : Nat}
    (ha : Check.answerOwnTail f tc tl i w .actual R = .bounded) {b : Binding n} (hb : b.Injective) :
    ∃ c : Core n, c.task = (Check.effectiveTask f tc).task ∧
      ∀ r, Check.Runs (Check.effectiveTask f tc) c r →
        ∀ S : Check.TailSplit f (tc.getD fun _ => 0) r, ∀ h,
          PathLatency (traceTail r b S) (b.node i) (b.path i) (b.outs i) R h := by
  obtain ⟨c, hc, hall⟩ := Check.answerOwnTail_sound ha
  exact ⟨c, hc, fun r hr S h => pathLatency_of_done hb (hall r hr S) h⟩

/-- **From the own-tail check over the whole core.** -/
theorem pathLatency_of_answerAllOwnTail {f : Check.CoreFacts n} {tc : Option (Fin n → Nat)}
    {tl : Option (Check.TailLock n)} {w : Fin n → Check.Found} {R : Fin n → Nat} {i : Fin n}
    (ha : Check.answerAllOwnTail f tc tl w .actual R i = .bounded) {b : Binding n} (hb : b.Injective) :
    ∃ c : Core n, c.task = (Check.effectiveTask f tc).task ∧
      ∀ r, Check.RunsAll (Check.effectiveTask f tc) c r →
        ∀ S : Check.TailSplit f (tc.getD fun _ => 0) r, ∀ h,
          PathLatency (traceTail r b S) (b.node i) (b.path i) (b.outs i) (R i) h := by
  obtain ⟨c, hc, hall⟩ := Check.answerAllOwnTail_sound ha
  exact ⟨c, hc, fun r hr S h => pathLatency_of_done hb (hall r hr S) h⟩

namespace Example

open Check.OwnTailExample in
/-- `Check.OwnTailExample`'s three callbacks as paths `a`, `b`, `c` of node
`n`, each with output `o`. -/
def bind3 : Binding 3 :=
  ⟨fun _ => "n", fun i => if i = 0 then "a" else if i = 1 then "b" else "c", fun _ => ["o"],
    fun _ _ _ => 0⟩

theorem bind3_injective : bind3.Injective := by
  intro i i' _ hp
  rcases Check.OwnTailExample.fin3 i with rfl | rfl | rfl <;>
    rcases Check.OwnTailExample.fin3 i' with rfl | rfl | rfl <;> first | rfl | (simp [bind3] at hp)

open Check.OwnTailExample in
/-- **Not vacuous**: the own-tail check bounds `/x/a`'s callback within 90 of
its release, so on the example run, split into callback and tail, path `a`
emits within 90 of each activation. -/
example (h : Nat) : PathLatency (traceTail run bind3 split) "n" "a" ["o"] 90 h := by
  have ha : Check.answerOwnTail facts (some tc) none 0 (found 0) .actual 90 = .bounded := by decide
  obtain ⟨c, hc, hall⟩ := pathLatency_of_answerOwnTail ha bind3_injective
  exact hall run (runs hc) split h

end Example

end RlmProofs.Link
