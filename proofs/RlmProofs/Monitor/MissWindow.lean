import RlmProofs.Time

/-!
# The weakly-hard miss window: `miss { max, in, max_consecutive }`

4.3: in every window of `in` consecutive activations of a path, at most
`max` miss their deadline, and no run of misses is longer than
`max_consecutive`. No `Keys` file states it over a run yet, so it is stated
here over a sequence of jobs (`WindowHolds`), each with its release and its
finish.

**The monitor** judges each job against the deadline `D` from the start it
can see, which is the release (an **exact** start: a timer's due instant, or
an arrival stamp) or a later instant (a **lower bound**: the instant a scan
found the job ready, the job's own start, or none at all). It flags a job
whose finish is more than `D` after that start, and reports the window when
the flags break it. nano-ros's `miss_window_judge` labels each job by which
kind of start it was judged from (`ResponseFrom::is_upper_bound`), and
`silence_proves_window` is true exactly when every judged job's start was
exact.

* **sound for both kinds of start** (`report_sound`): a start no earlier than
  the release only shortens what the monitor measures, so a flagged job
  misses, and a window the flags break the misses break too;
* **complete only when every start is exact** (`silence_proves_window`): no
  report then means the window holds. A lower-bound start can hide a miss,
  and with it a broken window (`Example.late_start_hides_miss`).
-/

namespace RlmProofs.Monitor

/-- One judged job: its release, its finish, and the start the monitor judged
it from. -/
structure Job where
  release : Nat
  finish : Nat
  start : Nat

/-- The job misses its deadline `D`. -/
def Job.misses (D : Nat) (j : Job) : Bool := decide (D < j.finish - j.release)

/-- The monitor flags the job: its finish is more than `D` after the start it
saw. -/
def Job.flagged (D : Nat) (j : Job) : Bool := decide (D < j.finish - j.start)

/-- How many of jobs `w, w + 1, …, w + K - 1` `p` holds of. -/
def countIn (p : Nat → Bool) (w K : Nat) : Nat := ((List.range K).filter fun i => p (w + i)).length

/-- **The window holds over the first `n` jobs**: every `K` consecutive jobs
hold at most `m` of `p`, and no `c + 1` consecutive jobs all hold `p`. -/
def WindowHolds (p : Nat → Bool) (m K c n : Nat) : Prop :=
  (∀ w, w < n + 1 → w + K ≤ n → countIn p w K ≤ m) ∧
  (∀ w, w < n + 1 → w + (c + 1) ≤ n → ∃ i, i < c + 1 ∧ p (w + i) = false)

instance (p : Nat → Bool) (m K c n : Nat) : Decidable (WindowHolds p m K c n) := by
  unfold WindowHolds; exact inferInstance

/-- Fewer marked jobs never break a window more. -/
theorem countIn_mono {p q : Nat → Bool} (h : ∀ k, q k = true → p k = true) (w K : Nat) :
    countIn q w K ≤ countIn p w K := by
  unfold countIn
  induction (List.range K) with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.filter_cons]
    cases hq : q (w + i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact ih
    · simp only [h _ hq, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ ih

theorem WindowHolds.mono {p q : Nat → Bool} (h : ∀ k, q k = true → p k = true) {m K c n : Nat}
    (hp : WindowHolds p m K c n) : WindowHolds q m K c n := by
  refine ⟨fun w hw hwK => Nat.le_trans (countIn_mono h w K) (hp.1 w hw hwK), fun w hw hwc => ?_⟩
  obtain ⟨i, hi, hpi⟩ := hp.2 w hw hwc
  refine ⟨i, hi, ?_⟩
  cases hq : q (w + i)
  · rfl
  · rw [h _ hq] at hpi; exact absurd hpi (by decide)

/-! ## Sound for both kinds of start -/

/-- A start no earlier than the release only shortens what is measured: a
flagged job misses. -/
theorem flagged_misses {D : Nat} {j : Job} (h : j.release ≤ j.start) (hf : j.flagged D = true) :
    j.misses D = true := by
  simp only [Job.flagged, Job.misses, decide_eq_true_eq] at hf ⊢
  omega

/-- **A reported window is broken.** With every judged job's start no earlier
than its release, exact or a lower bound, a window the flags break the
misses break too. -/
theorem report_sound {jobs : Nat → Job} {D m K c n : Nat}
    (hstart : ∀ k, (jobs k).release ≤ (jobs k).start)
    (hr : ¬ WindowHolds (fun k => (jobs k).flagged D) m K c n) :
    ¬ WindowHolds (fun k => (jobs k).misses D) m K c n :=
  fun hw => hr (hw.mono fun k hk => flagged_misses (hstart k) hk)

/-! ## Complete only when every start is exact -/

/-- **Silence proves the window when every judged job's start is exact.** -/
theorem silence_proves_window {jobs : Nat → Job} {D m K c n : Nat}
    (hexact : ∀ k, k < n → (jobs k).start = (jobs k).release)
    (hs : WindowHolds (fun k => (jobs k).flagged D) m K c n) :
    WindowHolds (fun k => (jobs k).misses D) m K c n := by
  -- over the judged jobs the flags are the misses
  have heq : ∀ k, k < n → (jobs k).flagged D = (jobs k).misses D := by
    intro k hk
    simp only [Job.flagged, Job.misses, hexact k hk]
  refine ⟨fun w hw hwK => ?_, fun w hw hwc => ?_⟩
  · have := hs.1 w hw hwK
    have hc : countIn (fun k => (jobs k).misses D) w K = countIn (fun k => (jobs k).flagged D) w K := by
      unfold countIn
      congr 1
      apply List.filter_congr
      intro i hi
      exact (heq (w + i) (by have := List.mem_range.mp hi; omega)).symm
    omega
  · obtain ⟨i, hi, hfi⟩ := hs.2 w hw hwc
    refine ⟨i, hi, ?_⟩
    show (jobs (w + i)).misses D = false
    rw [← heq (w + i) (by omega)]
    exact hfi

/-! ## Runs -/

namespace Example

/-- A job released at 0 that finishes at 7 against a deadline of 5, judged
from the instant a scan found it ready, 3. -/
def lateStart : Nat → Job := fun _ => ⟨0, 7, 3⟩

/-- **A lower-bound start hides a miss.** The job misses (7 > 5), but the
monitor, measuring 4 from the start it saw, does not flag it; with a window
that allows no miss, the window is broken and the monitor stays silent. -/
theorem late_start_hides_miss :
    (lateStart 0).misses 5 = true ∧ (lateStart 0).flagged 5 = false ∧
    WindowHolds (fun k => (lateStart k).flagged 5) 0 1 0 1 ∧
    ¬ WindowHolds (fun k => (lateStart k).misses 5) 0 1 0 1 := by
  decide

/-- Jobs judged from exact starts: every third misses. -/
def exactJobs : Nat → Job := fun k => ⟨10 * k, 10 * k + (if k % 3 = 2 then 8 else 3), 10 * k⟩

/-- **Not vacuous**: over exact starts the monitor is silent on a window of
at most 1 miss in 3 with no two in a row, and the theorem gives the window
over the misses. -/
example : WindowHolds (fun k => (exactJobs k).misses 5) 1 3 1 9 :=
  silence_proves_window (fun _ _ => rfl) (by decide)

/-- And a broken window is reported, by `report_sound`, as broken. -/
example : ¬ WindowHolds (fun k => (exactJobs k).misses 5) 0 3 0 9 :=
  report_sound (fun _ => Nat.le_refl _) (by decide)

end Example

end RlmProofs.Monitor
