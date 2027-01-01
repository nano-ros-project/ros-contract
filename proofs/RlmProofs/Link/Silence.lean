import RlmProofs.Link.SampledCheck
import RlmProofs.Monitor.SilenceFtti

/-!
# A route that starts at a silence (#225 (B), format 20)

The stimulus is an **absence**: a stream `s` stops, and a watchdog task `wd`
detects it and starts the route. `Monitor/Outage.lean` models the watchdog
(`OutageMonitor`, `Reports`), and this file lifts its detection to the
system run:
- the watchdog **wakes** at its timer task's releases. A stated timer with
  tick gap `Tm` and jitter `J` releases within `Tm + J` of any instant
  (`timer_wakes`);
- it **credits** each arrival on `s` within `κ`, the recording callback's
  claimed response `R` (a premise of the run, `SilenceRun`);
- on its clock, of drift `ρ/den` and granularity `g`, it reports once the
  timeout `B` has elapsed since the last credit (`B + A` since its start,
  before any credit).

**The silent stream is not delivered** (`D s = none`), so the run's
`Delivers` says nothing of it. A run cannot both deliver it losslessly and
fall silent. Its facts are `SilenceRun`'s:
- every arrival on `s` carries a message published by the last good
  publish `t₀`, and arrives within `dmax` of that publish;
- the watchdog starts by `t₀ + dmax`;
- every credit is of an arrival within `κ`, and none precedes the start.

**The charge** is
`dmax + κ + (B + A + ε) + Tm + J_wd` up to the detecting job's release, with
`ε = ⌈(B + A + g)·ρ/(den − ρ)⌉ + g`, the clock error
`silence_within_ftti_charged` uses. The route's walk from `wd` then charges
`R_wd` and the rest.

**The change** is the watchdog's detection: its job `a₀`, whose release is a
report, and every later job (the alarm is latched, as format 7 takes its
change to persist). The route's end reflects one of their emissions.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Monitor

/-! ## The watchdog's wakes -/

/-- **A stated timer wakes within `Tm + J` of any instant.** -/
theorem timer_wakes {cs : Array Case5} {run : SystemRun cs} {g : STask} {Tm : Nat}
    {h : g.1 < cs.size} {hm : g.2 < (cs[g.1]'h).n} (hK : (cs[g.1]'h).Kept (run g.1 h) ⟨g.2, hm⟩)
    (hP : 0 < vPer cs g) (hgap : TickGap cs run g Tm) (t : Nat) :
    ∃ a, t ≤ relT cs run g a ∧ relT cs run g a ≤ t + (Tm + vJit cs g) := by
  obtain ⟨hap, hear, hlat⟩ := kept_flat hK
  obtain ⟨h0, hg⟩ := hgap h hm
  obtain ⟨k, hk₁, hk₂⟩ := next_nominal h0 hg (nominal_unbounded hP hap) t
  exact ⟨k, Nat.le_trans hk₁ (hear k), by have := hlat k; omega⟩

/-- The watchdog of a timer task: it wakes at the task's releases. -/
noncomputable def wdMon (cs : Array Case5) (run : SystemRun cs) (wd : STask) (credit : Nat → Bool)
    (start B A : Nat) : OutageMonitor where
  wake w := @decide (∃ a, relT cs run wd a = w) (Classical.propDecidable _)
  credit := credit
  start := start
  B := B
  A := A

theorem wdMon_wake {cs : Array Case5} {run : SystemRun cs} {wd : STask} {credit : Nat → Bool}
    {start B A a : Nat} : (wdMon cs run wd credit start B A).wake (relT cs run wd a) = true := by
  simp only [wdMon, decide_eq_true_eq]
  exact ⟨a, rfl⟩

theorem wdMon_wakes {cs : Array Case5} {run : SystemRun cs} {wd : STask} {credit : Nat → Bool}
    {start B A lam : Nat} (h : ∀ t, ∃ a, t ≤ relT cs run wd a ∧ relT cs run wd a ≤ t + lam) :
    Wakes (wdMon cs run wd credit start B A) lam := fun t => by
  obtain ⟨a, h₁, h₂⟩ := h t
  exact ⟨_, wdMon_wake, h₁, h₂⟩

/-! ## Detection, on arrivals -/

/-- **`quiet_reported` on arrivals**: `Monitor.quiet_reported` with the
monitor's takes an arbitrary predicate, here a silent stream's arrivals
(which no trace's on-time takes describe on a run that does not deliver it).
Only the credits' genuineness is used: detection needs no credit to happen. -/
theorem quiet_reported_on {m : OutageMonitor} {k : Clock} {ρ den g P κ Dref : Nat}
    {arr : Nat → Prop} (hden : 0 < den) (hk : k.Drift ρ den g) (hw : Wakes m P)
    (genuine : ∀ z, m.credit z = true → m.start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ)
    (hD : den * (m.B + m.A + g) ≤ (den - ρ) * Dref) {s : Nat} (hstart : m.start ≤ s)
    (quiet : ∀ x, s < x → x ≤ s + κ + Dref + P → ¬ arr x) :
    ∃ w, Reports m k w ∧ s + κ + Dref ≤ w ∧ w ≤ s + κ + Dref + P := by
  obtain ⟨w, hwk, hw₁, hw₂⟩ := hw (s + κ + Dref)
  have shows : ∀ z, z ≤ w → Dref ≤ w - z → m.B + m.A ≤ k.read w - k.read z := by
    intro z hz hd
    have h₁ := hk.slow hz
    have h₂ : (den - ρ) * Dref ≤ (den - ρ) * (w - z) := Nat.mul_le_mul_left _ hd
    have h₃ : den * (m.B + m.A + g) ≤ den * (k.read w - k.read z + g) :=
      Nat.le_trans hD (Nat.le_trans h₂ h₁)
    have := Nat.le_of_mul_le_mul_left h₃ hden
    omega
  refine ⟨w, ⟨hwk, by omega, ?_⟩, hw₁, hw₂⟩
  by_cases hany : ∃ z, z ≤ w ∧ (m.start ≤ z ∧ m.credit z = true)
  · obtain ⟨z, hz, ⟨hzs, hzc⟩, hmax⟩ := exists_greatest _ w hany
    obtain ⟨x, hx, hxz, hzx⟩ := genuine z hzc hzs
    have hxs : x ≤ s := by
      rcases Nat.lt_or_ge s x with h | h
      · exact absurd hx (quiet x h (by omega))
      · exact h
    refine .inl ⟨z, by omega, hzs, hzc, fun z' hz' hz's hz'c => hmax z' (by omega) ⟨hz's, hz'c⟩, ?_⟩
    have := shows z hz (by omega)
    omega
  · refine .inr ⟨fun z hz hzs => ?_, shows m.start (by omega) (by omega)⟩
    cases hcz : m.credit z
    · rfl
    · exact absurd ⟨z, by omega, hzs, hcz⟩ hany

/-- **A silent stream, on the run**: the watchdog's credits, start and clock,
and the stream's arrivals `arr`, after the last good publish at `t₀`. -/
structure SilenceRun (cs : Array Case5) (run : SystemRun cs) (wd : STask) (st : StreamFacts)
    (κ B A ρ den gr t₀ : Nat) (credit : Nat → Bool) (start : Nat) (k : Clock) (arr : Nat → Prop) :
    Prop where
  /-- The watchdog's clock keeps to its drift and granularity. -/
  drift : k.Drift ρ den gr
  /-- Every credit after the start is of an arrival, within `κ`. -/
  genuine : ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ
  /-- No arrival precedes the watchdog's start. -/
  before : ∀ x, arr x → start ≤ x
  /-- **The silence**: every arrival is of a message published by `t₀`, within
  the stream's `dmax`. -/
  silent : ∀ x, arr x → ∃ e, e ≤ t₀ ∧ x ≤ e + st.dmax
  /-- The watchdog has started by then. -/
  started : start ≤ t₀ + st.dmax

/-- **The watchdog detects the silence**: one of its jobs, released by
`t₀ + dmax + κ + Dref + Tm + J`, reports. -/
theorem silence_detected {cs : Array Case5} {run : SystemRun cs} {wd : STask} {st : StreamFacts}
    {κ B A ρ den gr t₀ Tm : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : SilenceRun cs run wd st κ B A ρ den gr t₀ credit start k arr)
    (hρ : ρ < den) {h : wd.1 < cs.size} {hm : wd.2 < (cs[wd.1]'h).n}
    (hK : (cs[wd.1]'h).Kept (run wd.1 h) ⟨wd.2, hm⟩) (hP : 0 < vPer cs wd) (hgap : TickGap cs run wd Tm) :
    ∃ a, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a) ∧
      relT cs run wd a ≤ t₀ + st.dmax + κ + (B + A + clockError (B + A) ρ den gr) + (Tm + vJit cs wd) := by
  have hD := outage_epsilon hρ (B + A) gr
  have hD' : den * (B + A + gr) ≤ (den - ρ) * (B + A + clockError (B + A) ρ den gr) := by
    simpa [clockError, Nat.add_assoc] using hD
  have hw := wdMon_wakes (credit := credit) (start := start) (B := B) (A := A)
    (timer_wakes hK hP hgap)
  let T := t₀ + st.dmax
  have hlate : ∀ x, arr x → x ≤ T := fun x hx => by
    obtain ⟨e, he, hx'⟩ := hS.silent x hx
    show x ≤ t₀ + st.dmax
    omega
  -- the gap's start: the last arrival, or the watchdog's start
  obtain ⟨s, hsT, hss, hq⟩ : ∃ s, s ≤ T ∧ start ≤ s ∧ ∀ x, s < x → ¬ arr x := by
    by_cases hany : ∃ x, x ≤ T ∧ arr x
    · obtain ⟨s, hsT, hs, hmax⟩ := exists_greatest _ T hany
      exact ⟨s, hsT, hS.before s hs, fun x hx hax => by
        have := hmax x (hlate x hax) hax; omega⟩
    · exact ⟨start, hS.started, Nat.le_refl _, fun x _ hax => hany ⟨x, hlate x hax, hax⟩⟩
  obtain ⟨w, hrep, _, hw₂⟩ := quiet_reported_on (m := wdMon cs run wd credit start B A) (κ := κ)
    (by omega) hS.drift hw hS.genuine hD' hss (fun x hx _ => hq x hx)
  -- a report is at a wake, so at a release
  have hrep' := hrep
  obtain ⟨hwk, _, _⟩ := hrep'
  simp only [wdMon, decide_eq_true_eq] at hwk
  obtain ⟨a, rfl⟩ := hwk
  refine ⟨a, hrep, ?_⟩
  · show relT cs run wd a ≤ t₀ + st.dmax + κ + (B + A + clockError (B + A) ρ den gr) + (Tm + vJit cs wd)
    omega

/-! ## The check -/

/-- Why a silence start is not answered. -/
inductive SilenceWhy where
  /-- The silent stream is not one of the system's streams. -/
  | noStream (s : Nat)
  /-- Its recording callback is not bounded, so its credit lag is unknown. -/
  | notBounded (g : STask)
  /-- The watchdog is not a timer with stated releases, a positive period and
  a tick gap. -/
  | notTimer (g : STask)
  /-- The clock's drift is not below one. -/
  | badClock
deriving Repr, DecidableEq

/-- A silence route's answer. -/
inductive SilenceAnswer where
  | certified (total : Nat)
  | exceeds (total : Nat)
  | unknownSilence (why : SilenceWhy)
  | unknown (why : SampledWhy)
deriving Repr, DecidableEq

/-- **The detection charge** of a silence: the stream's `dmax`, the credit lag
`κ`, the timeout and allowance with the clock error, and the watchdog's wake
latency `Tm + J`. -/
def silenceCharge (dmax κ B A ρ den gr Tm J : Nat) : Nat :=
  dmax + κ + (B + A + clockError (B + A) ρ den gr) + (Tm + J)

/-- **The check of a route that starts at a silence**: stream `s` falls
silent, the watchdog `wd` detects it with timeout `B` and allowance `A` on a
clock of drift `ρ/den` and granularity `gr`, and the route walks `hops` from
`wd`. -/
def silenceCheck (cs : Array Case5) (ss cc : Array StreamFacts) (kc : Array CurveFacts)
    (tmax : STask → Option Nat)
    (s : Nat) (wd : STask) (B A ρ den gr : Nat) (hops : List Hop) (Bnd : Nat) : SilenceAnswer :=
  match ss[s]? with
  | none => .unknownSilence (.noStream s)
  | some st =>
    match boundT cs ss st.consumer with
    | none => .unknownSilence (.notBounded st.consumer)
    | some κ =>
      match tmax wd with
      | none => .unknownSilence (.notTimer wd)
      | some Tm =>
        if vPer cs wd = 0 then .unknownSilence (.notTimer wd)
        else if ¬ ρ < den then .unknownSilence .badClock
        else
          match walkS cs ss cc kc tmax wd hops with
          | .error w => .unknown w
          | .ok tot =>
            if silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot ≤ Bnd then
              .certified (silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot)
            else .exceeds (silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot)

/-- **A certified silence route is sound.** On a run that keeps the system,
delivers its releasing and cache streams as stated, and on which the silent
stream's facts hold (`SilenceRun`, with `κ` the recording callback's claimed
response), the watchdog has a job `a₀` that reports, and the last task emits on
`fin`, by `t₀ + Bnd`, a message reflecting one of the watchdog's emissions
from `a₀` on. -/
theorem silence_route_sound {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs}
    {N : Names} {CN : CNames} {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat}
    {kc : Array CurveFacts} {KN : CNames} {Dk : Nat → Option CurveDelivery}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t₀ : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : ∀ st κ, ss[s]? = some st → boundT cs ss st.consumer = some κ →
      SilenceRun cs run wd st κ B A ρ den gr t₀ credit start k arr)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀) :
    ∃ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) ∧
      ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m') t' ∧
        Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) m' ∧
        t' ≤ t₀ + Bnd := by
  unfold silenceCheck at hck
  split at hck
  · cases hck
  · next st hst =>
    split at hck
    · cases hck
    · next κ hκ =>
      split at hck
      · cases hck
      · next Tm hTm =>
        split at hck
        · cases hck
        · next hP0 =>
          split at hck
          · cases hck
          · next hρ =>
            split at hck
            · cases hck
            · next tot' hw =>
              split at hck
              · next hle =>
                have hS' := hS st κ hst hκ
                obtain ⟨R, hb⟩ := walkS_bound hw
                obtain ⟨hgh, hgm, hKw⟩ := bound_kept hk hb
                obtain ⟨a₂, hrep₂, ha₂⟩ := silence_detected hS' (Classical.byContradiction hρ) hKw
                  (Nat.pos_of_ne_zero hP0) (hc.gap wd Tm hTm)
                -- the first job that reports
                obtain ⟨a₀, hrep, hmin⟩ := exists_least
                  (P := fun a => Reports (wdMon cs run wd credit start B A) k (relT cs run wd a)) ⟨a₂, hrep₂⟩
                have hfirst : ∀ a', a' < a₀ →
                    ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a') :=
                  fun a' hlt hr' => by have := hmin a' hr'; omega
                have ha₀ := Nat.le_trans (relT_mono hk ⟨hgh, hgm⟩ _ _ (hmin a₂ hrep₂)) ha₂
                have hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
                    (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) N cs run wd
                    (· + 1) (a₀ + 1) (relT cs run wd a₀) :=
                  ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right h 1, a₀, Nat.le_refl _, Nat.le_refl _⟩,
                    fun a ha E m t he => ⟨m, ⟨a, E, t, Nat.le_of_succ_le_succ ha, he⟩, .refl⟩⟩
                obtain ⟨a, m', t', he, hm', ht⟩ := route_end_reflects hk hd hc hkd hw hD hC hK (hSend a₀ hrep hfirst) hf
                  (Or.inr fun c rest st w hh hst hw' =>
                    ⟨a₀, Nat.le_refl _, Nat.le_refl _, hR a₀ hrep hfirst c rest st w hh hst hw'⟩) hfin
                refine ⟨a₀, hrep, a, m', t', he, hm', ?_⟩
                have h1 : silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot' ≤ Bnd := hle
                have h2 : relT cs run wd a₀ ≤ t₀ + silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) := by
                  unfold silenceCharge; simpa only [Nat.add_assoc] using ha₀
                have h3 : t' ≤ relT cs run wd a₀ + tot' := ht
                refine Nat.le_trans h3 ?_
                have h4 := Nat.add_le_add_right h2 tot'
                rw [Nat.add_assoc] at h4
                exact Nat.le_trans h4 (Nat.add_le_add_left h1 _)
              · cases hck

end RlmProofs.Link
