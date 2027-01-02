import RlmProofs.Link.SilenceRouteFtti
import RlmProofs.Monitor.SilenceFttiLate

/-!
# A silence route, per episode (#252, play 133's review)

`Silence.lean`'s `SilenceRun` and `SilenceArrival.lean`'s `within` constrain
**every** arrival of the run, and the route starts at the **first report of the
run**. Two ordinary runs fall outside such a statement: one whose sender
recovers after the safe state was reached, and one with two faults and good
frames between them. This file states the silence per episode, as
`Monitor/SilenceFtti.lean` does:

* **the window** (`WindowRun`): no good arrival in `(T, T + W]`, where
  `T = t₀ + dmax` and `W = κ + (B + A + ε) + (Tm + J)` is the detection part of
  the bound. Arrivals before `T` and after `T + W` are unconstrained;
* **the report**: the route starts at the first report at or after `t₀`, not
  the first of the run (`silence_route_sound_window`).

`windowRun_of_silenceRun`: format 20's `SilenceRun` implies the window, so the
windowed statement covers every run the old one does.

**The FTTI needs no `noEarly`.** With `t₀ = t_f + D` (good frames arrive at most
`D` after the fault, within the episode), the route's end reflects a report
made at or after `t₀ ≥ t_f`, so the reaction comes at or after the fault by
causality (`reflects_not_before`), whatever the watchdog did before. A report
made earlier, on late frames, does not take the run out of the statement: it
is simply not the report the route starts from. So `Keys.Ftti` follows from
the window, `D` and the route (`silence_route_reacts_window`), with no fact
about the sender's period or jitter, and `FttiOrHeld` follows from it
(`ftti_or_held_of_reacts`) without `Persists`.

`hcmd`, the realizer premise "the route's output is the safe-state command",
is unchanged. It is also where a latched alarm is claimed: the route's change
is every watchdog emission from the report on.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Monitor

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-- **A silent episode**: the watchdog's clock and credits, and no good arrival
in `(T, T + W]`, where `T = t₀ + dmax` and `W` is the detection part of the
bound for a watchdog whose timer has tick gap `Tm` and jitter `J`. -/
structure WindowRun (st : StreamFacts) (κ B A ρ den gr t₀ : Nat) (credit : Nat → Bool) (start : Nat)
    (k : Clock) (arr : Nat → Prop) (Tm J : Nat) : Prop where
  /-- The watchdog's clock keeps to its drift and granularity. -/
  drift : k.Drift ρ den gr
  /-- Every credit after the start is of an arrival, within `κ`. -/
  genuine : ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ
  /-- The watchdog has started by `T`. -/
  started : start ≤ t₀ + st.dmax
  /-- **The episode**: no good arrival in `(T, T + W]`. -/
  quiet : ∀ x, t₀ + st.dmax < x →
    x ≤ t₀ + st.dmax + κ + (B + A + clockError (B + A) ρ den gr) + (Tm + J) → ¬ arr x

/-- **Format 20's silence is an episode**: arrivals all at or before `T` leave
none in the window. -/
theorem windowRun_of_silenceRun {wd : STask} {st : StreamFacts} {κ B A ρ den gr t₀ : Nat}
    {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : SilenceRun cs run wd st κ B A ρ den gr t₀ credit start k arr) (Tm J : Nat) :
    WindowRun st κ B A ρ den gr t₀ credit start k arr Tm J where
  drift := hS.drift
  genuine := hS.genuine
  started := hS.started
  quiet x hx _ hax := by
    obtain ⟨e, he, hxe⟩ := hS.silent x hax
    omega

/-- **The watchdog reports in the window**: one of its jobs, released in
`[T, T + W]`, reports. -/
theorem silence_detected_window {wd : STask} {st : StreamFacts} {κ B A ρ den gr t₀ Tm : Nat}
    {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : WindowRun st κ B A ρ den gr t₀ credit start k arr Tm (vJit cs wd))
    (hρ : ρ < den) {h : wd.1 < cs.size} {hm : wd.2 < (cs[wd.1]'h).n}
    (hK : (cs[wd.1]'h).Kept (run wd.1 h) ⟨wd.2, hm⟩) (hP : 0 < vPer cs wd) (hgap : TickGap cs run wd Tm) :
    ∃ a, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a) ∧
      t₀ + st.dmax ≤ relT cs run wd a ∧
      relT cs run wd a ≤ t₀ + st.dmax + κ + (B + A + clockError (B + A) ρ den gr) + (Tm + vJit cs wd) := by
  have hD := outage_epsilon hρ (B + A) gr
  have hD' : den * (B + A + gr) ≤ (den - ρ) * (B + A + clockError (B + A) ρ den gr) := by
    simpa [clockError, Nat.add_assoc] using hD
  have hw := wdMon_wakes (credit := credit) (start := start) (B := B) (A := A)
    (timer_wakes hK hP hgap)
  obtain ⟨w, hrep, hw₁, hw₂⟩ := quiet_reported_on (m := wdMon cs run wd credit start B A) (κ := κ)
    (by omega) hS.drift hw hS.genuine hD' hS.started (fun x hx hx' => hS.quiet x hx hx')
  have hrep' := hrep
  obtain ⟨hwk, _, _⟩ := hrep'
  simp only [wdMon, decide_eq_true_eq] at hwk
  obtain ⟨a, rfl⟩ := hwk
  exact ⟨a, hrep, by omega, hw₂⟩

/-- **A certified silence route is sound, per episode.** As
`silence_route_sound`, with the silence a window (`WindowRun`) and the route
starting at the watchdog's first report at or after `t₀`. -/
theorem silence_route_sound_window (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t₀ : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : ∀ st κ Tm, ss[s]? = some st → boundT cs ss st.consumer = some κ → tmax wd = some Tm →
      WindowRun st κ B A ρ den gr t₀ credit start k arr Tm (vJit cs wd))
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀) :
    ∃ a₀, t₀ ≤ relT cs run wd a₀ ∧ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) ∧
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
                have hS' := hS st κ Tm hst hκ hTm
                obtain ⟨R, hb⟩ := walkS_bound hw
                obtain ⟨hgh, hgm, hKw⟩ := bound_kept hk hb
                obtain ⟨a₂, hrep₂, hT₂, ha₂⟩ := silence_detected_window hS'
                  (Classical.byContradiction hρ) hKw (Nat.pos_of_ne_zero hP0) (hc.gap wd Tm hTm)
                -- the first job at or after `t₀` that reports
                obtain ⟨a₀, ⟨ht₀, hrep⟩, hmin⟩ := exists_least
                  (P := fun a => t₀ ≤ relT cs run wd a ∧
                    Reports (wdMon cs run wd credit start B A) k (relT cs run wd a))
                  ⟨a₂, by omega, hrep₂⟩
                have hfirst : ∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
                    ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a') :=
                  fun a' hlt ht hr' => by have := hmin a' ⟨ht, hr'⟩; omega
                have ha₀ := Nat.le_trans (relT_mono hk ⟨hgh, hgm⟩ _ _ (hmin a₂ ⟨by omega, hrep₂⟩)) ha₂
                have hf : FreshR (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
                    (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) N cs run wd
                    (· + 1) (a₀ + 1) (relT cs run wd a₀) :=
                  ⟨Nat.succ_pos _, ⟨fun _ _ h => Nat.add_le_add_right h 1, a₀, Nat.le_refl _, Nat.le_refl _⟩,
                    fun a ha E m t he => ⟨m, ⟨a, E, t, Nat.le_of_succ_le_succ ha, he⟩, .refl⟩⟩
                obtain ⟨a, m', t', he, hm', ht⟩ := route_end_reflects hk hd hc hkd hw hD hC hK
                  (hSend a₀ ht₀ hrep hfirst) hf
                  (Or.inr fun c rest st w hh hst hw' =>
                    ⟨a₀, Nat.le_refl _, Nat.le_refl _, hR a₀ ht₀ hrep hfirst c rest st w hh hst hw'⟩) hfin
                refine ⟨a₀, ht₀, hrep, a, m', t', he, hm', ?_⟩
                have h1 : silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot' ≤ Bnd := hle
                unfold silenceCharge at h1
                have h3 : t' ≤ relT cs run wd a₀ + tot' := ht
                (try unfold RlmProofs.Time at *) <;> omega
              · cases hck

/-- **A silence route reacts within the FTTI, per episode, with no fact about
the sender.** For a fault of `H` at `t_f`: good frames arrive at most `D`
after it within the episode, so the window starts at `t₀ = t_f + D`
(`WindowRun`). If the route's output is the safe-state command (`hcmd`) and
`D + Bnd + settle ≤ ftti`, a reaction to `H` comes at or after `t_f`, early
enough that the safe state is reached by `t_f + ftti`. No premise excludes an
earlier report: the route starts from the first report at or after `t₀`. -/
theorem silence_route_reacts_window {σ : Trace} {H : HazardName} {ftti settle : Nat}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk) (hN : MsgIds N)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t_f Dlate : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : ∀ st κ Tm, ss[s]? = some st → boundT cs ss st.consumer = some κ → tmax wd = some Tm →
      WindowRun st κ B A ρ den gr (t_f + Dlate) credit start k arr Tm (vJit cs wd))
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, t_f + Dlate ≤ relT cs run wd a₀ →
      Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t_f + Dlate ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, t_f + Dlate ≤ relT cs run wd a₀ →
      Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t_f + Dlate ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀)
    (hcmd : ∀ a₀ a m t, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m) t →
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t) m →
      σ.Has (.react H) t)
    (hfit : Dlate + Bnd + settle ≤ ftti) :
    ∃ t₂, σ.Has (.react H) t₂ ∧ t_f ≤ t₂ ∧ t₂ + settle ≤ t_f + ftti := by
  have hwd := silenceCheck_valid hk hck
  obtain ⟨a₀, ht₀, hrep, a, m', t', he, hm, ht⟩ :=
    silence_route_sound_window hk hd hc hkd hck hD hC hK hS hfin hSend hR
  have hlow : relT cs run wd a₀ ≤ t' :=
    reflects_not_before hd hc hkd hN (fun m₀ h₀ => emissions_from_job hk hd hc hkd hN hwd h₀) hm
      _ _ _ _ _ he
  refine ⟨t', hcmd a₀ a m' t' hrep he hm, by omega, ?_⟩
  (try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega

/-- **`FttiOrHeld` from a reaction in the window**: the safety answer needs
nothing more than the strict one here, and in particular no `Persists`. -/
theorem ftti_or_held_of_reacts {σ : Trace} {H : HazardName} {ftti settle : Nat}
    {held : Nat → Nat → Prop} {t_f : Nat}
    (hr : ∃ t₂, σ.Has (.react H) t₂ ∧ t_f ≤ t₂ ∧ t₂ + settle ≤ t_f + ftti) :
    FttiOrHeld σ H ftti settle held t_f := .inl hr

end RlmProofs.Link
