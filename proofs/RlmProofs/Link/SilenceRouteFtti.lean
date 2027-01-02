import RlmProofs.Link.SilenceArrival
import RlmProofs.Link.Causality
import RlmProofs.Keys.Safety

/-!
# A silence route's FTTI (#252)

`SilenceArrival.lean` bounds a certified silence route's end by
`t_f + (D + Bnd)`, with `D` the stated late-arrival bound. This file makes
that an answer to `Keys.Ftti`: the route's end is the hazard's reaction, it
comes at or after the fault, and the safe state is reached within the FTTI
when `D + Bnd + settle ≤ ftti`.

`Monitor/SilenceFtti.lean` assumed `ReactsAfter`: a reaction at or after the
first report and within `R` of it. Here the route discharges both halves:
* **not too late**: the route's certified bound (`silence_route_sound_within_D`);
* **not too early**: the route's end reflects the watchdog's report, so it is
  never emitted before that report was made (`reflects_not_before`), and the
  first report comes at or after the fault (`noEarly`, as in B2 of
  `Monitor/SilenceFttiLate.lean`).

Two premises tie the system trace to the hazard trace:
* **the route's output is the safe-state command** (`hcmd`, a realizer
  premise): an emission on `fin` by the route's last task that reflects the
  watchdog's report is a reaction to `H` at that instant;
* **message ids name publications** (`MsgIds`), which `Reflects` needs to
  mean anything.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Monitor

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-- A certified silence route's watchdog is a task of the system. -/
theorem silenceCheck_valid (hk : Keeps cs ss run) {s : Nat} {wd : STask} {B A ρ den gr : Nat}
    {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot) : Valid cs wd := by
  unfold silenceCheck at hck
  split at hck
  · cases hck
  · split at hck
    · cases hck
    · split at hck
      · cases hck
      · split at hck
        · cases hck
        · split at hck
          · cases hck
          · split at hck
            · cases hck
            · next tot' hw =>
              obtain ⟨R, hb⟩ := walkS_bound hw
              exact (bound_done hk hb).1

/-- **A silence route reacts within the FTTI.** For a fault of `H` at `t_f`:
every good frame arrives before `t_f` or at most `D` after it, the watchdog
has started by `t_f + D` and makes no report before `t_f`, and the route is
certified with bound `Bnd`. If the route's output is the safe-state command
(`hcmd`) and `D + Bnd + settle ≤ ftti`, a reaction to `H` comes at or after
`t_f`, early enough that the safe state is reached by `t_f + ftti`. -/
theorem silence_route_reacts {σ : Trace} {H : HazardName} {ftti settle : Nat}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk) (hN : MsgIds N)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w) (hC : ∀ c, Hop.cache c ∈ hops → ∃ w, Dc c = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t_f Dlate : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (drift : k.Drift ρ den gr)
    (genuine : ∀ κ, (∃ st, ss[s]? = some st ∧ boundT cs ss st.consumer = some κ) →
      ∀ z, credit z = true → start ≤ z → ∃ x, arr x ∧ x ≤ z ∧ z ≤ x + κ)
    (before : ∀ x, arr x → start ≤ x)
    (within : ∀ x, arr x → x < t_f ∨ x ≤ t_f + Dlate) (started : start ≤ t_f + Dlate)
    (noEarly : ∀ a, relT cs run wd a < t_f →
      ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a))
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (fun m => ∃ a E t, a₀ ≤ a ∧
          (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node wd) (N.path wd) a E m) t)
            N cs run st.producer w.sends)
    (hR : ∀ a₀, Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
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
  obtain ⟨a₀, hrep, a, m', t', he, hm, ht⟩ := silence_route_sound_within_D hk hd hc hkd hck hD hC hK
    drift genuine before within started hfin hSend hR
  -- not too early: the end reflects the report, which is at or after the fault
  have hlow : relT cs run wd a₀ ≤ t' :=
    reflects_not_before hd hc hkd hN (fun m₀ h₀ => emissions_from_job hk hd hc hkd hN hwd h₀) hm
      _ _ _ _ _ he
  have hrep_late : t_f ≤ relT cs run wd a₀ :=
    Nat.le_of_not_lt fun hlt => noEarly a₀ hlt hrep
  refine ⟨t', hcmd a₀ a m' t' hrep he hm, Nat.le_trans hrep_late hlow, ?_⟩
  have : t' + settle ≤ t_f + (Dlate + Bnd) + settle := Nat.add_le_add_right ht _
  (try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega

/-- **`Keys.Ftti` from each fault's reaction.** When every fault of `H` has a
reaction in its window (as `silence_route_reacts` gives for a fault whose
silence the route certifies), `Keys.Ftti` holds. -/
theorem ftti_of_reacts {σ : Trace} {H : HazardName} {ftti settle h : Nat}
    (hr : ∀ t_f, σ.Has (.fault H) t_f → ∃ t₂, σ.Has (.react H) t₂ ∧ t_f ≤ t₂ ∧ t₂ + settle ≤ t_f + ftti) :
    Ftti σ H ftti settle h := fun t_f hf _ => hr t_f hf

end RlmProofs.Link
