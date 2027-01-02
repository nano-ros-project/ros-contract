import RlmProofs.Link.SilenceWindow

/-!
# A silence route whose watchdog commands once per episode (#252)

`Silence.lean` takes the alarm to be latched: the route's change is every
watchdog emission from the first report on, and `hcmd` says each of them,
carried to `fin`, commands the safe state. A watchdog that commands **once
per outage** meets no such premise. nano-ros's `check_silence` sends once and
sets `silence_reported`, which only a good arrival resets. Then a report
after the fault may send nothing, and the only reaction can come before the
fault (play 133's run on #252: timeout 10, tick 5, last good frame at 0,
report at 10, fault at 12). `Keys.Ftti` fails there, though the safe state is
in force.

This file states that watchdog:
* **the episode** starts at `t₀`, the last good arrival, with `t₀ ≤ t_f + D`,
  and no good arrival in the window after it (`WindowRun`);
* **once-per-episode emission** (`hcmd_once`, a realizer premise): the first
  report at or after `t₀` emits, and its emission carried to `fin` commands
  the safe state. No other report is assumed to emit. The route's change is
  that one job's emissions, not every later job's;
* **the route** is walked from that emission (`walk_from_emission`) over
  stream and curve hops. A cache hop is refused: a later write can replace
  a one-shot alarm before the reader reads it.

`route_ftti_or_held_once` then gives `FttiOrHeld`, with no `noEarly` and no
fact about the sender. The reaction `t'` lies in `[t₀, t₀ + Bnd]`:
* if `t' ≥ t_f`, it is within `t_f + D + Bnd`, and `Keys.Ftti`'s window is met;
* if `t' < t_f`, the safe state was commanded before the fault, and
  `Persists` (a realizer premise: the commanded safe state stays in force
  through the fault's window) gives the held branch.
-/

namespace RlmProofs.Link

open RlmProofs RlmProofs.Keys RlmProofs.Rta RlmProofs.Check RlmProofs.Compose.Latency RlmProofs.Monitor

variable {cs : Array Case5} {ss cc : Array StreamFacts} {run : SystemRun cs} {N : Names} {CN : CNames}
  {D Dc : Nat → Option Delivery} {tmax : STask → Option Nat} {kc : Array CurveFacts} {KN : CNames}
  {Dk : Nat → Option CurveDelivery}

/-- The change of a once-per-episode alarm: the emissions of job `a₀` of `g`,
and of no other job. -/
def JobEmits (σ : Trace) (N : Names) (g : STask) (a₀ : Nat) (m : MsgId) : Prop :=
  ∃ E t, σ.Has (.emit (N.node g) (N.path g) a₀ E m) t

/-- **A walk from one job's emission.** Job `a₀` of the first task emits on
the route's first hop; with no cache hop, the last task emits on `fin`, by
`relT g a₀ + tot`, a message that reflects that emission. At a first curve
hop, `a₀` must send on it (`hsend0`). -/
theorem walk_from_emission (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {g : STask} {hops : List Hop} {tot a₀ : Nat}
    (hw : walkS cs ss cc kc tmax g hops = .ok tot) (hnc : hops.any Hop.isCache = false)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    (hS : ∀ k, Hop.curve k ∈ hops → ∀ st w, kc[k]? = some st → Dk k = some w →
      ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀)
        N cs run st.producer w.sends)
    (hsend0 : ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀)
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc g hops)) :
    ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g hops))
        (N.path (lastS ss cc kc g hops)) a fin m') t' ∧
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀) m' ∧
      t' ≤ relT cs run g a₀ + tot := by
  -- the last leg: a point walk from a job that read the change, then its emission on `fin`
  have finish : ∀ (rest : List Hop) (g' : STask) (tot' τ j : Nat),
      walkS cs ss cc kc tmax g' rest = .ok tot' → rest.any Hop.isCache = false →
      (∀ s, Hop.rel s ∈ rest → ∃ w, D s = some w) → (∀ k, Hop.curve k ∈ rest → ∃ w, Dk k = some w) →
      (∀ k, Hop.curve k ∈ rest → ∀ st w, kc[k]? = some st → Dk k = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk)
          (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀) N cs run st.producer w.sends) →
      relT cs run g' j ≤ τ →
      ReadsChange (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀)
        N cs run g' j →
      fin ∈ N.outs (lastS ss cc kc g' rest) →
      ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc g' rest))
          (N.path (lastS ss cc kc g' rest)) a fin m') t' ∧
        Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀) m' ∧
        t' ≤ τ + tot' := by
    intro rest g' tot' τ j hw' hnc' hD' hK' hS' hj hrc hfin'
    obtain ⟨a, h1, h2, h3⟩ := walkS_point_reflects hk hd hc hkd _ rest g' tot' τ j hw' hnc' hD' hK' hS' hj hrc
    have hv := h2
    obtain ⟨hvh, hvm, _⟩ := hv
    obtain ⟨m', t', he, ht⟩ := emit_fin hd ⟨hvh, hvm⟩ h1 h2 hfin'
    exact ⟨a, m', t', σC_of_σS he, h3 _ _ _ (σC_of_σS he), ht⟩
  match hops, hw, hnc, hD, hK, hS, hsend0, hfin with
  | [], hw, _, _, _, _, _, hfin =>
    simp only [walkS] at hw
    split at hw
    · next R hb =>
      obtain rfl : R = tot := by simpa using hw
      obtain ⟨hg, hdone⟩ := bound_done hk hb
      simp only [lastS] at hfin ⊢
      obtain ⟨m', t', he, ht⟩ := emit_fin hd hg (Nat.le_add_right _ _) (hdone a₀) hfin
      exact ⟨a₀, m', t', σC_of_σS he, ⟨m', ⟨fin, t', σC_of_σS he⟩, .refl⟩, ht⟩
    · cases hw
  | .rel s :: rest, hw, hnc, hD, hK, hS, _, hfin =>
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next tot' hr' =>
              obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
              have hp' : st.producer = g := by simpa using hp
              obtain ⟨w, hw'⟩ := hD s (List.mem_cons_self ..)
              have hdl : Dlv ss D s st w := ⟨hst, hw'⟩
              have hL := linkFlat hd hdl
              obtain ⟨_, hdone⟩ := bound_done hk hb
              obtain ⟨j, hj⟩ := hd.lossless s st w hdl a₀
              have he := hL.emits j _ (by rw [hj, hp']; exact hdone a₀)
              have hrel := hL.released j
              have hdm := hL.dmax j
              have hread : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.read (N.node st.consumer)
                  (N.path st.consumer) j (N.sin s) 0 (N.msg st.producer (w.σ j) (N.sout s)))
                  (relT cs run st.consumer j) :=
                σC_of_σS (sys_has_read.mpr ⟨rfl, Or.inl ⟨s, st, w, hdl, rfl, rfl, rfl, rfl, rfl⟩⟩)
              have hemit : (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node g) (N.path g) a₀
                  (N.sout s) (N.msg st.producer (w.σ j) (N.sout s))) (w.e j) := by
                rw [← hp', ← hj]
                exact σC_of_σS (sys_has_emit.mpr ⟨st.producer, hL.vp, rfl, rfl,
                  hd.sout_mem s st w hdl, rfl, (emitT_stream hd hdl j).symm,
                  Or.inl ⟨(s, st, w, j), hdl, rfl, rfl, rfl⟩⟩)
              simp only [lastS, hst] at hfin ⊢
              obtain ⟨a, m', t', he', hm', ht⟩ := finish rest st.consumer tot'
                (relT cs run g a₀ + R + st.dmax) j hr' (by simpa [Hop.isCache] using hnc)
                (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                (fun k hk' => hK k (List.mem_cons_of_mem _ hk'))
                (fun k hk' => hS k (List.mem_cons_of_mem _ hk')) (by omega)
                ⟨_, _, _, hread, ⟨_, ⟨_, _, hemit⟩, .refl⟩⟩ hfin
              exact ⟨a, m', t', he', hm', by (try unfold RlmProofs.Time at *) <;> omega⟩
  | .cache _ :: _, _, hnc, _, _, _, _, _ => simp [Hop.isCache] at hnc
  | .curve k :: rest, hw, hnc, hD, hK, hS, hsend0, hfin =>
    simp only [walkS] at hw
    split at hw
    · cases hw
    · next R hb =>
      split at hw
      · cases hw
      · next st hst =>
        split at hw
        · cases hw
        · next hp =>
          split at hw
          · cases hw
          · split at hw
            · cases hw
            · next hnc' =>
              split at hw
              · cases hw
              · next tot' hr' =>
                obtain rfl : R + st.dmax + tot' = tot := by simpa using hw
                have hp' : st.producer = g := by simpa using hp
                obtain ⟨w, hw'⟩ := hK k (List.mem_cons_self ..)
                have hs := hsend0 k rest st w rfl hst hw'
                obtain ⟨hrel, hrc'⟩ := curve_step (τ := relT cs run g a₀)
                  (New := JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N g a₀) hk hkd hb hst hw' hp'
                  (Nat.le_refl _) hs (fun E m t he => ⟨m, ⟨E, t, he⟩, .refl⟩)
                simp only [lastS, hst] at hfin ⊢
                obtain ⟨a, m', t', he', hm', ht⟩ := finish rest st.consumer tot'
                  (relT cs run g a₀ + R + st.dmax) (w.τ a₀) hr' (by simpa using hnc')
                  (fun s' hs' => hD s' (List.mem_cons_of_mem _ hs'))
                  (fun k' hk' => hK k' (List.mem_cons_of_mem _ hk'))
                  (fun k' hk' => hS k' (List.mem_cons_of_mem _ hk')) hrel hrc' hfin
                exact ⟨a, m', t', he', hm', by (try unfold RlmProofs.Time at *) <;> omega⟩

/-- **A certified silence route, once per episode.** The window (`WindowRun`)
after `t₀`; the route walked, with no cache hop, from the emission of the
watchdog's first report at or after `t₀`. Its end reflects that emission, by
`t₀ + Bnd`. -/
theorem silence_route_sound_once (hk : Keeps cs ss run) (hd : Delivers cs ss run N D)
    (hc : CacheDelivers cs cc run Dc tmax) (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hnc : hops.any Hop.isCache = false)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t₀ : Nat} {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : ∀ st κ Tm, ss[s]? = some st → boundT cs ss st.consumer = some κ → tmax wd = some Tm →
      WindowRun st κ B A ρ den gr t₀ credit start k arr Tm (vJit cs wd))
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk)
          (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N wd a₀) N cs run st.producer w.sends)
    (hR : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀) :
    ∃ a₀, t₀ ≤ relT cs run wd a₀ ∧ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) ∧
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) ∧
      ∃ a m' t', (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m') t' ∧
        Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N wd a₀) m' ∧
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
                obtain ⟨a₀, ⟨ht₀, hrep⟩, hmin⟩ := exists_least
                  (P := fun a => t₀ ≤ relT cs run wd a ∧
                    Reports (wdMon cs run wd credit start B A) k (relT cs run wd a))
                  ⟨a₂, by omega, hrep₂⟩
                have hfirst : ∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
                    ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a') :=
                  fun a' hlt ht hr' => by have := hmin a' ⟨ht, hr'⟩; omega
                have ha₀ := Nat.le_trans (relT_mono hk ⟨hgh, hgm⟩ _ _ (hmin a₂ ⟨by omega, hrep₂⟩)) ha₂
                obtain ⟨a, m', t', he, hm', ht⟩ := walk_from_emission hk hd hc hkd hw hnc hD hK
                  (hSend a₀ ht₀ hrep hfirst) (hR a₀ ht₀ hrep hfirst) hfin
                refine ⟨a₀, ht₀, hrep, hfirst, a, m', t', he, hm', ?_⟩
                have h1 : silenceCharge st.dmax κ B A ρ den gr Tm (vJit cs wd) + tot' ≤ Bnd := hle
                unfold silenceCharge at h1
                (try unfold RlmProofs.Time at *) <;> omega
              · cases hck

/-- **A once-per-episode silence route's FTTI, or the safe state held.** For a
fault of `H` at `t_f`: the episode starts at `t₀ ≤ t_f + D`, the last good
arrival, with the window after it (`WindowRun`); the route has no cache hop;
the first report at or after `t₀` emits, and its emission carried to `fin`
commands the safe state (`hcmd_once`); a safe state commanded before the
fault stays in force through `t_f + ftti` (`hpersist`). Then, when
`D + Bnd + settle ≤ ftti`, the fault has a reaction in `Keys.Ftti`'s window,
or the safe state is settled and held at `t_f + ftti`. No premise excludes an
early report, and none is about the sender. -/
theorem route_ftti_or_held_once {σ : Trace} {H : HazardName} {ftti settle : Nat}
    {held : Nat → Nat → Prop}
    (hk : Keeps cs ss run) (hd : Delivers cs ss run N D) (hc : CacheDelivers cs cc run Dc tmax)
    (hkd : CurveDelivers cs kc run Dk)
    {s : Nat} {wd : STask} {B A ρ den gr : Nat} {hops : List Hop} {Bnd tot : Nat}
    (hck : silenceCheck cs ss cc kc tmax s wd B A ρ den gr hops Bnd = .certified tot)
    (hnc : hops.any Hop.isCache = false)
    (hD : ∀ s, Hop.rel s ∈ hops → ∃ w, D s = some w)
    (hK : ∀ k, Hop.curve k ∈ hops → ∃ w, Dk k = some w)
    {t_f Dlate t₀ : Nat} (hep : t₀ ≤ t_f + Dlate)
    {credit : Nat → Bool} {start : Nat} {k : Clock} {arr : Nat → Prop}
    (hS : ∀ st κ Tm, ss[s]? = some st → boundT cs ss st.consumer = some κ → tmax wd = some Tm →
      WindowRun st κ B A ρ den gr t₀ credit start k arr Tm (vJit cs wd))
    {fin : EndpointName} (hfin : fin ∈ N.outs (lastS ss cc kc wd hops))
    (hSend : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c, Hop.curve c ∈ hops → ∀ st w, kc[c]? = some st → Dk c = some w →
        ChangeSends (σC cs cc ss run N CN D Dc kc KN Dk)
          (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N wd a₀) N cs run st.producer w.sends)
    (hR : ∀ a₀, t₀ ≤ relT cs run wd a₀ → Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      ∀ c rest st w, hops = .curve c :: rest → kc[c]? = some st → Dk c = some w → w.sends a₀)
    (hcmd_once : ∀ a₀ a m t, t₀ ≤ relT cs run wd a₀ →
      Reports (wdMon cs run wd credit start B A) k (relT cs run wd a₀) →
      (∀ a', a' < a₀ → t₀ ≤ relT cs run wd a' →
        ¬ Reports (wdMon cs run wd credit start B A) k (relT cs run wd a')) →
      (σC cs cc ss run N CN D Dc kc KN Dk).Has (.emit (N.node (lastS ss cc kc wd hops))
          (N.path (lastS ss cc kc wd hops)) a fin m) t →
      Reflects (σC cs cc ss run N CN D Dc kc KN Dk) (JobEmits (σC cs cc ss run N CN D Dc kc KN Dk) N wd a₀) m →
      σ.Has (.react H) t)
    (hpersist : ∀ t_r, σ.Has (.react H) t_r → t_r < t_f → held t_r (t_f + ftti))
    (hfit : Dlate + Bnd + settle ≤ ftti) :
    FttiOrHeld σ H ftti settle held t_f := by
  obtain ⟨a₀, ht₀, hrep, hfirst, a, m', t', he, hm, ht⟩ :=
    silence_route_sound_once hk hd hc hkd hck hnc hD hK hS hfin hSend hR
  have hr := hcmd_once a₀ a m' t' ht₀ hrep hfirst he hm
  rcases Nat.lt_or_ge t' t_f with hlt | hge
  · refine .inr ⟨t_f + ftti, Nat.le_add_right _ _, Nat.le_refl _, t', hr, ?_, hpersist t' hr hlt⟩
    (try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega
  · refine .inl ⟨t', hr, hge, ?_⟩
    (try unfold RlmProofs.Time at *) <;> (try unfold RlmProofs.Duration at *) <;> omega

end RlmProofs.Link
