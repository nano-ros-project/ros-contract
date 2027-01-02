import Lean.Data.Json
import RlmProofs.Check.Response
import RlmProofs.Check.Tail
import RlmProofs.Check.OwnTail
import RlmProofs.Check.OwnTailBursts
import RlmProofs.Check.Releases
import RlmProofs.Check.Budget
import RlmProofs.Check.SystemRuns
import RlmProofs.Check.SystemJoint
import RlmProofs.Check.StreamTreeCheck
import RlmProofs.Link.RouteChain
import RlmProofs.Link.RouteEntry
import RlmProofs.Link.SampledCheck
import RlmProofs.Link.Silence
import RlmProofs.Twca.Check
import RlmProofs.Check.Global
import RlmProofs.Check.GlobalIrq
import RlmProofs.Check.GlobalIrqHeld
import RlmProofs.Check.GlobalIrqMoves
import RlmProofs.Check.GlobalNp
import RlmProofs.Check.GlobalLock
import RlmProofs.Check.GlobalPi
import RlmProofs.Check.SetLate
import RlmProofs.Rta.PoolSporadic
import RlmProofs.Check.PoolBelow
import RlmProofs.Check.PoolBelowWithin
import RlmProofs.Check.PoolBelowAll

/-!
# `lake exe rta-check`

Reads cases in the format of `docs/rta-check-format.md` (versions 1 to 20), one
per line on standard input, and prints one line per claim with the answer of
`RlmProofs.Check.answerTail` (or `answerAllTail`), which are `answer` and
`answerAll` when no tail cost is stated. Format 4 states each task's own tail
and where `R` ends: at the end of the tail, `answerTaskTail` (or
`answerAllTaskTail`), or at the end of the callback, `answerOwnTail` (or
`answerAllOwnTail`). Format 5 states per task whether its releases are proved,
and answers with the `Rel` forms of the format 4 checks (`Check/Releases.lean`).
Format 6 is a system of format 5 cases and the streams between them
(`Check/System.lean`); format 7 adds routes across those streams, answered by
`RlmProofs.Link.routeCheck` (`Link/RouteCheck.lean`).
It adds no logic of its own: it
decodes, calls the checker, and prints. A case that does not decode prints one
`error` line and its claims are not checked. The exit status is 0 when every
case decoded, whatever the answers, and 1 otherwise.
-/

open Lean (Json)
open RlmProofs.Rta RlmProofs.Check

namespace RtaCheck

abbrev Decode := Except String

def field (j : Json) (path k : String) : Decode Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"{path}{k}: missing"

def nat (j : Json) (path k : String) : Decode Nat := do
  match (← field j path k).getNat? with
  | .ok v => pure v
  | .error _ => throw s!"{path}{k}: not a natural number"

/-- Absent or `null` is not stated. -/
def optBool (j : Json) (path k : String) : Decode (Option Bool) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => pure none
  | .ok v => match v.getBool? with
    | .ok b => pure (some b)
    | .error _ => throw s!"{path}{k}: not a bool"

def natList (j : Json) (path : String) : Decode (List Nat) := do
  let .ok a := j.getArr? | throw s!"{path}: not a list"
  let mut out := #[]
  for h : x in [0:a.size] do
    match a[x].getNat? with
    | .ok v => out := out.push v
    | .error _ => throw s!"{path}[{x}]: not a natural number"
  pure out.toList

structure TaskIn where
  task : Task
  budgeted : Option Bool
  suspends : Option Bool
  waits : Option Bool
  bursts : Option Bool
  /-- Format 5: whether its releases are proved to keep its period and jitter. -/
  releases : Bool
  /-- In a system (format 6): proved only by a stream that holds. -/
  stream : Bool

def taskIn (fmt : Nat) (inSystem : Bool) (j : Json) (path : String) : Decode TaskIn := do
  let task : Task := {
    level := ← nat j path "level", rank := ← nat j path "rank",
    threshold := ← nat j path "threshold", cost := ← nat j path "cost",
    period := ← nat j path "period", jitter := ← nat j path "jitter" }
  let budgeted ← optBool j path "budgeted"
  let suspends ← optBool j path "suspends"
  let waits ← optBool j path "waits"
  let bursts ← optBool j path "bursts"
  -- Format 5: `releases`, "proved" or "unproved"; absent or
  -- `null` is proved. Formats 1 to 4 have no such field, so one that names
  -- it is refused rather than read as proved.
  let (releases, stream) ← match j.getObjVal? "releases" with
    | .error _ | .ok .null => pure (true, false)
    | .ok v => do
      unless fmt ≥ 5 do throw s!"{path}releases: formats 1 to 4 have no releases; state format 5"
      match v.getStr? with
      | .ok "proved" => pure (true, false)
      | .ok "unproved" => pure (false, false)
      -- Format 6 (rlm #165): proved only by a stream of the system that holds.
      | .ok "stream" =>
        unless inSystem do
          throw s!"{path}releases: \"stream\" is read only in a system (format 6)"
        pure (false, true)
      | _ =>
        if inSystem then throw s!"{path}releases: not \"proved\", \"unproved\" or \"stream\""
        else throw s!"{path}releases: not \"proved\" or \"unproved\""
  pure { task, budgeted, suspends, waits, bursts, releases, stream }

def found (j : Json) (path : String) : Decode Found := do
  let p := path ++ "found."
  let f ← field j path "found"
  pure {
    blocking := ← nat f p "blocking", length := ← nat f p "length"
    starts := ← natList (← field f p "starts") (p ++ "starts")
    ends := ← natList (← field f p "ends") (p ++ "ends") }

def whyName : Why → String
  | .budget => "budget" | .suspension => "suspension" | .lock => "lock"
  | .tail => "tail" | .burst => "burst" | .queue => "queue" | .invalid => "invalid"
  | .releases => "releases"

def answerJson : Answer → Json
  | .bounded => "bounded"
  | .not_shown => "not_shown"
  | .unanalysable w => Json.mkObj [("unanalysable", Json.str (whyName w))]

/-- How many iterations `twcaCheck` may search for a busy period or a
response; it affects only completeness, never what `certified` means. -/
def twcaFuel : Nat := 100000

/-- Rounds of format 21's tree iteration (`treeCheck`): past them a core's
trees are not shown. -/
def treeFuel : Nat := 100000

/-- A claim's `twca` block (format 8), and its stated `Ω`s as
`(task, K, value)` for the `assumed` line. -/
def twcaBlock (n : Nat) (j : Json) (p : String) : Decode (RlmProofs.Twca.TwcaBlock n × List (Nat × Nat × Nat)) := do
  let over ← natList (← field j p "over") s!"{p}over"
  for o in over do
    unless o < n do throw s!"{p}over: task {o} is not < {n}"
  let mut stated : List (Nat × Nat × Nat) := []
  match j.getObjVal? "omega" with
  | .error _ | .ok .null => pure ()
  | .ok oj =>
    let .ok os := oj.getArr? | throw s!"{p}omega: not a list"
    for h : k in [0:os.size] do
      let q := s!"{p}omega[{k}]."
      let t ← nat os[k] q "task"
      unless over.contains t do throw s!"{q}task: {t} is not an overload task"
      if stated.any (·.1 == t) then throw s!"{q}task: {t} already has an omega"
      let K ← nat os[k] q "K"
      unless 0 < K do throw s!"{q}K: must be at least 1"
      stated := stated ++ [(t, K, ← nat os[k] q "value")]
  let periodic ← match (← optBool j p "periodic") with
    | some b => pure b
    | none => pure false
  let mj ← field j p "miss"
  let y ← natList (← field j p "y") s!"{p}y"
  unless y.length == n do throw s!"{p}y: {y.length} entries, not one per task ({n})"
  let st := stated
  pure ({
    over := fun m => over.contains m.val
    omega := fun m => (st.find? (·.1 == m.val)).map fun (_, K, v) => (K, v)
    periodic
    deadline := ← nat j p "deadline"
    max := ← nat mj s!"{p}miss." "max"
    window := ← nat mj s!"{p}miss." "in"
    consecutive := ← nat mj s!"{p}miss." "max_consecutive"
    y := fun m => y.getD m.val 0
    s := ← nat j p "s" }, stated)

def twcaWhy : RlmProofs.Twca.TwcaUnknown → Json
  | .sporadic_claim => "sporadic_claim"
  | .over_below_level => "over_below_level"
  | .no_lmax => "no_lmax"
  | .box_too_large => "box_too_large"
  | .combination_fails => "combination_fails"
  | .passes => "passes"
  | .unanalysable w => Json.mkObj [("unanalysable", Json.str (whyName w))]

/-- One `twca` line: the answer, and for `certified` the stated `Ω`s taken
on trust. -/
def twcaLine (id : Json) (m : Nat) (stated : List (Nat × Nat × Nat)) : RlmProofs.Twca.TwcaAnswer → Json
  | .certified k c =>
    let base := [("id", id), ("task", Json.num m), ("twca", ("certified" : Json)),
      ("dmm_in", Json.num k), ("dmm_consecutive", Json.num c)]
    if stated.isEmpty then Json.mkObj base else
    Json.mkObj (base ++ [("assumed", Json.mkObj [("omega", Json.arr (stated.map fun (t, K, v) =>
      Json.mkObj [("task", Json.num t), ("K", Json.num K), ("value", Json.num v)]).toArray)])])
  | .exceeds k c => Json.mkObj [("id", id), ("task", Json.num m), ("twca", ("exceeds" : Json)),
      ("dmm_in", Json.num k), ("dmm_consecutive", Json.num c)]
  | .unknown w => Json.mkObj [("id", id), ("task", Json.num m),
      ("twca", Json.mkObj [("unknown", twcaWhy w)])]

/-- A case decoded: what a system reads of it, and its answers with the
releases `rel` (task by task). Formats 1 to 4 read no releases. -/
structure Decoded where
  id : Json
  /-- How many tasks it states. -/
  size : Nat
  /-- Each task's releases stated proved. -/
  stated : Nat → Bool
  /-- A format 5 case, as `Check/SystemRuns.lean` states it: a system reads
  its view and answers it with `Case5.answers`. -/
  case5 : Option Case5
  /-- A task stated `releases: "stream"`. -/
  stream : Nat → Bool
  answers : (Nat → Bool) → Array (Nat × Answer)
  /-- Each claim's task and `R`. -/
  claimed : Array (Nat × Nat)
  /-- Format 8: one line per `twca` block. -/
  twca : Array Json := #[]
  /-- Format 23: every budget stated enforced, so a `bounded` echoes it. -/
  enforced : Bool := false

/-- One case's line: its facts and claims, and the answer each claim gets
with the releases a system gives. -/
def decode (j : Json) (inSystem : Bool) : Decode Decoded := do
  let id ← field j "" "id"
  let fmt ← nat j "" "format"
  unless fmt == 1 || fmt == 2 || fmt == 3 || fmt == 4 || fmt == 5 || fmt == 8 || fmt == 23 do
    throw s!"format: {fmt} is not a format this checker knows"
  if inSystem && fmt != 5 then
    throw s!"format: a case of a system is format 5, not {fmt}"
  -- Format 8 (rlm #32) is format 5 plus a `twca` block on any claim.
  -- Format 23 (ros-contract #35, P7) is format 5 plus `facts.budget_enforced`.
  let fmt5 := fmt == 5 || fmt == 8 || fmt == 23
  let facts ← field j "" "facts"
  -- A multi-threaded executor's pool (rlm #172) is its own case, format 11,
  -- whose reduction to the serialised core is proved (`poolCheck_sound`). A
  -- core that carries the old `reduction` marker is refused, never read as
  -- an ordinary core.
  if (j.getObjVal? "reduction").isOk || (facts.getObjVal? "reduction").isOk then
    throw "reduction: a pool is stated as a format 11 case, not as a marker on a core (rlm #172)"
  -- Format 2 (rlm #123): `facts.tail_cost`, each level's tail cost. A level
  -- it does not list costs 0. Format 1 has no such field, so one that names
  -- it is refused rather than read as format 2.
  -- Format 4 (rlm #129) lists each task's own tail instead, read once the
  -- tasks are known.
  let tc ← if fmt ≥ 4 then pure none else match facts.getObjVal? "tail_cost" with
    | .error _ | .ok .null => pure none
    | .ok v => do
      unless fmt ≥ 2 do throw "facts.tail_cost: format 1 has no tail cost; state format 2"
      let .ok a := v.getArr? | throw "facts.tail_cost: not a list"
      let mut out : Array (Nat × Nat) := #[]
      for h : x in [0:a.size] do
        let p := s!"facts.tail_cost[{x}]."
        let l ← nat a[x] p "level"
        if out.any (·.1 == l) then throw s!"{p}level: level {l} already has a tail cost"
        out := out.push (l, ← nat a[x] p "cost")
      let costs := out
      pure (some fun (l : Nat) => ((costs.find? (·.1 == l)).map (·.2)).getD 0)
  let .ok ts := (← field facts "facts." "tasks").getArr? | throw "facts.tasks: not a list"
  let mut tasks := #[]
  for h : m in [0:ts.size] do
    tasks := tasks.push (← taskIn fmt inSystem ts[m] s!"facts.tasks[{m}].")
  let n := tasks.size
  let get (i : Fin n) : TaskIn := tasks[i.val]'(by omega)
  -- Since v0.3.89 (rlm #220): a timer its executor may arm late states
  -- `set_late: {section, base_jitter}`, and its stated `jitter` must already
  -- cover the lateness. The lateness is checked against the more urgent
  -- tasks' stated jitters (`Check.SetLate.setLateOk`, sound by
  -- `set_late_sound`).
  for h : m in [0:ts.size] do
    let p := s!"facts.tasks[{m}].set_late."
    match ts[m].getObjVal? "set_late" with
    | .error _ | .ok .null => pure ()
    | .ok sl =>
      unless fmt ≥ 5 do throw s!"facts.tasks[{m}].set_late: read from format 5"
      let sec ← nat sl p "section"
      let j0 ← nat sl p "base_jitter"
      let some me := tasks[m]? | throw s!"{p}: no task {m}"
      let mut loads : List RlmProofs.Rta.SetLate.Load := []
      for h2 : i in [0:tasks.size] do
        let t := tasks[i]
        if t.task.level < me.task.level then
          if t.bursts == some true then
            throw s!"{p}section: more urgent task {i} bursts, so its arrivals in a window are not stated"
          loads := loads ++ [{ cost := t.task.cost, period := t.task.period, jitter := t.task.jitter }]
      unless RlmProofs.Check.SetLate.setLateOk loads me.task.period sec j0 me.task.jitter do
        throw s!"{p}section: not shown that the timer is armed within its jitter; with section {sec} and base_jitter {j0}, either the lateness reaches the period {me.task.period} or base_jitter plus the lateness exceeds the stated jitter {me.task.jitter}"
  let slot ← match facts.getObjVal? "slot" with
    | .error _ | .ok .null => pure none
    | .ok v => do
      let s ← natList v "facts.slot"
      unless s.length == n do throw s!"facts.slot: {s.length} entries for {n} tasks"
      pure (some fun (i : Fin n) => s.getD i.val 0)
  -- Format 3 (rlm #124): `facts.lock_facts`, each lock's protocol, ceiling
  -- and takers with their longest section, and `facts.nested`. Formats 1
  -- and 2 have neither, so one that names them is refused.
  let lockFacts ← match facts.getObjVal? "lock_facts" with
    | .error _ | .ok .null => pure []
    | .ok v => do
      unless fmt ≥ 3 do throw "facts.lock_facts: formats 1 and 2 have no lock facts; state format 3"
      let .ok a := v.getArr? | throw "facts.lock_facts: not a list"
      let mut out : Array (LockFacts n) := #[]
      for h : x in [0:a.size] do
        let p := s!"facts.lock_facts[{x}]."
        let protocol ← match (← field a[x] p "protocol").getStr? with
          | .ok "ceiling" => pure Protocol.ceiling
          | .ok "inherit" => pure Protocol.inherit
          | .ok "plain" => pure Protocol.plain
          | _ => throw s!"{p}protocol: not \"ceiling\", \"inherit\" or \"plain\""
        let ceiling ← nat a[x] p "ceiling"
        let .ok ks := (← field a[x] p "takers").getArr? | throw s!"{p}takers: not a list"
        let mut takers : Array (Fin n × Option Nat) := #[]
        for h : y in [0:ks.size] do
          let q := s!"{p}takers[{y}]."
          let t ← nat ks[y] q "task"
          let sec ← match ks[y].getObjVal? "section" with
            | .error _ | .ok .null => pure none
            | .ok sv => match sv.getNat? with
              | .ok v => pure (some v)
              | .error _ => throw s!"{q}section: not a natural number"
          if ht : t < n then takers := takers.push (⟨t, ht⟩, sec)
          else throw s!"{q}task: {t} is not < {n}"
        out := out.push { protocol, ceiling, takers := takers.toList }
      pure out.toList
  let nested ← optBool facts "facts." "nested"
  if nested.isSome && fmt < 3 then
    throw "facts.nested: formats 1 and 2 have no lock facts; state format 3"
  -- A core stated to share no lock has no sections. `criticalOf` would still
  -- read listed ones, counting an unstated section as 0, so stating one
  -- could refuse a claim (`Check.stating_a_section_is_not_easier`, rlm #173):
  -- the inconsistency is refused rather than judged.
  if (← optBool facts "facts." "locks") == some false && !lockFacts.isEmpty then
    throw "facts.lock_facts: listed while \"locks\" is false; a core that shares no lock has no lock facts"
  let f : CoreFacts n := {
    task := fun i => (get i).task
    budgeted := fun i => (get i).budgeted, suspends := fun i => (get i).suspends
    waits := fun i => (get i).waits, bursts := fun i => (get i).bursts
    locks := ← optBool facts "facts." "locks", tail := ← optBool facts "facts." "tail"
    slot := slot, lockFacts := lockFacts, nested := nested }
  -- Format 4 (rlm #129): `facts.tail_cost` per task, `{ "task", "cost" }`,
  -- and `r_ends`, the event `R` ends at.
  let tcTask : Option (Fin n → Nat) ← if fmt < 4 then pure none else
    match facts.getObjVal? "tail_cost" with
    | .error _ | .ok .null => pure none
    | .ok v => do
      let .ok a := v.getArr? | throw "facts.tail_cost: not a list"
      let mut out : Array (Nat × Nat) := #[]
      for h : x in [0:a.size] do
        let p := s!"facts.tail_cost[{x}]."
        if (a[x].getObjVal? "level").isOk then
          throw s!"{p}level: format 4 states each task's tail, as \"task\""
        let t ← nat a[x] p "task"
        unless t < n do throw s!"{p}task: {t} is not < {n}"
        if out.any (·.1 == t) then throw s!"{p}task: task {t} already has a tail cost"
        out := out.push (t, ← nat a[x] p "cost")
      let costs := out
      pure (some fun (i : Fin n) => ((costs.find? (·.1 == i.val)).map (·.2)).getD 0)
  -- Format 4 (rlm #129, D5): `facts.tail_lock`, the executor's lock the
  -- tails run under, as a place in `lock_facts` with how it is held.
  let tl : Option (TailLock n) ← match facts.getObjVal? "tail_lock" with
    | .error _ | .ok .null => pure none
    | .ok v => do
      unless fmt ≥ 4 do throw "facts.tail_lock: formats 1 to 3 have no tail lock; state format 4"
      let p := "facts.tail_lock."
      let lock ← nat v p "lock"
      unless lock < lockFacts.length do
        throw s!"{p}lock: {lock} is not < {lockFacts.length}, the number of lock_facts"
      let hold ← match v.getObjVal? "hold" with
        | .error _ | .ok .null => pure none
        | .ok h => match h.getStr? with
          | .ok "per_piece" => pure (some TailHold.perPiece)
          | .ok "whole_tail" => pure (some TailHold.wholeTail)
          | _ => throw s!"{p}hold: not \"per_piece\" or \"whole_tail\""
      pure (some { lock, hold, handoff := ← optBool v p "handoff" })
  let toCallback ← match j.getObjVal? "r_ends" with
    | .error _ | .ok .null =>
      if fmt ≥ 4 then throw "r_ends: missing" else pure false
    | .ok v => do
      unless fmt ≥ 4 do throw "r_ends: formats 1 to 3 have no r_ends; state format 4"
      match v.getStr? with
      | .ok "tail" => pure false
      | .ok "callback" => pure true
      | _ => throw "r_ends: not \"tail\" or \"callback\""
  let origin ← match (← field j "" "origin").getStr? with
    | .ok "nominal" => pure Origin.nominal
    | .ok "actual" => pure Origin.actual
    | _ => throw "origin: not \"nominal\" or \"actual\""
  let all ← match (← field j "" "check").getStr? with
    | .ok "answer" => pure false
    | .ok "answerAll" => pure true
    | _ => throw "check: not \"answer\" or \"answerAll\""
  let .ok cs := (← field j "" "claims").getArr? | throw "claims: not a list"
  let mut claims : Array (Fin n × Nat × Found) := #[]
  let mut blocks : Array (Fin n × RlmProofs.Twca.TwcaBlock n × List (Nat × Nat × Nat)) := #[]
  for h : k in [0:cs.size] do
    let p := s!"claims[{k}]."
    let t ← nat cs[k] p "task"
    if ht : t < n then
      if claims.any (·.1.val == t) then
        throw s!"claims[{k}].task: task {t} already has a claim"
      claims := claims.push (⟨t, ht⟩, ← nat cs[k] p "R", ← found cs[k] p)
      match cs[k].getObjVal? "twca" with
      | .error _ | .ok .null => pure ()
      | .ok tj =>
        unless fmt == 8 do throw s!"{p}twca: format {fmt} has no twca block; state format 8"
        let (b, stated) ← twcaBlock n tj s!"{p}twca."
        blocks := blocks.push (⟨t, ht⟩, b, stated)
    else throw s!"claims[{k}].task: {t} is not < {n}"
  -- Format 23 (ros-contract #35, P7): `facts.budget_enforced`, that every
  -- budget is enforced. The claims are then answered with every budget
  -- cleared (`CoreFacts.unbudgeted`), sound by `answerTaskTailRel_budget_sound`,
  -- which covers `check: "answer"` with `r_ends: "tail"` only.
  let enforced ← optBool facts "facts." "budget_enforced"
  if enforced.isSome && fmt != 23 then
    throw s!"facts.budget_enforced: format {fmt} has no budget enforcement; state format 23"
  let enforced := enforced == some true
  if enforced && (all || toCallback) then
    throw "facts.budget_enforced: judged with check \"answer\" and r_ends \"tail\" only"
  let f : CoreFacts n := if enforced then f.unbudgeted else f
  -- The answers, with the releases `rel` a caller gives (format 5 only).
  let at? (m : Nat) : Option TaskIn := if h : m < n then some (get ⟨m, h⟩) else none
  let stated (m : Nat) : Bool := ((at? m).map (·.releases)).getD false
  let case5 : Case5 := {
    n, f, tc := tcTask, tl, all, toCallback, origin, claims, stated }
  let answers (rel' : Nat → Bool) : Array (Nat × Answer) :=
    if fmt5 then case5.answers rel' else
    if all then
      let byTask (i : Fin n) := claims.find? (·.1 == i)
      let w (i : Fin n) : Found := ((byTask i).map (·.2.2)).getD ⟨0, 0, [], []⟩
      let r (i : Fin n) : Nat := ((byTask i).map (·.2.1)).getD 0
      if fmt == 4 then
        if toCallback then
          claims.map fun (i, _, _) => (i.val, answerAllOwnTail f tcTask tl w origin r i)
        else
          claims.map fun (i, _, _) => (i.val, answerAllTaskTail f tcTask tl w origin r i)
      else
        claims.map fun (i, _, _) => (i.val, answerAllTail f tc w origin r i)
    else if fmt == 4 then
      if toCallback then
        claims.map fun (i, r, w) => (i.val, answerOwnTail f tcTask tl i w origin r)
      else
        claims.map fun (i, r, w) => (i.val, answerTaskTail f tcTask tl i w origin r)
    else
      claims.map fun (i, r, w) => (i.val, answerTail f tc i w origin r)
  if all then
    let byTask (i : Fin n) := claims.find? (·.1 == i)
    for h : m in [0:n] do
      if (byTask ⟨m, h.upper⟩).isNone then
        throw s!"claims: answerAll needs a claim for every task, and task {m} has none"
  let claimed := claims.map fun (i, r, _) => (i.val, r)
  -- Format 8: each `twca` block, by `twcaCheck` (`Twca/Check.lean`), sound
  -- by `twca_check_sound`. A task whose releases are stated unproved leaves
  -- the core's run premises unmet, so every block is then refused.
  let anyUnproved := (List.range n).any fun m => !stated m
  let twca : Array Json := blocks.map fun (i, b, so) =>
    let a := if anyUnproved then RlmProofs.Twca.TwcaAnswer.unknown (.unanalysable .releases)
      else RlmProofs.Twca.twcaCheck f i b twcaFuel
    twcaLine id i.val so a
  pure {
    id
    size := n
    stated
    case5 := if fmt5 then some case5 else none
    twca
    stream := fun m => ((at? m).map (·.stream)).getD false
    answers
    claimed
    enforced }

def line (id : Json) (m : Nat) (a : Answer) : Json :=
  Json.mkObj [("id", id), ("task", Json.num m), ("answer", answerJson a)]

/-- A format-23 claim's line: a `bounded` answer echoes the enforcement it
assumed. -/
def lineEnforced (id : Json) (m : Nat) (a : Answer) : Json :=
  match a with
  | .bounded => Json.mkObj [("id", id), ("task", Json.num m), ("answer", answerJson a),
      ("assumed", Json.mkObj [("budget_enforced", true)])]
  | _ => line id m a

/-- A format-11 pool, decoded (`RtaCheck.check.poolParse`). -/
structure PoolParsed where
  id : Json
  f : RlmProofs.Rta.Pool.PoolFacts
  R : Nat
  set : List Nat
  names : Array String
  jitters : Array Nat
  /-- The answer every job gets before the check: the dispatch, a premise
  or releases unknown. -/
  unknown : Option Json
  assumed : Json

/-- One case: an `error` line, or one line per claim. -/
def check (line' : String) : Decode (Json × Array Json) := do
  let j ← match Json.parse line' with
    | .ok j => pure j
    | .error e => throw s!"not JSON: {e}"
  if (j.getObjVal? "streams").isOk then return ← checkSystem j
  if (j.getObjValAs? Nat "format").toOption == some 9 then return ← checkCluster j
  if (j.getObjValAs? Nat "format").toOption == some 12 then return ← checkCluster j
  if (j.getObjValAs? Nat "format").toOption == some 15 then return ← checkCluster j
  if (j.getObjValAs? Nat "format").toOption == some 16 then return ← checkCluster j
  if (j.getObjValAs? Nat "format").toOption == some 17 then return ← checkCluster j
  if (j.getObjValAs? Nat "format").toOption == some 11 then return ← checkPool j
  if (j.getObjValAs? Nat "format").toOption == some 14 then return ← checkBelow j
  let d ← decode j false
  pure (d.id, (d.answers d.stated).map (fun (m, a) =>
    if d.enforced then lineEnforced d.id m a else line d.id m a) ++ d.twca)
where
  /-- Format 6 (rlm #165): a system of format-5 cases and its streams. Each
  case is answered with the releases stated proved and those of the streams
  that hold (`Check/System.lean`). Format 7 (rlm #30) adds its routes, each
  answered by `routeCheck` (`Link/RouteCheck.lean`). -/
  checkSystem (j : Json) : Decode (Json × Array Json) := do
    let id ← field j "" "id"
    let fmt ← nat j "" "format"
    unless fmt == 6 || fmt == 7 || fmt == 10 || fmt == 13 || fmt == 18 || fmt == 19 || fmt == 20 || fmt == 21 || fmt == 22 do
      throw s!"format: a system is format 6, 7, 10, 13, 18, 19, 20, 21 or 22, not {fmt}"
    let .ok cs := (← field j "" "cases").getArr? | throw "cases: not a list"
    let mut cases : Array Decoded := #[]
    for h : c in [0:cs.size] do
      match decode cs[c] true with
      | .ok d => cases := cases.push d
      | .error e => throw s!"cases[{c}].{e}"
    let .ok ss := (← field j "" "streams").getArr? | throw "streams: not a list"
    let mut streams : Array StreamFacts := #[]
    for h : k in [0:ss.size] do
      let p := s!"streams[{k}]."
      let end' (key : String) : Decode (Nat × Nat) := do
        let e ← field ss[k] p key
        let q := s!"{p}{key}."
        let ci ← nat e q "case"
        let t ← nat e q "task"
        match cases[ci]? with
        | none => throw s!"{q}case: {ci} is not < {cases.size}"
        | some d =>
          unless t < d.size do throw s!"{q}task: {t} is not < {d.size}"
          pure (ci, t)
      let consumer ← end' "consumer"
      let producer ← end' "producer"
      match cases[consumer.1]? with
      | some d =>
        unless d.stream consumer.2 do
          throw s!"{p}consumer: task {consumer.2} of case {consumer.1} is not stated \"stream\""
      | none => pure ()
      if streams.any (·.consumer == consumer) then
        throw s!"{p}consumer: case {consumer.1} task {consumer.2} already has a stream"
      streams := streams.push {
        consumer, producer
        best := ← nat ss[k] p "best", dmin := ← nat ss[k] p "dmin", dmax := ← nat ss[k] p "dmax" }
    -- Format 19 (rlm #225): cache streams, each read by a timer task that
    -- states its tick gap (`timer.max_gap`), in a list of their own so the
    -- system check never sees them.
    let mut caches : Array StreamFacts := #[]
    let mut cacheEps : Array ((Nat × Nat) × String) := #[]
    match j.getObjVal? "cache_streams" with
    | .error _ | .ok .null => pure ()
    | .ok cv =>
      unless fmt == 19 || fmt == 20 || fmt == 22 do throw s!"cache_streams: read only in formats 19, 20 and 22"
      let .ok cl := cv.getArr? | throw "cache_streams: not a list"
      for h : k in [0:cl.size] do
        let p := s!"cache_streams[{k}]."
        let end' (key : String) : Decode (Nat × Nat) := do
          let e ← field cl[k] p key
          let q := s!"{p}{key}."
          let ci ← nat e q "case"
          let t ← nat e q "task"
          match cases[ci]? with
          | none => throw s!"{q}case: {ci} is not < {cases.size}"
          | some d =>
            unless t < d.size do throw s!"{q}task: {t} is not < {d.size}"
            pure (ci, t)
        let consumer ← end' "consumer"
        let producer ← end' "producer"
        let ep ← match (← field cl[k] p "endpoint").getStr? with
          | .ok v => if v.isEmpty then throw s!"{p}endpoint: empty" else pure v
          | .error _ => throw s!"{p}endpoint: not a string"
        if cacheEps.any (· == (consumer, ep)) then
          throw s!"{p}endpoint: case {consumer.1} task {consumer.2} already reads {ep} from a cache stream; a cache has one writer"
        cacheEps := cacheEps.push (consumer, ep)
        caches := caches.push {
          consumer, producer
          best := ← nat cl[k] p "best", dmin := ← nat cl[k] p "dmin", dmax := ← nat cl[k] p "dmax" }
    -- Format 22 (rlm #237): curve streams, each into a consumer whose releases
    -- are stated, in a list of their own so the system check never sees them.
    let mut curves : Array CurveFacts := #[]
    match j.getObjVal? "curve_streams" with
    | .error _ | .ok .null => pure ()
    | .ok kv =>
      unless fmt == 22 do throw s!"curve_streams: read only in format 22"
      let .ok kl := kv.getArr? | throw "curve_streams: not a list"
      for h : k in [0:kl.size] do
        let p := s!"curve_streams[{k}]."
        let end' (key : String) : Decode (Nat × Nat) := do
          let e ← field kl[k] p key
          let q := s!"{p}{key}."
          let ci ← nat e q "case"
          let t ← nat e q "task"
          match cases[ci]? with
          | none => throw s!"{q}case: {ci} is not < {cases.size}"
          | some d =>
            unless t < d.size do throw s!"{q}task: {t} is not < {d.size}"
            pure (ci, t)
        let consumer ← end' "consumer"
        let producer ← end' "producer"
        curves := curves.push { consumer, producer, dmax := ← nat kl[k] p "dmax" }
    -- Format 19: each cache reader's tick gap, `cases[c].facts.tasks[m].timer.max_gap`.
    let mut gaps : Array ((Nat × Nat) × Nat) := #[]
    for h : c in [0:cs.size] do
      match (cs[c].getObjVal? "facts").toOption.bind (·.getObjVal? "tasks" |>.toOption) with
      | some (.arr ts) =>
        for h2 : m in [0:ts.size] do
          match ts[m].getObjVal? "timer" with
          | .error _ | .ok .null => pure ()
          | .ok tv =>
            let q := s!"cases[{c}].facts.tasks[{m}].timer."
            unless fmt == 19 || fmt == 20 || fmt == 22 do throw s!"{q}: read only in formats 19, 20 and 22"
            gaps := gaps.push ((c, m), ← nat tv q "max_gap")
      | _ => pure ()
    let tmax : RlmProofs.Link.STask → Option Nat := fun g => (gaps.find? (·.1 == g)).map (·.2)
    -- Format 7 (rlm #30): routes across the system's streams.
    -- Format 18 (rlm #223): a route or chain may name its `entry`, a stream
    -- into its first task, whose `dmax` the check adds.
    let entryOf (o : Json) (p : String) : Decode (Option Nat) := do
      match o.getObjVal? "entry" with
      | .error _ | .ok .null => pure none
      | .ok v =>
        unless fmt == 18 || fmt == 19 || fmt == 20 || fmt == 22 do throw s!"{p}entry: read only in formats 18 to 20 and 22"
        match v.getNat? with
        | .ok e => pure (some e)
        | .error _ => throw s!"{p}entry: not a natural number"
    let mut routes : Array (Nat × Nat × List Nat × Nat × Option Nat × Option (List RlmProofs.Link.Hop)) := #[]
    -- Format 20: a route's silence start `(stream, timeout, allowance, ρ, den, g)`, by route index.
    let mut silences : Array (Nat × (Nat × Nat × Nat × Nat × Nat × Nat)) := #[]
    match j.getObjVal? "routes" with
    | .error _ | .ok .null => pure ()
    | .ok rj =>
      unless fmt == 7 || fmt == 10 || fmt == 18 || fmt == 19 || fmt == 20 || fmt == 22 do throw s!"routes: format {fmt} has no routes; state format 7"
      let .ok rs := rj.getArr? | throw "routes: not a list"
      for h : k in [0:rs.size] do
        let p := s!"routes[{k}]."
        let st ← field rs[k] p "start"
        let ci ← nat st s!"{p}start." "case"
        let t ← nat st s!"{p}start." "task"
        let B ← nat rs[k] p "bound"
        -- Format 20: `silence`, the route starts at its first task, a watchdog,
        -- detecting that a stream fell silent.
        match rs[k].getObjVal? "silence" with
        | .error _ | .ok .null => pure ()
        | .ok sv =>
          let q := s!"{p}silence."
          unless fmt == 20 || fmt == 22 do throw s!"{p}silence: read only in formats 20 and 22"
          if (rs[k].getObjVal? "entry").toOption.any (· != .null) then
            throw s!"{p}silence: a route starts at a silence or at an entry, not both"
          let ck ← field sv q "clock"
          let qc := s!"{q}clock."
          let A ← match sv.getObjVal? "allowance" with
            | .error _ | .ok .null => pure 0
            | .ok _ => nat sv q "allowance"
          silences := silences.push (k, (← nat sv q "stream", ← nat sv q "timeout", A,
            ← nat ck qc "drift", ← nat ck qc "per", ← nat ck qc "granularity"))
        -- Format 19: `hops`, each `{"stream": i}` or `{"cache": c}`, in place of `streams`.
        match rs[k].getObjVal? "hops" with
        | .error _ | .ok .null =>
          let ls ← natList (← field rs[k] p "streams") s!"{p}streams"
          routes := routes.push (ci, t, ls, B, ← entryOf rs[k] p, none)
        | .ok hv =>
          unless fmt == 19 || fmt == 20 || fmt == 22 do throw s!"{p}hops: read only in formats 19, 20 and 22"
          if (rs[k].getObjVal? "streams").isOk then throw s!"{p}hops: state hops or streams, not both"
          let .ok hl := hv.getArr? | throw s!"{p}hops: not a list"
          let mut hops : List RlmProofs.Link.Hop := []
          for h2 : x in [0:hl.size] do
            let q := s!"{p}hops[{x}]."
            -- Format 22 (rlm #237): `{"curve": k}`, a hop into a callback
            -- released by its own stated arrivals.
            let hasCurve := (hl[x].getObjVal? "curve").isOk
            if hasCurve && fmt != 22 then throw s!"{q}curve: read only in format 22"
            match hl[x].getObjVal? "stream", hl[x].getObjVal? "cache", hasCurve with
            | .ok sv, .error _, false => match sv.getNat? with
              | .ok i => hops := hops ++ [.rel i]
              | .error _ => throw s!"{q}stream: not a natural number"
            | .error _, .ok cv, false => match cv.getNat? with
              | .ok i => hops := hops ++ [.cache i]
              | .error _ => throw s!"{q}cache: not a natural number"
            | .error _, .error _, true => match (← field hl[x] q "curve").getNat? with
              | .ok i => hops := hops ++ [.curve i]
              | .error _ => throw s!"{q}curve: not a natural number"
            | _, _, _ => throw s!"{q}: state exactly one of stream, cache and curve"
          let ls := hops.filterMap fun | .rel i => some i | _ => none
          routes := routes.push (ci, t, ls, B, ← entryOf rs[k] p, some hops)
    -- Format 10 (rlm #30): chains of routes joined by stated external legs.
    let mut chains : Array (RlmProofs.Link.Seg × List (Nat × RlmProofs.Link.Seg) × List (String × Nat) × Nat × Option Nat) := #[]
    match j.getObjVal? "chains" with
    | .error _ | .ok .null => pure ()
    | .ok cj =>
      unless fmt == 10 || fmt == 18 || fmt == 19 || fmt == 20 || fmt == 22 do throw s!"chains: format {fmt} has no chains; state format 10"
      let .ok chs := cj.getArr? | throw "chains: not a list"
      for h : k in [0:chs.size] do
        let p := s!"chains[{k}]."
        let .ok legs := (← field chs[k] p "legs").getArr? | throw s!"{p}legs: not a list"
        let seg (l : Json) (q : String) : Decode RlmProofs.Link.Seg := do
          let r ← field l q "route"
          let st ← field r s!"{q}route." "start"
          let ci ← nat st s!"{q}route.start." "case"
          let t ← nat st s!"{q}route.start." "task"
          let ls ← natList (← field r s!"{q}route." "streams") s!"{q}route.streams"
          pure ⟨(ci, t), ls, "", ""⟩
        unless legs.size % 2 == 1 do
          throw s!"{p}legs: routes and external legs alternate, starting and ending with a route"
        let first ← seg legs[0]! s!"{p}legs[0]."
        let mut rest : List (Nat × RlmProofs.Link.Seg) := []
        let mut ext : List (String × Nat) := []
        let mut x := 1
        while x < legs.size do
          let q := s!"{p}legs[{x}]."
          let e ← field legs[x]! q "external"
          let from' ← match (← field e s!"{q}external." "from_out").getStr? with
            | .ok v => pure v
            | .error _ => throw s!"{q}external.from_out: not a string"
          let D ← nat e s!"{q}external." "bound"
          let s' ← seg legs[x+1]! s!"{p}legs[{x+1}]."
          rest := rest ++ [(D, s')]
          ext := ext ++ [(from', D)]
          x := x + 2
        chains := chains.push (first, rest, ext, ← nat chs[k] p "bound", ← entryOf chs[k] p)
    -- Format 21 (rlm #230): stream trees. Each is a root stated "proved" and
    -- the streams that carry its chains, all on one case; each member's one
    -- stream is its tree's (`OneJobPerMember`, `Rta/StreamTree.lean`).
    let mut trees : Array ((Nat × Nat) × Array Nat) := #[]
    match j.getObjVal? "trees" with
    | .error _ | .ok .null => pure ()
    | .ok tv =>
      unless fmt == 21 do throw s!"trees: read only in format 21"
      let .ok tl := tv.getArr? | throw "trees: not a list"
      let mut inTree : Array (Nat × Nat) := #[]
      let mut listed : Array Nat := #[]
      for h : i in [0:tl.size] do
        let p := s!"trees[{i}]."
        let r ← field tl[i] p "root"
        let ci ← nat r s!"{p}root." "case"
        let t ← nat r s!"{p}root." "task"
        let some d := cases[ci]? | throw s!"{p}root.case: {ci} is not < {cases.size}"
        unless t < d.size do throw s!"{p}root.task: {t} is not < {d.size}"
        unless d.stated t && !d.stream t do throw s!"{p}root: a tree's root is stated \"proved\""
        match tl[i].getObjVal? "one_message_per_job" with
        | .ok (.bool true) => pure ()
        | _ => throw s!"{p}one_message_per_job: a tree states one_message_per_job: true"
        let .ok sl := (← field tl[i] p "streams").getArr? | throw s!"{p}streams: not a list"
        let mut pending : Array Nat := #[]
        for h : x in [0:sl.size] do
          let k ← match sl[x].getNat? with
            | .ok k => pure k
            | .error _ => throw s!"{p}streams[{x}]: not a natural number"
          let some st := streams[k]? | throw s!"{p}streams[{x}]: {k} is not < {streams.size}"
          if listed.contains k then throw s!"{p}streams[{x}]: stream {k} is in two trees, or twice in one"
          listed := listed.push k
          unless st.consumer.1 == ci && st.producer.1 == ci do
            throw s!"{p}streams[{x}]: stream {k} leaves case {ci}: a tree is on one core"
          pending := pending.push k
        let mut members : Array (Nat × Nat) := #[(ci, t)]
        let mut go := true
        while go do
          let ms := members
          let (now, later) := pending.partition fun k => (streams[k]?).any fun st => ms.contains st.producer
          members := members ++ now.filterMap fun k => (streams[k]?).map (·.consumer)
          pending := later
          go := !now.isEmpty && !later.isEmpty
        if let some k := pending[0]? then
          throw s!"{p}streams: stream {k}'s producer is not the root or a member reached from it (a tree is connected from its root, without cycles)"
        for m in members do
          if inTree.contains m then throw s!"{p}streams: case {m.1} task {m.2} is a member of two trees"
          inTree := inTree.push m
        trees := trees.push ((ci, t), sl.filterMap fun v => v.getNat?.toOption)
    let mut cs5 : Array Case5 := #[]
    for d in cases do
      match d.case5 with
      | some k => cs5 := cs5.push k
      | none => throw "format: a case of a system is format 5"
    -- `system_sound` (`Check/SystemRuns.lean`) is about exactly these:
    -- `views cs5`, `systemRel` and `Case5.answers`.
    -- Format 13 (rlm #206): the streams judged jointly (`Check/SystemJoint.lean`,
    -- `joint_sound_rules`). Where the joint check fails, the system is
    -- answered as format 6, whose answers stay sound (`system_sound`).
    -- Each round of streams is computed once (`holdsTab`, `jointOkTab`); they
    -- answer as `holds` and `jointOk` (`relOf_holdsTab`, `jointOkTab_eq`), and
    -- evaluating those as written takes time exponential in the streams.
    let tab := holdsTab (views cs5) streams
    let est : Nat → Bool := fun s => tab.getD s false
    let joint := (fmt == 13 || fmt == 21) && streamsOk cs5 streams && jointOkTab (views cs5) streams
    let rel := if joint then jointRel (views cs5) streams else relOf (views cs5) streams est
    let mut out := #[]
    if fmt == 13 || fmt == 21 then
      out := out.push (Json.mkObj [("id", id), ("joint", if joint then "holds" else "not_shown")])
    -- Format 21 (rlm #230): the stream trees, by `treeCheck`
    -- (`Check/StreamTreeCheck.lean`), from the system's answers. A task in
    -- no tree is charged with its own answered bound, so one not answered
    -- `bounded` leaves its core's trees not shown. A case's search stops at
    -- its largest claimed `R`.
    let ans : Array (Array (Nat × Answer)) :=
      (List.range cases.size).toArray.map fun c => (cs5[c]?.map (·.answers (rel c))).getD #[]
    let rTau := RlmProofs.Check.treeRTauTab cs5 streams
    let horizon : Nat → Nat := fun c =>
      ((cases[c]?).map fun d => d.claimed.foldl (fun h (_, r) => max h r) 0).getD 0
    -- The trees `MemberWindow`'s construction covers (rlm #230): members on
    -- any level (a burst, a waiting pass and a shared queue included), no
    -- priority-inheriting lock on the case, no task that suspends. A tree outside that is not shown, and is not solved with the
    -- others: its members are charged to them as tasks in no tree, with their
    -- own answers.
    let covered := RlmProofs.Check.treeCovered cs5 streams
    let solved := (List.range trees.size).filter fun i => (trees[i]?).any covered
    -- `treeCheck_system_sound` reads each stream's ends as `streamsOk` checks
    -- them: where they fail, no tree is shown.
    let solvedAns := if fmt == 21 && streamsOk cs5 streams then
        RlmProofs.Check.treeCheck cs5 streams (solved.filterMap (trees[·]?)).toArray rTau horizon treeFuel
      else #[]
    let treeAns : Array (Option (Array ((Nat × Nat) × Nat))) :=
      (List.range trees.size).toArray.map fun i =>
        (solved.idxOf? i).bind fun p => (solvedAns[p]?).join
    -- A member of a tree that holds, with a claim at or above its bound, is
    -- answered `bounded` where its case measures from the actual release:
    -- every job of it ends within `R_m` of its own release
    -- (`treeCheck_system_sound`). A claim from the nominal release, which
    -- may be earlier, keeps its format 13 answer.
    let memberR : Nat × Nat → Option Nat := fun m =>
      treeAns.findSome? fun o => o.bind fun ms => (ms.find? (·.1 == m)).map (·.2)
    for h : c in [0:cases.size] do
      let d := cases[c]
      for (m, a) in ans.getD c #[] do
        let actual := (cs5[c]?).any fun k => k.origin == .actual
        let a' := match memberR (c, m), d.claimed.find? (·.1 == m) with
          | some rm, some (_, r) => if actual && rm ≤ r then Answer.bounded else a
          | _, _ => a
        out := out.push (line d.id m a')
    for h : i in [0:treeAns.size] do
      match treeAns[i] with
      | none => out := out.push (Json.mkObj [("id", id), ("tree", Json.num i), ("holds", false)])
      | some ms =>
        let rT : Nat := ms.foldl (fun h (_, r) => max h r) 0
        out := out.push (Json.mkObj [("id", id), ("tree", Json.num i), ("holds", true),
          ("R", Json.num rT), ("assumed", Json.mkObj [("one_message_per_job", true)])])
        for (mb, r) in ms do
          out := out.push (Json.mkObj [("id", id), ("tree", Json.num i),
            ("member", Json.mkObj [("case", Json.num mb.1), ("task", Json.num mb.2)]),
            ("R", Json.num r)])
    -- What a stream that holds takes on trust: the producer's best case
    -- (where above 0) and the delivery range. Nothing checks them, and one
    -- overstated makes the consumer's jitter too small.
    let held : Nat → Bool := if joint then fun _ => true else est
    for h : k in [0:streams.size] do
      if held k then
        let st := streams[k]
        let assumed :=
          (if st.best > 0 then [("best", Json.num st.best)] else []) ++
            [("dmin", Json.num st.dmin), ("dmax", Json.num st.dmax)]
        out := out.push (Json.mkObj [("id", id), ("stream", Json.num k),
          ("assumed", Json.mkObj assumed)])
    -- Each route: `routeCheck` (`Link/RouteCheck.lean`), sound by
    -- `route_check_sound`. A certified route also takes on trust that each
    -- of its streams loses no message.
    -- With an entry (format 18): `routeEntryCheck`, sound by
    -- `route_entry_sound`, from the entry producer's emit; the entry stream's
    -- no loss is taken on trust as well.
    -- With sampled hops (format 19): `sampledCheck` / `sampledEntryCheck`,
    -- sound by `sampled_route_sound` / `sampled_entry_sound`.
    -- Format 22 (rlm #237): what a certified route with curve hops takes on
    -- trust, beside its streams' and caches' no loss: each curve hop loses no
    -- message and coalesces none (`Takes`), its consumer's stated releases
    -- count the producer's messages (`Keeps.stated`), and the producer's first
    -- job that reads the change sends on the hop (`ChangeSends`). Absent on a
    -- route with no curve hop, so formats 19 and 20 print as before.
    let curveAssumed (hops : List RlmProofs.Link.Hop) : List (String × Json) :=
      let kl := hops.filterMap fun | .curve i => some i | _ => none
      if kl.isEmpty then [] else
        let cv : Nat → Option CurveFacts := fun i => curves[i]?
        let tj (g : Nat × Nat) : Json := Json.mkObj [("case", Json.num g.1), ("task", Json.num g.2)]
        [("lossless_curve", Json.arr (kl.map (fun (i : Nat) => (Json.num i : Json))).toArray),
         ("envelope", Json.arr (kl.filterMap fun i => (cv i).map fun (cf : CurveFacts) =>
            Json.mkObj [("curve", Json.num i), ("consumer", tj cf.consumer),
              ("counts", tj cf.producer)]).toArray),
         ("sends_on_change", Json.arr (kl.filterMap fun i => (cv i).map fun (cf : CurveFacts) =>
            Json.mkObj [("curve", Json.num i), ("producer", tj cf.producer)]).toArray)]
    for h : k in [0:routes.size] do
      let (ci, t, ls, B, en, hs) := routes[k]
      -- With a silence start (format 20): `silenceCheck`, sound by
      -- `silence_route_sound`.
      match silences.find? (·.1 == k) with
      | some (_, (sl, tB, tA, ρ, den, gr)) =>
        let hops := hs.getD (ls.map .rel)
        let cl := hops.filterMap fun | .cache i => some i | _ => none
        let readers := (ci, t) :: cl.filterMap fun c => (caches[c]?).map (·.consumer)
        out := out.push (silenceLine id k sl tB tA ρ den gr ls cl readers tmax (curveAssumed hops)
          (RlmProofs.Link.silenceCheck cs5 streams caches curves tmax sl (ci, t) tB tA ρ den gr hops B))
        continue
      | none => pure ()
      match hs with
      | some hops =>
        let cl := hops.filterMap fun | .cache i => some i | _ => none
        let readers := cl.filterMap fun c => (caches[c]?).map (·.consumer)
        let lsE := match en with | some e => e :: ls | none => ls
        match en with
        | none => out := out.push (sampledLine id k lsE cl readers tmax (curveAssumed hops)
            (RlmProofs.Link.sampledCheck cs5 streams caches curves tmax (ci, t) hops B))
        | some e => out := out.push (sampledEntryLine id k lsE cl readers tmax (curveAssumed hops)
            (RlmProofs.Link.sampledEntryCheck cs5 streams caches curves tmax e (ci, t) hops B))
        continue
      | none => pure ()
      match en with
      | none => out := out.push (routeLine id k ls (RlmProofs.Link.routeCheck cs5 streams (ci, t) ls B))
      | some e =>
        out := out.push (routeEntryLine id k (e :: ls)
          (RlmProofs.Link.routeEntryCheck cs5 streams e (ci, t) ls B))
    -- Each chain: `chainCheck` (`Link/RouteChain.lean`), sound by
    -- `chain_check_sound`. A certified chain takes its streams' no loss and
    -- its external legs on trust.
    -- With an entry (format 18): `chainEntryCheck`, sound by `chain_entry_sound`.
    for h : k in [0:chains.size] do
      let (s0, rest, ext, B, en) := chains[k]
      let ls := s0.ls ++ rest.flatMap (·.2.ls)
      match en with
      | none => out := out.push (chainLine id k ls ext (RlmProofs.Link.chainCheck cs5 streams s0 rest B))
      | some e =>
        out := out.push (chainEntryLine id k (e :: ls) ext
          (RlmProofs.Link.chainEntryCheck cs5 streams e s0 rest B))
    pure (id, out)
  chainLine (id : Json) (k : Nat) (ls : List Nat) (ext : List (String × Nat)) :
      RlmProofs.Link.ChainAnswer → Json
    | .certified tot => Json.mkObj [("id", id), ("chain", Json.num k), ("answer", "certified"),
        ("total", Json.num tot),
        ("assumed", Json.mkObj [
          ("lossless", Json.arr (ls.map (fun (s : Nat) => (Json.num s : Json))).toArray),
          ("legs", Json.arr (ext.map (fun (f, D) =>
            Json.mkObj [("from_out", Json.str f), ("bound", Json.num D)])).toArray)])]
    | .exceeds tot => Json.mkObj [("id", id), ("chain", Json.num k), ("answer", "exceeds"),
        ("total", Json.num tot)]
    | .unknown seg w => Json.mkObj [("id", id), ("chain", Json.num k),
        ("answer", Json.mkObj [("unknown", Json.mkObj [("segment", Json.num seg), ("why", whyJson w)])])]
  /-- Format 9 (rlm #151): one cluster of identical CPUs under global fixed
  priority with dispatch lag `lag` (0 is work conserving), answered by
  `answerGlobal` (`Check/Global.lean`), sound by `answer_global_sound`. The claims hold jointly, so each claim is
  `bounded` only when all are. -/
  checkCluster (j : Json) : Decode (Json × Array Json) := do
    let id ← field j "" "id"
    let fmt ← nat j "" "format"
    -- Format 15 (rlm #151, scope note v1.5) is format 12 plus non-preemptible
    -- sections and FIFO spin locks; both read the interrupt sources.
    let irqFmt := fmt == 12 || fmt == 15 || fmt == 16 || fmt == 17
    -- Format 16 (rlm #151, scope note v1.6) is format 15 plus FIFO
    -- suspension locks with a boosted holder (`Check/GlobalLock.lean`).
    let npFmt := fmt == 15 || fmt == 16 || fmt == 17
    -- Format 17 (rlm #151, scope note v1.7) is format 16 plus
    -- priority-inheritance mutexes (`Check/GlobalPi.lean`).
    let facts ← field j "" "facts"
    let cl ← field facts "facts." "cluster"
    let cpus ← nat cl "facts.cluster." "cpus"
    unless 0 < cpus do throw "facts.cluster.cpus: must be at least 1"
    match (← field cl "facts.cluster." "policy").getStr? with
    | .ok "global_fixed_priority" => pure ()
    | _ => throw "facts.cluster.policy: not \"global_fixed_priority\""
    let .ok ts := (← field facts "facts." "tasks").getArr? | throw "facts.tasks: not a list"
    let n := ts.size
    let mut tasks : Array RlmProofs.Rta.Global.GTask := #[]
    -- Format 15: the cluster's locks, each a FIFO non-preemptive spin lock.
    let mut lockNames : Array String := #[]
    -- Format 16: the suspension locks, in order, with their implementation.
    let mut suspNames : Array String := #[]
    let mut suspImpl : Array Json := #[]
    -- Format 17: the priority-inheritance locks, in order, with their implementation.
    let mut piNames : Array String := #[]
    let mut piImpl : Array Json := #[]
    if npFmt then
      match cl.getObjVal? "locks" with
      | .error _ | .ok .null => pure ()
      | .ok lv =>
        let .ok ls := lv.getArr? | throw "facts.cluster.locks: not a list"
        for h : k in [0:ls.size] do
          let p := s!"facts.cluster.locks[{k}]."
          let name ← match (← field ls[k] p "name").getStr? with
            | .ok v => if v.isEmpty then throw s!"{p}name: empty" else pure v
            | .error _ => throw s!"{p}name: not a string"
          if lockNames.contains name then throw s!"{p}name: {name} is stated twice"
          match (← field ls[k] p "protocol").getStr? with
          | .ok "fifo_spin" => pure ()
          | .ok "fifo_suspend" =>
            unless fmt == 16 || fmt == 17 do
              throw s!"{p}protocol: fifo_suspend is read only in formats 16 and 17"
            let impl ← match (← field ls[k] p "implementation").getStr? with
              | .ok v => if v.isEmpty then throw s!"{p}implementation: empty" else pure v
              | .error _ => throw s!"{p}implementation: not a string"
            suspNames := suspNames.push name
            suspImpl := suspImpl.push (Json.mkObj [("name", Json.str name), ("protocol", "fifo_suspend"),
              ("implementation", Json.str impl)])
          | .ok "pi" =>
            unless fmt == 17 do
              throw s!"{p}protocol: pi is read only in format 17"
            let impl ← match (← field ls[k] p "implementation").getStr? with
              | .ok v => if v.isEmpty then throw s!"{p}implementation: empty" else pure v
              | .error _ => throw s!"{p}implementation: not a string"
            if (impl.toLower.splitOn "k_mutex").length > 1 then
              throw s!"{p}implementation: {impl} is refused; Zephyr's k_mutex is not analysed until its wait-queue order is confirmed from source at the pinned version"
            piNames := piNames.push name
            piImpl := piImpl.push (Json.mkObj [("name", Json.str name), ("protocol", "pi"),
              ("implementation", Json.str impl)])
          | .ok other => throw s!"{p}protocol: {other} is refused; only \"fifo_spin\" (a FIFO non-preemptive spin lock), in formats 16 and 17 \"fifo_suspend\" (a FIFO suspension lock whose holder is boosted), and in format 17 \"pi\" (a priority-inheritance mutex) are analysed. A mutex with no protocol has unbounded priority inversion"
          | .error _ => throw s!"{p}protocol: not a string"
          lockNames := lockNames.push name
    -- Per task, its longest non-preemptive section and its spin-lock
    -- requests `(count, hold)` (format 15).
    let mut blocks : Array Nat := #[]
    -- Format 16: each task's suspension requests `(lock, count, hold)`.
    let mut suspReqs : Array (Nat × Nat × Nat × Nat) := #[]
    -- Format 17: each task's priority-inheritance requests `(lock, count, hold)`.
    let mut piReqs : Array (Nat × Nat × Nat × Nat) := #[]
    if !piNames.isEmpty && !suspNames.isEmpty then
      throw "facts.cluster.locks: a pi lock and a fifo_suspend lock in one cluster are not analysed together"
    if suspNames.size > cpus then
      throw s!"facts.cluster.locks: {suspNames.size} fifo_suspend locks on {cpus} CPUs; more locks than CPUs is not analysed yet"
    for h : m in [0:n] do
      let p := s!"facts.tasks[{m}]."
      let mut cost ← nat ts[m] p "cost"
      let mut blk := 0
      if npFmt then
        blk ← match ts[m].getObjVal? "np" with
          | .error _ | .ok .null => pure 0
          | .ok v => match v.getNat? with
            | .ok d => pure d
            | .error _ => throw s!"{p}np: not a natural number"
        match ts[m].getObjVal? "requests" with
        | .error _ | .ok .null => pure ()
        | .ok rv =>
          let .ok rs := rv.getArr? | throw s!"{p}requests: not a list"
          unless rs.isEmpty do
            unless (← optBool ts[m] p "nests") == some false do
              throw s!"{p}nests: a task with lock requests must state nests: false (a nested request is refused)"
          for h : q in [0:rs.size] do
            let pq := s!"{p}requests[{q}]."
            let lk ← match (← field rs[q] pq "lock").getStr? with
              | .ok v => pure v
              | .error _ => throw s!"{pq}lock: not a string"
            unless lockNames.contains lk do throw s!"{pq}lock: {lk} is not in facts.cluster.locks"
            let count ← nat rs[q] pq "count"
            let hold ← nat rs[q] pq "hold"
            if let some li := suspNames.findIdx? (· == lk) then
              -- A suspension request: its waiting and the holds of less
              -- urgent tasks are charged by `answerLock`; the hold itself
              -- is in the task's cost.
              suspReqs := suspReqs.push (m, li, count, hold)
              continue
            if let some li := piNames.findIdx? (· == lk) then
              -- A priority-inheritance request: `hold` is the holder's service
              -- in one hold, which stays in the task's cost; the waits are
              -- charged by `answerPi`.
              piReqs := piReqs.push (m, li, count, hold)
              continue
            -- Each request spins behind at most `cpus - 1` holders, then
            -- holds; the spin and the hold run non-preemptively.
            cost := cost + count * ((cpus - 1) * hold)
            blk := max blk ((cpus - 1) * hold + hold)
      else if (ts[m].getObjVal? "np").isOk || (ts[m].getObjVal? "requests").isOk
          || (ts[m].getObjVal? "nests").isOk then
        throw s!"{p}np: np, requests and nests are read only in formats 15 to 17"
      blocks := blocks.push blk
      tasks := tasks.push {
        prio := ← nat ts[m] p "level", cost
        period := ← nat ts[m] p "period", jitter := ← nat ts[m] p "jitter" }
    let .ok cs := (← field j "" "claims").getArr? | throw "claims: not a list"
    let mut claims : Array (Nat × Nat) := #[]
    let mut migs : Array (Nat × Nat) := #[]
    for h : k in [0:cs.size] do
      let p := s!"claims[{k}]."
      let t ← nat cs[k] p "task"
      unless t < n do throw s!"{p}task: {t} is not < {n}"
      if claims.any (·.1 == t) then throw s!"{p}task: task {t} already has a claim"
      claims := claims.push (t, ← nat cs[k] p "R")
      -- Format 12, since v0.3.87 (rlm #151, scope note v1.3): how many CPUs
      -- the claimed job can be at home on in its window, less one.
      match cs[k].getObjVal? "migrations" with
      | .error _ | .ok .null => pure ()
      | .ok v => match v.getNat? with
        | .ok M => migs := migs.push (t, M)
        | .error _ => throw s!"{p}migrations: not a natural number"
    -- The dispatch lag Δ (`Rta/GlobalLag.lean`); absent is 0, work
    -- conservation exactly.
    let lag ← match cl.getObjVal? "lag" with
      | .error _ | .ok .null => pure 0
      | .ok v => match v.getNat? with
        | .ok d => pure d
        | .error _ => throw "facts.cluster.lag: not a natural number"
    let f : RlmProofs.Check.Global.GFacts n :=
      { cpus, task := fun m => tasks.getD m.val ⟨0, 0, 0, 0⟩, lag }
    let cf : Fin n → Option Nat := fun m => (claims.find? (·.1 == m.val)).map (·.2)
    -- Format 12 (rlm #151): the cluster's interrupt sources, `cluster.irq`,
    -- answered by `answerIrq` (`Check/GlobalIrq.lean`, `answer_irq_sound`);
    -- with none it answers as format 9 (`answerIrq_nil`).
    let mut srcs : Array RlmProofs.Rta.Global.IrqSrc := #[]
    let mut echo : Array Json := #[]
    let mut affs : Array (List Nat) := #[]
    if irqFmt then
      let .ok is := (← field cl "facts.cluster." "irq").getArr? | throw "facts.cluster.irq: not a list"
      for h : k in [0:is.size] do
        let p := s!"facts.cluster.irq[{k}]."
        let name ← match (← field is[k] p "name").getStr? with
          | .ok s => if s.isEmpty then throw s!"{p}name: empty" else pure s
          | .error _ => throw s!"{p}name: not a string"
        let x : RlmProofs.Rta.Global.IrqSrc :=
          { cost := ← nat is[k] p "cost", period := ← nat is[k] p "period",
            jitter := ← nat is[k] p "jitter", resp := ← nat is[k] p "R" }
        unless 0 < x.period do throw s!"{p}period: must be positive"
        unless x.cost ≤ x.period do throw s!"{p}cost: above the period"
        unless x.cost ≤ x.resp do throw s!"{p}R: below the cost"
        srcs := srcs.push x
        -- The CPUs it can interrupt (since v0.3.87); absent, every CPU.
        let aff ← match is[k].getObjVal? "cpus" with
          | .error _ | .ok .null => pure (List.range cpus)
          | .ok v =>
            let l ← natList v s!"{p}cpus"
            for c in l do
              unless c < cpus do throw s!"{p}cpus: {c} is not < {cpus}"
            pure l
        affs := affs.push aff
        echo := echo.push (Json.mkObj [("name", Json.str name), ("R", Json.num x.resp)])
    -- Stated migration counts take the premise that a running job is not
    -- moved mid-run (`Rta/GlobalIrqBy.lean`); without it they are refused.
    let noMid ← optBool cl "facts.cluster." "no_midrun_migration"
    -- Since v0.3.87 (rlm #151): each move of a job's home maps to a release
    -- or completion in the cluster (`Rta/GlobalIrqMoves.lean`); with
    -- `no_midrun_migration`, the migration count is derived.
    let movesOn ← optBool cl "facts.cluster." "moves_on_events"
    if movesOn == some true && noMid != some true then
      throw "facts.cluster.moves_on_events: needs no_midrun_migration: true"
    if movesOn.isSome && !irqFmt then
      throw "facts.cluster.moves_on_events: read only in format 12"
    let der : Bool := noMid == some true && movesOn == some true
    unless migs.isEmpty do
      unless irqFmt do throw "claims: migrations is read only in formats 12 and 15"
      unless noMid == some true do
        throw "facts.cluster.no_midrun_migration: a claim states migrations, so it must be true"
    let srcL := srcs.toList
    let aff : Fin srcL.length → List (Fin f.cpus) := fun s =>
      (affs.getD s.val []).filterMap fun c => if h : c < cpus then some ⟨c, h⟩ else none
    let mig : Fin n → Option Nat := fun m => (migs.find? (·.1 == m.val)).map (·.2)
    -- Format 15: hold stretches are anchors unless the cluster states that a
    -- held job resumes on its CPU unless an event moves it.
    let resumes ← optBool cl "facts.cluster." "hold_resumes_on_event"
    if resumes.isSome && !npFmt then
      throw "facts.cluster.hold_resumes_on_event: read only in formats 15 to 17"
    if resumes == some true && !suspNames.isEmpty then
      throw "facts.cluster.hold_resumes_on_event: refused with a fifo_suspend lock; a job resuming from a lock wait or a boost block resumes at no event"
    if resumes == some true && !piNames.isEmpty then
      throw "facts.cluster.hold_resumes_on_event: refused with a pi lock; a job granted a lock resumes at no event"
    if resumes == some true && noMid != some true then
      throw "facts.cluster.hold_resumes_on_event: needs no_midrun_migration: true"
    let holds : Bool := resumes != some true
    -- B_k: the longest non-preemptive stretch of a less urgent task.
    let Bn : Nat → Nat := fun k =>
      (List.range n).foldl (fun acc i =>
        if (tasks.getD k ⟨0, 0, 0, 0⟩).prio < (tasks.getD i ⟨0, 0, 0, 0⟩).prio
        then max acc (blocks.getD i 0) else acc) 0
    let B : Fin n → Nat := fun k => Bn k.val
    -- Format 16: per suspension lock, its wall-clock hold bound: its longest
    -- hold plus the cluster's longest non-preemptive stretch.
    let maxBlk := blocks.foldl max 0
    let nl := suspNames.size
    let Lw : Nat → Nat := fun l =>
      suspReqs.foldl (fun acc (_, li, _, hold) => if li == l then max acc hold else acc) 0 + maxBlk
    let nreq : Fin n → Nat → Nat := fun k l =>
      suspReqs.foldl (fun acc (t, li, c, _) => if t == k.val && li == l then acc + c else acc) 0
    -- Format 17: per task and pi lock, its request count and its longest
    -- stated service in one hold.
    let nlPi := piNames.size
    let nreqPi : Fin n → Nat → Nat := fun k l =>
      piReqs.foldl (fun acc (t, li, c, _) => if t == k.val && li == l then acc + c else acc) 0
    let csPi : Fin n → Nat → Nat := fun k l =>
      piReqs.foldl (fun acc (t, li, _, hold) => if t == k.val && li == l then max acc hold else acc) 0
    let ans0 :=
      if fmt == 17 && nlPi > 0 then
        RlmProofs.Check.Global.answerPi f srcL aff mig der B nlPi nreqPi csPi cf
      else if fmt == 16 || fmt == 17 then RlmProofs.Check.Global.answerLock f srcL aff mig der B nl nreq Lw cf
      else if fmt == 15 then RlmProofs.Check.Global.answerNp f srcL aff mig der holds B cf
      else RlmProofs.Check.Global.answerIrqMoves f srcL aff mig der cf
    let (a, irqAt) : RlmProofs.Check.Global.GlobalAnswer n × Option Nat :=
      match ans0 with
      | .answer a => (a, none)
      | .irq_exceeds c => (.bounded, some c.val)
    let ans (k : Nat) : Json := match irqAt with
      | some c =>
        if c == k then (if npFmt then "held_exceeds" else "irq_exceeds")
        else Json.mkObj [("joint", Json.num c)]
      | none => match a with
      | .bounded => "bounded"
      | .no_cpus => Json.mkObj [("unknown", "no_cpus")]
      | .unclaimed above c =>
        if c.val == k then Json.mkObj [("unclaimed", Json.num above.val)]
        else Json.mkObj [("joint", Json.num c.val)]
      | .not_shown c =>
        if c.val == k then "not_shown" else Json.mkObj [("joint", Json.num c.val)]
      | .lag_exceeds c =>
        if c.val == k then "lag_exceeds" else Json.mkObj [("joint", Json.num c.val)]
    pure (id, claims.map fun (k, _) =>
      if irqFmt && irqAt.isNone && (match a with | .bounded => true | _ => false) then
        Json.mkObj [("id", id), ("task", Json.num k), ("answer", ans k),
          ("assumed", Json.mkObj ([("irq", Json.arr echo)] ++
            (match migs.find? (·.1 == k) with
            | some (_, M) => [("no_midrun_migration", Json.bool true), ("migrations", Json.num M)]
            | none => []) ++
            (if der then [("no_midrun_migration", Json.bool true), ("moves_on_events", Json.bool true)]
             else []) ++
            (if npFmt then
              [("locks", Json.arr (((lockNames.filter fun l => !suspNames.contains l && !piNames.contains l).map fun l =>
                  Json.mkObj [("name", Json.str l), ("protocol", "fifo_spin")]) ++ suspImpl ++ piImpl)),
               ("np_block", Json.num (Bn k))] ++
              (if resumes == some true then [("hold_resumes_on_event", Json.bool true)] else [])
             else [])))]
      else Json.mkObj [("id", id), ("task", Json.num k), ("answer", ans k)])
  /-- Format 11 (rlm #172): a pool of workers sharing one ready set on a set
  of CPUs, bounded by its serialised core. Answered by `Rta.Pool.poolCheck`,
  sound by `poolCheck_sound` (`Rta/PoolSporadic.lean`), under the stated
  dispatch rule, the five platform premises and the stated stream releases
  and equal-priority response bounds, all echoed under `assumed`. -/
  poolParse (j : Json) : Decode PoolParsed := do
    let id ← field j "" "id"
    let facts ← field j "" "facts"
    let pl ← field facts "facts." "pool"
    let pp := "facts.pool."
    let str (o : Json) (p k : String) : Decode String := do
      match (← field o p k).getStr? with
      | .ok s => if s.isEmpty then throw s!"{p}{k}: empty" else pure s
      | .error _ => throw s!"{p}{k}: not a string"
    let _ ← str pl pp "thread"
    let set ← natList (← field pl pp "set") s!"{pp}set"
    if set.isEmpty then throw s!"{pp}set: empty"
    let wake ← nat pl pp "wake"
    let handoff ← nat pl pp "handoff"
    let dispatch ← str pl pp "dispatch"
    let pin ← field pl pp "pinned_by"
    let mut pinOut : List (String × Json) := []
    for k in ["executor", "version", "distro", "test"] do
      pinOut := pinOut ++ [(k, Json.str (← str pin s!"{pp}pinned_by." k))]
    -- The five platform premises, each stated or broken.
    let flags : List (String × Bool) :=
      [("fifo", true), ("set_fixed", true), ("throttling", false), ("confined", true), ("suspends", false)]
    let mut broken : Option String := none
    for (k, want) in flags do
      let v ← optBool pl pp k
      if broken.isNone && v != some want then broken := some k
    -- Releases: "proved", "stream" (with "from"), or "unproved"/absent.
    let rel (o : Json) (p : String) : Decode (Bool × Option String) := do
      match o.getObjVal? "releases" with
      | .error _ | .ok .null => pure (false, none)
      | .ok v => match v.getStr? with
        | .ok "proved" => pure (true, none)
        | .ok "unproved" => pure (false, none)
        | .ok "stream" => pure (true, some (← str o p "from"))
        | _ => throw s!"{p}releases: not \"proved\", \"stream\" or \"unproved\""
    let burst (o : Json) (p : String) : Decode Nat := do
      match o.getObjVal? "burst" with
      | .error _ | .ok .null => pure 1
      | .ok v => match v.getNat? with
        | .ok b => if b == 0 then throw s!"{p}burst: must be at least 1" else pure b
        | .error _ => throw s!"{p}burst: not a natural number"
    let .ok js := (← field facts "facts." "jobs").getArr? | throw "facts.jobs: not a list"
    if js.isEmpty then throw "facts.jobs: empty"
    let mut jobs : Array RlmProofs.Rta.Pool.JobFact := #[]
    let mut names : Array String := #[]
    let mut unproved := false
    let mut streams : Array Json := #[]
    for h : k in [0:js.size] do
      let p := s!"facts.jobs[{k}]."
      let o := js[k]
      let name ← str o p "task"
      let x : RlmProofs.Rta.Pool.JobFact :=
        { cost := ← nat o p "cost", period := ← nat o p "period", jitter := ← nat o p "jitter",
          burst := ← burst o p }
      unless 0 < x.period do throw s!"{p}period: must be positive"
      let (ok, src) ← rel o p
      if !ok then unproved := true
      if let some s := src then
        streams := streams.push (Json.mkObj [("task", Json.str name), ("from", Json.str s)])
      jobs := jobs.push x
      names := names.push name
    let .ok as := (← field facts "facts." "above").getArr? | throw "facts.above: not a list"
    let mut above : Array RlmProofs.Rta.Pool.AboveFact := #[]
    let mut equal : Array RlmProofs.Rta.Pool.EqualFact := #[]
    let mut bounds : Array Json := #[]
    for h : k in [0:as.size] do
      let p := s!"facts.above[{k}]."
      let o := as[k]
      let name ← str o p "name"
      let cpu ← nat o p "cpu"
      unless set.contains cpu do throw s!"{p}cpu: {cpu} is not in facts.pool.set"
      let cost ← nat o p "cost"
      let period ← nat o p "period"
      let jitter ← nat o p "jitter"
      unless 0 < period do throw s!"{p}period: must be positive"
      let b ← burst o p
      let (ok, src) ← rel o p
      if !ok then unproved := true
      if let some s := src then
        streams := streams.push (Json.mkObj [("task", Json.str name), ("from", Json.str s)])
      match ← str o p "priority" with
      | "above" => above := above.push { cpu, cost, period, jitter, burst := b }
      | "equal" =>
        let resp ← nat o p "R"
        unless cost ≤ resp do throw s!"{p}R: below the cost"
        unless cost ≤ period do throw s!"{p}cost: above the period"
        unless b == 1 do throw s!"{p}burst: an equal-priority load takes no burst"
        equal := equal.push { cpu, cost, period, jitter, resp }
        bounds := bounds.push (Json.mkObj [("name", Json.str name), ("R", Json.num resp)])
      | _ => throw s!"{p}priority: not \"above\" or \"equal\""
    let R ← nat (← field j "" "claim") "claim." "R"
    let f : RlmProofs.Rta.Pool.PoolFacts :=
      { wake, handoff, jobs := jobs.toList, above := above.toList, equal := equal.toList }
    let assumed := Json.mkObj [("dispatch", Json.str dispatch), ("pinned_by", Json.mkObj pinOut),
      ("wake", Json.num wake), ("handoff", Json.num handoff),
      ("premises", Json.mkObj (flags.map fun (k, v) => (k, Json.bool v))),
      ("above_bounds", Json.arr bounds), ("streams", Json.arr streams)]
    let unknown : Option Json :=
      if dispatch != "work-conserving" then some (Json.mkObj [("unknown", "dispatch")])
      else if let some k := broken then some (Json.mkObj [("unknown", Json.str k)])
      else if unproved then some (Json.mkObj [("unknown", Json.mkObj [("unanalysable", "releases")])])
      else none
    pure { id, f, R, set, names, jitters := jobs.map (·.jitter), unknown, assumed }
  checkPool (j : Json) : Decode (Json × Array Json) := do
    let pp ← poolParse j
    let id := pp.id
    let lineOf (k : Nat) (a : Json) (extra : List (String × Json)) : Json :=
      Json.mkObj ([("id", id), ("job", Json.num k), ("task", Json.str (pp.names.getD k "")),
        ("answer", a)] ++ extra)
    let all (a : Json) : Array Json := (Array.range pp.names.size).map fun k => lineOf k a []
    if let some u := pp.unknown then return (id, all u)
    if RlmProofs.Rta.Pool.poolCheck pp.f pp.R then
      return (id, (Array.range pp.names.size).map fun k =>
        lineOf k "bounded" [("R", Json.num pp.R),
          ("from_nominal", Json.num (pp.R + pp.jitters.getD k 0)), ("assumed", pp.assumed)])
    return (id, all "not_shown")
  /-- Format 14 (rlm #208): a core on CPU `cpu` of a pool's set, below the
  pool. The core is a format-5 case answered with `answer` on
  `CoreFacts.withTop` at level 0, the pool charged as its carry-in work
  callback by callback (`Rta.Pool.carryWithin`, at the pool's format-11
  bound `R`: Bertogna and Cirinei's `within` for a callback with burst 1, its
  demand otherwise); sound by `pool_below_bounded_within`. Level 0 is the pool's: every task, threshold and
  lock ceiling of the core is at level 1 or below. -/
  checkBelow (j : Json) : Decode (Json × Array Json) := do
    let id ← field j "" "id"
    let cpu ← nat j "" "cpu"
    let pp ← poolParse (← field j "" "pool")
    unless pp.set.contains cpu do throw s!"cpu: {cpu} is not in pool.facts.pool.set"
    let d ← match decode (← field j "" "core") false with
      | .ok d => pure d
      | .error e => throw s!"core.{e}"
    let some k := d.case5 | throw "core.format: the core is a format-5 case"
    for h : m in [0:k.n] do
      let t := k.f.task ⟨m, h.2.1⟩
      unless 1 ≤ t.level do throw s!"core.facts.tasks[{m}].level: level 0 is the pool's"
      unless 1 ≤ t.threshold do throw s!"core.facts.tasks[{m}].threshold: level 0 is the pool's"
    for L in k.f.lockFacts do
      unless 1 ≤ L.ceiling do throw "core.facts.lock_facts: a ceiling at level 0 is the pool's"
    let lineOf (m : Nat) (a : Json) (extra : List (String × Json)) : Json :=
      Json.mkObj ([("id", id), ("task", Json.num m), ("answer", a)] ++ extra)
    if let some u := pp.unknown then
      return (id, k.claims.map fun x => lineOf x.1.val (Json.mkObj [("pool", u)]) [])
    if !(RlmProofs.Rta.Pool.poolCheck pp.f pp.R) then
      return (id, k.claims.map fun x => lineOf x.1.val (Json.mkObj [("pool", "not_shown")]) [])
    if hok : pp.f.ok = true then
      -- The core with the pool on top as task `n`, answered as format 5
      -- (`Case5.answers`): sound by `pool_below_task_tail`,
      -- `pool_below_task_tail_all`, `pool_below_callback` and
      -- `pool_below_callback_all` (`Check/PoolBelowAll.lean`) on the curve
      -- `withinCurve`.
      let k' : Case5 := {
        n := k.n + 1
        f := k.f.withTop 0 (RlmProofs.Rta.Pool.withinCurve pp.f hok pp.R cpu)
        tc := k.tc.map liftTail
        tl := k.tl.map fun t => ⟨t.lock, t.hold, t.handoff⟩
        all := k.all, toCallback := k.toCallback, origin := k.origin
        claims := k.claims.map fun (i, R, w) => (i.castSucc, R, w)
        stated := fun m => m == k.n || k.stated m }
      let assumed := Json.mkObj [("cpu", Json.num cpu), ("pool_R", Json.num pp.R), ("pool", pp.assumed)]
      return (id, (k'.answers k'.stated).map fun (m, a) =>
        match a with
        | .bounded => lineOf m (answerJson a) [("assumed", assumed)]
        | _ => lineOf m (answerJson a) [])
    else
      return (id, k.claims.map fun x => lineOf x.1.val (Json.mkObj [("pool", "not_shown")]) [])
  taskJson (g : Nat × Nat) : Json := Json.mkObj [("case", Json.num g.1), ("task", Json.num g.2)]
  whyJson : RlmProofs.Link.RouteWhy → Json
    | .notBounded g => Json.mkObj [("not_bounded", taskJson g)]
    | .noStream s => Json.mkObj [("no_stream", Json.num s)]
    | .notFrom s g => Json.mkObj [("not_from", Json.mkObj [("stream", Json.num s), ("task", taskJson g)])]
    | .notHeld s => Json.mkObj [("not_held", Json.num s)]
  entryWhyJson : RlmProofs.Link.EntryWhy → Json
    | .noStream e => Json.mkObj [("entry", Json.mkObj [("no_stream", Json.num e)])]
    | .notInto e g => Json.mkObj [("entry", Json.mkObj [("not_into",
        Json.mkObj [("stream", Json.num e), ("task", taskJson g)])])]
    | .notHeld e => Json.mkObj [("entry", Json.mkObj [("not_held", Json.num e)])]
    | .route w => whyJson w
  routeEntryLine (id : Json) (k : Nat) (ls : List Nat) : RlmProofs.Link.EntryAnswer → Json
    | .certified tot => routeLine id k ls (.certified tot)
    | .exceeds tot => routeLine id k ls (.exceeds tot)
    | .unknown w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", entryWhyJson w)])]
  chainEntryLine (id : Json) (k : Nat) (ls : List Nat) (ext : List (String × Nat)) :
      RlmProofs.Link.ChainEntryAnswer → Json
    | .certified tot => chainLine id k ls ext (.certified tot)
    | .exceeds tot => chainLine id k ls ext (.exceeds tot)
    | .unknownEntry w => Json.mkObj [("id", id), ("chain", Json.num k),
        ("answer", Json.mkObj [("unknown", entryWhyJson w)])]
    | .unknown seg w => chainLine id k ls ext (.unknown seg w)
  sampledWhyJson : RlmProofs.Link.SampledWhy → Json
    | .notBounded g => Json.mkObj [("not_bounded", taskJson g)]
    | .noStream s => Json.mkObj [("no_stream", Json.num s)]
    | .notFrom s g => Json.mkObj [("not_from", Json.mkObj [("stream", Json.num s), ("task", taskJson g)])]
    | .notHeld s => Json.mkObj [("not_held", Json.num s)]
    | .noCache c => Json.mkObj [("no_cache", Json.num c)]
    | .cacheNotFrom c g => Json.mkObj [("cache_not_from", Json.mkObj [("cache", Json.num c), ("task", taskJson g)])]
    | .notTimer g => Json.mkObj [("not_timer", taskJson g)]
    | .outOfOrder c => Json.mkObj [("out_of_order", Json.num c)]
    | .noCurve k => Json.mkObj [("no_curve", Json.num k)]
    | .curveNotFrom k g => Json.mkObj [("curve_not_from", Json.mkObj [("curve", Json.num k), ("task", taskJson g)])]
    | .notStated g => Json.mkObj [("not_stated", taskJson g)]
    | .cacheAfterCurve k => Json.mkObj [("cache_after_curve", Json.num k)]
  sampledAssumed (ls cl : List Nat) (readers : List (Nat × Nat)) (tmax : RlmProofs.Link.STask → Option Nat)
      (cx : List (String × Json)) : Json :=
    Json.mkObj <| [
      ("lossless", Json.arr (ls.map (fun (s : Nat) => (Json.num s : Json))).toArray),
      ("lossless_cache", Json.arr (cl.map (fun (s : Nat) => (Json.num s : Json))).toArray),
      ("timers", Json.arr (readers.map fun g => Json.mkObj [("case", Json.num g.1), ("task", Json.num g.2),
        ("max_gap", Json.num ((tmax g).getD 0))]).toArray),
      ("tie", "arrival_before_read")] ++ cx
  sampledLine (id : Json) (k : Nat) (ls cl : List Nat) (readers : List (Nat × Nat))
      (tmax : RlmProofs.Link.STask → Option Nat) (cx : List (String × Json)) :
      RlmProofs.Link.SampledAnswer → Json
    | .certified tot => Json.mkObj [("id", id), ("route", Json.num k), ("answer", "certified"),
        ("total", Json.num tot), ("assumed", sampledAssumed ls cl readers tmax cx)]
    | .exceeds tot => Json.mkObj [("id", id), ("route", Json.num k), ("answer", "exceeds"),
        ("total", Json.num tot)]
    | .unknown w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", sampledWhyJson w)])]
  sampledEntryLine (id : Json) (k : Nat) (ls cl : List Nat) (readers : List (Nat × Nat))
      (tmax : RlmProofs.Link.STask → Option Nat) (cx : List (String × Json)) :
      RlmProofs.Link.SampledEntryAnswer → Json
    | .certified tot => sampledLine id k ls cl readers tmax cx (.certified tot)
    | .exceeds tot => sampledLine id k ls cl readers tmax cx (.exceeds tot)
    | .unknownEntry w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", entryWhyJson w)])]
    | .unknown w => sampledLine id k ls cl readers tmax cx (.unknown w)
  silenceWhyJson : RlmProofs.Link.SilenceWhy → Json
    | .noStream s => Json.mkObj [("no_stream", Json.num s)]
    | .notBounded g => Json.mkObj [("not_bounded", taskJson g)]
    | .notTimer g => Json.mkObj [("not_timer", taskJson g)]
    | .badClock => "bad_clock"
  silenceLine (id : Json) (k sl tB tA ρ den gr : Nat) (ls cl : List Nat) (readers : List (Nat × Nat))
      (tmax : RlmProofs.Link.STask → Option Nat) (cx : List (String × Json)) :
      RlmProofs.Link.SilenceAnswer → Json
    | .certified tot =>
      let base := match sampledAssumed ls cl readers tmax cx with
        | .obj kvs => kvs.toArray.toList
        | _ => []
      Json.mkObj [("id", id), ("route", Json.num k), ("answer", "certified"), ("total", Json.num tot),
        ("assumed", Json.mkObj (base ++ [
          ("silence", Json.mkObj [("stream", Json.num sl), ("timeout", Json.num tB),
            ("allowance", Json.num tA)]),
          ("clock", Json.mkObj [("drift", Json.num ρ), ("per", Json.num den),
            ("granularity", Json.num gr)])]))]
    | .exceeds tot => Json.mkObj [("id", id), ("route", Json.num k), ("answer", "exceeds"),
        ("total", Json.num tot)]
    | .unknownSilence w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", Json.mkObj [("silence", silenceWhyJson w)])])]
    | .unknown w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", sampledWhyJson w)])]
  routeLine (id : Json) (k : Nat) (ls : List Nat) : RlmProofs.Link.RouteAnswer → Json
    | .certified tot => Json.mkObj [("id", id), ("route", Json.num k), ("answer", "certified"),
        ("total", Json.num tot),
        ("assumed", Json.mkObj [("lossless", Json.arr (ls.map (fun (s : Nat) => (Json.num s : Json))).toArray)])]
    | .exceeds tot => Json.mkObj [("id", id), ("route", Json.num k), ("answer", "exceeds"),
        ("total", Json.num tot)]
    | .unknown w => Json.mkObj [("id", id), ("route", Json.num k),
        ("answer", Json.mkObj [("unknown", whyJson w)])]

end RtaCheck

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut failed := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    match RtaCheck.check line with
    | .ok (_, out) => for o in out do stdout.putStrLn o.compress
    | .error e =>
      failed := true
      let id := match Lean.Json.parse line >>= (·.getObjVal? "id") with
        | .ok v => v
        | .error _ => Lean.Json.null
      stdout.putStrLn (Lean.Json.mkObj [("id", id), ("error", Lean.Json.str e)]).compress
  pure (if failed then 1 else 0)
