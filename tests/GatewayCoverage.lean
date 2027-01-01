import Composition.BitVM.Machine.Proofs

/-! Short-circuit traces of the ordinary Gateway programs. The first output line
reconstructs the ordinary subtable for comparison with GatewayTable.lean. -/
open Composition.BitVM Composition.BitVM.Machine

private abbrev Storage := State Nat Nat Nat
private abbrev CallArgs := Args Nat Nat Nat

private def world (denied : Option Nat) : World Nat Nat where
  digest b := ((b.drop 4).headD 0).toNat
  parse _ := none
  owner _ := some 0
  accepted tx := denied ≠ some tx
  zero := 0
  unused := 0

private instance (d : Option Nat) : DecidablePred (world d).accepted :=
  fun tx => inferInstanceAs (Decidable (d ≠ some tx))

private def state (w : WithdrawStatus) (p : PeginStatus) : Storage where
  pegin _ := ⟨p, 1⟩
  graph g := ⟨fun key => if g = 1 then 0 else match key with
    | .peginTxid => 1 | .kickoffTxid => 2 | _ => 3, fun _ => []⟩
  withdraw _ := ⟨w, 1, 0⟩
  log := []

private def args (graph : Nat) (tx : UInt8) (instanceId := 0) : CallArgs :=
  ⟨instanceId, graph, (state .none .none).graph 0,
   ⟨⟨Vector.replicate 4 0, [tx], []⟩, Vector.replicate 4 0⟩⟩

private def withdrawals : List WithdrawStatus :=
  [.none, .processing, .initialized, .canceled, .complete, .disproved]

private def pegins : List PeginStatus :=
  [.none, .pending, .withdrawable, .processing, .locked, .claimed, .discarded]

private def entries : List (Entry × CallArgs) :=
  [(.postPeginRequest, args 0 0), (.answerPeginRequest, args 0 0), (.postPeginData, args 0 1),
   (.postGraphData, args 1 0), (.initWithdraw, args 0 0), (.committeeCancelWithdraw, args 0 0),
   (.proceedWithdraw, args 0 2), (.unlockOperatorStake, args 0 0)]

private def entryName : Entry → String
  | .postPeginRequest => "postPeginRequest"
  | .answerPeginRequest => "answerPeginRequest"
  | .postPeginData => "postPeginData"
  | .postGraphData => "postGraphData"
  | .initWithdraw => "initWithdraw"
  | .committeeCancelWithdraw => "committeeCancelWithdraw"
  | .proceedWithdraw => "proceedWithdraw"
  | .unlockOperatorStake => "unlockOperatorStake"

private def guardName : Op → Option String
  | .peginIs .. => some "peginIs"
  | .withdrawIn .. => some "withdrawIn"
  | .instanceParsed => some "instanceParsed"
  | .graphUnposted => some "graphUnposted"
  | .graphOnPegin => some "graphOnPegin"
  | .graphBound .pegin => some "graphBound.pegin"
  | .graphBound .withdrawal => some "graphBound.withdrawal"
  | .txidIs .kickoffTxid => some "txidIs.kickoffTxid"
  | .txidIs _ => some "txidIs.other"
  | .verified => some "verified"
  | .setPegin .. | .setWithdraw .. | .setPeginTxid | .setGraph | .setInstance
  | .setWithdrawTxid | .mint | .escrow | .refund | .burn => none

/-- The index counts writes too. A guard following a skipped operation never receives a hit. -/
private structure Guard where
  entry : String
  index : Nat
  label : String
  deriving BEq

private def site (e : Entry) (i : Nat) (op : Op) : Option Guard :=
  (guardName op).map fun label => ⟨entryName e, i, label⟩

private def sites (e : Entry) : List Guard :=
  (program e).zipIdx.filterMap fun (op, i) => site e i op

private abbrev Hits := List (Guard × Bool)

/-- Use the extracted guard and transition semantics at the current state.
A rejected call has no committed successor. -/
private def trace (e : Entry) (a : CallArgs) (d : Option Nat) :
    List Op → Nat → Storage → Hits × Option Storage
  | [], _, s => ([], some s)
  | op :: ops, i, s =>
    let ok := decide (op.allow (world d) a s)
    let hit := (site e i op).toList.map fun g => (g, ok)
    if ok then
      let (rest, out) := trace e a d ops (i + 1) (op.apply (world d) a s)
      (hit ++ rest, out)
    else (hit, none)

private inductive Origin (d : Option Nat) (s : Storage) where
  | calls (witness : Reachable (world d) s)
  | synthetic

private structure Example where
  e : Entry
  index : Nat
  a : CallArgs
  s : Storage
  denied : Option Nat
  origin : Origin denied s

/-- Each prefix consists of successful extracted calls in the same world.
The subtype retains a reachability witness for the pre-state. -/
private def prepare (d : Option Nat) (calls : List (Entry × CallArgs)) :
    IO { s : Storage // Reachable (world d) s } := do
  let mut cur : { s : Storage // Reachable (world d) s } := ⟨initial (world d), .start⟩
  for (e, a) in calls do
    if h : allowed (world d) a (program e) cur.val then
      cur := ⟨after (world d) a (program e) cur.val, .step cur.property
        (.entry e a ((exec_iff a (program e) cur.val).mpr ⟨h, rfl⟩))⟩
    else throw <| IO.userError s!"setup failed at {entryName e}"
  return cur

private def missing : IO (List Example) := do
  let request : List (Entry × CallArgs) :=
    [(.postPeginRequest, args 0 0), (.answerPeginRequest, args 0 0)]
  let openGraph := request ++ [(.postPeginData, args 0 1), (.postGraphData, args 0 0)]
  let initGraph := openGraph ++ [(.initWithdraw, args 0 0)]
  let different ← prepare none [(.postPeginRequest, args 0 0 1)]
  let pending ← prepare (some 1) request
  let ready ← prepare none openGraph
  let active ← prepare none initGraph
  let noHeader ← prepare (some 2) initGraph
  let data := (args 1 0).data
  let other := { args 1 0 with data := { data with
    field := fun key => match key with | .peginTxid => 2 | _ => data.field key } }
  -- Only this case supplies an inconsistent withdrawal reference.
  let synthetic := active.val.setWithdraw 0 { active.val.withdraw 0 with txid := 0 }
  return [
    ⟨.postPeginData, 1, args 0 1 1, different.val, none, .calls different.property⟩,
    ⟨.postPeginData, 2, args 0 1, pending.val, some 1, .calls pending.property⟩,
    ⟨.postGraphData, 0, args 0 0, ready.val, none, .calls ready.property⟩,
    ⟨.postGraphData, 1, other, ready.val, none, .calls ready.property⟩,
    ⟨.initWithdraw, 2, args 1 0, ready.val, none, .calls ready.property⟩,
    ⟨.proceedWithdraw, 1, args 0 2, synthetic, none, .synthetic⟩,
    ⟨.proceedWithdraw, 2, args 0 3, active.val, none, .calls active.property⟩,
    ⟨.proceedWithdraw, 3, args 0 2, noHeader.val, some 2, .calls noHeader.property⟩]

private def targeted (c : Example) : IO Hits := do
  let (hits, out) := trace c.e c.a c.denied (program c.e) 0 c.s
  let guards := sites c.e
  let some target := guards.find? (·.index == c.index)
    | throw <| IO.userError "missing target guard"
  let prior := (guards.takeWhile (·.index < c.index)).map fun g => (g, true)
  -- Machine.exec_iff makes failed allowed sufficient to exclude every successful write set.
  unless hits == prior ++ [(target, false)] && out.isNone &&
      !decide (allowed (world c.denied) c.a (program c.e) c.s) do
    throw <| IO.userError s!"unexpected trace at {target.entry}[{target.index}]"
  return hits

private def count (hits : Hits) (g : Guard) (pass : Bool) : Nat :=
  hits.countP (· == (g, pass))

def main : IO Unit := do
  let mut base : Hits := []
  let mut table := ""
  for (e, a) in entries do
    for w in withdrawals do
      for p in pegins do
        let s := state w p
        let (hits, out) := trace e a none (program e) 0 s
        unless out.isSome == decide (allowed (world none) a (program e) s) do
          throw <| IO.userError "trace differs from Machine.allowed"
        let final := out.getD s
        let w' := withdrawals.idxOf (final.withdraw a.graph).status
        let p' := pegins.idxOf (final.pegin 0).status
        table := table ++ s!"0{out.isSome.toNat}0{w'}0{p'}"
        base := hits ++ base
  IO.println table
  let cases ← missing
  let added := (← cases.mapM targeted).flatten
  let guards := entries.flatMap fun (e, _) => sites e
  let mut covered := 0
  IO.println "entry\top\tguard\tpass\tfail\taddedPass\taddedFail\trejectionSetup"
  for g in guards do
    let yes := count base g true
    let no := count base g false
    let extra := count added g false
    unless yes > 0 && extra == (if no == 0 then 1 else 0) do
      throw <| IO.userError s!"missing or redundant outcome at {g.entry}[{g.index}]"
    covered := covered + 1 + (if no > 0 then 1 else 0)
    let setup := match cases.find? (fun c => entryName c.e == g.entry && c.index == g.index) with
      | none => "-"
      | some c => match c.origin with | .calls _ => "calls" | .synthetic => "synthetic"
    IO.println s!"{g.entry}\t{g.index}\t{g.label}\t{yes}\t{no}\t{count added g true}\t{extra}\t{setup}"
  unless guards.length == 15 && covered == 22 && cases.length == 8 do
    throw <| IO.userError "unexpected Gateway guard inventory"
