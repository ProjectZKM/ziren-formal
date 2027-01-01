import Composition.BitVM.Machine.Proofs
import Lean.Data.Json

/-! Finite observations for two ordinary Gateway programs. Each pair shares the
same arguments, initial state and interpretation of external predicates. -/
namespace Composition.BitVM.SemanticDiff

open Machine
open Lean (Json toJson)

private def entries : List (String × Entry) := [
  ("postPeginRequest", .postPeginRequest), ("answerPeginRequest", .answerPeginRequest),
  ("postPeginData", .postPeginData), ("postGraphData", .postGraphData),
  ("initWithdraw", .initWithdraw), ("committeeCancelWithdraw", .committeeCancelWithdraw),
  ("proceedWithdraw", .proceedWithdraw), ("unlockOperatorStake", .unlockOperatorStake)]

private def pegins : List PeginStatus :=
  [.none, .pending, .withdrawable, .processing, .locked, .claimed, .discarded]

private def withdrawals : List WithdrawStatus :=
  [.none, .processing, .initialized, .canceled, .complete, .disproved]

private structure Fixture where
  name : String
  owner : Option Nat := some 1
  included : Bool := true
  stored : Nat := 1
  graphPeg : Nat := 11
  postedPeg : Nat := 11
  withdrawalPeg : Nat := 11
  rawTx : UInt8 := 22

private def fixtures : List Fixture := [
  { name := "matching" },
  { name := "unverified", included := false },
  { name := "unknownOwner", owner := none },
  { name := "otherOwner", owner := some 2 },
  { name := "otherKickoff", rawTx := 23 },
  { name := "otherInstance", stored := 2 },
  { name := "unposted", graphPeg := 0 },
  { name := "unpostedOtherInstance", graphPeg := 0, stored := 2 },
  { name := "unpostedWrongData", graphPeg := 0, postedPeg := 44 },
  { name := "otherGraphPeg", graphPeg := 44 },
  { name := "otherWithdrawalPeg", withdrawalPeg := 44 },
  { name := "otherGraphAndWithdrawalPeg", graphPeg := 44, withdrawalPeg := 44 }]

private def world (f : Fixture) : World Nat Nat where
  digest b := ((b.drop 4).headD 0).toNat
  parse _ := none
  owner _ := f.owner
  accepted _ := f.included = true
  zero := 0
  unused := 0

private instance (f : Fixture) : DecidablePred (world f).accepted :=
  fun _ => inferInstanceAs (Decidable (f.included = true))

private def graph (peg offset : Nat) : Disprove.Data Nat where
  field
    | .peginTxid => peg
    | .kickoffTxid => 22 + offset
    | .take1Txid => 31 + offset
    | .take2Txid => 32 + offset
    | .watchtowerChallengeInitTxid => 33 + offset
    | .proverAssertTxid => 34 + offset
    | .operatorCommitTimeoutTxid => 35 + offset
  table
    | .verifierAssertTxids => [40 + offset, 41 + offset]
    | .operatorChallengeNackTxids => [42 + offset]

private def state (f : Fixture) (p : PeginStatus) (w : WithdrawStatus) : State Nat Nat Nat where
  pegin i := if i = 1 then ⟨p, 11⟩ else ⟨.locked, 33⟩
  graph _ := graph f.graphPeg 0
  withdraw _ := ⟨w, f.withdrawalPeg, f.stored⟩
  log := []

private def args (f : Fixture) : Args Nat Nat Nat :=
  ⟨1, 7, graph f.postedPeg 100, ⟨⟨Vector.replicate 4 0, [f.rawTx], []⟩, Vector.replicate 4 0⟩⟩

private def tag {α : Type} [Repr α] (x : α) := ((reprStr x).splitOn ".").getLast!

private def event : Event Nat Nat → String
  | .minted i => s!"minted({i})"
  | .escrowed i g => s!"escrowed({i},{g})"
  | .refunded i g => s!"refunded({i},{g})"
  | .burned i g => s!"burned({i},{g})"
  | .settled .. | .disproved .. => unreachable!

private def observe (s : State Nat Nat Nat) : Json :=
  let peg := fun i => Json.mkObj [("status", toJson (tag (s.pegin i).status)),
    ("txid", toJson (s.pegin i).txid)]
  let w := s.withdraw 7
  let g := s.graph 7
  Json.mkObj [
    ("pegin", peg 1), ("otherPegin", peg 2),
    ("withdrawal", Json.mkObj [("status", toJson (tag w.status)),
      ("txid", toJson w.txid), ("instance", toJson w.inst)]),
    ("graph", Json.mkObj [
      ("peginTxid", toJson (g.field .peginTxid)), ("kickoffTxid", toJson (g.field .kickoffTxid)),
      ("take1Txid", toJson (g.field .take1Txid)), ("take2Txid", toJson (g.field .take2Txid)),
      ("watchtowerChallengeInitTxid", toJson (g.field .watchtowerChallengeInitTxid)),
      ("proverAssertTxid", toJson (g.field .proverAssertTxid)),
      ("operatorCommitTimeoutTxid", toJson (g.field .operatorCommitTimeoutTxid))]),
    ("verifierAssertTxids", toJson (g.table .verifierAssertTxids)),
    ("operatorChallengeNackTxids", toJson (g.table .operatorChallengeNackTxids)),
    ("events", toJson (s.log.reverse.map event))]

/-- On refusal, observe the initial state. The success branch uses the evaluator
related to the source-order execution relation by `Machine.exec_iff`. -/
private def outcome (f : Fixture) (a : Args Nat Nat Nat) (s : State Nat Nat Nat)
    (ops : List Op) : Json :=
  let ok := decide (allowed (world f) a ops s)
  Json.mkObj [("success", toJson ok), ("state", observe (if ok then after (world f) a ops s else s))]

def comparePrograms (before candidate : Entry → List Op) (selected : String) : IO Unit := do
  for (name, e) in entries do
    for f in fixtures do
      let a := args f
      for p in pegins do
        for w in withdrawals do
          let key := String.intercalate "/" [name, f.name, tag p, tag w]
          if !selected.isEmpty && key != selected then continue
          let s := state f p w
          let row := Json.mkObj [
            ("entry", toJson name), ("fixture", toJson f.name),
            ("pegin", toJson (tag p)), ("withdrawal", toJson (tag w)),
            ("before", outcome f a s (before e)), ("after", outcome f a s (candidate e))]
          IO.println row.compress

end Composition.BitVM.SemanticDiff
