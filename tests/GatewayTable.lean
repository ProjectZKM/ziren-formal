import Composition.BitVM.Machine.Proofs

/-! Status table of the extracted entries for the comparison with the compiled
Gateway. All other guards hold. Each cell holds success and both statuses. -/
open Composition.BitVM Composition.BitVM.Machine

private def world : World Nat Nat where
  digest b := ((b.drop 4).headD 0).toNat
  parse _ := none
  owner _ := some 0
  accepted _ := True
  zero := 0
  unused := 0

private instance : DecidablePred world.accepted := fun _ => inferInstanceAs (Decidable True)

/-- Peg-in 1 has two graphs. Graph 1 is not posted yet. -/
private def state (w : WithdrawStatus) (p : PeginStatus) : State Nat Nat Nat where
  pegin _ := ⟨p, 1⟩
  graph g := ⟨fun key => if g = 1 then 0 else match key with
    | .peginTxid => 1 | .kickoffTxid => 2 | _ => 3, fun _ => []⟩
  withdraw _ := ⟨w, 1, 0⟩
  log := []

private def raw (k : UInt8) : Raw := ⟨⟨Vector.replicate 4 0, [k], []⟩, Vector.replicate 4 0⟩

private def withdrawals : List WithdrawStatus :=
  [.none, .processing, .initialized, .canceled, .complete, .disproved]

private def pegins : List PeginStatus :=
  [.none, .pending, .withdrawable, .processing, .locked, .claimed, .discarded]

private def cell (s s' : State Nat Nat Nat) (g : Nat) (ok : Bool) : List Nat :=
  let final := if ok then s' else s
  [if ok then 1 else 0, withdrawals.idxOf (final.withdraw g).status,
    pegins.idxOf (final.pegin 0).status]

private def entry (e : Entry) (g : Nat) (tx : UInt8) (s : State Nat Nat Nat) : List Nat :=
  let a : Args Nat Nat Nat := ⟨0, g, (state .none .none).graph 0, raw tx⟩
  cell s (after world a (program e) s) g (decide (allowed world a (program e) s))

/-- The settling entries read the withdraw status only. See `Happy.success_iff`,
`success_iff` and `Disprove.success_iff`. -/
private def settling (path : Field) (s : State Nat Nat Nat) : List Nat :=
  cell s (s.settle 0 path ⟨true, true⟩) 0 (decide ((s.withdraw 0).status = .processing))

private def disputing (s : State Nat Nat Nat) : List Nat :=
  cell s (s.disprove 0 .disprove true) 0 (decide ((s.withdraw 0).status ≠ .disproved))

private def rows : List (State Nat Nat Nat → List Nat) :=
  [entry .postPeginRequest 0 0, entry .answerPeginRequest 0 0, entry .postPeginData 0 1,
   entry .postGraphData 1 0, entry .initWithdraw 0 0, entry .committeeCancelWithdraw 0 0,
   entry .proceedWithdraw 0 2, entry .unlockOperatorStake 0 0,
   settling Happy.expected, settling expected, disputing]

#eval IO.println (String.join (((rows.flatMap fun row => withdrawals.flatMap fun w =>
  pegins.flatMap fun p => row (state w p))).map fun n => s!"0{n}"))
