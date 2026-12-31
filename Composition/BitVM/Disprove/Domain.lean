import Composition.BitVM.Ledger

/-! Types for `finishWithdrawDisproved`. The posted data include the two
identifier arrays that the entry indexes with a caller-supplied number. -/
namespace Composition.BitVM.Disprove

/-- `DisproveTxType` in source order. -/
inductive Kind where
  | disprove | quickChallenge | challengeIncompleteKickoff | pubinDisprove
  | operatorChallengeNack | operatorCommitTimeout
  deriving DecidableEq

inductive Table where
  | verifierAssertTxids | operatorChallengeNackTxids

structure Data (α : Type) where
  field : Field → α
  table : Table → List α

/-- A posted identifier. `entry` selects the array element at the call's index. -/
inductive Ref where
  | field (key : Field) | entry (key : Table)

/-- An output index. `size` is an array length converted to `uint32`. -/
inductive Slot where
  | const (n : Nat) | size (key : Table)

inductive Test where
  | inRange (key : Table)
  | input (position : Nat) (parent : Ref) (slot : Slot)
  | spends (parent : Ref) (slot : Slot)
  | txidIs (r : Ref)
  | txidIsNot (r : Ref)

inductive Action where
  | committee | open | start | finish | verified | disproved | slash | payChallenger | payDisprover

/-- `closed` holds when the withdrawal is already Disproved. The last three
predicates state that the external calls after the status write succeed. -/
structure Call (α : Type) where
  posted : Data α
  kind : Kind
  index : Nat
  start : Raw
  finish : Raw
  authorized : Prop
  closed : Prop
  verified : α → Prop
  slashed : Prop
  challengerPaid : Prop
  disproverPaid : Prop

variable {α : Type}

def Ref.val (c : Call α) : Ref → Option α
  | .field key => some (c.posted.field key)
  | .entry key => (c.posted.table key)[c.index]?

def Slot.val (c : Call α) : Slot → Nat
  | .const n => n
  | .size key => (c.posted.table key).length % 2 ^ 32

/-- A missing array element or an input vector that does not parse reverts. -/
def Test.holds (c : Call α) (txid : α) (inputs : Option (List (α × Nat))) : Test → Prop
  | .inRange key => c.index < (c.posted.table key).length
  | .input position parent slot =>
    ∃ l p, inputs = some l ∧ parent.val c = some p ∧ l[position]? = some (p, slot.val c)
  | .spends parent slot =>
    ∃ l p, inputs = some l ∧ parent.val c = some p ∧ (p, slot.val c) ∈ l
  | .txidIs r => r.val c = some txid
  | .txidIsNot r => ∃ x, r.val c = some x ∧ txid ≠ x

end Composition.BitVM.Disprove
