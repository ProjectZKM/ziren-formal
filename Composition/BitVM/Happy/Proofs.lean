import Composition.BitVM.Proofs
import Composition.BitVM.Happy.Extraction

/-! The happy path runs the guards and writes of the unhappy path with the
posted Take1 identifier in place of the Take2 identifier. -/
open BitVM.Graph

namespace Composition.BitVM.Happy

variable {α : Type} {w v : Nat}

def Success (digest : List UInt8 → α) (c : Invocation α) (out : Writes) : Prop :=
  exec c (digest (packed.flatMap c.raw.part)) expected out route {}

theorem success_iff (digest : List UInt8 → α) (c : Invocation α) (out : Writes) :
    Success digest c out ↔
      c.authorized ∧ c.processing ∧ c.posted .peginTxid ≠ c.zero ∧
      c.posted .peginTxid = c.withdrawPeg ∧ digest c.raw.consensus = c.posted .take1Txid ∧
      c.verified (digest c.raw.consensus) ∧ c.rewardPaid ∧ out = ⟨true, true⟩ := by
  simp [Success, packed_eq, expected, route, exec, allow, write, and_assoc]

/-- Take1 spends the peg-in and all four outputs of the posted Kickoff that
feed the graph. No dispute transaction is among its parents. -/
theorem outpoints {id : Tx w v → α} {c : Invocation α} (h : Posted id c) :
    spent id .take1 =
      [(c.posted .peginTxid, 0), (c.posted .kickoffTxid, 0), (c.posted .kickoffTxid, 1),
       (c.posted .kickoffTxid, 2), (c.posted .kickoffTxid, 3)] := by
  unfold Posted at h
  simp [spent, take1_inputs, h, role]

end Composition.BitVM.Happy
