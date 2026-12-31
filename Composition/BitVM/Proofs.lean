import Composition.BitVM.Extraction

open BitVM.Graph

namespace Composition.BitVM

variable {α : Type} {w v : Nat}

/-- For the zero-locktime constructor, the two byte layouts coincide. -/
theorem packed_eq (b : Body) : packed.flatMap b.part = b.consensus := by
  simp [packed, Body.part, Body.consensus]

def Success (digest : List UInt8 → α) (c : Invocation α) (out : Writes) : Prop :=
  exec c (digest (packed.flatMap c.raw.part)) expected out route {}

theorem success_iff (digest : List UInt8 → α) (c : Invocation α) (out : Writes) :
    Success digest c out ↔
      c.authorized ∧ c.processing ∧ c.posted .peginTxid ≠ c.zero ∧
      c.posted .peginTxid = c.withdrawPeg ∧ digest c.raw.consensus = c.posted .take2Txid ∧
      c.verified (digest c.raw.consensus) ∧ c.rewardPaid ∧ out = ⟨true, true⟩ := by
  simp [Success, packed_eq, expected, route, exec, allow, write, and_assoc]

/-- The posted fields belong to this graph and retain their original byte order. -/
def Posted (id : Tx w v → α) (c : Invocation α) : Prop :=
  ∀ key, c.posted key = id (role key)

theorem outpoints {id : Tx w v → α} {c : Invocation α} (h : Posted id c) :
    spent id .take2 =
      [(c.posted .peginTxid, 0), (c.posted .proverAssertTxid, v),
       (c.posted .watchtowerChallengeInitTxid, w * 2 + 1), (c.posted .kickoffTxid, 3)] := by
  unfold Posted at h
  simp [spent, take2_inputs, h, role]

/-- Each implication is a separate environment obligation for this proof
and Bitcoin history. The last one includes transaction identity binding. -/
structure Chain (id : Tx w v → α) (c : Invocation α) (history : List (Tx w v)) where
  included : α → Prop
  confirmed : α → Prop
  finalized : α → Prop
  spv : ∀ x, c.verified x → included x
  depth : ∀ x, included x → confirmed x
  finality : ∀ x, confirmed x → finalized x
  represented : ∀ t, finalized (id t) → t ∈ history

end Composition.BitVM
