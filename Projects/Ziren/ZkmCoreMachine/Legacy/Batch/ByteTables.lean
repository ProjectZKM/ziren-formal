import ZirenDet.Spec.Field
import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

/-! The opaque Picus byte helpers as membership in the extracted Byte table.
Each relation is a function of the two operands. -/

namespace ZirenDet.ByteTable
open Ziren.Lookup (InTable)

/-- Membership of the message `(operation, a, 0, b, c)`. -/
def bitwise (op : Ziren.Lookup.Selector) : List F → List F → Prop
  | [b, c], [a] => InTable (Ziren.Lookup.bitwise a.val b.val c.val op)
  | _, _ => False

/-- Membership of the message `(ShrCarry, a, carry, b, c)`. -/
def shrCarry : List F → List F → Prop
  | [b, c], [a, carry] => InTable ⟨5, a.val, carry.val, b.val, c.val⟩
  | _, _ => False

theorem bitwise_unique (op : Ziren.Lookup.Selector) (i o o' : List F)
    (h : bitwise op i o) (h' : bitwise op i o') : o = o' := by
  unfold bitwise at h h'
  split at h <;> try contradiction
  split at h' <;> try contradiction
  rename_i hi
  simp only [List.cons.injEq, and_true] at hi
  obtain ⟨hb, hc⟩ := hi
  subst hb hc
  rw [Ziren.Lookup.bitwise_iff] at h h'
  obtain ⟨x, y, hx, hy, ha⟩ := h
  obtain ⟨x', y', hx', hy', ha'⟩ := h'
  obtain rfl : x = x' := BitVec.eq_of_toNat_eq (hx.symm.trans hx')
  obtain rfl : y = y' := BitVec.eq_of_toNat_eq (hy.symm.trans hy')
  rw [ZMod.val_injective KB (ha.trans ha'.symm)]

private theorem shrCarry_table (a k b c : Nat) (h : InTable ⟨5, a, k, b, c⟩) :
    ∃ x y : BitVec 8, b = x.toNat ∧ c = y.toNat ∧
      a = (Ziren.Lookup.shrCarry x y).1.toNat ∧ k = (Ziren.Lookup.shrCarry x y).2.toNat := by
  rcases h with ⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩
  · refine ⟨x, y, ?_⟩
    cases op <;> simp [Ziren.Lookup.byte] at h
    exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
  · simp [Ziren.Lookup.rangeRow] at h

theorem shrCarry_unique (i o o' : List F) (h : shrCarry i o) (h' : shrCarry i o') : o = o' := by
  unfold shrCarry at h h'
  split at h <;> try contradiction
  split at h' <;> try contradiction
  rename_i hi
  simp only [List.cons.injEq, and_true] at hi
  obtain ⟨hb, hc⟩ := hi
  subst hb hc
  obtain ⟨x, y, hx, hy, ha, hk⟩ := shrCarry_table _ _ _ _ h
  obtain ⟨x', y', hx', hy', ha', hk'⟩ := shrCarry_table _ _ _ _ h'
  obtain rfl : x = x' := BitVec.eq_of_toNat_eq (hx.symm.trans hx')
  obtain rfl : y = y' := BitVec.eq_of_toNat_eq (hy.symm.trans hy')
  rw [ZMod.val_injective KB (ha.trans ha'.symm), ZMod.val_injective KB (hk.trans hk'.symm)]

end ZirenDet.ByteTable
