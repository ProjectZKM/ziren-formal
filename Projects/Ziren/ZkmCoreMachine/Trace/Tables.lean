import ZirenDet.Basic
import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

/-! Table meaning of the helper relations that Picus leaves opaque, with decision
procedures that the row evaluator can run. Each relation is membership of the
gated message in the extracted Byte table. -/

namespace Ziren.Trace
open ZirenDet
open Ziren.Lookup

/-- `(operation, a, 0, b, c)` belongs to the Byte table. -/
def bitwiseRel (k : Selector) : List F → List F → Prop
  | [b, c], [a] => InTable (bitwise a.val b.val c.val k)
  | _, _ => False

/-- `(ShrCarry, shifted, carry, b, c)` belongs to the Byte table. -/
def shrCarryRel : List F → List F → Prop
  | [b, c], [a1, a2] => InTable ⟨5, a1.val, a2.val, b.val, c.val⟩
  | _, _ => False

private theorem byte_toNat {n : Nat} (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]
  omega

theorem bitwise_table (a b c : Nat) (k : Selector) :
    InTable (bitwise a b c k) ↔
    b < 256 ∧ c < 256 ∧ a = (result (.ofNat 8 b) (.ofNat 8 c) k).toNat := by
  rw [bitwise_iff]
  constructor
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact ⟨x.isLt, y.isLt, by simp⟩
  · rintro ⟨hb, hc, ha⟩
    exact ⟨.ofNat 8 b, .ofNat 8 c, (byte_toNat hb).symm, (byte_toNat hc).symm, ha⟩

theorem shr_carry_table (a1 a2 b c : Nat) :
    InTable ⟨5, a1, a2, b, c⟩ ↔
    b < 256 ∧ c < 256 ∧ a1 = (shrCarry (.ofNat 8 b) (.ofNat 8 c)).1.toNat ∧
      a2 = (shrCarry (.ofNat 8 b) (.ofNat 8 c)).2.toNat := by
  constructor
  · rintro (⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩)
    · cases op <;> simp only [byte, Message.mk.injEq] at h <;> try omega
      obtain ⟨_, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨x.isLt, y.isLt, by simp, by simp⟩
    · simp [rangeRow] at h
  · rintro ⟨hb, hc, h1, h2⟩
    refine Or.inl ⟨.ofNat 8 b, .ofNat 8 c, .ShrCarry, ?_⟩
    simp only [byte, Message.mk.injEq, byte_toNat hb, byte_toNat hc]
    exact ⟨trivial, h1, h2, trivial, trivial⟩

instance (k : Selector) : ∀ i o, Decidable (bitwiseRel k i o)
  | [b, c], [a] => decidable_of_iff _ (bitwise_table a.val b.val c.val k).symm
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => isFalse (by simp [bitwiseRel])
  | [_, _], [] | [_, _], _ :: _ :: _ => isFalse (by simp [bitwiseRel])

instance : ∀ i o, Decidable (shrCarryRel i o)
  | [b, c], [a1, a2] => decidable_of_iff _ (shr_carry_table a1.val a2.val b.val c.val).symm
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => isFalse (by simp [shrCarryRel])
  | [_, _], [] | [_, _], [_] | [_, _], _ :: _ :: _ :: _ => isFalse (by simp [shrCarryRel])

end Ziren.Trace
