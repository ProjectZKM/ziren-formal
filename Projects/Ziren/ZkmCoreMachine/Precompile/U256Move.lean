import Projects.Ziren.ZkmCoreMachine.Precompile.Word256
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256Copy
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256RevCopy
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256Set
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256Swap

set_option autoImplicit false
set_option maxRecDepth 100000

/-! Byte bounds of the `U256_COPY`, `U256_REVCOPY`, `U256_SWAP` and `U256_SET` rows.

The written words of these chips are read columns, so the constraints only have to supply
the byte bounds. `U256Bus` states the results on the extracted Memory messages. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes)

section
open ZirenDet.Forms.U256Copy ZirenDet.Forms.U256Copy.U256Copy

/-- The bytes of `y` that a `U256_COPY` row reads are canonical. -/
theorem u256_copy (row : U256CopyCols) (aux : Aux) (h : Constraints row aux) :
    Bytes fun i => (row.y i).access.value := by
  obtain ⟨-, -, -, -, m0, m1, m2, -, -⟩ := h
  simp only [Group.memory_send__0, Group.memory_send__1, Group.memory_send__2] at m0 m1 m2
  casesm* _ ∧ _
  slot_bytes

end

section
open ZirenDet.Forms.U256RevCopy ZirenDet.Forms.U256RevCopy.U256RevCopy

/-- The bytes of `y` that a `U256_REVCOPY` row reads are canonical. -/
theorem u256_revcopy (row : U256CopyCols) (aux : Aux) (h : Constraints row aux) :
    Bytes fun i => (row.y i).access.value := by
  obtain ⟨-, -, -, -, m0, m1, m2, -, -⟩ := h
  simp only [Group.memory_send__0, Group.memory_send__1, Group.memory_send__2] at m0 m1 m2
  casesm* _ ∧ _
  slot_bytes

end

section
open ZirenDet.Forms.U256Swap ZirenDet.Forms.U256Swap.U256Swap

/-- The bytes of `x` and `y` that a `U256_SWAP` row reads are canonical. -/
theorem u256_swap (row : U256SwapCols) (aux : Aux) (h : Constraints row aux) :
    Bytes (fun i => (row.x i).prev_value) ∧ Bytes (fun i => (row.y i).prev_value) := by
  obtain ⟨-, -, -, -, -, -, m0, m1, m2, -, -⟩ := h
  simp only [Group.memory_send__0, Group.memory_send__1, Group.memory_send__2] at m0 m1 m2
  casesm* _ ∧ _
  exact ⟨by slot_bytes, by slot_bytes⟩

end

section
open ZirenDet.Forms.U256Set ZirenDet.Forms.U256Set.U256Set

/-- A `U256_SET` row writes to word 0 of `x` the four bytes of the 32-bit argument whose
16-bit halves `value[0] + 256 value[1]` and `value[2] + 256 value[3]` the syscall message
carries. -/
theorem u256_set (row : U256SetCols) (aux : Aux) (h : Constraints row aux) :
    Encodes [row.value 0, row.value 1, row.value 2, row.value 3]
        (BitVec.ofNat 32 ((row.value 0 + row.value 1 * 256).val +
          65536 * (row.value 2 + row.value 3 * 256).val)) ∧
      (row.value 0 + row.value 1 * 256).val + 65536 * (row.value 2 + row.value 3 * 256).val <
        2 ^ 32 := by
  obtain ⟨-, -, b, -, -, -, -⟩ := h
  simp only [Group.byte_send] at b
  casesm* _ ∧ _
  have v0 : (row.value 0).val ≤ 255 := by with_reducible assumption
  have v1 : (row.value 1).val ≤ 255 := by with_reducible assumption
  have v2 : (row.value 2).val ≤ 255 := by with_reducible assumption
  have v3 : (row.value 3).val ≤ 255 := by with_reducible assumption
  have half : ∀ {a b : F}, a.val ≤ 255 → b.val ≤ 255 → (a + b * 256).val = a.val + 256 * b.val := by
    intro a b ha hb
    have : a + b * 256 = ((a.val + 256 * b.val : ℕ) : F) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      ring
    rw [this, ZMod.val_natCast_of_lt (by unfold KB; omega)]
  rw [half v0 v1, half v2 v3]
  refine ⟨Bridge.Alu.encodes_limbs v0 v1 v2 v3 ?_, by omega⟩
  simp only [toWord, List.foldr_cons, List.foldr_nil]
  congr 1
  omega

end

end ZirenDet.Bridge.Precompile
