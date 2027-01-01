import Projects.Ziren.ZkmCoreMachine.Precompile.Word256
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256AddSub

set_option autoImplicit false
set_option maxRecDepth 100000

/-! `U256_ADD` and `U256_SUB` rows write the 256-bit sum and difference of the slots they read. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Forms.U256AddSub

/-- The slot `x` before the call, which the row reads through its store columns. -/
abbrev addSubX (row : U256AddSubCols) : Fin 8 → Fin 4 → F := fun i => (row.x i).prev_value

/-- The slot `y`. -/
abbrev addSubY (row : U256AddSubCols) : Fin 8 → Fin 4 → F := fun i => (row.y i).access.value

section
open U256AddSub_is_add

private theorem add_bytes (row : U256AddSubCols) (aux : Aux) (h : Constraints row aux) :
    Bytes (addSubX row) ∧ Bytes (addSubY row) ∧ Bytes row.result := by
  obtain ⟨-, -, -, -, -, b0, b1, b2, m0, m1, m2, -, -⟩ := h
  simp only [Group.byte_send__0, Group.byte_send__1, Group.byte_send__2, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at b0 b1 b2 m0 m1 m2
  casesm* _ ∧ _
  exact ⟨by slot_bytes, by slot_bytes, by slot_bytes⟩

/-- A `U256_ADD` row writes `y + x` modulo 2^256 to the slot `x`. -/
theorem u256_add (row : U256AddSubCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result) (slot (words (addSubY row)) + slot (words (addSubX row))) := by
  obtain ⟨hx, hy, hr⟩ := add_bytes row aux h
  exact ⟨byteWords hr, add_slots hy hx hr h.eval⟩

end

section
open U256AddSub_is_sub

private theorem sub_bytes (row : U256AddSubCols) (aux : Aux) (h : Constraints row aux) :
    Bytes (addSubX row) ∧ Bytes (addSubY row) ∧ Bytes row.result := by
  obtain ⟨-, -, -, -, -, b0, b1, b2, m0, m1, m2, -, -⟩ := h
  simp only [Group.byte_send__0, Group.byte_send__1, Group.byte_send__2, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at b0 b1 b2 m0 m1 m2
  casesm* _ ∧ _
  exact ⟨by slot_bytes, by slot_bytes, by slot_bytes⟩

/-- A `U256_SUB` row writes `y - x` modulo 2^256 to the slot `x`. -/
theorem u256_sub (row : U256AddSubCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result) (slot (words (addSubY row)) - slot (words (addSubX row))) := by
  obtain ⟨hx, hy, hr⟩ := sub_bytes row aux h
  refine ⟨byteWords hr, ?_⟩
  rw [add_slots hr hx hy h.eval, BitVec.add_sub_cancel]

end

section
open Chips.U256AddSub.U256AddSub_is_add

/-- The sum on the ports of the raw extraction: `mem_write[2i+1]` is word `i` of the result,
`mem_read[2i]` word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_add_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_1_val w, out_mem_write_3_val w, out_mem_write_5_val w,
      out_mem_write_7_val w, out_mem_write_9_val w, out_mem_write_11_val w,
      out_mem_write_13_val w, out_mem_write_15_val w]
      (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] +
        slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256AddSub_is_add.toRaw_surjective w
  exact u256_add row aux ((U256AddSub_is_add.link row aux).mp hw)

end

section
open Chips.U256AddSub.U256AddSub_is_sub

/-- The difference on the ports of the raw extraction: `mem_write[2i+1]` is word `i` of the result,
`mem_read[2i]` word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_sub_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_1_val w, out_mem_write_3_val w, out_mem_write_5_val w,
      out_mem_write_7_val w, out_mem_write_9_val w, out_mem_write_11_val w,
      out_mem_write_13_val w, out_mem_write_15_val w]
      (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] -
        slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256AddSub_is_sub.toRaw_surjective w
  exact u256_sub row aux ((U256AddSub_is_sub.link row aux).mp hw)

end

end ZirenDet.Bridge.Precompile
