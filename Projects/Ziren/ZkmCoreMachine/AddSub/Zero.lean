import Projects.Ziren.ZkmCoreMachine.AddSub.Existence

/-! The zero-register destination suppresses the write for either selector. -/
namespace ZirenDet.Bridge.AddSub
open ZirenDet.Chips.AddSub

open AddSub_is_add in
theorem add_zero_write (w : W) (hw : constraints w) (hz : in_program_op_a_0 w = 1) :
    out_mem_write_2_val w = [0, 0, 0, 0] := by
  change w.v12 = 1 at hz
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, a0, a1, a2, a3, _⟩
  simp only [hz, one_mul] at a0 a1 a2 a3
  simp only [out_mem_write_2_val, a0, a1, a2, a3]

open AddSub_is_sub in
theorem sub_zero_write (w : W) (hw : constraints w) (hz : in_program_op_a_0 w = 1) :
    out_mem_write_2_val w = [0, 0, 0, 0] := by
  change w.v12 = 1 at hz
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, a0, a1, a2, a3, _⟩
  simp only [hz, one_mul] at a0 a1 a2 a3
  simp only [out_mem_write_2_val, a0, a1, a2, a3]

open AddSub_is_add in
theorem add_zero_exists (b c : Isa.W) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = 1 ∧ in_program_op_a w = 0 ∧
      toWord (in_mem_read_0_val w) = b ∧ toWord (in_mem_read_1_val w) = c ∧
      out_mem_write_2_val w = [0, 0, 0, 0] := by
  obtain ⟨w, hw, _, hb, hc, _⟩ := add_exists b c
  refine ⟨{ w with v2 := 0, v3 := 0, v9 := 0, v12 := 1,
                   v17 := 0, v18 := 0, v19 := 0, v20 := 0 }, ?_, rfl, rfl, hb, hc, rfl⟩
  unfold constraints constraints_0 at hw
  casesm* _ ∧ _
  simp only [constraints, constraints_0, zero_mul, one_mul, true_and]
  repeat' apply And.intro
  all_goals first | assumption | decide

open AddSub_is_sub in
theorem sub_zero_exists (b c : Isa.W) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = 1 ∧ in_program_op_a w = 0 ∧
      toWord (in_mem_read_0_val w) = b ∧ toWord (in_mem_read_1_val w) = c ∧
      out_mem_write_2_val w = [0, 0, 0, 0] := by
  obtain ⟨w, hw, _, hb, hc, _⟩ := sub_exists b c
  refine ⟨{ w with v2 := 0, v3 := 0, v9 := 0, v12 := 1,
                   v17 := 0, v18 := 0, v19 := 0, v20 := 0 }, ?_, rfl, rfl, hb, hc, rfl⟩
  unfold constraints constraints_0 at hw
  casesm* _ ∧ _
  simp only [constraints, constraints_0, zero_mul, one_mul, true_and]
  repeat' apply And.intro
  all_goals first | assumption | decide

end ZirenDet.Bridge.AddSub
