import Projects.Ziren.ZkmCoreMachine.Integer.Source

/-! Instruction selection of the memory and jump chips. Each row fetches the instruction of its
selector from the program table, and the selectors of a memory chip are exclusive. The jump
selectors are treated with the [CPU](../CPU/README.md) target. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.Alu
open private fetched from Projects.Ziren.ZkmCoreMachine.Integer.Source

/-- The instruction fetched by each LoadWord row. -/
theorem load_word_fetch :
    (∀ w, LoadWord_is_ll_fetch w = [Chips.LoadWord.LoadWord_is_ll.in_program_pc w, (Isa.Opc.LL :
      ℕ), Chips.LoadWord.LoadWord_is_ll.in_program_op_a w] ++
      [Chips.LoadWord.LoadWord_is_ll.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadWord.LoadWord_is_ll.in_program_op_c w ++
      [Chips.LoadWord.LoadWord_is_ll.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, LoadWord_is_lw_fetch w = [Chips.LoadWord.LoadWord_is_lw.in_program_pc w, (Isa.Opc.LW :
      ℕ), Chips.LoadWord.LoadWord_is_lw.in_program_op_a w] ++
      [Chips.LoadWord.LoadWord_is_lw.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadWord.LoadWord_is_lw.in_program_op_c w ++
      [Chips.LoadWord.LoadWord_is_lw.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one LoadWord selector is active. -/
theorem load_word_selectors (w : Chips.LoadWord.top.W) (h : Chips.LoadWord.top.constraints w) :
    Selects (Chips.LoadWord.top.outputs w) := by
  simp only [Chips.LoadWord.top.constraints, Chips.LoadWord.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.LoadWord.top.outputs]) ?_
  · simp only [Chips.LoadWord.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!⟩
  · rw [show (Chips.LoadWord.top.outputs w).sum = w.v43 + w.v44 by
      simp only [Chips.LoadWord.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each LoadNarrow row. -/
theorem load_narrow_fetch :
    (∀ w, LoadNarrow_is_lb_fetch w = [Chips.LoadNarrow.LoadNarrow_is_lb.in_program_pc w,
      (Isa.Opc.LB : ℕ), Chips.LoadNarrow.LoadNarrow_is_lb.in_program_op_a w] ++
      [Chips.LoadNarrow.LoadNarrow_is_lb.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadNarrow.LoadNarrow_is_lb.in_program_op_c w ++
      [Chips.LoadNarrow.LoadNarrow_is_lb.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, LoadNarrow_is_lbu_fetch w = [Chips.LoadNarrow.LoadNarrow_is_lbu.in_program_pc w,
      (Isa.Opc.LBU : ℕ), Chips.LoadNarrow.LoadNarrow_is_lbu.in_program_op_a w] ++
      [Chips.LoadNarrow.LoadNarrow_is_lbu.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadNarrow.LoadNarrow_is_lbu.in_program_op_c w ++
      [Chips.LoadNarrow.LoadNarrow_is_lbu.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, LoadNarrow_is_lh_fetch w = [Chips.LoadNarrow.LoadNarrow_is_lh.in_program_pc w,
      (Isa.Opc.LH : ℕ), Chips.LoadNarrow.LoadNarrow_is_lh.in_program_op_a w] ++
      [Chips.LoadNarrow.LoadNarrow_is_lh.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadNarrow.LoadNarrow_is_lh.in_program_op_c w ++
      [Chips.LoadNarrow.LoadNarrow_is_lh.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, LoadNarrow_is_lhu_fetch w = [Chips.LoadNarrow.LoadNarrow_is_lhu.in_program_pc w,
      (Isa.Opc.LHU : ℕ), Chips.LoadNarrow.LoadNarrow_is_lhu.in_program_op_a w] ++
      [Chips.LoadNarrow.LoadNarrow_is_lhu.in_program_op_b w, 0, 0, 0] ++
      Chips.LoadNarrow.LoadNarrow_is_lhu.in_program_op_c w ++
      [Chips.LoadNarrow.LoadNarrow_is_lhu.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one LoadNarrow selector is active. -/
theorem load_narrow_selectors (w : Chips.LoadNarrow.top.W)
    (h : Chips.LoadNarrow.top.constraints w) :
    Selects (Chips.LoadNarrow.top.outputs w) := by
  simp only [Chips.LoadNarrow.top.constraints, Chips.LoadNarrow.top.constraints_0,
    Chips.LoadNarrow.top.constraints_1] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.LoadNarrow.top.outputs]) ?_
  · simp only [Chips.LoadNarrow.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!, fact!⟩
  · rw [show (Chips.LoadNarrow.top.outputs w).sum = w.v43 + w.v44 + w.v45 + w.v46 by
      simp only [Chips.LoadNarrow.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each StoreWord row. -/
theorem store_word_fetch :
    (∀ w, StoreWord_is_sc_fetch w = [Chips.StoreWord.StoreWord_is_sc.in_program_pc w, (Isa.Opc.SC
      : ℕ), Chips.StoreWord.StoreWord_is_sc.in_program_op_a w] ++
      [Chips.StoreWord.StoreWord_is_sc.in_program_op_b w, 0, 0, 0] ++
      Chips.StoreWord.StoreWord_is_sc.in_program_op_c w ++
      [Chips.StoreWord.StoreWord_is_sc.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, StoreWord_is_sw_fetch w = [Chips.StoreWord.StoreWord_is_sw.in_program_pc w, (Isa.Opc.SW
      : ℕ), Chips.StoreWord.StoreWord_is_sw.in_program_op_a w] ++
      [Chips.StoreWord.StoreWord_is_sw.in_program_op_b w, 0, 0, 0] ++
      Chips.StoreWord.StoreWord_is_sw.in_program_op_c w ++
      [Chips.StoreWord.StoreWord_is_sw.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one StoreWord selector is active. -/
theorem store_word_selectors (w : Chips.StoreWord.top.W) (h : Chips.StoreWord.top.constraints w) :
    Selects (Chips.StoreWord.top.outputs w) := by
  simp only [Chips.StoreWord.top.constraints, Chips.StoreWord.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.StoreWord.top.outputs]) ?_
  · simp only [Chips.StoreWord.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!⟩
  · rw [show (Chips.StoreWord.top.outputs w).sum = w.v43 + w.v44 by
      simp only [Chips.StoreWord.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each StoreNarrow row. -/
theorem store_narrow_fetch :
    (∀ w, StoreNarrow_is_sb_fetch w = [Chips.StoreNarrow.StoreNarrow_is_sb.in_program_pc w,
      (Isa.Opc.SB : ℕ), Chips.StoreNarrow.StoreNarrow_is_sb.in_program_op_a w] ++
      [Chips.StoreNarrow.StoreNarrow_is_sb.in_program_op_b w, 0, 0, 0] ++
      Chips.StoreNarrow.StoreNarrow_is_sb.in_program_op_c w ++
      [Chips.StoreNarrow.StoreNarrow_is_sb.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, StoreNarrow_is_sh_fetch w = [Chips.StoreNarrow.StoreNarrow_is_sh.in_program_pc w,
      (Isa.Opc.SH : ℕ), Chips.StoreNarrow.StoreNarrow_is_sh.in_program_op_a w] ++
      [Chips.StoreNarrow.StoreNarrow_is_sh.in_program_op_b w, 0, 0, 0] ++
      Chips.StoreNarrow.StoreNarrow_is_sh.in_program_op_c w ++
      [Chips.StoreNarrow.StoreNarrow_is_sh.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one StoreNarrow selector is active. -/
theorem store_narrow_selectors (w : Chips.StoreNarrow.top.W)
    (h : Chips.StoreNarrow.top.constraints w) :
    Selects (Chips.StoreNarrow.top.outputs w) := by
  simp only [Chips.StoreNarrow.top.constraints, Chips.StoreNarrow.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.StoreNarrow.top.outputs]) ?_
  · simp only [Chips.StoreNarrow.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!⟩
  · rw [show (Chips.StoreNarrow.top.outputs w).sum = w.v47 + w.v48 by
      simp only [Chips.StoreNarrow.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each MemoryUnaligned row. -/
theorem memory_unaligned_fetch :
    (∀ w, MemoryUnaligned_is_lwl_fetch w =
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.in_program_pc w, (Isa.Opc.LWL : ℕ),
      Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.in_program_op_a w] ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.in_program_op_b w, 0, 0, 0] ++
      Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.in_program_op_c w ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, MemoryUnaligned_is_lwr_fetch w =
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.in_program_pc w, (Isa.Opc.LWR : ℕ),
      Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.in_program_op_a w] ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.in_program_op_b w, 0, 0, 0] ++
      Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.in_program_op_c w ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, MemoryUnaligned_is_swl_fetch w =
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swl.in_program_pc w, (Isa.Opc.SWL : ℕ),
      Chips.MemoryUnaligned.MemoryUnaligned_is_swl.in_program_op_a w] ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swl.in_program_op_b w, 0, 0, 0] ++
      Chips.MemoryUnaligned.MemoryUnaligned_is_swl.in_program_op_c w ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swl.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, MemoryUnaligned_is_swr_fetch w =
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swr.in_program_pc w, (Isa.Opc.SWR : ℕ),
      Chips.MemoryUnaligned.MemoryUnaligned_is_swr.in_program_op_a w] ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swr.in_program_op_b w, 0, 0, 0] ++
      Chips.MemoryUnaligned.MemoryUnaligned_is_swr.in_program_op_c w ++
      [Chips.MemoryUnaligned.MemoryUnaligned_is_swr.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one MemoryUnaligned selector is active. -/
theorem memory_unaligned_selectors (w : Chips.MemoryUnaligned.top.W)
    (h : Chips.MemoryUnaligned.top.constraints w) :
    Selects (Chips.MemoryUnaligned.top.outputs w) := by
  simp only [Chips.MemoryUnaligned.top.constraints, Chips.MemoryUnaligned.top.constraints_0,
    Chips.MemoryUnaligned.top.constraints_1] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.MemoryUnaligned.top.outputs]) ?_
  · simp only [Chips.MemoryUnaligned.top.outputs, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨fact!, fact!, fact!, fact!⟩
  · rw [show (Chips.MemoryUnaligned.top.outputs w).sum = w.v47 + w.v48 + w.v49 + w.v50 by
      simp only [Chips.MemoryUnaligned.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each Jump row. The immediate flags are columns. -/
theorem jump_fetch :
    (∀ w, Jump_is_jump_fetch w = [Chips.Jump.Jump_is_jump.in_program_pc w, (Isa.Opc.Jump : ℕ),
      Chips.Jump.Jump_is_jump.in_program_op_a w] ++ Chips.Jump.Jump_is_jump.in_program_op_b w ++
      Chips.Jump.Jump_is_jump.in_program_op_c w ++ [Chips.Jump.Jump_is_jump.in_program_op_a_0 w,
      Chips.Jump.Jump_is_jump.in_program_imm_b w, Chips.Jump.Jump_is_jump.in_program_imm_c w]) ∧
    (∀ w, Jump_is_jumpdirect_fetch w = [Chips.Jump.Jump_is_jumpdirect.in_program_pc w,
      (Isa.Opc.JumpDirect : ℕ), Chips.Jump.Jump_is_jumpdirect.in_program_op_a w] ++
      Chips.Jump.Jump_is_jumpdirect.in_program_op_b w ++
      Chips.Jump.Jump_is_jumpdirect.in_program_op_c w ++
      [Chips.Jump.Jump_is_jumpdirect.in_program_op_a_0 w,
      Chips.Jump.Jump_is_jumpdirect.in_program_imm_b w,
      Chips.Jump.Jump_is_jumpdirect.in_program_imm_c w]) ∧
    (∀ w, Jump_is_jumpi_fetch w = [Chips.Jump.Jump_is_jumpi.in_program_pc w, (Isa.Opc.Jumpi : ℕ),
      Chips.Jump.Jump_is_jumpi.in_program_op_a w] ++ Chips.Jump.Jump_is_jumpi.in_program_op_b w ++
      Chips.Jump.Jump_is_jumpi.in_program_op_c w ++ [Chips.Jump.Jump_is_jumpi.in_program_op_a_0 w,
      Chips.Jump.Jump_is_jumpi.in_program_imm_b w,
      Chips.Jump.Jump_is_jumpi.in_program_imm_c w]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

end ZirenDet.Bridge.Integer
