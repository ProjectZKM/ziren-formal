import Projects.Ziren.ZkmCoreMachine.Integer.Lift
import Projects.Ziren.ZkmCoreMachine.Integer.Extraction

/-! Instruction selection. Each row fetches the instruction of its selector from the program
table, and the selectors of a chip are exclusive. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.Alu

/-- No selector is active, or exactly one is. -/
def Selects (l : List F) : Prop :=
  (∀ x ∈ l, x = 0) ∨ ∃ a b : List F, l = a ++ 1 :: b ∧ ∀ x ∈ a ++ b, x = 0

private theorem none_active {l : List F} (h : ∀ x ∈ l, x * (x - 1) = 0) (short : l.length < 256) :
    ∃ n : ℕ, n ≤ l.length ∧ l.sum = (n : F) ∧ (n = 0 → ∀ x ∈ l, x = 0) ∧
      (n = 1 → ∃ a b : List F, l = a ++ 1 :: b ∧ ∀ x ∈ a ++ b, x = 0) := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp, fun _ => nofun, fun h => absurd h (by decide)⟩
  | cons y t ih =>
    rw [List.length_cons] at short
    obtain ⟨n, le, sum, zero, one⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    rcases bit (h y List.mem_cons_self) with rfl | rfl
    · refine ⟨n, by rw [List.length_cons]; omega, by rw [List.sum_cons, sum, zero_add], ?_, ?_⟩
      · intro e
        exact List.forall_mem_cons.mpr ⟨rfl, zero e⟩
      · intro e
        obtain ⟨a, b, rfl, rest⟩ := one e
        exact ⟨0 :: a, b, rfl, List.forall_mem_cons.mpr ⟨rfl, rest⟩⟩
    · refine ⟨n + 1, by rw [List.length_cons]; omega, by rw [List.sum_cons, sum]; push_cast; ring,
        fun e => absurd e (by omega), fun e => ⟨[], t, rfl, zero (by omega)⟩⟩

/-- Boolean selectors with a Boolean sum are exclusive. -/
theorem exclusive {l : List F} (h : ∀ x ∈ l, x * (x - 1) = 0) (short : l.length < 256)
    (total : l.sum * (l.sum - 1) = 0) : Selects l := by
  obtain ⟨n, le, sum, zero, one⟩ := none_active h short
  rcases bit total with e | e
  · refine Or.inl (zero ?_)
    have := congrArg ZMod.val (sum.symm.trans e)
    rwa [val_nat (by omega), ZMod.val_zero] at this
  · refine Or.inr (one ?_)
    have := congrArg ZMod.val (sum.symm.trans e)
    rwa [val_nat (by omega), show (1 : F).val = 1 from rfl] at this

private theorem fetched {p o q : F} {l : List F} (h : o = q) : p :: o :: l = p :: q :: l := by rw
    [h]

/-- The instruction fetched by each AddSubImm row, in the order of the selectors. -/
theorem add_sub_imm_fetch :
    (∀ w, AddSubImm_is_add_fetch w = [Chips.AddSubImm.AddSubImm_is_add.in_program_pc w,
      (Isa.Opc.ADD : ℕ),
      Chips.AddSubImm.AddSubImm_is_add.in_program_op_a w] ++
        [Chips.AddSubImm.AddSubImm_is_add.in_program_op_b w, 0, 0, 0] ++
      Chips.AddSubImm.AddSubImm_is_add.in_program_op_c w ++
      [Chips.AddSubImm.AddSubImm_is_add.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, AddSubImm_is_sub_fetch w = [Chips.AddSubImm.AddSubImm_is_sub.in_program_pc w,
      (Isa.Opc.SUB : ℕ),
      Chips.AddSubImm.AddSubImm_is_sub.in_program_op_a w] ++
        [Chips.AddSubImm.AddSubImm_is_sub.in_program_op_b w, 0, 0, 0] ++
      Chips.AddSubImm.AddSubImm_is_sub.in_program_op_c w ++
      [Chips.AddSubImm.AddSubImm_is_sub.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one AddSubImm selector is active. -/
theorem add_sub_imm_selectors (w : Chips.AddSubImm.top.W) (h : Chips.AddSubImm.top.constraints w) :
    Selects (Chips.AddSubImm.top.outputs w) := by
  simp only [Chips.AddSubImm.top.constraints, Chips.AddSubImm.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.AddSubImm.top.outputs]) ?_
  · simp only [Chips.AddSubImm.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!⟩
  · rw [show (Chips.AddSubImm.top.outputs w).sum = w.v4 + w.v5 by
      simp only [Chips.AddSubImm.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each BitwiseImm row, in the order of the selectors. -/
theorem bitwise_imm_fetch :
    (∀ w, BitwiseImm_is_and_fetch w = [Chips.BitwiseImm.BitwiseImm_is_and.in_program_pc w,
      (Isa.Opc.AND : ℕ),
      Chips.BitwiseImm.BitwiseImm_is_and.in_program_op_a w] ++
        [Chips.BitwiseImm.BitwiseImm_is_and.in_program_op_b w, 0, 0, 0] ++
      Chips.BitwiseImm.BitwiseImm_is_and.in_program_op_c w ++
      [Chips.BitwiseImm.BitwiseImm_is_and.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, BitwiseImm_is_or_fetch w = [Chips.BitwiseImm.BitwiseImm_is_or.in_program_pc w,
      (Isa.Opc.OR : ℕ),
      Chips.BitwiseImm.BitwiseImm_is_or.in_program_op_a w] ++
        [Chips.BitwiseImm.BitwiseImm_is_or.in_program_op_b w, 0, 0, 0] ++
      Chips.BitwiseImm.BitwiseImm_is_or.in_program_op_c w ++
      [Chips.BitwiseImm.BitwiseImm_is_or.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, BitwiseImm_is_xor_fetch w = [Chips.BitwiseImm.BitwiseImm_is_xor.in_program_pc w,
      (Isa.Opc.XOR : ℕ),
      Chips.BitwiseImm.BitwiseImm_is_xor.in_program_op_a w] ++
        [Chips.BitwiseImm.BitwiseImm_is_xor.in_program_op_b w, 0, 0, 0] ++
      Chips.BitwiseImm.BitwiseImm_is_xor.in_program_op_c w ++
      [Chips.BitwiseImm.BitwiseImm_is_xor.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one BitwiseImm selector is active. -/
theorem bitwise_imm_selectors (w : Chips.BitwiseImm.top.W) (h : Chips.BitwiseImm.top.constraints w)
    :
    Selects (Chips.BitwiseImm.top.outputs w) := by
  simp only [Chips.BitwiseImm.top.constraints, Chips.BitwiseImm.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.BitwiseImm.top.outputs]) ?_
  · simp only [Chips.BitwiseImm.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!⟩
  · rw [show (Chips.BitwiseImm.top.outputs w).sum = w.v3 + w.v4 + w.v5 by
      simp only [Chips.BitwiseImm.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each LtImm row, in the order of the selectors. -/
theorem lt_imm_fetch :
    (∀ w, LtImm_is_slt_fetch w = [Chips.LtImm.LtImm_is_slt.in_program_pc w, (Isa.Opc.SLT : ℕ),
      Chips.LtImm.LtImm_is_slt.in_program_op_a w] ++ [Chips.LtImm.LtImm_is_slt.in_program_op_b w,
        0, 0, 0] ++
      Chips.LtImm.LtImm_is_slt.in_program_op_c w ++
      [Chips.LtImm.LtImm_is_slt.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, LtImm_is_sltu_fetch w = [Chips.LtImm.LtImm_is_sltu.in_program_pc w, (Isa.Opc.SLTU : ℕ),
      Chips.LtImm.LtImm_is_sltu.in_program_op_a w] ++ [Chips.LtImm.LtImm_is_sltu.in_program_op_b w,
        0, 0, 0] ++
      Chips.LtImm.LtImm_is_sltu.in_program_op_c w ++
      [Chips.LtImm.LtImm_is_sltu.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one LtImm selector is active. -/
theorem lt_imm_selectors (w : Chips.LtImm.top.W) (h : Chips.LtImm.top.constraints w) :
    Selects (Chips.LtImm.top.outputs w) := by
  simp only [Chips.LtImm.top.constraints, Chips.LtImm.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.LtImm.top.outputs]) ?_
  · simp only [Chips.LtImm.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!⟩
  · rw [show (Chips.LtImm.top.outputs w).sum = w.v2 + w.v3 by
      simp only [Chips.LtImm.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by the ShiftLeftImm row. -/
theorem shift_left_imm_fetch :
    (∀ w, ShiftLeftImm_fetch w = [Chips.ShiftLeftImm.ShiftLeftImm.in_program_pc w, (Isa.Opc.SLL :
      ℕ),
      Chips.ShiftLeftImm.ShiftLeftImm.in_program_op_a w] ++
        [Chips.ShiftLeftImm.ShiftLeftImm.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftLeftImm.ShiftLeftImm.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftLeftImm.ShiftLeftImm.in_program_op_a_0 w, 0, 1]) := by
  intro w
  exact fetched (by decide)

/-- The instruction fetched by each ShiftRight row, in the order of the selectors. -/
theorem shift_right_fetch :
    (∀ w, ShiftRight_is_srl_fetch w = [Chips.ShiftRight.ShiftRight_is_srl.in_program_pc w,
      (Isa.Opc.SRL : ℕ),
      Chips.ShiftRight.ShiftRight_is_srl.in_program_op_a w] ++
        [Chips.ShiftRight.ShiftRight_is_srl.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_srl.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_srl.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, ShiftRight_is_ror_fetch w = [Chips.ShiftRight.ShiftRight_is_ror.in_program_pc w,
      (Isa.Opc.ROR : ℕ),
      Chips.ShiftRight.ShiftRight_is_ror.in_program_op_a w] ++
        [Chips.ShiftRight.ShiftRight_is_ror.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_ror.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_ror.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, ShiftRight_is_sra_fetch w = [Chips.ShiftRight.ShiftRight_is_sra.in_program_pc w,
      (Isa.Opc.SRA : ℕ),
      Chips.ShiftRight.ShiftRight_is_sra.in_program_op_a w] ++
        [Chips.ShiftRight.ShiftRight_is_sra.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_sra.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRight.ShiftRight_is_sra.in_program_op_a_0 w, 0, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one ShiftRight selector is active. -/
theorem shift_right_selectors (w : Chips.ShiftRight.top.W) (h : Chips.ShiftRight.top.constraints w)
    :
    Selects (Chips.ShiftRight.top.outputs w) := by
  simp only [Chips.ShiftRight.top.constraints, Chips.ShiftRight.top.constraints_0,
    Chips.ShiftRight.top.constraints_1] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.ShiftRight.top.outputs]) ?_
  · simp only [Chips.ShiftRight.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!⟩
  · rw [show (Chips.ShiftRight.top.outputs w).sum = w.v58 by
      simp only [Chips.ShiftRight.top.outputs, List.sum_cons, List.sum_nil]
      have e : w.v55 + w.v57 + w.v56 - w.v58 = 0 := fact!
      linear_combination e]
    exact fact!

/-- The instruction fetched by each ShiftRightImm row, in the order of the selectors. -/
theorem shift_right_imm_fetch :
    (∀ w, ShiftRightImm_is_srl_fetch w = [Chips.ShiftRightImm.ShiftRightImm_is_srl.in_program_pc w,
      (Isa.Opc.SRL : ℕ),
      Chips.ShiftRightImm.ShiftRightImm_is_srl.in_program_op_a w] ++
        [Chips.ShiftRightImm.ShiftRightImm_is_srl.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_srl.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_srl.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, ShiftRightImm_is_ror_fetch w = [Chips.ShiftRightImm.ShiftRightImm_is_ror.in_program_pc w,
      (Isa.Opc.ROR : ℕ),
      Chips.ShiftRightImm.ShiftRightImm_is_ror.in_program_op_a w] ++
        [Chips.ShiftRightImm.ShiftRightImm_is_ror.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_ror.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_ror.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, ShiftRightImm_is_sra_fetch w = [Chips.ShiftRightImm.ShiftRightImm_is_sra.in_program_pc w,
      (Isa.Opc.SRA : ℕ),
      Chips.ShiftRightImm.ShiftRightImm_is_sra.in_program_op_a w] ++
        [Chips.ShiftRightImm.ShiftRightImm_is_sra.in_program_op_b w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_sra.in_program_op_c w, 0, 0, 0] ++
      [Chips.ShiftRightImm.ShiftRightImm_is_sra.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one ShiftRightImm selector is active. -/
theorem shift_right_imm_selectors (w : Chips.ShiftRightImm.top.W) (h :
    Chips.ShiftRightImm.top.constraints w) :
    Selects (Chips.ShiftRightImm.top.outputs w) := by
  simp only [Chips.ShiftRightImm.top.constraints, Chips.ShiftRightImm.top.constraints_0,
    Chips.ShiftRightImm.top.constraints_1] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.ShiftRightImm.top.outputs]) ?_
  · simp only [Chips.ShiftRightImm.top.outputs, List.forall_mem_cons, List.not_mem_nil,
    false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!⟩
  · rw [show (Chips.ShiftRightImm.top.outputs w).sum = w.v58 by
      simp only [Chips.ShiftRightImm.top.outputs, List.sum_cons, List.sum_nil]
      have e : w.v55 + w.v57 + w.v56 - w.v58 = 0 := fact!
      linear_combination e]
    exact fact!

/-- The instruction fetched by the CloClz row. -/
theorem clo_clz_fetch :
    (∀ w, CloClz_is_clz_fetch w = [Chips.CloClz.CloClz_is_clz.in_program_pc w, (Isa.Opc.CLZ : ℕ),
      Chips.CloClz.CloClz_is_clz.in_program_op_a w] ++ [Chips.CloClz.CloClz_is_clz.in_program_op_b
        w, 0, 0, 0] ++
      Chips.CloClz.CloClz_is_clz.in_program_op_c w ++
      [Chips.CloClz.CloClz_is_clz.in_program_op_a_0 w, 0, 1]) := by
  intro w
  exact fetched (by decide)

/-- A CLO row has the padding flag set and the CLZ selector clear. A CLZ row sets both. -/
theorem clo_clz_selectors (w : Chips.CloClz.top.W) (h : Chips.CloClz.top.constraints w) :
    (w.v65 = 0 ∧ w.v64 = 0) ∨ (w.v65 = 1 ∧ w.v64 = 0) ∨ (w.v65 = 1 ∧ w.v64 = 1) := by
  simp only [Chips.CloClz.top.constraints, Chips.CloClz.top.constraints_0,
    Chips.CloClz.top.constraints_1, Chips.CloClz.top.constraints_2] at h
  casesm* _ ∧ _
  have both : w.v64 * (w.v65 - 1) = 0 := fact!
  rcases bit (x := w.v65) fact! with r | r <;> rcases bit (x := w.v64) fact! with s | s <;>
    rw [r, s] at both <;> first | exact absurd both (by decide) | simp [r, s]

/-- The instruction fetched by the CloClzClo row. -/
theorem clo_clz_clo_fetch :
    (∀ w, CloClzClo_is_clo_fetch w = [Chips.CloClzClo.CloClzClo_is_clo.in_program_pc w,
      (Isa.Opc.CLO : ℕ),
      Chips.CloClzClo.CloClzClo_is_clo.in_program_op_a w] ++
        [Chips.CloClzClo.CloClzClo_is_clo.in_program_op_b w, 0, 0, 0] ++
      Chips.CloClzClo.CloClzClo_is_clo.in_program_op_c w ++
      [Chips.CloClzClo.CloClzClo_is_clo.in_program_op_a_0 w, 0, 1]) := by
  intro w
  exact fetched (by decide)

/-- The instruction fetched by each MovCond row, in the order of the selectors. -/
theorem mov_cond_fetch :
    (∀ w, MovCond_is_mne_fetch w = [Chips.MovCond.MovCond_is_mne.in_program_pc w, (Isa.Opc.MNE : ℕ),
      Chips.MovCond.MovCond_is_mne.in_program_op_a w] ++
        Chips.MovCond.MovCond_is_mne.in_program_op_b w ++
      Chips.MovCond.MovCond_is_mne.in_program_op_c w ++
      [Chips.MovCond.MovCond_is_mne.in_program_op_a_0 w,
        Chips.MovCond.MovCond_is_mne.in_program_imm_b w,
        Chips.MovCond.MovCond_is_mne.in_program_imm_c w]) ∧
    (∀ w, MovCond_is_meq_fetch w = [Chips.MovCond.MovCond_is_meq.in_program_pc w, (Isa.Opc.MEQ : ℕ),
      Chips.MovCond.MovCond_is_meq.in_program_op_a w] ++
        Chips.MovCond.MovCond_is_meq.in_program_op_b w ++
      Chips.MovCond.MovCond_is_meq.in_program_op_c w ++
      [Chips.MovCond.MovCond_is_meq.in_program_op_a_0 w,
        Chips.MovCond.MovCond_is_meq.in_program_imm_b w,
        Chips.MovCond.MovCond_is_meq.in_program_imm_c w]) ∧
    (∀ w, MovCond_is_wsbh_fetch w = [Chips.MovCond.MovCond_is_wsbh.in_program_pc w, (Isa.Opc.WSBH :
      ℕ),
      Chips.MovCond.MovCond_is_wsbh.in_program_op_a w] ++
        Chips.MovCond.MovCond_is_wsbh.in_program_op_b w ++
      Chips.MovCond.MovCond_is_wsbh.in_program_op_c w ++
      [Chips.MovCond.MovCond_is_wsbh.in_program_op_a_0 w,
        Chips.MovCond.MovCond_is_wsbh.in_program_imm_b w,
        Chips.MovCond.MovCond_is_wsbh.in_program_imm_c w]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one MovCond selector is active. -/
theorem mov_cond_selectors (w : Chips.MovCond.top.W) (h : Chips.MovCond.top.constraints w) :
    Selects (Chips.MovCond.top.outputs w) := by
  simp only [Chips.MovCond.top.constraints, Chips.MovCond.top.constraints_0] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.MovCond.top.outputs]) ?_
  · simp only [Chips.MovCond.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!⟩
  · rw [show (Chips.MovCond.top.outputs w).sum = w.v8 + w.v9 + w.v10 by
      simp only [Chips.MovCond.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each Branch row, in the order of the selectors. -/
theorem branch_fetch :
    (∀ w, Branch_is_beq_fetch w = [Chips.Branch.Branch_is_beq.in_program_pc w, (Isa.Opc.BEQ : ℕ),
      Chips.Branch.Branch_is_beq.in_program_op_a w] ++ [Chips.Branch.Branch_is_beq.in_program_op_b
        w, 0, 0, 0] ++
      Chips.Branch.Branch_is_beq.in_program_op_c w ++
      [Chips.Branch.Branch_is_beq.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, Branch_is_bne_fetch w = [Chips.Branch.Branch_is_bne.in_program_pc w, (Isa.Opc.BNE : ℕ),
      Chips.Branch.Branch_is_bne.in_program_op_a w] ++ [Chips.Branch.Branch_is_bne.in_program_op_b
        w, 0, 0, 0] ++
      Chips.Branch.Branch_is_bne.in_program_op_c w ++
      [Chips.Branch.Branch_is_bne.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, Branch_is_bltz_fetch w = [Chips.Branch.Branch_is_bltz.in_program_pc w, (Isa.Opc.BLTZ : ℕ),
      Chips.Branch.Branch_is_bltz.in_program_op_a w] ++
        [Chips.Branch.Branch_is_bltz.in_program_op_b w, 0, 0, 0] ++
      Chips.Branch.Branch_is_bltz.in_program_op_c w ++
      [Chips.Branch.Branch_is_bltz.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, Branch_is_blez_fetch w = [Chips.Branch.Branch_is_blez.in_program_pc w, (Isa.Opc.BLEZ : ℕ),
      Chips.Branch.Branch_is_blez.in_program_op_a w] ++
        [Chips.Branch.Branch_is_blez.in_program_op_b w, 0, 0, 0] ++
      Chips.Branch.Branch_is_blez.in_program_op_c w ++
      [Chips.Branch.Branch_is_blez.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, Branch_is_bgtz_fetch w = [Chips.Branch.Branch_is_bgtz.in_program_pc w, (Isa.Opc.BGTZ : ℕ),
      Chips.Branch.Branch_is_bgtz.in_program_op_a w] ++
        [Chips.Branch.Branch_is_bgtz.in_program_op_b w, 0, 0, 0] ++
      Chips.Branch.Branch_is_bgtz.in_program_op_c w ++
      [Chips.Branch.Branch_is_bgtz.in_program_op_a_0 w, 0, 1]) ∧
    (∀ w, Branch_is_bgez_fetch w = [Chips.Branch.Branch_is_bgez.in_program_pc w, (Isa.Opc.BGEZ : ℕ),
      Chips.Branch.Branch_is_bgez.in_program_op_a w] ++
        [Chips.Branch.Branch_is_bgez.in_program_op_b w, 0, 0, 0] ++
      Chips.Branch.Branch_is_bgez.in_program_op_c w ++
      [Chips.Branch.Branch_is_bgez.in_program_op_a_0 w, 0, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one Branch selector is active. -/
theorem branch_selectors (w : Chips.Branch.top.W) (h : Chips.Branch.top.constraints w) :
    Selects (Chips.Branch.top.outputs w) := by
  simp only [Chips.Branch.top.constraints, Chips.Branch.top.constraints_0,
    Chips.Branch.top.constraints_1] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.Branch.top.outputs]) ?_
  · simp only [Chips.Branch.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!, fact!, fact!, fact!⟩
  · rw [show (Chips.Branch.top.outputs w).sum = w.v36 + w.v37 + w.v38 + w.v41 + w.v39 + w.v40 by
      simp only [Chips.Branch.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each Mul row, in the order of the selectors. -/
theorem mul_fetch :
    (∀ w, Mul_is_mul_fetch w = [Chips.Mul.Mul_is_mul.in_program_pc w, (Isa.Opc.MUL : ℕ),
      Chips.Mul.Mul_is_mul.in_program_op_a w] ++ [Chips.Mul.Mul_is_mul.in_program_op_b w, 0, 0, 0]
        ++
      [Chips.Mul.Mul_is_mul.in_program_op_c w, 0, 0, 0] ++
      [Chips.Mul.Mul_is_mul.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, Mul_is_mult_fetch w = [Chips.Mul.Mul_is_mult.in_program_pc w, (Isa.Opc.MULT : ℕ),
      Chips.Mul.Mul_is_mult.in_program_op_a w] ++ [Chips.Mul.Mul_is_mult.in_program_op_b w, 0, 0,
        0] ++
      [Chips.Mul.Mul_is_mult.in_program_op_c w, 0, 0, 0] ++
      [Chips.Mul.Mul_is_mult.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, Mul_is_multu_fetch w = [Chips.Mul.Mul_is_multu.in_program_pc w, (Isa.Opc.MULTU : ℕ),
      Chips.Mul.Mul_is_multu.in_program_op_a w] ++ [Chips.Mul.Mul_is_multu.in_program_op_b w, 0, 0,
        0] ++
      [Chips.Mul.Mul_is_multu.in_program_op_c w, 0, 0, 0] ++
      [Chips.Mul.Mul_is_multu.in_program_op_a_0 w, 0, 0]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one Mul selector is active. -/
theorem mul_selectors (w : Chips.Mul.top.W) (h : Chips.Mul.top.constraints w) :
    Selects (Chips.Mul.top.outputs w) := by
  simp only [Chips.Mul.top.constraints, Chips.Mul.top.constraints_0, Chips.Mul.top.constraints_1]
    at h
  casesm* _ ∧ _
  have real : w.v29 * (w.v26 + w.v27 + w.v28 - 1) = 0 := fact!
  have high : (w.v29 - 1) * w.v43 = 0 := fact!
  have used : (w.v27 + w.v28) * (w.v43 - 1) = 0 := fact!
  refine exclusive ?_ (by simp [Chips.Mul.top.outputs]) ?_
  · simp only [Chips.Mul.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!⟩
  · rw [show (Chips.Mul.top.outputs w).sum = w.v26 + (w.v27 + w.v28) by
      simp only [Chips.Mul.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    rcases bit (x := w.v29) fact! with r | r
    · rw [r] at high
      have m : w.v43 = 0 := by linear_combination -high
      rw [m] at used
      rw [show w.v27 + w.v28 = 0 by linear_combination -used, add_zero]
      exact fact!
    · rw [r] at real
      rw [show w.v26 + (w.v27 + w.v28) = 1 by linear_combination real]
      decide

/-- The instruction fetched by each DivRem row, in the order of the selectors. -/
theorem div_rem_fetch :
    (∀ w, DivRem_is_div_fetch w = [Chips.DivRem.DivRem_is_div.in_program_pc w, (Isa.Opc.DIV : ℕ),
      Chips.DivRem.DivRem_is_div.in_program_op_a w] ++ [Chips.DivRem.DivRem_is_div.in_program_op_b
        w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_div.in_program_op_c w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_div.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, DivRem_is_divu_fetch w = [Chips.DivRem.DivRem_is_divu.in_program_pc w, (Isa.Opc.DIVU : ℕ),
      Chips.DivRem.DivRem_is_divu.in_program_op_a w] ++
        [Chips.DivRem.DivRem_is_divu.in_program_op_b w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_divu.in_program_op_c w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_divu.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, DivRem_is_mod_fetch w = [Chips.DivRem.DivRem_is_mod.in_program_pc w, 7,
      Chips.DivRem.DivRem_is_mod.in_program_op_a w] ++ [Chips.DivRem.DivRem_is_mod.in_program_op_b
        w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_mod.in_program_op_c w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_mod.in_program_op_a_0 w, 0, 0]) ∧
    (∀ w, DivRem_is_modu_fetch w = [Chips.DivRem.DivRem_is_modu.in_program_pc w, 8,
      Chips.DivRem.DivRem_is_modu.in_program_op_a w] ++
        [Chips.DivRem.DivRem_is_modu.in_program_op_b w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_modu.in_program_op_c w, 0, 0, 0] ++
      [Chips.DivRem.DivRem_is_modu.in_program_op_a_0 w, 0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one DivRem selector is active. -/
theorem div_rem_selectors (w : Chips.DivRem.top.W) (h : Chips.DivRem.top.constraints w) :
    Selects (Chips.DivRem.top.outputs w) := by
  simp only [Chips.DivRem.top.constraints, Chips.DivRem.top.constraints_0,
    Chips.DivRem.top.constraints_1, Chips.DivRem.top.constraints_2, Chips.DivRem.top.constraints_3,
    Chips.DivRem.top.constraints_4] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.DivRem.top.outputs]) ?_
  · simp only [Chips.DivRem.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!, fact!⟩
  · rw [show (Chips.DivRem.top.outputs w).sum = w.v86 + w.v87 + w.v88 + w.v89 by
      simp only [Chips.DivRem.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

/-- The instruction fetched by each MiscInstrs row, in the order of the selectors. -/
theorem misc_instrs_fetch :
    (∀ w, MiscInstrs_is_sext_fetch w = [Chips.MiscInstrs.MiscInstrs_is_sext.in_program_pc w,
      (Isa.Opc.SEXT : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_sext.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_sext.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_sext.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_sext.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_sext.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_sext.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_ins_fetch w = [Chips.MiscInstrs.MiscInstrs_is_ins.in_program_pc w,
      (Isa.Opc.INS : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_ins.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_ins.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_ins.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_ins.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_ins.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_ins.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_ext_fetch w = [Chips.MiscInstrs.MiscInstrs_is_ext.in_program_pc w,
      (Isa.Opc.EXT : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_ext.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_ext.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_ext.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_ext.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_ext.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_ext.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_maddu_fetch w = [Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_pc w,
      (Isa.Opc.MADDU : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_maddu.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_msubu_fetch w = [Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_pc w,
      (Isa.Opc.MSUBU : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_msubu.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_madd_fetch w = [Chips.MiscInstrs.MiscInstrs_is_madd.in_program_pc w,
      (Isa.Opc.MADD : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_madd.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_madd.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_madd.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_madd.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_madd.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_madd.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_msub_fetch w = [Chips.MiscInstrs.MiscInstrs_is_msub.in_program_pc w,
      (Isa.Opc.MSUB : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_msub.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_msub.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_msub.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_msub.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_msub.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_msub.in_program_imm_c w]) ∧
    (∀ w, MiscInstrs_is_teq_fetch w = [Chips.MiscInstrs.MiscInstrs_is_teq.in_program_pc w,
      (Isa.Opc.TEQ : ℕ),
      Chips.MiscInstrs.MiscInstrs_is_teq.in_program_op_a w] ++
        Chips.MiscInstrs.MiscInstrs_is_teq.in_program_op_b w ++
      Chips.MiscInstrs.MiscInstrs_is_teq.in_program_op_c w ++
      [Chips.MiscInstrs.MiscInstrs_is_teq.in_program_op_a_0 w,
        Chips.MiscInstrs.MiscInstrs_is_teq.in_program_imm_b w,
        Chips.MiscInstrs.MiscInstrs_is_teq.in_program_imm_c w]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro w <;> exact fetched (by decide)

/-- At most one MiscInstrs selector is active. -/
theorem misc_instrs_selectors (w : Chips.MiscInstrs.top.W) (h : Chips.MiscInstrs.top.constraints w)
    :
    Selects (Chips.MiscInstrs.top.outputs w) := by
  simp only [Chips.MiscInstrs.top.constraints, Chips.MiscInstrs.top.constraints_0,
    Chips.MiscInstrs.top.constraints_1, Chips.MiscInstrs.top.constraints_2,
    Chips.MiscInstrs.top.constraints_3, Chips.MiscInstrs.top.constraints_4,
    Chips.MiscInstrs.top.constraints_5, Chips.MiscInstrs.top.constraints_6,
    Chips.MiscInstrs.top.constraints_7, Chips.MiscInstrs.top.constraints_8,
    Chips.MiscInstrs.top.constraints_9, Chips.MiscInstrs.top.constraints_10,
    Chips.MiscInstrs.top.constraints_11, Chips.MiscInstrs.top.constraints_12,
    Chips.MiscInstrs.top.constraints_13] at h
  casesm* _ ∧ _
  refine exclusive ?_ (by simp [Chips.MiscInstrs.top.outputs]) ?_
  · simp only [Chips.MiscInstrs.top.outputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fact!, fact!, fact!, fact!, fact!, fact!, fact!, fact!⟩
  · rw [show (Chips.MiscInstrs.top.outputs w).sum = w.v420 + w.v421 + w.v422 + w.v423 + w.v424 +
    w.v425 + w.v426 + w.v427 by
      simp only [Chips.MiscInstrs.top.outputs, List.sum_cons, List.sum_nil]
      ring]
    exact fact!

end ZirenDet.Bridge.Integer
