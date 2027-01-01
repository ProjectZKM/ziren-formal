import Projects.Ziren.ZkmCoreMachine.Step.Alu
import Projects.Ziren.ZkmCoreMachine.Step.Extraction
import Projects.Ziren.ZkmCoreMachine.Integer.BitField
import Projects.Ziren.ZkmCoreMachine.Integer.DivRem
import Projects.Ziren.ZkmCoreMachine.Integer.CloClz

/-! The rows of the multiply, divide, conditional move, count and miscellaneous chips. The
premises of each statement are a satisfying row, the Program tuple it sends as a member of the
table, the State tuple it receives as the program counters of `s`, and the Memory tuples it
consumes as registers of `s`. -/

namespace ZirenDet.Step
open ZirenDet

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

/-- A gated copy of a column with the gate open. -/
theorem scaled {x y m : F} (h : x - y * m = 0) (hm : m = 1) : x = y := by
  rw [hm, mul_one] at h
  exact sub_eq_zero.mp h

open Chips.Mul.Mul_is_mul in
/-- A satisfying `Mul_is_mul` row performs the step of the MUL at its program counter. -/
theorem mul_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Mul_is_mul_fetch w ∈ T) (state : At s (Mul_is_mul_state_receive w))
    (regs : ∀ m ∈ Mul_is_mul_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MUL false (Mul_is_mul_state_send w)
      (Mul_is_mul_memory_sends w) (Mul_is_mul_memory_receives w) := by
  obtain ⟨enc, idle⟩ := Bridge.Integer.mul_computes_alu w hw
  exact alu_row (imm := false) (kept := false) (hold := []) (hnew := []) ctx (by decide) mul_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_zero 1).symm (sub_zero 1).symm (fun h => absurd h (by decide))
    (fun _ => ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact idle,
      fun x hx => by rw [List.mem_singleton.mp hx]; exact idle⟩)
    fun _ _ _ _ => ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.Mul.Mul_is_mult in
/-- A satisfying `Mul_is_mult` row performs the step of the MULT at its program counter. -/
theorem mult_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Mul_is_mult_fetch w ∈ T) (state : At s (Mul_is_mult_state_receive w))
    (regs : ∀ m ∈ Mul_is_mult_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MULT true (Mul_is_mult_state_send w)
      (Mul_is_mult_memory_sends w) (Mul_is_mult_memory_receives w) := by
  have real : w.v43 = 1 ∧ out_mem_write_3_val w = [w.v34, w.v35, w.v36, w.v37] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2] at h
    casesm* _ ∧ _
    have one : w.v43 = 1 := sub_eq_zero.mp fact!
    refine ⟨one, ?_⟩
    simp only [out_mem_write_3_val, List.cons.injEq, and_true]
    exact ⟨scaled fact! one, scaled fact! one, scaled fact! one, scaled fact! one⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.mult_computes w hw
  rw [real.2] at high
  exact alu_row (imm := false) (kept := false) (hold := [w.v30, w.v31, w.v32, w.v33])
    (hnew := [w.v34, w.v35, w.v36, w.v37]) ctx (by decide) mult_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_zero 1).symm (sub_zero 1).symm
    (fun _ => ⟨_, _, _, _, by rw [real.1], by rw [real.1]⟩) (fun h => absurd h (by decide))
    fun _ _ _ _ => ⟨trivial, fun _ _ => lo, fun _ => high⟩

open Chips.Mul.Mul_is_multu in
/-- A satisfying `Mul_is_multu` row performs the step of the MULTU at its program counter. -/
theorem multu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Mul_is_multu_fetch w ∈ T) (state : At s (Mul_is_multu_state_receive w))
    (regs : ∀ m ∈ Mul_is_multu_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MULTU true (Mul_is_multu_state_send w)
      (Mul_is_multu_memory_sends w) (Mul_is_multu_memory_receives w) := by
  have real : w.v43 = 1 ∧ out_mem_write_3_val w = [w.v34, w.v35, w.v36, w.v37] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2] at h
    casesm* _ ∧ _
    have one : w.v43 = 1 := sub_eq_zero.mp fact!
    refine ⟨one, ?_⟩
    simp only [out_mem_write_3_val, List.cons.injEq, and_true]
    exact ⟨scaled fact! one, scaled fact! one, scaled fact! one, scaled fact! one⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.multu_computes w hw
  rw [real.2] at high
  exact alu_row (imm := false) (kept := false) (hold := [w.v30, w.v31, w.v32, w.v33])
    (hnew := [w.v34, w.v35, w.v36, w.v37]) ctx (by decide) multu_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_zero 1).symm (sub_zero 1).symm
    (fun _ => ⟨_, _, _, _, by rw [real.1], by rw [real.1]⟩) (fun h => absurd h (by decide))
    fun _ _ _ _ => ⟨trivial, fun _ _ => lo, fun _ => high⟩

open Chips.DivRem.DivRem_is_div in
/-- A satisfying `DivRem_is_div` row performs the step of the DIV at its program counter. -/
theorem div_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : DivRem_is_div_fetch w ∈ T) (state : At s (DivRem_is_div_state_receive w))
    (regs : ∀ m ∈ DivRem_is_div_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.DIV true (DivRem_is_div_state_send w)
      (DivRem_is_div_memory_sends w) (DivRem_is_div_memory_receives w) := by
  obtain ⟨-, lo, high⟩ := Bridge.Integer.div_computes w hw
  exact alu_row (imm := false) (kept := false) ctx (by decide) div_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_zero 1).symm (sub_zero 1).symm (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by
        decide))
    fun _ _ _ _ => ⟨trivial, fun _ _ => lo, fun _ => high⟩

open Chips.DivRem.DivRem_is_divu in
/-- A satisfying `DivRem_is_divu` row performs the step of the DIVU at its program counter. -/
theorem divu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : DivRem_is_divu_fetch w ∈ T) (state : At s (DivRem_is_divu_state_receive w))
    (regs : ∀ m ∈ DivRem_is_divu_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.DIVU true (DivRem_is_divu_state_send w)
      (DivRem_is_divu_memory_sends w) (DivRem_is_divu_memory_receives w) := by
  obtain ⟨-, lo, high⟩ := Bridge.Integer.divu_computes w hw
  exact alu_row (imm := false) (kept := false) ctx (by decide) divu_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_zero 1).symm (sub_zero 1).symm (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by
        decide))
    fun _ _ _ _ => ⟨trivial, fun _ _ => lo, fun _ => high⟩

open Chips.MovCond.MovCond_is_mne in
/-- A satisfying `MovCond_is_mne` row performs the step of the MOVN at its program counter. -/
theorem movn_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MovCond_is_mne_fetch w ∈ T) (state : At s (MovCond_is_mne_state_receive w))
    (regs : ∀ m ∈ MovCond_is_mne_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MNE false (MovCond_is_mne_state_send w)
      (MovCond_is_mne_memory_sends w) (MovCond_is_mne_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) (hold := []) (hnew := []) (high := []) (high' :=
      []) ctx (by decide) movn_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] ∧
      in_mem_read_1_val w = [w.v40, w.v41, w.v42, w.v43] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, ib, ic, sub_zero, mul_one] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have enc := Bridge.Integer.movn_computes w hw ib ic
  rw [ports.1, ports.2] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.MovCond.MovCond_is_meq in
/-- A satisfying `MovCond_is_meq` row performs the step of the MOVZ at its program counter. -/
theorem movz_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MovCond_is_meq_fetch w ∈ T) (state : At s (MovCond_is_meq_state_receive w))
    (regs : ∀ m ∈ MovCond_is_meq_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MEQ false (MovCond_is_meq_state_send w)
      (MovCond_is_meq_memory_sends w) (MovCond_is_meq_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) (hold := []) (hnew := []) (high := []) (high' :=
      []) ctx (by decide) movz_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] ∧
      in_mem_read_1_val w = [w.v40, w.v41, w.v42, w.v43] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, ib, ic, sub_zero, mul_one] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have enc := Bridge.Integer.movz_computes w hw ib ic
  rw [ports.1, ports.2] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.MovCond.MovCond_is_wsbh in
/-- A satisfying `MovCond_is_wsbh` row performs the step of the WSBH at its program counter. -/
theorem wsbh_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MovCond_is_wsbh_fetch w ∈ T) (state : At s (MovCond_is_wsbh_state_receive w))
    (regs : ∀ m ∈ MovCond_is_wsbh_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.WSBH false (MovCond_is_wsbh_state_send w)
      (MovCond_is_wsbh_memory_sends w) (MovCond_is_wsbh_memory_receives w) := by
  refine alu_row (imm := true) (kept := false) (hold := []) (hnew := []) (high := []) (high' := [])
      ctx (by decide) wsbh_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ports : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, ib, sub_zero, mul_one] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have enc := Bridge.Integer.wsbh_computes w hw ib
  rw [ports] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.CloClz.CloClz_is_clz in
/-- A satisfying `CloClz_is_clz` row performs the step of the CLZ at its program counter. -/
theorem clz_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : CloClz_is_clz_fetch w ∈ T) (state : At s (CloClz_is_clz_state_receive w))
    (regs : ∀ m ∈ CloClz_is_clz_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.CLZ false (CloClz_is_clz_state_send w)
      (CloClz_is_clz_memory_sends w) (CloClz_is_clz_memory_receives w) := by
  have enc := Bridge.Integer.clz_computes_alu w hw
  exact alu_row_short ctx (by decide) clz_form lookup state regs rfl (by decide) rfl rfl rfl rfl
    fun _ _ => ⟨trivial, fun _ => enc⟩

open Chips.CloClzClo.CloClzClo_is_clo in
/-- A satisfying `CloClzClo_is_clo` row performs the step of the CLO at its program counter. -/
theorem clo_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : CloClzClo_is_clo_fetch w ∈ T) (state : At s (CloClzClo_is_clo_state_receive w))
    (regs : ∀ m ∈ CloClzClo_is_clo_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.CLO false (CloClzClo_is_clo_state_send w)
      (CloClzClo_is_clo_memory_sends w) (CloClzClo_is_clo_memory_receives w) := by
  have enc := Bridge.Integer.clo_computes_alu w hw
  exact alu_row_short ctx (by decide) clo_form lookup state regs rfl (by decide) rfl rfl rfl rfl
    fun _ _ => ⟨trivial, fun _ => enc⟩

open Chips.MiscInstrs.MiscInstrs_is_sext in
/-- A satisfying `MiscInstrs_is_sext` row performs the step of the SEB or SEH at its program
    counter. -/
theorem sext_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_sext_fetch w ∈ T) (state : At s (MiscInstrs_is_sext_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_sext_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.SEXT false (MiscInstrs_is_sext_state_send w)
      (MiscInstrs_is_sext_memory_sends w) (MiscInstrs_is_sext_memory_receives w) := by
  refine alu_row (imm := true) (kept := false) (hold := []) (hnew := []) (high := []) (high' := [])
      ctx (by decide) sext_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_one.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, ib, ic, sub_zero, mul_one, one_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have enc := Bridge.Integer.sext_computes_alu w hw ib ic (hc rfl).2
  rw [ports] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.MiscInstrs.MiscInstrs_is_ext in
/-- A satisfying `MiscInstrs_is_ext` row performs the step of the EXT at its program counter. -/
theorem ext_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_ext_fetch w ∈ T) (state : At s (MiscInstrs_is_ext_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_ext_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.EXT false (MiscInstrs_is_ext_state_send w)
      (MiscInstrs_is_ext_memory_sends w) (MiscInstrs_is_ext_memory_receives w) := by
  refine alu_row (imm := true) (kept := false) (hold := []) (hnew := []) (high := []) (high' := [])
      ctx (by decide) ext_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_one.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, ib, ic, sub_zero, mul_one, one_mul,
        Chips.MiscInstrs.byte_shr_carry.rel] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨-, enc⟩ := Bridge.Integer.ext_computes w hw ib ic (hc rfl).1
  rw [ports] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.MiscInstrs.MiscInstrs_is_ins in
/-- A satisfying `MiscInstrs_is_ins` row performs the step of the INS at its program counter. -/
theorem ins_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_ins_fetch w ∈ T) (state : At s (MiscInstrs_is_ins_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_ins_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.INS false (MiscInstrs_is_ins_state_send w)
      (MiscInstrs_is_ins_memory_sends w) (MiscInstrs_is_ins_memory_receives w) := by
  refine alu_row (imm := true) (kept := false) (hold := []) (hnew := []) (high := []) (high' := [])
      ctx (by decide) ins_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_one.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, constraints_13, constraints_14,
        constraints_15, ib, ic, sub_zero, mul_one, one_mul,
        Chips.MiscInstrs.byte_shr_carry.rel] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨-, -, enc⟩ := Bridge.Integer.ins_computes w hw ib ic (hc rfl).1
  rw [ports] at enc
  exact ⟨trivial, fun _ _ => enc, (fun h => absurd h (by decide))⟩

open Chips.MiscInstrs.MiscInstrs_is_madd in
/-- A satisfying `MiscInstrs_is_madd` row performs the step of the MADD at its program counter. -/
theorem madd_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_madd_fetch w ∈ T) (state : At s (MiscInstrs_is_madd_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_madd_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MADD true (MiscInstrs_is_madd_state_send w)
      (MiscInstrs_is_madd_memory_sends w) (MiscInstrs_is_madd_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) ctx (by decide) madd_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by decide))
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] ∧
      in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
        one_mul, zero_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.madd_computes w hw ib ic
  rw [ports.1, ports.2] at lo high
  exact ⟨trivial, fun h e => by rw [← e rfl]; exact lo, fun _ => high⟩

open Chips.MiscInstrs.MiscInstrs_is_maddu in
/-- A satisfying `MiscInstrs_is_maddu` row performs the step of the MADDU at its program counter. -/
theorem maddu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_maddu_fetch w ∈ T) (state : At s (MiscInstrs_is_maddu_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_maddu_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MADDU true (MiscInstrs_is_maddu_state_send w)
      (MiscInstrs_is_maddu_memory_sends w) (MiscInstrs_is_maddu_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) ctx (by decide) maddu_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by decide))
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] ∧
      in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
        one_mul, zero_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.maddu_computes w hw ib ic
  rw [ports.1, ports.2] at lo high
  exact ⟨trivial, fun h e => by rw [← e rfl]; exact lo, fun _ => high⟩

open Chips.MiscInstrs.MiscInstrs_is_msub in
/-- A satisfying `MiscInstrs_is_msub` row performs the step of the MSUB at its program counter. -/
theorem msub_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_msub_fetch w ∈ T) (state : At s (MiscInstrs_is_msub_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_msub_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MSUB true (MiscInstrs_is_msub_state_send w)
      (MiscInstrs_is_msub_memory_sends w) (MiscInstrs_is_msub_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) ctx (by decide) msub_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by decide))
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] ∧
      in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
        one_mul, zero_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.msub_computes w hw ib ic
  rw [ports.1, ports.2] at lo high
  exact ⟨trivial, fun h e => by rw [← e rfl]; exact lo, fun _ => high⟩

open Chips.MiscInstrs.MiscInstrs_is_msubu in
/-- A satisfying `MiscInstrs_is_msubu` row performs the step of the MSUBU at its program counter. -/
theorem msubu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_msubu_fetch w ∈ T) (state : At s (MiscInstrs_is_msubu_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_msubu_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.MSUBU true (MiscInstrs_is_msubu_state_send w)
      (MiscInstrs_is_msubu_memory_sends w) (MiscInstrs_is_msubu_memory_receives w) := by
  refine alu_row (imm := false) (kept := false) ctx (by decide) msubu_form
    (fun h => absurd h (by decide)) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun _ => ⟨_, _, _, _, rfl, rfl⟩) (fun h => absurd h (by decide))
    fun _ ib ic hc => ?_
  have ic := ic.trans (flag_zero.mpr rfl)
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] ∧
      in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
        one_mul, zero_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩,
      sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨lo, high⟩ := Bridge.Integer.msubu_computes w hw ib ic
  rw [ports.1, ports.2] at lo high
  exact ⟨trivial, fun h e => by rw [← e rfl]; exact lo, fun _ => high⟩

open Chips.MiscInstrs.MiscInstrs_is_teq in
/-- A satisfying `MiscInstrs_is_teq` row performs the step of the TEQ at its program counter. The
    two
operands differ and the ISA model does not trap. -/
theorem teq_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MiscInstrs_is_teq_fetch w ∈ T) (state : At s (MiscInstrs_is_teq_state_receive w))
    (regs : ∀ m ∈ MiscInstrs_is_teq_memory_sends w, Holds s m) :
    AluStep p s s' Isa.Opc.TEQ false (MiscInstrs_is_teq_state_send w)
      (MiscInstrs_is_teq_memory_sends w) (MiscInstrs_is_teq_memory_receives w) := by
  refine alu_row (imm := true) (kept := true) (hold := []) (hnew := []) (high := []) (high' := [])
      ctx (by decide) teq_form
    (fun _ _ _ _ _ => rfl) lookup state regs rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun h => absurd h (by decide)) (fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)
    fun _ ib ic hc => ?_
  have ports : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, ib, sub_zero, mul_one, one_mul] at h
    casesm* _ ∧ _
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  obtain ⟨ne, keep, -⟩ := Bridge.Integer.teq_computes w hw ib
  rw [ports] at ne
  exact ⟨ne, keep, (fun h => absurd h (by decide))⟩

end ZirenDet.Step
