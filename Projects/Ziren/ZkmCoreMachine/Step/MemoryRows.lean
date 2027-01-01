import Projects.Ziren.ZkmCoreMachine.Step.Memory
import Projects.Ziren.ZkmCoreMachine.Step.Extraction
import Projects.Ziren.ZkmCoreMachine.Integer.Load

/-! The rows of the load and store chips. Each theorem takes a satisfying row, the Program tuple
it sends as a member of the table, the State tuple it receives as the program counters of `s`,
and the Memory tuples it consumes as registers and memory words of `s`. -/

namespace ZirenDet.Step
open ZirenDet

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

open Chips.LoadWord.LoadWord_is_lw in
/-- A satisfying `LoadWord_is_lw` row performs the step of the LW at its program counter. -/
theorem lw_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadWord_is_lw_fetch w ∈ T) (state : At s (LoadWord_is_lw_state_receive w))
    (regs : ∀ m ∈ LoadWord_is_lw_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadWord_is_lw_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LW (· = 0) (LoadWord_is_lw_state_send w)
      (LoadWord_is_lw_memory_sends w) (LoadWord_is_lw_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lw_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, -, keep, -⟩ := Bridge.Integer.lw_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.LoadWord.LoadWord_is_ll in
/-- A satisfying `LoadWord_is_ll` row performs the step of the LL at its program counter. -/
theorem ll_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadWord_is_ll_fetch w ∈ T) (state : At s (LoadWord_is_ll_state_receive w))
    (regs : ∀ m ∈ LoadWord_is_ll_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadWord_is_ll_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LL (· = 0) (LoadWord_is_ll_state_send w)
      (LoadWord_is_ll_memory_sends w) (LoadWord_is_ll_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) ll_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, -, keep, -⟩ := Bridge.Integer.ll_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.LoadNarrow.LoadNarrow_is_lb in
/-- A satisfying `LoadNarrow_is_lb` row performs the step of the LB at its program counter. -/
theorem lb_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadNarrow_is_lb_fetch w ∈ T) (state : At s (LoadNarrow_is_lb_state_receive w))
    (regs : ∀ m ∈ LoadNarrow_is_lb_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadNarrow_is_lb_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LB (fun _ => True) (LoadNarrow_is_lb_state_send w)
      (LoadNarrow_is_lb_memory_sends w) (LoadNarrow_is_lb_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lb_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, -, keep, -⟩ := Bridge.Integer.lb_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.LoadNarrow.LoadNarrow_is_lbu in
/-- A satisfying `LoadNarrow_is_lbu` row performs the step of the LBU at its program counter. -/
theorem lbu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadNarrow_is_lbu_fetch w ∈ T) (state : At s (LoadNarrow_is_lbu_state_receive w))
    (regs : ∀ m ∈ LoadNarrow_is_lbu_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadNarrow_is_lbu_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LBU (fun _ => True) (LoadNarrow_is_lbu_state_send w)
      (LoadNarrow_is_lbu_memory_sends w) (LoadNarrow_is_lbu_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lbu_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, -, keep, -⟩ := Bridge.Integer.lbu_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.LoadNarrow.LoadNarrow_is_lh in
/-- A satisfying `LoadNarrow_is_lh` row performs the step of the LH at its program counter. -/
theorem lh_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadNarrow_is_lh_fetch w ∈ T) (state : At s (LoadNarrow_is_lh_state_receive w))
    (regs : ∀ m ∈ LoadNarrow_is_lh_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadNarrow_is_lh_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LH (fun k => k % 2 = 0) (LoadNarrow_is_lh_state_send w)
      (LoadNarrow_is_lh_memory_sends w) (LoadNarrow_is_lh_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lh_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, -, keep, -⟩ := Bridge.Integer.lh_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.LoadNarrow.LoadNarrow_is_lhu in
/-- A satisfying `LoadNarrow_is_lhu` row performs the step of the LHU at its program counter. -/
theorem lhu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LoadNarrow_is_lhu_fetch w ∈ T) (state : At s (LoadNarrow_is_lhu_state_receive w))
    (regs : ∀ m ∈ LoadNarrow_is_lhu_memory_sends w, Holds s m)
    (mem : ∀ m ∈ LoadNarrow_is_lhu_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LHU (fun k => k % 2 = 0) (LoadNarrow_is_lhu_state_send w)
      (LoadNarrow_is_lhu_memory_sends w) (LoadNarrow_is_lhu_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lhu_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, -, keep, -⟩ := Bridge.Integer.lhu_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.MemoryUnaligned.MemoryUnaligned_is_lwl in
/-- A satisfying `MemoryUnaligned_is_lwl` row performs the step of the LWL at its program counter. -/
theorem lwl_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MemoryUnaligned_is_lwl_fetch w ∈ T) (state : At s (MemoryUnaligned_is_lwl_state_receive w))
    (regs : ∀ m ∈ MemoryUnaligned_is_lwl_memory_sends w, Holds s m)
    (mem : ∀ m ∈ MemoryUnaligned_is_lwl_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LWL (fun _ => True) (MemoryUnaligned_is_lwl_state_send w)
      (MemoryUnaligned_is_lwl_memory_sends w) (MemoryUnaligned_is_lwl_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lwl_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, -, keep, -⟩ := Bridge.Integer.lwl_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.MemoryUnaligned.MemoryUnaligned_is_lwr in
/-- A satisfying `MemoryUnaligned_is_lwr` row performs the step of the LWR at its program counter. -/
theorem lwr_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MemoryUnaligned_is_lwr_fetch w ∈ T) (state : At s (MemoryUnaligned_is_lwr_state_receive w))
    (regs : ∀ m ∈ MemoryUnaligned_is_lwr_memory_sends w, Holds s m)
    (mem : ∀ m ∈ MemoryUnaligned_is_lwr_memory_sends w, Stores s m) :
    LoadStep p s s' Isa.Opc.LWR (fun _ => True) (MemoryUnaligned_is_lwr_state_send w)
      (MemoryUnaligned_is_lwr_memory_sends w) (MemoryUnaligned_is_lwr_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine load_row ctx (by decide) lwr_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, -, keep, -⟩ := Bridge.Integer.lwr_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.StoreWord.StoreWord_is_sw in
/-- A satisfying `StoreWord_is_sw` row performs the step of the SW at its program counter. -/
theorem sw_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : StoreWord_is_sw_fetch w ∈ T) (state : At s (StoreWord_is_sw_state_receive w))
    (regs : ∀ m ∈ StoreWord_is_sw_memory_sends w, Holds s m)
    (mem : ∀ m ∈ StoreWord_is_sw_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SW (· = 0) false (StoreWord_is_sw_state_send w)
      (StoreWord_is_sw_memory_sends w) (StoreWord_is_sw_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) sw_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, keep, -, -⟩ := Bridge.Integer.sw_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.StoreWord.StoreWord_is_sc in
/-- A satisfying `StoreWord_is_sc` row performs the step of the SC at its program counter. -/
theorem sc_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : StoreWord_is_sc_fetch w ∈ T) (state : At s (StoreWord_is_sc_state_receive w))
    (regs : ∀ m ∈ StoreWord_is_sc_memory_sends w, Holds s m)
    (mem : ∀ m ∈ StoreWord_is_sc_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SC (· = 0) true (StoreWord_is_sc_state_send w)
      (StoreWord_is_sc_memory_sends w) (StoreWord_is_sc_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) sc_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, keep, -, -⟩ := Bridge.Integer.sc_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.StoreNarrow.StoreNarrow_is_sb in
/-- A satisfying `StoreNarrow_is_sb` row performs the step of the SB at its program counter. -/
theorem sb_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : StoreNarrow_is_sb_fetch w ∈ T) (state : At s (StoreNarrow_is_sb_state_receive w))
    (regs : ∀ m ∈ StoreNarrow_is_sb_memory_sends w, Holds s m)
    (mem : ∀ m ∈ StoreNarrow_is_sb_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SB (fun _ => True) false (StoreNarrow_is_sb_state_send w)
      (StoreNarrow_is_sb_memory_sends w) (StoreNarrow_is_sb_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) sb_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, keep, -, -⟩ := Bridge.Integer.sb_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.StoreNarrow.StoreNarrow_is_sh in
/-- A satisfying `StoreNarrow_is_sh` row performs the step of the SH at its program counter. -/
theorem sh_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : StoreNarrow_is_sh_fetch w ∈ T) (state : At s (StoreNarrow_is_sh_state_receive w))
    (regs : ∀ m ∈ StoreNarrow_is_sh_memory_sends w, Holds s m)
    (mem : ∀ m ∈ StoreNarrow_is_sh_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SH (fun k => k % 2 = 0) false (StoreNarrow_is_sh_state_send w)
      (StoreNarrow_is_sh_memory_sends w) (StoreNarrow_is_sh_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) sh_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, al, enc, keep, -, -⟩ := Bridge.Integer.sh_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, al, enc, keep⟩

open Chips.MemoryUnaligned.MemoryUnaligned_is_swl in
/-- A satisfying `MemoryUnaligned_is_swl` row performs the step of the SWL at its program counter. -/
theorem swl_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MemoryUnaligned_is_swl_fetch w ∈ T) (state : At s (MemoryUnaligned_is_swl_state_receive w))
    (regs : ∀ m ∈ MemoryUnaligned_is_swl_memory_sends w, Holds s m)
    (mem : ∀ m ∈ MemoryUnaligned_is_swl_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SWL (fun _ => True) false (MemoryUnaligned_is_swl_state_send w)
      (MemoryUnaligned_is_swl_memory_sends w) (MemoryUnaligned_is_swl_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) swl_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, keep, -, -⟩ := Bridge.Integer.swl_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

open Chips.MemoryUnaligned.MemoryUnaligned_is_swr in
/-- A satisfying `MemoryUnaligned_is_swr` row performs the step of the SWR at its program counter. -/
theorem swr_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : MemoryUnaligned_is_swr_fetch w ∈ T) (state : At s (MemoryUnaligned_is_swr_state_receive w))
    (regs : ∀ m ∈ MemoryUnaligned_is_swr_memory_sends w, Holds s m)
    (mem : ∀ m ∈ MemoryUnaligned_is_swr_memory_sends w, Stores s m) :
    StoreStep p s s' Isa.Opc.SWR (fun _ => True) false (MemoryUnaligned_is_swr_state_send w)
      (MemoryUnaligned_is_swr_memory_sends w) (MemoryUnaligned_is_swr_memory_receives w) := by
  have addr : in_mem_read_0_addr w =
      w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30 := by
    have h := hw
    simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at h
    casesm* _ ∧ _
    exact sub_eq_zero.mp (by assumption)
  refine store_row ctx (by decide) swr_form lookup state regs mem rfl (by decide) rfl rfl rfl
    rfl fun hc hz => ?_
  obtain ⟨acc, enc, keep, -, -⟩ := Bridge.Integer.swr_computes w hw hc
  exact ⟨by rw [← addr]; exact acc, trivial, enc, keep⟩

end ZirenDet.Step
