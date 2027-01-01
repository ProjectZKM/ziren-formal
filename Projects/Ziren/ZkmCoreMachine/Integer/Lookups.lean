-- Generated from the pinned Ziren AIR by Integer/check.py.
import Projects.Ziren.ZkmCoreMachine.Integer.Table
import Projects.Ziren.ZkmCoreMachine.Integer.Extraction


namespace ZirenDet.Bridge.Integer
open ZirenDet

open Chips.AddSubImm.AddSubImm_is_add in
/-- Every active byte send of a satisfying `AddSubImm_is_add` row is in the table. -/
theorem AddSubImm_is_add_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ AddSubImm_is_add_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0] at hw
  casesm* _ ∧ _
  unfold AddSubImm_is_add_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 2) -
    w.v29) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 3) -
    w.v24) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.AddSubImm.AddSubImm_is_sub in
/-- Every active byte send of a satisfying `AddSubImm_is_sub` row is in the table. -/
theorem AddSubImm_is_sub_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ AddSubImm_is_sub_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0] at hw
  casesm* _ ∧ _
  unfold AddSubImm_is_sub_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 2) -
    w.v29) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 3) -
    w.v24) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.BitwiseImm.BitwiseImm_is_and in
/-- Every active byte send of a satisfying `BitwiseImm_is_and` row is in the table. -/
theorem BitwiseImm_is_and_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ BitwiseImm_is_and_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold BitwiseImm_is_and_sends
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v25 * w.v2) (x1 := w.v11 *
    w.v2) (x2 := w.v20 * w.v2) (link! (w.v25) h) (link! (w.v11) h) (link! (w.v20) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v26 * w.v2) (x1 := w.v12 *
    w.v2) (x2 := w.v21 * w.v2) (link! (w.v26) h) (link! (w.v12) h) (link! (w.v21) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v27 * w.v2) (x1 := w.v13 *
    w.v2) (x2 := w.v22 * w.v2) (link! (w.v27) h) (link! (w.v13) h) (link! (w.v22) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v28 * w.v2) (x1 := w.v14 *
    w.v2) (x2 := w.v23 * w.v2) (link! (w.v28) h) (link! (w.v14) h) (link! (w.v23) h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 2) -
    w.v29) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 3) -
    w.v24) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.BitwiseImm.BitwiseImm_is_or in
/-- Every active byte send of a satisfying `BitwiseImm_is_or` row is in the table. -/
theorem BitwiseImm_is_or_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ BitwiseImm_is_or_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_or.rel] at hw
  casesm* _ ∧ _
  unfold BitwiseImm_is_or_sends
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v25 * w.v2) (x1 := w.v11 *
    w.v2) (x2 := w.v20 * w.v2) (link! (w.v25) h) (link! (w.v11) h) (link! (w.v20) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v26 * w.v2) (x1 := w.v12 *
    w.v2) (x2 := w.v21 * w.v2) (link! (w.v26) h) (link! (w.v12) h) (link! (w.v21) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v27 * w.v2) (x1 := w.v13 *
    w.v2) (x2 := w.v22 * w.v2) (link! (w.v27) h) (link! (w.v13) h) (link! (w.v22) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v28 * w.v2) (x1 := w.v14 *
    w.v2) (x2 := w.v23 * w.v2) (link! (w.v28) h) (link! (w.v14) h) (link! (w.v23) h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 2) -
    w.v29) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 3) -
    w.v24) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.BitwiseImm.BitwiseImm_is_xor in
/-- Every active byte send of a satisfying `BitwiseImm_is_xor` row is in the table. -/
theorem BitwiseImm_is_xor_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ BitwiseImm_is_xor_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_xor.rel] at hw
  casesm* _ ∧ _
  unfold BitwiseImm_is_xor_sends
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v25 * w.v2) (x1 := w.v11 *
    w.v2) (x2 := w.v20 * w.v2) (link! (w.v25) h) (link! (w.v11) h) (link! (w.v20) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v26 * w.v2) (x1 := w.v12 *
    w.v2) (x2 := w.v21 * w.v2) (link! (w.v26) h) (link! (w.v12) h) (link! (w.v21) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v27 * w.v2) (x1 := w.v13 *
    w.v2) (x2 := w.v22 * w.v2) (link! (w.v27) h) (link! (w.v13) h) (link! (w.v22) h) fact!) ?_
  refine next (fun (h : (w.v2 : F) = 1) => bitwise_member (x0 := w.v28 * w.v2) (x1 := w.v14 *
    w.v2) (x2 := w.v23 * w.v2) (link! (w.v28) h) (link! (w.v14) h) (link! (w.v23) h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 2) -
    w.v29) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v8 * 65536) + w.v7) + 3) -
    w.v24) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.LtImm.LtImm_is_slt in
/-- Every active byte send of a satisfying `LtImm_is_slt` row is in the table. -/
theorem LtImm_is_slt_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LtImm_is_slt_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold LtImm_is_slt_sends
  refine next (fun (h : (1 : F) = 1) => mask_member (h := w.v339) fact! fact! fact! fact! fact!)
    ?_
  refine next (fun (h : (1 : F) = 1) => mask_member (h := w.v340) fact! fact! fact! fact! fact!)
    ?_
  refine next (fun (h : (1 : F) = 1) => compare_member fact! fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v6 * 65536) + w.v5) + 2) -
    w.v27) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v6 * 65536) + w.v5) + 3) -
    w.v22) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.LtImm.LtImm_is_sltu in
/-- Every active byte send of a satisfying `LtImm_is_sltu` row is in the table. -/
theorem LtImm_is_sltu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LtImm_is_sltu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold LtImm_is_sltu_sends
  refine next (fun (h : (1 : F) = 1) => mask_member (h := w.v344) fact! fact! fact! fact! fact!)
    ?_
  refine next (fun (h : (1 : F) = 1) => mask_member (h := w.v345) fact! fact! fact! fact! fact!)
    ?_
  refine next (fun (h : (1 : F) = 1) => compare_member fact! fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v6 * 65536) + w.v5) + 2) -
    w.v27) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v6 * 65536) + w.v5) + 3) -
    w.v22) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftLeftImm.ShiftLeftImm in
/-- Every active byte send of a satisfying `ShiftLeftImm` row is in the table. -/
theorem ShiftLeftImm_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftLeftImm_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold ShiftLeftImm_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v23 * 65536) + w.v22) + 2)
    - w.v41) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v23 * 65536) + w.v22) + 3)
    - w.v36) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRight.ShiftRight_is_ror in
/-- Every active byte send of a satisfying `ShiftRight_is_ror` row is in the table. -/
theorem ShiftRight_is_ror_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRight_is_ror_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRight_is_ror_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v425) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 1)
    - w.v84) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRight.ShiftRight_is_sra in
/-- Every active byte send of a satisfying `ShiftRight_is_sra` row is in the table. -/
theorem ShiftRight_is_sra_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRight_is_sra_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRight_is_sra_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v429) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 1)
    - w.v84) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRight.ShiftRight_is_srl in
/-- Every active byte send of a satisfying `ShiftRight_is_srl` row is in the table. -/
theorem ShiftRight_is_srl_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRight_is_srl_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRight_is_srl_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v421) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 1)
    - w.v84) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRightImm.ShiftRightImm_is_ror in
/-- Every active byte send of a satisfying `ShiftRightImm_is_ror` row is in the table. -/
theorem ShiftRightImm_is_ror_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRightImm_is_ror_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRightImm_is_ror_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v415) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRightImm.ShiftRightImm_is_sra in
/-- Every active byte send of a satisfying `ShiftRightImm_is_sra` row is in the table. -/
theorem ShiftRightImm_is_sra_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRightImm_is_sra_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRightImm_is_sra_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v419) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.ShiftRightImm.ShiftRightImm_is_srl in
/-- Every active byte send of a satisfying `ShiftRightImm_is_srl` row is in the table. -/
theorem ShiftRightImm_is_srl_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ ShiftRightImm_is_srl_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold ShiftRightImm_is_srl_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v411) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v21) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v45) (x3 := w.v37) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v20) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v44) (x3 := w.v36) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v19) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v43) (x3 := w.v35) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v18) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v42) (x3 := w.v34) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v17) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v41) (x3 := w.v33) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v16) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v40) (x3 := w.v32) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v15) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v39) (x3 := w.v31) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v14) (x1 := (w.v47 + (w.v48 * 2)) +
    (w.v49 * 4)) (x2 := w.v38) (x3 := w.v30) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 2)
    - w.v79) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v61 * 65536) + w.v60) + 3)
    - w.v74) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.CloClz.CloClz_is_clz in
/-- Every active byte send of a satisfying `CloClz_is_clz` row is in the table. -/
theorem CloClz_is_clz_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ CloClz_is_clz_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.CloClz.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold CloClz_is_clz_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => less_member fact! (by decide) (below (n := 33) rfl fact!))
    ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v68 * 65536) + w.v67) + 2)
    - w.v89) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v68 * 65536) + w.v67) + 3)
    - w.v84) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => sign_member (r := w.v433) (pull_zero (x := w.v55 *
    (w.v55 - 1)) (link! 0 h) fact!) (pull_le (x := w.v433 * (1 - w.v10)) (link! (w.v433) h) fact!)
    (pull_zero (x := (1 - w.v10) * (w.v9 - ((w.v55 * 128) + w.v433))) (link! (w.v9 - (w.v55 * 128
    + w.v433)) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v30 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v54 * (1 - w.v10)) (x3 := w.v46
    * (1 - w.v10)) (link! (w.v30) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v54) h)
    (link! (w.v46) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v29 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v53 * (1 - w.v10)) (x3 := w.v45
    * (1 - w.v10)) (link! (w.v29) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v53) h)
    (link! (w.v45) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v28 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v52 * (1 - w.v10)) (x3 := w.v44
    * (1 - w.v10)) (link! (w.v28) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v52) h)
    (link! (w.v44) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v27 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v51 * (1 - w.v10)) (x3 := w.v43
    * (1 - w.v10)) (link! (w.v27) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v51) h)
    (link! (w.v43) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v26 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v50 * (1 - w.v10)) (x3 := w.v42
    * (1 - w.v10)) (link! (w.v26) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v50) h)
    (link! (w.v42) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v25 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v49 * (1 - w.v10)) (x3 := w.v41
    * (1 - w.v10)) (link! (w.v25) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v49) h)
    (link! (w.v41) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v24 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v48 * (1 - w.v10)) (x3 := w.v40
    * (1 - w.v10)) (link! (w.v24) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v48) h)
    (link! (w.v40) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v23 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v47 * (1 - w.v10)) (x3 := w.v39
    * (1 - w.v10)) (link! (w.v23) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v47) h)
    (link! (w.v39) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v23 * (1 - w.v10))
    (link! (w.v23) h) fact!) (pull_le (x := w.v24 * (1 - w.v10)) (link! (w.v24) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v25 * (1 - w.v10))
    (link! (w.v25) h) fact!) (pull_le (x := w.v26 * (1 - w.v10)) (link! (w.v26) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v27 * (1 - w.v10))
    (link! (w.v27) h) fact!) (pull_le (x := w.v28 * (1 - w.v10)) (link! (w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v29 * (1 - w.v10))
    (link! (w.v29) h) fact!) (pull_le (x := w.v30 * (1 - w.v10)) (link! (w.v30) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v31 * (1 - w.v10))
    (link! (w.v31) h) fact!) (pull_le (x := w.v32 * (1 - w.v10)) (link! (w.v32) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v33 * (1 - w.v10))
    (link! (w.v33) h) fact!) (pull_le (x := w.v34 * (1 - w.v10)) (link! (w.v34) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v35 * (1 - w.v10))
    (link! (w.v35) h) fact!) (pull_le (x := w.v36 * (1 - w.v10)) (link! (w.v36) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v37 * (1 - w.v10))
    (link! (w.v37) h) fact!) (pull_le (x := w.v38 * (1 - w.v10)) (link! (w.v38) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v39 * (1 - w.v10))
    (link! (w.v39) h) fact!) (pull_le (x := w.v40 * (1 - w.v10)) (link! (w.v40) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v41 * (1 - w.v10))
    (link! (w.v41) h) fact!) (pull_le (x := w.v42 * (1 - w.v10)) (link! (w.v42) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v43 * (1 - w.v10))
    (link! (w.v43) h) fact!) (pull_le (x := w.v44 * (1 - w.v10)) (link! (w.v44) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v45 * (1 - w.v10))
    (link! (w.v45) h) fact!) (pull_le (x := w.v46 * (1 - w.v10)) (link! (w.v46) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v47 * (1 - w.v10))
    (link! (w.v47) h) fact!) (pull_le (x := w.v48 * (1 - w.v10)) (link! (w.v48) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v49 * (1 - w.v10))
    (link! (w.v49) h) fact!) (pull_le (x := w.v50 * (1 - w.v10)) (link! (w.v50) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v51 * (1 - w.v10))
    (link! (w.v51) h) fact!) (pull_le (x := w.v52 * (1 - w.v10)) (link! (w.v52) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v53 * (1 - w.v10))
    (link! (w.v53) h) fact!) (pull_le (x := w.v54 * (1 - w.v10)) (link! (w.v54) h) fact!)) ?_
  exact nofun

open Chips.CloClzClo.CloClzClo_is_clo in
/-- Every active byte send of a satisfying `CloClzClo_is_clo` row is in the table. -/
theorem CloClzClo_is_clo_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ CloClzClo_is_clo_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.CloClzClo.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold CloClzClo_is_clo_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => less_member fact! (by decide) (below (n := 33) rfl fact!))
    ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v68 * 65536) + w.v67) + 2)
    - w.v89) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v68 * 65536) + w.v67) + 3)
    - w.v84) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => sign_member (r := w.v433) (pull_zero (x := w.v55 *
    (w.v55 - 1)) (link! 0 h) fact!) (pull_le (x := w.v433 * (1 - w.v10)) (link! (w.v433) h) fact!)
    (pull_zero (x := (1 - w.v10) * (w.v9 - ((w.v55 * 128) + w.v433))) (link! (w.v9 - (w.v55 * 128
    + w.v433)) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v30 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v54 * (1 - w.v10)) (x3 := w.v46
    * (1 - w.v10)) (link! (w.v30) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v54) h)
    (link! (w.v46) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v29 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v53 * (1 - w.v10)) (x3 := w.v45
    * (1 - w.v10)) (link! (w.v29) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v53) h)
    (link! (w.v45) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v28 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v52 * (1 - w.v10)) (x3 := w.v44
    * (1 - w.v10)) (link! (w.v28) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v52) h)
    (link! (w.v44) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v27 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v51 * (1 - w.v10)) (x3 := w.v43
    * (1 - w.v10)) (link! (w.v27) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v51) h)
    (link! (w.v43) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v26 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v50 * (1 - w.v10)) (x3 := w.v42
    * (1 - w.v10)) (link! (w.v26) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v50) h)
    (link! (w.v42) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v25 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v49 * (1 - w.v10)) (x3 := w.v41
    * (1 - w.v10)) (link! (w.v25) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v49) h)
    (link! (w.v41) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v24 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v48 * (1 - w.v10)) (x3 := w.v40
    * (1 - w.v10)) (link! (w.v24) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v48) h)
    (link! (w.v40) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => shift_member (x0 := w.v23 * (1 - w.v10)) (x1 :=
    ((w.v56 + (w.v57 * 2)) + (w.v58 * 4)) * (1 - w.v10)) (x2 := w.v47 * (1 - w.v10)) (x3 := w.v39
    * (1 - w.v10)) (link! (w.v23) h) (link! (w.v56 + w.v57 * 2 + w.v58 * 4) h) (link! (w.v47) h)
    (link! (w.v39) h) fact!) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v23 * (1 - w.v10))
    (link! (w.v23) h) fact!) (pull_le (x := w.v24 * (1 - w.v10)) (link! (w.v24) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v25 * (1 - w.v10))
    (link! (w.v25) h) fact!) (pull_le (x := w.v26 * (1 - w.v10)) (link! (w.v26) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v27 * (1 - w.v10))
    (link! (w.v27) h) fact!) (pull_le (x := w.v28 * (1 - w.v10)) (link! (w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v29 * (1 - w.v10))
    (link! (w.v29) h) fact!) (pull_le (x := w.v30 * (1 - w.v10)) (link! (w.v30) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v31 * (1 - w.v10))
    (link! (w.v31) h) fact!) (pull_le (x := w.v32 * (1 - w.v10)) (link! (w.v32) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v33 * (1 - w.v10))
    (link! (w.v33) h) fact!) (pull_le (x := w.v34 * (1 - w.v10)) (link! (w.v34) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v35 * (1 - w.v10))
    (link! (w.v35) h) fact!) (pull_le (x := w.v36 * (1 - w.v10)) (link! (w.v36) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v37 * (1 - w.v10))
    (link! (w.v37) h) fact!) (pull_le (x := w.v38 * (1 - w.v10)) (link! (w.v38) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v39 * (1 - w.v10))
    (link! (w.v39) h) fact!) (pull_le (x := w.v40 * (1 - w.v10)) (link! (w.v40) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v41 * (1 - w.v10))
    (link! (w.v41) h) fact!) (pull_le (x := w.v42 * (1 - w.v10)) (link! (w.v42) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v43 * (1 - w.v10))
    (link! (w.v43) h) fact!) (pull_le (x := w.v44 * (1 - w.v10)) (link! (w.v44) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v45 * (1 - w.v10))
    (link! (w.v45) h) fact!) (pull_le (x := w.v46 * (1 - w.v10)) (link! (w.v46) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v47 * (1 - w.v10))
    (link! (w.v47) h) fact!) (pull_le (x := w.v48 * (1 - w.v10)) (link! (w.v48) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v49 * (1 - w.v10))
    (link! (w.v49) h) fact!) (pull_le (x := w.v50 * (1 - w.v10)) (link! (w.v50) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v51 * (1 - w.v10))
    (link! (w.v51) h) fact!) (pull_le (x := w.v52 * (1 - w.v10)) (link! (w.v52) h) fact!)) ?_
  refine next (fun (h : (1 - w.v10 : F) = 1) => u8_member (pull_le (x := w.v53 * (1 - w.v10))
    (link! (w.v53) h) fact!) (pull_le (x := w.v54 * (1 - w.v10)) (link! (w.v54) h) fact!)) ?_
  exact nofun

open Chips.MovCond.MovCond_is_meq in
/-- Every active byte send of a satisfying `MovCond_is_meq` row is in the table. -/
theorem MovCond_is_meq_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MovCond_is_meq_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold MovCond_is_meq_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v24 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 2) - w.v39) - 1) * (1 - w.v24)) (link! (1 + w.v12 + w.v13 * 65536 - w.v39) h) fact!))
    ?_
  refine next (fun (h : (1 - w.v25 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 1) - w.v44) - 1) * (1 - w.v25)) (link! (w.v12 + w.v13 * 65536 - w.v44) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v13 * 65536) + w.v12) + 3)
    - w.v34) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MovCond.MovCond_is_mne in
/-- Every active byte send of a satisfying `MovCond_is_mne` row is in the table. -/
theorem MovCond_is_mne_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MovCond_is_mne_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold MovCond_is_mne_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v24 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 2) - w.v39) - 1) * (1 - w.v24)) (link! (1 + w.v12 + w.v13 * 65536 - w.v39) h) fact!))
    ?_
  refine next (fun (h : (1 - w.v25 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 1) - w.v44) - 1) * (1 - w.v25)) (link! (w.v12 + w.v13 * 65536 - w.v44) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v13 * 65536) + w.v12) + 3)
    - w.v34) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MovCond.MovCond_is_wsbh in
/-- Every active byte send of a satisfying `MovCond_is_wsbh` row is in the table. -/
theorem MovCond_is_wsbh_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MovCond_is_wsbh_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold MovCond_is_wsbh_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v24 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 2) - w.v39) - 1) * (1 - w.v24)) (link! (1 + w.v12 + w.v13 * 65536 - w.v39) h) fact!))
    ?_
  refine next (fun (h : (1 - w.v25 : F) = 1) => u16_member (pull_le (x := (((((w.v13 * 65536) +
    w.v12) + 1) - w.v44) - 1) * (1 - w.v25)) (link! (w.v12 + w.v13 * 65536 - w.v44) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v13 * 65536) + w.v12) + 3)
    - w.v34) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_beq in
/-- Every active byte send of a satisfying `Branch_is_beq` row is in the table. -/
theorem Branch_is_beq_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_beq_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_beq_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_bgez in
/-- Every active byte send of a satisfying `Branch_is_bgez` row is in the table. -/
theorem Branch_is_bgez_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_bgez_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_bgez_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v382) fact! fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_bgtz in
/-- Every active byte send of a satisfying `Branch_is_bgtz` row is in the table. -/
theorem Branch_is_bgtz_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_bgtz_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_bgtz_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v376) fact! fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_blez in
/-- Every active byte send of a satisfying `Branch_is_blez` row is in the table. -/
theorem Branch_is_blez_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_blez_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_blez_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v370) fact! fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_bltz in
/-- Every active byte send of a satisfying `Branch_is_bltz` row is in the table. -/
theorem Branch_is_bltz_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_bltz_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_bltz_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v364) fact! fact! fact!) ?_
  exact nofun

open Chips.Branch.Branch_is_bne in
/-- Every active byte send of a satisfying `Branch_is_bne` row is in the table. -/
theorem Branch_is_bne_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Branch_is_bne_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Branch_is_bne_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 - w.v29 : F) = 1) => less_member (pull_le (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v28 * (1 - w.v29))
    (link! (w.v28) h) fact!))) ?_
  refine next (fun (h : (1 - w.v34 : F) = 1) => less_member (pull_le (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v33 * (1 - w.v34))
    (link! (w.v33) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.Mul.Mul_is_mul in
/-- Every active byte send of a satisfying `Mul_is_mul` row is in the table. -/
theorem Mul_is_mul_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Mul_is_mul_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  unfold Mul_is_mul_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v391) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v392) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 2)
    - w.v64) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 1)
    - w.v69) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 3)
    - w.v59) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u16_member (pull_le (x := w.v41 * w.v43) (link!
    (w.v41) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => clock_member (pull_le (x := w.v42 * w.v43) (link!
    (w.v42) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v30 * w.v43) (link! (w.v30)
    h) fact!) (pull_le (x := w.v31 * w.v43) (link! (w.v31) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v32 * w.v43) (link! (w.v32)
    h) fact!) (pull_le (x := w.v33 * w.v43) (link! (w.v33) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v34 * w.v43) (link! (w.v34)
    h) fact!) (pull_le (x := w.v35 * w.v43) (link! (w.v35) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v36 * w.v43) (link! (w.v36)
    h) fact!) (pull_le (x := w.v37 * w.v43) (link! (w.v37) h) fact!)) ?_
  exact nofun

open Chips.Mul.Mul_is_mult in
/-- Every active byte send of a satisfying `Mul_is_mult` row is in the table. -/
theorem Mul_is_mult_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Mul_is_mult_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  unfold Mul_is_mult_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v404) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v405) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 2)
    - w.v64) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 1)
    - w.v69) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 3)
    - w.v59) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u16_member (pull_le (x := w.v41 * w.v43) (link!
    (w.v41) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => clock_member (pull_le (x := w.v42 * w.v43) (link!
    (w.v42) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v30 * w.v43) (link! (w.v30)
    h) fact!) (pull_le (x := w.v31 * w.v43) (link! (w.v31) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v32 * w.v43) (link! (w.v32)
    h) fact!) (pull_le (x := w.v33 * w.v43) (link! (w.v33) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v34 * w.v43) (link! (w.v34)
    h) fact!) (pull_le (x := w.v35 * w.v43) (link! (w.v35) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v36 * w.v43) (link! (w.v36)
    h) fact!) (pull_le (x := w.v37 * w.v43) (link! (w.v37) h) fact!)) ?_
  exact nofun

open Chips.Mul.Mul_is_multu in
/-- Every active byte send of a satisfying `Mul_is_multu` row is in the table. -/
theorem Mul_is_multu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Mul_is_multu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  unfold Mul_is_multu_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v417) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v418) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 2)
    - w.v64) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 1)
    - w.v69) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v46 * 65536) + w.v45) + 3)
    - w.v59) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u16_member (pull_le (x := w.v41 * w.v43) (link!
    (w.v41) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => clock_member (pull_le (x := w.v42 * w.v43) (link!
    (w.v42) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v30 * w.v43) (link! (w.v30)
    h) fact!) (pull_le (x := w.v31 * w.v43) (link! (w.v31) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v32 * w.v43) (link! (w.v32)
    h) fact!) (pull_le (x := w.v33 * w.v43) (link! (w.v33) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v34 * w.v43) (link! (w.v34)
    h) fact!) (pull_le (x := w.v35 * w.v43) (link! (w.v35) h) fact!)) ?_
  refine next (fun (h : (w.v43 : F) = 1) => u8_member (pull_le (x := w.v36 * w.v43) (link! (w.v36)
    h) fact!) (pull_le (x := w.v37 * w.v43) (link! (w.v37) h) fact!)) ?_
  exact nofun

open Chips.DivRem.DivRem_is_div in
set_option maxHeartbeats 2000000 in
/-- Every active byte send of a satisfying `DivRem_is_div` row is in the table. -/
theorem DivRem_is_div_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ DivRem_is_div_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6] at hw
  casesm* _ ∧ _
  unfold DivRem_is_div_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v569) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v570) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v111 * w.v144) (link!
    (w.v111) h) fact!) (pull_le (x := w.v112 * w.v144) (link! (w.v112) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v113 * w.v144) (link!
    (w.v113) h) fact!) (pull_le (x := w.v114 * w.v144) (link! (w.v114) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v14 * w.v144) (link!
    (w.v14) h) fact!) (pull_le (x := w.v15 * w.v144) (link! (w.v15) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v16 * w.v144) (link!
    (w.v16) h) fact!) (pull_le (x := w.v17 * w.v144) (link! (w.v17) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v42 * w.v144) (link!
    (w.v42) h) fact!) (pull_le (x := w.v43 * w.v144) (link! (w.v43) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v44 * w.v144) (link!
    (w.v44) h) fact!) (pull_le (x := w.v45 * w.v144) (link! (w.v45) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v6 * w.v143) (link! (w.v6)
    h) fact!) (pull_le (x := w.v7 * w.v143) (link! (w.v7) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v8 * w.v143) (link! (w.v8)
    h) fact!) (pull_le (x := w.v9 * w.v143) (link! (w.v9) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v10 * w.v143) (link!
    (w.v10) h) fact!) (pull_le (x := w.v11 * w.v143) (link! (w.v11) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v12 * w.v143) (link!
    (w.v12) h) fact!) (pull_le (x := w.v13 * w.v143) (link! (w.v13) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v46 * w.v143) (link!
    (w.v46) h) fact!) (pull_le (x := w.v47 * w.v143) (link! (w.v47) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v48 * w.v143) (link!
    (w.v48) h) fact!) (pull_le (x := w.v49 * w.v143) (link! (w.v49) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v571) (pull_le (x := w.v13 *
    w.v145) (link! (w.v13) h) fact!) (pull_le (x := w.v50 * w.v145) (link! (w.v50) h) fact!)
    (pull_lt (x := w.v50 * w.v145) (link! (w.v50) h) fact!) (pull_zero (x := (w.v145 * w.v571) *
    (w.v571 - 1)) (link! (w.v571 * (w.v571 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v13 -
    ((w.v571 * 128) + w.v50))) (link! (w.v13 - (w.v571 * 128 + w.v50)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v572) (pull_le (x := w.v21 *
    w.v145) (link! (w.v21) h) fact!) (pull_le (x := w.v51 * w.v145) (link! (w.v51) h) fact!)
    (pull_lt (x := w.v51 * w.v145) (link! (w.v51) h) fact!) (pull_zero (x := (w.v145 * w.v572) *
    (w.v572 - 1)) (link! (w.v572 * (w.v572 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v21 -
    ((w.v572 * 128) + w.v51))) (link! (w.v21 - (w.v572 * 128 + w.v51)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => compare_member (pull_le (x := w.v59 * w.v145) (link!
    (w.v59) h) fact!) (pull_le (x := w.v60 * w.v145) (link! (w.v60) h) fact!) (pull_zero (x :=
    (w.v145 * w.v52) * (w.v52 - 1)) (link! (w.v52 * (w.v52 - 1)) h) fact!) (pull_iff (x := w.v52 *
    w.v145) (y := w.v59 * w.v145) (z := w.v60 * w.v145) (link! (w.v52) h) (link! (w.v59) h) (link!
    (w.v60) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v573) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v574) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v575) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 2)
    - w.v110) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 1)
    - w.v115) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 3)
    - w.v105) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.DivRem.DivRem_is_divu in
set_option maxHeartbeats 2000000 in
/-- Every active byte send of a satisfying `DivRem_is_divu` row is in the table. -/
theorem DivRem_is_divu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ DivRem_is_divu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6] at hw
  casesm* _ ∧ _
  unfold DivRem_is_divu_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v579) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v580) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v111 * w.v144) (link!
    (w.v111) h) fact!) (pull_le (x := w.v112 * w.v144) (link! (w.v112) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v113 * w.v144) (link!
    (w.v113) h) fact!) (pull_le (x := w.v114 * w.v144) (link! (w.v114) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v14 * w.v144) (link!
    (w.v14) h) fact!) (pull_le (x := w.v15 * w.v144) (link! (w.v15) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v16 * w.v144) (link!
    (w.v16) h) fact!) (pull_le (x := w.v17 * w.v144) (link! (w.v17) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v42 * w.v144) (link!
    (w.v42) h) fact!) (pull_le (x := w.v43 * w.v144) (link! (w.v43) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v44 * w.v144) (link!
    (w.v44) h) fact!) (pull_le (x := w.v45 * w.v144) (link! (w.v45) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v6 * w.v143) (link! (w.v6)
    h) fact!) (pull_le (x := w.v7 * w.v143) (link! (w.v7) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v8 * w.v143) (link! (w.v8)
    h) fact!) (pull_le (x := w.v9 * w.v143) (link! (w.v9) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v10 * w.v143) (link!
    (w.v10) h) fact!) (pull_le (x := w.v11 * w.v143) (link! (w.v11) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v12 * w.v143) (link!
    (w.v12) h) fact!) (pull_le (x := w.v13 * w.v143) (link! (w.v13) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v46 * w.v143) (link!
    (w.v46) h) fact!) (pull_le (x := w.v47 * w.v143) (link! (w.v47) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v48 * w.v143) (link!
    (w.v48) h) fact!) (pull_le (x := w.v49 * w.v143) (link! (w.v49) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v581) (pull_le (x := w.v13 *
    w.v145) (link! (w.v13) h) fact!) (pull_le (x := w.v50 * w.v145) (link! (w.v50) h) fact!)
    (pull_lt (x := w.v50 * w.v145) (link! (w.v50) h) fact!) (pull_zero (x := (w.v145 * w.v581) *
    (w.v581 - 1)) (link! (w.v581 * (w.v581 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v13 -
    ((w.v581 * 128) + w.v50))) (link! (w.v13 - (w.v581 * 128 + w.v50)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v582) (pull_le (x := w.v21 *
    w.v145) (link! (w.v21) h) fact!) (pull_le (x := w.v51 * w.v145) (link! (w.v51) h) fact!)
    (pull_lt (x := w.v51 * w.v145) (link! (w.v51) h) fact!) (pull_zero (x := (w.v145 * w.v582) *
    (w.v582 - 1)) (link! (w.v582 * (w.v582 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v21 -
    ((w.v582 * 128) + w.v51))) (link! (w.v21 - (w.v582 * 128 + w.v51)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => compare_member (pull_le (x := w.v59 * w.v145) (link!
    (w.v59) h) fact!) (pull_le (x := w.v60 * w.v145) (link! (w.v60) h) fact!) (pull_zero (x :=
    (w.v145 * w.v52) * (w.v52 - 1)) (link! (w.v52 * (w.v52 - 1)) h) fact!) (pull_iff (x := w.v52 *
    w.v145) (y := w.v59 * w.v145) (z := w.v60 * w.v145) (link! (w.v52) h) (link! (w.v59) h) (link!
    (w.v60) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v583) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v584) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v585) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 2)
    - w.v110) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 1)
    - w.v115) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 3)
    - w.v105) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.DivRem.DivRem_is_mod in
set_option maxHeartbeats 2000000 in
/-- Every active byte send of a satisfying `DivRem_is_mod` row is in the table. -/
theorem DivRem_is_mod_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ DivRem_is_mod_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5] at hw
  casesm* _ ∧ _
  unfold DivRem_is_mod_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v589) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v590) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v111 * w.v144) (link!
    (w.v111) h) fact!) (pull_le (x := w.v112 * w.v144) (link! (w.v112) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v113 * w.v144) (link!
    (w.v113) h) fact!) (pull_le (x := w.v114 * w.v144) (link! (w.v114) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v14 * w.v144) (link!
    (w.v14) h) fact!) (pull_le (x := w.v15 * w.v144) (link! (w.v15) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v16 * w.v144) (link!
    (w.v16) h) fact!) (pull_le (x := w.v17 * w.v144) (link! (w.v17) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v42 * w.v144) (link!
    (w.v42) h) fact!) (pull_le (x := w.v43 * w.v144) (link! (w.v43) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v44 * w.v144) (link!
    (w.v44) h) fact!) (pull_le (x := w.v45 * w.v144) (link! (w.v45) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v6 * w.v143) (link! (w.v6)
    h) fact!) (pull_le (x := w.v7 * w.v143) (link! (w.v7) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v8 * w.v143) (link! (w.v8)
    h) fact!) (pull_le (x := w.v9 * w.v143) (link! (w.v9) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v10 * w.v143) (link!
    (w.v10) h) fact!) (pull_le (x := w.v11 * w.v143) (link! (w.v11) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v12 * w.v143) (link!
    (w.v12) h) fact!) (pull_le (x := w.v13 * w.v143) (link! (w.v13) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v46 * w.v143) (link!
    (w.v46) h) fact!) (pull_le (x := w.v47 * w.v143) (link! (w.v47) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v48 * w.v143) (link!
    (w.v48) h) fact!) (pull_le (x := w.v49 * w.v143) (link! (w.v49) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v591) (pull_le (x := w.v13 *
    w.v145) (link! (w.v13) h) fact!) (pull_le (x := w.v50 * w.v145) (link! (w.v50) h) fact!)
    (pull_lt (x := w.v50 * w.v145) (link! (w.v50) h) fact!) (pull_zero (x := (w.v145 * w.v591) *
    (w.v591 - 1)) (link! (w.v591 * (w.v591 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v13 -
    ((w.v591 * 128) + w.v50))) (link! (w.v13 - (w.v591 * 128 + w.v50)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v592) (pull_le (x := w.v21 *
    w.v145) (link! (w.v21) h) fact!) (pull_le (x := w.v51 * w.v145) (link! (w.v51) h) fact!)
    (pull_lt (x := w.v51 * w.v145) (link! (w.v51) h) fact!) (pull_zero (x := (w.v145 * w.v592) *
    (w.v592 - 1)) (link! (w.v592 * (w.v592 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v21 -
    ((w.v592 * 128) + w.v51))) (link! (w.v21 - (w.v592 * 128 + w.v51)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => compare_member (pull_le (x := w.v59 * w.v145) (link!
    (w.v59) h) fact!) (pull_le (x := w.v60 * w.v145) (link! (w.v60) h) fact!) (pull_zero (x :=
    (w.v145 * w.v52) * (w.v52 - 1)) (link! (w.v52 * (w.v52 - 1)) h) fact!) (pull_iff (x := w.v52 *
    w.v145) (y := w.v59 * w.v145) (z := w.v60 * w.v145) (link! (w.v52) h) (link! (w.v59) h) (link!
    (w.v60) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v593) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v594) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v595) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 2)
    - w.v110) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 1)
    - w.v115) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 3)
    - w.v105) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.DivRem.DivRem_is_modu in
set_option maxHeartbeats 2000000 in
/-- Every active byte send of a satisfying `DivRem_is_modu` row is in the table. -/
theorem DivRem_is_modu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ DivRem_is_modu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5] at hw
  casesm* _ ∧ _
  unfold DivRem_is_modu_sends
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v599) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v600) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v111 * w.v144) (link!
    (w.v111) h) fact!) (pull_le (x := w.v112 * w.v144) (link! (w.v112) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v113 * w.v144) (link!
    (w.v113) h) fact!) (pull_le (x := w.v114 * w.v144) (link! (w.v114) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v14 * w.v144) (link!
    (w.v14) h) fact!) (pull_le (x := w.v15 * w.v144) (link! (w.v15) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v16 * w.v144) (link!
    (w.v16) h) fact!) (pull_le (x := w.v17 * w.v144) (link! (w.v17) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v42 * w.v144) (link!
    (w.v42) h) fact!) (pull_le (x := w.v43 * w.v144) (link! (w.v43) h) fact!)) ?_
  refine next (fun (h : (w.v144 : F) = 1) => u8_member (pull_le (x := w.v44 * w.v144) (link!
    (w.v44) h) fact!) (pull_le (x := w.v45 * w.v144) (link! (w.v45) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v6 * w.v143) (link! (w.v6)
    h) fact!) (pull_le (x := w.v7 * w.v143) (link! (w.v7) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v8 * w.v143) (link! (w.v8)
    h) fact!) (pull_le (x := w.v9 * w.v143) (link! (w.v9) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v10 * w.v143) (link!
    (w.v10) h) fact!) (pull_le (x := w.v11 * w.v143) (link! (w.v11) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v12 * w.v143) (link!
    (w.v12) h) fact!) (pull_le (x := w.v13 * w.v143) (link! (w.v13) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v46 * w.v143) (link!
    (w.v46) h) fact!) (pull_le (x := w.v47 * w.v143) (link! (w.v47) h) fact!)) ?_
  refine next (fun (h : (w.v143 : F) = 1) => u8_member (pull_le (x := w.v48 * w.v143) (link!
    (w.v48) h) fact!) (pull_le (x := w.v49 * w.v143) (link! (w.v49) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v601) (pull_le (x := w.v13 *
    w.v145) (link! (w.v13) h) fact!) (pull_le (x := w.v50 * w.v145) (link! (w.v50) h) fact!)
    (pull_lt (x := w.v50 * w.v145) (link! (w.v50) h) fact!) (pull_zero (x := (w.v145 * w.v601) *
    (w.v601 - 1)) (link! (w.v601 * (w.v601 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v13 -
    ((w.v601 * 128) + w.v50))) (link! (w.v13 - (w.v601 * 128 + w.v50)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => mask_member (h := w.v602) (pull_le (x := w.v21 *
    w.v145) (link! (w.v21) h) fact!) (pull_le (x := w.v51 * w.v145) (link! (w.v51) h) fact!)
    (pull_lt (x := w.v51 * w.v145) (link! (w.v51) h) fact!) (pull_zero (x := (w.v145 * w.v602) *
    (w.v602 - 1)) (link! (w.v602 * (w.v602 - 1)) h) fact!) (pull_zero (x := w.v145 * (w.v21 -
    ((w.v602 * 128) + w.v51))) (link! (w.v21 - (w.v602 * 128 + w.v51)) h) fact!)) ?_
  refine next (fun (h : (w.v145 : F) = 1) => compare_member (pull_le (x := w.v59 * w.v145) (link!
    (w.v59) h) fact!) (pull_le (x := w.v60 * w.v145) (link! (w.v60) h) fact!) (pull_zero (x :=
    (w.v145 * w.v52) * (w.v52 - 1)) (link! (w.v52 * (w.v52 - 1)) h) fact!) (pull_iff (x := w.v52 *
    w.v145) (y := w.v59 * w.v145) (z := w.v60 * w.v145) (link! (w.v52) h) (link! (w.v59) h) (link!
    (w.v60) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v603) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v604) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v605) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 2)
    - w.v110) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 1)
    - w.v115) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v92 * 65536) + w.v91) + 3)
    - w.v105) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_ext in
/-- Every active byte send of a satisfying `MiscInstrs_is_ext` row is in the table. -/
theorem MiscInstrs_is_ext_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_ext_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, Chips.MiscInstrs.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_ext_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1173) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v386) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v410) (x3 := w.v402) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v385) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v409) (x3 := w.v401) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v384) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v408) (x3 := w.v400) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v383) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v407) (x3 := w.v399) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v382) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v406) (x3 := w.v398) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v381) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v405) (x3 := w.v397) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v380) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v404) (x3 := w.v396) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v379) (x1 := (w.v412 + (w.v413 * 2))
    + (w.v414 * 4)) (x2 := w.v403) (x3 := w.v395) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => less_member fact! (by decide) (below (n := 32) rfl fact!))
    ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_ins in
set_option maxHeartbeats 2000000 in
/-- Every active byte send of a satisfying `MiscInstrs_is_ins` row is in the table. -/
theorem MiscInstrs_is_ins_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_ins_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, constraints_14,
    constraints_15, Chips.MiscInstrs.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_ins_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1145) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v112) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v136) (x3 := w.v128) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v111) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v135) (x3 := w.v127) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v110) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v134) (x3 := w.v126) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v109) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v133) (x3 := w.v125) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v108) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v132) (x3 := w.v124) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v107) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v131) (x3 := w.v123) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v106) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v130) (x3 := w.v122) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v105) (x1 := (w.v138 + (w.v139 * 2))
    + (w.v140 * 4)) (x2 := w.v129) (x3 := w.v121) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1146) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v165) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v189) (x3 := w.v181) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v164) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v188) (x3 := w.v180) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v163) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v187) (x3 := w.v179) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v162) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v186) (x3 := w.v178) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v161) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v185) (x3 := w.v177) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v160) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v184) (x3 := w.v176) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v159) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v183) (x3 := w.v175) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v158) (x1 := (w.v191 + (w.v192 * 2))
    + (w.v193 * 4)) (x2 := w.v182) (x3 := w.v174) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1147) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v218) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v242) (x3 := w.v234) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v217) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v241) (x3 := w.v233) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v216) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v240) (x3 := w.v232) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v215) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v239) (x3 := w.v231) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v214) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v238) (x3 := w.v230) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v213) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v237) (x3 := w.v229) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v212) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v236) (x3 := w.v228) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v211) (x1 := (w.v244 + (w.v245 * 2))
    + (w.v246 * 4)) (x2 := w.v235) (x3 := w.v227) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1148) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v304) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v328) (x3 := w.v320) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v303) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v327) (x3 := w.v319) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v302) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v326) (x3 := w.v318) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v301) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v325) (x3 := w.v317) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v300) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v324) (x3 := w.v316) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v299) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v323) (x3 := w.v315) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v298) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v322) (x3 := w.v314) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => shift_member (x0 := w.v297) (x1 := (w.v330 + (w.v331 * 2))
    + (w.v332 * 4)) (x2 := w.v321) (x3 := w.v313) (link! 0 h) (link! 0 h) (link! 0 h) (link! 0 h)
    fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => less_member fact! (pull_le (x := w.v45 + 1) (link! 0 h)
    fact!) (pull_less (x := w.v44) (y := w.v45 + 1) (link! 0 h) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => less_member fact! (by decide) (below (n := 32) rfl fact!))
    ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_madd in
/-- Every active byte send of a satisfying `MiscInstrs_is_madd` row is in the table. -/
theorem MiscInstrs_is_madd_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_madd_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_madd_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1250) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1251) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_maddu in
/-- Every active byte send of a satisfying `MiscInstrs_is_maddu` row is in the table. -/
theorem MiscInstrs_is_maddu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_maddu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_maddu_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1198) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1199) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_msub in
/-- Every active byte send of a satisfying `MiscInstrs_is_msub` row is in the table. -/
theorem MiscInstrs_is_msub_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_msub_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_msub_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1276) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1277) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_msubu in
/-- Every active byte send of a satisfying `MiscInstrs_is_msubu` row is in the table. -/
theorem MiscInstrs_is_msubu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_msubu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_msubu_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1224) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1225) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_sext in
/-- Every active byte send of a satisfying `MiscInstrs_is_sext` row is in the table. -/
theorem MiscInstrs_is_sext_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_sext_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_sext_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v1120) fact! fact! fact!) ?_
  exact nofun

open Chips.MiscInstrs.MiscInstrs_is_teq in
/-- Every active byte send of a satisfying `MiscInstrs_is_teq` row is in the table. -/
theorem MiscInstrs_is_teq_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MiscInstrs_is_teq_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11] at hw
  casesm* _ ∧ _
  unfold MiscInstrs_is_teq_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.LoadWord.LoadWord_is_ll in
/-- Every active byte send of a satisfying `LoadWord_is_ll` row is in the table. -/
theorem LoadWord_is_ll_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadWord_is_ll_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadWord_is_ll_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.LoadWord.LoadWord_is_lw in
/-- Every active byte send of a satisfying `LoadWord_is_lw` row is in the table. -/
theorem LoadWord_is_lw_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadWord_is_lw_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadWord_is_lw_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.LoadNarrow.LoadNarrow_is_lb in
/-- Every active byte send of a satisfying `LoadNarrow_is_lb` row is in the table. -/
theorem LoadNarrow_is_lb_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadNarrow_is_lb_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadNarrow_is_lb_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v364) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.LoadNarrow.LoadNarrow_is_lbu in
/-- Every active byte send of a satisfying `LoadNarrow_is_lbu` row is in the table. -/
theorem LoadNarrow_is_lbu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadNarrow_is_lbu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadNarrow_is_lbu_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.LoadNarrow.LoadNarrow_is_lh in
/-- Every active byte send of a satisfying `LoadNarrow_is_lh` row is in the table. -/
theorem LoadNarrow_is_lh_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadNarrow_is_lh_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadNarrow_is_lh_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => sign_member (r := w.v375) fact! fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.LoadNarrow.LoadNarrow_is_lhu in
/-- Every active byte send of a satisfying `LoadNarrow_is_lhu` row is in the table. -/
theorem LoadNarrow_is_lhu_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ LoadNarrow_is_lhu_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold LoadNarrow_is_lhu_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.StoreWord.StoreWord_is_sc in
/-- Every active byte send of a satisfying `StoreWord_is_sc` row is in the table. -/
theorem StoreWord_is_sc_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ StoreWord_is_sc_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold StoreWord_is_sc_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.StoreWord.StoreWord_is_sw in
/-- Every active byte send of a satisfying `StoreWord_is_sw` row is in the table. -/
theorem StoreWord_is_sw_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ StoreWord_is_sw_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold StoreWord_is_sw_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.StoreNarrow.StoreNarrow_is_sb in
/-- Every active byte send of a satisfying `StoreNarrow_is_sb` row is in the table. -/
theorem StoreNarrow_is_sb_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ StoreNarrow_is_sb_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold StoreNarrow_is_sb_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.StoreNarrow.StoreNarrow_is_sh in
/-- Every active byte send of a satisfying `StoreNarrow_is_sh` row is in the table. -/
theorem StoreNarrow_is_sh_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ StoreNarrow_is_sh_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold StoreNarrow_is_sh_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.Jump.Jump_is_jump in
/-- Every active byte send of a satisfying `Jump_is_jump` row is in the table. -/
theorem Jump_is_jump_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Jump_is_jump_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Jump_is_jump_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v49 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v22 * (1 - w.v49)) (link! (w.v22) h) fact!))) ?_
  refine next (fun (h : (1 - w.v39 : F) = 1) => less_member (pull_le (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!))) ?_
  refine next (fun (h : (1 - w.v44 : F) = 1) => less_member (pull_le (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!))) ?_
  exact nofun

open Chips.Jump.Jump_is_jumpdirect in
/-- Every active byte send of a satisfying `Jump_is_jumpdirect` row is in the table. -/
theorem Jump_is_jumpdirect_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Jump_is_jumpdirect_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Jump_is_jumpdirect_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v49 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v22 * (1 - w.v49)) (link! (w.v22) h) fact!))) ?_
  refine next (fun (h : (1 - w.v39 : F) = 1) => less_member (pull_le (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!))) ?_
  refine next (fun (h : (1 - w.v44 : F) = 1) => less_member (pull_le (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!))) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  exact nofun

open Chips.Jump.Jump_is_jumpi in
/-- Every active byte send of a satisfying `Jump_is_jumpi` row is in the table. -/
theorem Jump_is_jumpi_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ Jump_is_jumpi_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  unfold Jump_is_jumpi_sends
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 - w.v13 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 2) - w.v28) - 1) * (1 - w.v13)) (link! (1 + w.v1 + w.v2 * 65536 - w.v28) h) fact!)) ?_
  refine next (fun (h : (1 - w.v14 : F) = 1) => u16_member (pull_le (x := (((((w.v2 * 65536) +
    w.v1) + 1) - w.v33) - 1) * (1 - w.v14)) (link! (w.v1 + w.v2 * 65536 - w.v33) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v49 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v22 * (1 - w.v49)) (link! (w.v22) h) fact!))) ?_
  refine next (fun (h : (1 - w.v39 : F) = 1) => less_member (pull_le (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v38 * (1 - w.v39))
    (link! (w.v38) h) fact!))) ?_
  refine next (fun (h : (1 - w.v44 : F) = 1) => less_member (pull_le (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!) (by decide) (below (n := 127) rfl (pull_lt (x := w.v43 * (1 - w.v44))
    (link! (w.v43) h) fact!))) ?_
  exact nofun

open Chips.MemoryUnaligned.MemoryUnaligned_is_lwl in
/-- Every active byte send of a satisfying `MemoryUnaligned_is_lwl` row is in the table. -/
theorem MemoryUnaligned_is_lwl_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MemoryUnaligned_is_lwl_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold MemoryUnaligned_is_lwl_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.MemoryUnaligned.MemoryUnaligned_is_lwr in
/-- Every active byte send of a satisfying `MemoryUnaligned_is_lwr` row is in the table. -/
theorem MemoryUnaligned_is_lwr_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MemoryUnaligned_is_lwr_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold MemoryUnaligned_is_lwr_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.MemoryUnaligned.MemoryUnaligned_is_swl in
/-- Every active byte send of a satisfying `MemoryUnaligned_is_swl` row is in the table. -/
theorem MemoryUnaligned_is_swl_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MemoryUnaligned_is_swl_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold MemoryUnaligned_is_swl_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

open Chips.MemoryUnaligned.MemoryUnaligned_is_swr in
/-- Every active byte send of a satisfying `MemoryUnaligned_is_swr` row is in the table. -/
theorem MemoryUnaligned_is_swr_lookups (w : W) (hw : constraints w) :
    ∀ m ∈ MemoryUnaligned_is_swr_sends w, m.1 = 1 → Member m.2 := by
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  unfold MemoryUnaligned_is_swr_sends
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u8_member fact! fact!) ?_
  refine next (fun (h : (1 - w.v31 : F) = 1) => less_member fact! (by decide) (below (n := 127)
    rfl (pull_lt (x := w.v29 * (1 - w.v31)) (link! (w.v29) h) fact!))) ?_
  refine next (fun (h : (w.v33 : F) = 1) => less_member (by decide) fact! (pull_less (x := w.v33 *
    35) (y := (w.v26 * w.v33) + (1 - w.v33)) (link! (35) h) (link! (w.v26 - 1) h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => bitwise_member (x0 := w.v26) (x1 := 3) (x2 := w.v30)
    (link! 0 h) (link! 0 h) (link! 0 h) fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => clock_member fact!) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 2) -
    w.v23) - 1) (link! 0 h) fact!)) ?_
  refine next (fun (h : (1 : F) = 1) => u16_member (pull_le (x := ((((w.v2 * 65536) + w.v1) + 3) -
    w.v18) - 1) (link! 0 h) fact!)) ?_
  exact nofun

end ZirenDet.Bridge.Integer
