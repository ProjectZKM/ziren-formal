-- Generated from the pinned Ziren AIR by Step/check.py.
import ZirenDet.Chips.AddSub
import ZirenDet.Chips.AluAIR
import ZirenDet.Chips.ShiftRight
import ZirenDet.Chips.AddSubImm
import ZirenDet.Chips.BitwiseImm
import ZirenDet.Chips.LtImm
import ZirenDet.Chips.ShiftLeftImm
import ZirenDet.Chips.ShiftRightImm
import ZirenDet.Chips.Branch
import ZirenDet.Chips.Jump
import ZirenDet.Chips.LoadWord
import ZirenDet.Chips.LoadNarrow
import ZirenDet.Chips.StoreWord
import ZirenDet.Chips.StoreNarrow
import ZirenDet.Chips.MemoryUnaligned


namespace ZirenDet.Step
open ZirenDet

/-- The Program chip receives its preprocessed columns, this many per row, with main column 0 as
the multiplicity. -/
def programWidth : ℕ := 14

/-- Instruction sent on the Program bus by the `AddSub_is_add` row. -/
def AddSub_is_add_fetch (w : Chips.AddSub.AddSub_is_add.W) : List F :=
  [w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v11, 0, 0, 0, w.v12, 0, 0]

/-- State received by the `AddSub_is_add` row. -/
def AddSub_is_add_state_receive (w : Chips.AddSub.AddSub_is_add.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `AddSub_is_add` row. -/
def AddSub_is_add_state_send (w : Chips.AddSub.AddSub_is_add.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `AddSub_is_add` row, with their multiplicities. -/
def AddSub_is_add_memory_sends (w : Chips.AddSub.AddSub_is_add.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v26, w.v10, w.v22, w.v23, w.v24, w.v25]),
   (1, [w.v6, w.v31, w.v11, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v6, w.v21, w.v9, w.v13, w.v14, w.v15, w.v16])]

/-- Memory tuples produced by the `AddSub_is_add` row, with their multiplicities. -/
def AddSub_is_add_memory_receives (w : Chips.AddSub.AddSub_is_add.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v22, w.v23, w.v24, w.v25]),
   (1, [w.v6, 1 + w.v7 + w.v8 * 65536, w.v11, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v17, w.v18, w.v19, w.v20])]

/-- Instruction sent on the Program bus by the `AddSub_is_sub` row. -/
def AddSub_is_sub_fetch (w : Chips.AddSub.AddSub_is_sub.W) : List F :=
  [w.v0, 1, w.v9, w.v10, 0, 0, 0, w.v11, 0, 0, 0, w.v12, 0, 0]

/-- State received by the `AddSub_is_sub` row. -/
def AddSub_is_sub_state_receive (w : Chips.AddSub.AddSub_is_sub.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `AddSub_is_sub` row. -/
def AddSub_is_sub_state_send (w : Chips.AddSub.AddSub_is_sub.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `AddSub_is_sub` row, with their multiplicities. -/
def AddSub_is_sub_memory_sends (w : Chips.AddSub.AddSub_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v26, w.v10, w.v22, w.v23, w.v24, w.v25]),
   (1, [w.v6, w.v31, w.v11, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v6, w.v21, w.v9, w.v13, w.v14, w.v15, w.v16])]

/-- Memory tuples produced by the `AddSub_is_sub` row, with their multiplicities. -/
def AddSub_is_sub_memory_receives (w : Chips.AddSub.AddSub_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v22, w.v23, w.v24, w.v25]),
   (1, [w.v6, 1 + w.v7 + w.v8 * 65536, w.v11, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v17, w.v18, w.v19, w.v20])]

/-- Instruction sent on the Program bus by the `Bitwise_is_and` row. -/
def Bitwise_is_and_fetch (w : Chips.Bitwise.Bitwise_is_and.W) : List F :=
  [w.v0, 15, w.v10, w.v11, 0, 0, 0, w.v12, 0, 0, 0, w.v13, 0, 0]

/-- State received by the `Bitwise_is_and` row. -/
def Bitwise_is_and_state_receive (w : Chips.Bitwise.Bitwise_is_and.W) : List F :=
  [w.v7, w.v8 + w.v9 * 65536, w.v0, w.v1]

/-- State sent by the `Bitwise_is_and` row. -/
def Bitwise_is_and_state_send (w : Chips.Bitwise.Bitwise_is_and.W) : List F :=
  [w.v7, 5 + w.v8 + w.v9 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Bitwise_is_and` row, with their multiplicities. -/
def Bitwise_is_and_memory_sends (w : Chips.Bitwise.Bitwise_is_and.W) :
    List (F × List F) :=
  [(1, [w.v7, w.v27, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, w.v32, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, w.v22, w.v10, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `Bitwise_is_and` row, with their multiplicities. -/
def Bitwise_is_and_memory_receives (w : Chips.Bitwise.Bitwise_is_and.W) :
    List (F × List F) :=
  [(1, [w.v7, 2 + w.v8 + w.v9 * 65536, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, 1 + w.v8 + w.v9 * 65536, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, 3 + w.v8 + w.v9 * 65536, w.v10, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `Bitwise_is_nor` row. -/
def Bitwise_is_nor_fetch (w : Chips.Bitwise.Bitwise_is_nor.W) : List F :=
  [w.v0, 18, w.v10, w.v11, 0, 0, 0, w.v12, 0, 0, 0, w.v13, 0, 0]

/-- State received by the `Bitwise_is_nor` row. -/
def Bitwise_is_nor_state_receive (w : Chips.Bitwise.Bitwise_is_nor.W) : List F :=
  [w.v7, w.v8 + w.v9 * 65536, w.v0, w.v1]

/-- State sent by the `Bitwise_is_nor` row. -/
def Bitwise_is_nor_state_send (w : Chips.Bitwise.Bitwise_is_nor.W) : List F :=
  [w.v7, 5 + w.v8 + w.v9 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Bitwise_is_nor` row, with their multiplicities. -/
def Bitwise_is_nor_memory_sends (w : Chips.Bitwise.Bitwise_is_nor.W) :
    List (F × List F) :=
  [(1, [w.v7, w.v27, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, w.v32, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, w.v22, w.v10, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `Bitwise_is_nor` row, with their multiplicities. -/
def Bitwise_is_nor_memory_receives (w : Chips.Bitwise.Bitwise_is_nor.W) :
    List (F × List F) :=
  [(1, [w.v7, 2 + w.v8 + w.v9 * 65536, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, 1 + w.v8 + w.v9 * 65536, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, 3 + w.v8 + w.v9 * 65536, w.v10, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `Bitwise_is_or` row. -/
def Bitwise_is_or_fetch (w : Chips.Bitwise.Bitwise_is_or.W) : List F :=
  [w.v0, 16, w.v10, w.v11, 0, 0, 0, w.v12, 0, 0, 0, w.v13, 0, 0]

/-- State received by the `Bitwise_is_or` row. -/
def Bitwise_is_or_state_receive (w : Chips.Bitwise.Bitwise_is_or.W) : List F :=
  [w.v7, w.v8 + w.v9 * 65536, w.v0, w.v1]

/-- State sent by the `Bitwise_is_or` row. -/
def Bitwise_is_or_state_send (w : Chips.Bitwise.Bitwise_is_or.W) : List F :=
  [w.v7, 5 + w.v8 + w.v9 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Bitwise_is_or` row, with their multiplicities. -/
def Bitwise_is_or_memory_sends (w : Chips.Bitwise.Bitwise_is_or.W) :
    List (F × List F) :=
  [(1, [w.v7, w.v27, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, w.v32, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, w.v22, w.v10, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `Bitwise_is_or` row, with their multiplicities. -/
def Bitwise_is_or_memory_receives (w : Chips.Bitwise.Bitwise_is_or.W) :
    List (F × List F) :=
  [(1, [w.v7, 2 + w.v8 + w.v9 * 65536, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, 1 + w.v8 + w.v9 * 65536, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, 3 + w.v8 + w.v9 * 65536, w.v10, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `Bitwise_is_xor` row. -/
def Bitwise_is_xor_fetch (w : Chips.Bitwise.Bitwise_is_xor.W) : List F :=
  [w.v0, 17, w.v10, w.v11, 0, 0, 0, w.v12, 0, 0, 0, w.v13, 0, 0]

/-- State received by the `Bitwise_is_xor` row. -/
def Bitwise_is_xor_state_receive (w : Chips.Bitwise.Bitwise_is_xor.W) : List F :=
  [w.v7, w.v8 + w.v9 * 65536, w.v0, w.v1]

/-- State sent by the `Bitwise_is_xor` row. -/
def Bitwise_is_xor_state_send (w : Chips.Bitwise.Bitwise_is_xor.W) : List F :=
  [w.v7, 5 + w.v8 + w.v9 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Bitwise_is_xor` row, with their multiplicities. -/
def Bitwise_is_xor_memory_sends (w : Chips.Bitwise.Bitwise_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v7, w.v27, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, w.v32, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, w.v22, w.v10, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `Bitwise_is_xor` row, with their multiplicities. -/
def Bitwise_is_xor_memory_receives (w : Chips.Bitwise.Bitwise_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v7, 2 + w.v8 + w.v9 * 65536, w.v11, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v7, 1 + w.v8 + w.v9 * 65536, w.v12, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v7, 3 + w.v8 + w.v9 * 65536, w.v10, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `Lt_is_slt` row. -/
def Lt_is_slt_fetch (w : Chips.Lt.Lt_is_slt.W) : List F :=
  [w.v0, 13, w.v7, w.v8, 0, 0, 0, w.v9, 0, 0, 0, w.v10, 0, 0]

/-- State received by the `Lt_is_slt` row. -/
def Lt_is_slt_state_receive (w : Chips.Lt.Lt_is_slt.W) : List F :=
  [w.v4, w.v5 + w.v6 * 65536, w.v0, w.v1]

/-- State sent by the `Lt_is_slt` row. -/
def Lt_is_slt_state_send (w : Chips.Lt.Lt_is_slt.W) : List F :=
  [w.v4, 5 + w.v5 + w.v6 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Lt_is_slt` row, with their multiplicities. -/
def Lt_is_slt_memory_sends (w : Chips.Lt.Lt_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v4, w.v24, w.v8, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v4, w.v29, w.v9, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v4, w.v19, w.v7, w.v11, w.v12, w.v13, w.v14])]

/-- Memory tuples produced by the `Lt_is_slt` row, with their multiplicities. -/
def Lt_is_slt_memory_receives (w : Chips.Lt.Lt_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v4, 2 + w.v5 + w.v6 * 65536, w.v8, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v4, 1 + w.v5 + w.v6 * 65536, w.v9, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v4, 3 + w.v5 + w.v6 * 65536, w.v7, w.v15, w.v16, w.v17, w.v18])]

/-- Instruction sent on the Program bus by the `Lt_is_sltu` row. -/
def Lt_is_sltu_fetch (w : Chips.Lt.Lt_is_sltu.W) : List F :=
  [w.v0, 14, w.v7, w.v8, 0, 0, 0, w.v9, 0, 0, 0, w.v10, 0, 0]

/-- State received by the `Lt_is_sltu` row. -/
def Lt_is_sltu_state_receive (w : Chips.Lt.Lt_is_sltu.W) : List F :=
  [w.v4, w.v5 + w.v6 * 65536, w.v0, w.v1]

/-- State sent by the `Lt_is_sltu` row. -/
def Lt_is_sltu_state_send (w : Chips.Lt.Lt_is_sltu.W) : List F :=
  [w.v4, 5 + w.v5 + w.v6 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `Lt_is_sltu` row, with their multiplicities. -/
def Lt_is_sltu_memory_sends (w : Chips.Lt.Lt_is_sltu.W) :
    List (F × List F) :=
  [(1, [w.v4, w.v24, w.v8, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v4, w.v29, w.v9, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v4, w.v19, w.v7, w.v11, w.v12, w.v13, w.v14])]

/-- Memory tuples produced by the `Lt_is_sltu` row, with their multiplicities. -/
def Lt_is_sltu_memory_receives (w : Chips.Lt.Lt_is_sltu.W) :
    List (F × List F) :=
  [(1, [w.v4, 2 + w.v5 + w.v6 * 65536, w.v8, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v4, 1 + w.v5 + w.v6 * 65536, w.v9, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v4, 3 + w.v5 + w.v6 * 65536, w.v7, w.v15, w.v16, w.v17, w.v18])]

/-- Instruction sent on the Program bus by the `ShiftLeft` row. -/
def ShiftLeft_fetch (w : Chips.ShiftLeft.ShiftLeft.W) : List F :=
  [w.v0, 9, w.v35, w.v36, 0, 0, 0, w.v37, 0, 0, 0, w.v38, 0, 0]

/-- State received by the `ShiftLeft` row. -/
def ShiftLeft_state_receive (w : Chips.ShiftLeft.ShiftLeft.W) : List F :=
  [w.v32, w.v33 + w.v34 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftLeft` row. -/
def ShiftLeft_state_send (w : Chips.ShiftLeft.ShiftLeft.W) : List F :=
  [w.v32, 5 + w.v33 + w.v34 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftLeft` row, with their multiplicities. -/
def ShiftLeft_memory_sends (w : Chips.ShiftLeft.ShiftLeft.W) :
    List (F × List F) :=
  [(1, [w.v32, w.v52, w.v36, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v32, w.v57, w.v37, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v32, w.v47, w.v35, w.v39, w.v40, w.v41, w.v42])]

/-- Memory tuples produced by the `ShiftLeft` row, with their multiplicities. -/
def ShiftLeft_memory_receives (w : Chips.ShiftLeft.ShiftLeft.W) :
    List (F × List F) :=
  [(1, [w.v32, 2 + w.v33 + w.v34 * 65536, w.v36, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v32, 1 + w.v33 + w.v34 * 65536, w.v37, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v32, 3 + w.v33 + w.v34 * 65536, w.v35, w.v43, w.v44, w.v45, w.v46])]

/-- Instruction sent on the Program bus by the `ShiftRight_is_ror` row. -/
def ShiftRight_is_ror_fetch (w : Chips.ShiftRight.ShiftRight_is_ror.W) : List F :=
  [w.v0, 12, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- State received by the `ShiftRight_is_ror` row. -/
def ShiftRight_is_ror_state_receive (w : Chips.ShiftRight.ShiftRight_is_ror.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRight_is_ror` row. -/
def ShiftRight_is_ror_state_send (w : Chips.ShiftRight.ShiftRight_is_ror.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRight_is_ror` row, with their multiplicities. -/
def ShiftRight_is_ror_memory_sends (w : Chips.ShiftRight.ShiftRight_is_ror.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v84, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRight_is_ror` row, with their multiplicities. -/
def ShiftRight_is_ror_memory_receives (w : Chips.ShiftRight.ShiftRight_is_ror.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 1 + w.v60 + w.v61 * 65536, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `ShiftRight_is_sra` row. -/
def ShiftRight_is_sra_fetch (w : Chips.ShiftRight.ShiftRight_is_sra.W) : List F :=
  [w.v0, 11, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- State received by the `ShiftRight_is_sra` row. -/
def ShiftRight_is_sra_state_receive (w : Chips.ShiftRight.ShiftRight_is_sra.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRight_is_sra` row. -/
def ShiftRight_is_sra_state_send (w : Chips.ShiftRight.ShiftRight_is_sra.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRight_is_sra` row, with their multiplicities. -/
def ShiftRight_is_sra_memory_sends (w : Chips.ShiftRight.ShiftRight_is_sra.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v84, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRight_is_sra` row, with their multiplicities. -/
def ShiftRight_is_sra_memory_receives (w : Chips.ShiftRight.ShiftRight_is_sra.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 1 + w.v60 + w.v61 * 65536, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `ShiftRight_is_srl` row. -/
def ShiftRight_is_srl_fetch (w : Chips.ShiftRight.ShiftRight_is_srl.W) : List F :=
  [w.v0, 10, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- State received by the `ShiftRight_is_srl` row. -/
def ShiftRight_is_srl_state_receive (w : Chips.ShiftRight.ShiftRight_is_srl.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRight_is_srl` row. -/
def ShiftRight_is_srl_state_send (w : Chips.ShiftRight.ShiftRight_is_srl.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRight_is_srl` row, with their multiplicities. -/
def ShiftRight_is_srl_memory_sends (w : Chips.ShiftRight.ShiftRight_is_srl.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v84, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRight_is_srl` row, with their multiplicities. -/
def ShiftRight_is_srl_memory_receives (w : Chips.ShiftRight.ShiftRight_is_srl.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 1 + w.v60 + w.v61 * 65536, w.v64, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `AddSubImm_is_add` row. -/
def AddSubImm_is_add_fetch (w : Chips.AddSubImm.AddSubImm_is_add.W) : List F :=
  [w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- State received by the `AddSubImm_is_add` row. -/
def AddSubImm_is_add_state_receive (w : Chips.AddSubImm.AddSubImm_is_add.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `AddSubImm_is_add` row. -/
def AddSubImm_is_add_state_send (w : Chips.AddSubImm.AddSubImm_is_add.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `AddSubImm_is_add` row, with their multiplicities. -/
def AddSubImm_is_add_memory_sends (w : Chips.AddSubImm.AddSubImm_is_add.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v29, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, w.v24, w.v9, w.v16, w.v17, w.v18, w.v19])]

/-- Memory tuples produced by the `AddSubImm_is_add` row, with their multiplicities. -/
def AddSubImm_is_add_memory_receives (w : Chips.AddSubImm.AddSubImm_is_add.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]

/-- Instruction sent on the Program bus by the `AddSubImm_is_sub` row. -/
def AddSubImm_is_sub_fetch (w : Chips.AddSubImm.AddSubImm_is_sub.W) : List F :=
  [w.v0, 1, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- State received by the `AddSubImm_is_sub` row. -/
def AddSubImm_is_sub_state_receive (w : Chips.AddSubImm.AddSubImm_is_sub.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `AddSubImm_is_sub` row. -/
def AddSubImm_is_sub_state_send (w : Chips.AddSubImm.AddSubImm_is_sub.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `AddSubImm_is_sub` row, with their multiplicities. -/
def AddSubImm_is_sub_memory_sends (w : Chips.AddSubImm.AddSubImm_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v29, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, w.v24, w.v9, w.v16, w.v17, w.v18, w.v19])]

/-- Memory tuples produced by the `AddSubImm_is_sub` row, with their multiplicities. -/
def AddSubImm_is_sub_memory_receives (w : Chips.AddSubImm.AddSubImm_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]

/-- Instruction sent on the Program bus by the `BitwiseImm_is_and` row. -/
def BitwiseImm_is_and_fetch (w : Chips.BitwiseImm.BitwiseImm_is_and.W) : List F :=
  [w.v0, 15, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- State received by the `BitwiseImm_is_and` row. -/
def BitwiseImm_is_and_state_receive (w : Chips.BitwiseImm.BitwiseImm_is_and.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `BitwiseImm_is_and` row. -/
def BitwiseImm_is_and_state_send (w : Chips.BitwiseImm.BitwiseImm_is_and.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `BitwiseImm_is_and` row, with their multiplicities. -/
def BitwiseImm_is_and_memory_sends (w : Chips.BitwiseImm.BitwiseImm_is_and.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v29, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, w.v24, w.v9, w.v16, w.v17, w.v18, w.v19])]

/-- Memory tuples produced by the `BitwiseImm_is_and` row, with their multiplicities. -/
def BitwiseImm_is_and_memory_receives (w : Chips.BitwiseImm.BitwiseImm_is_and.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]

/-- Instruction sent on the Program bus by the `BitwiseImm_is_or` row. -/
def BitwiseImm_is_or_fetch (w : Chips.BitwiseImm.BitwiseImm_is_or.W) : List F :=
  [w.v0, 16, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- State received by the `BitwiseImm_is_or` row. -/
def BitwiseImm_is_or_state_receive (w : Chips.BitwiseImm.BitwiseImm_is_or.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `BitwiseImm_is_or` row. -/
def BitwiseImm_is_or_state_send (w : Chips.BitwiseImm.BitwiseImm_is_or.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `BitwiseImm_is_or` row, with their multiplicities. -/
def BitwiseImm_is_or_memory_sends (w : Chips.BitwiseImm.BitwiseImm_is_or.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v29, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, w.v24, w.v9, w.v16, w.v17, w.v18, w.v19])]

/-- Memory tuples produced by the `BitwiseImm_is_or` row, with their multiplicities. -/
def BitwiseImm_is_or_memory_receives (w : Chips.BitwiseImm.BitwiseImm_is_or.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]

/-- Instruction sent on the Program bus by the `BitwiseImm_is_xor` row. -/
def BitwiseImm_is_xor_fetch (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) : List F :=
  [w.v0, 17, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- State received by the `BitwiseImm_is_xor` row. -/
def BitwiseImm_is_xor_state_receive (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) : List F :=
  [w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]

/-- State sent by the `BitwiseImm_is_xor` row. -/
def BitwiseImm_is_xor_state_send (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) : List F :=
  [w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `BitwiseImm_is_xor` row, with their multiplicities. -/
def BitwiseImm_is_xor_memory_sends (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v6, w.v29, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, w.v24, w.v9, w.v16, w.v17, w.v18, w.v19])]

/-- Memory tuples produced by the `BitwiseImm_is_xor` row, with their multiplicities. -/
def BitwiseImm_is_xor_memory_receives (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]

/-- Instruction sent on the Program bus by the `LtImm_is_slt` row. -/
def LtImm_is_slt_fetch (w : Chips.LtImm.LtImm_is_slt.W) : List F :=
  [w.v0, 13, w.v7, w.v8, 0, 0, 0, w.v9, w.v10, w.v11, w.v12, w.v13, 0, 1]

/-- State received by the `LtImm_is_slt` row. -/
def LtImm_is_slt_state_receive (w : Chips.LtImm.LtImm_is_slt.W) : List F :=
  [w.v4, w.v5 + w.v6 * 65536, w.v0, w.v1]

/-- State sent by the `LtImm_is_slt` row. -/
def LtImm_is_slt_state_send (w : Chips.LtImm.LtImm_is_slt.W) : List F :=
  [w.v4, 5 + w.v5 + w.v6 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `LtImm_is_slt` row, with their multiplicities. -/
def LtImm_is_slt_memory_sends (w : Chips.LtImm.LtImm_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v4, w.v27, w.v8, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v4, w.v22, w.v7, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `LtImm_is_slt` row, with their multiplicities. -/
def LtImm_is_slt_memory_receives (w : Chips.LtImm.LtImm_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v4, 2 + w.v5 + w.v6 * 65536, w.v8, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v4, 3 + w.v5 + w.v6 * 65536, w.v7, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `LtImm_is_sltu` row. -/
def LtImm_is_sltu_fetch (w : Chips.LtImm.LtImm_is_sltu.W) : List F :=
  [w.v0, 14, w.v7, w.v8, 0, 0, 0, w.v9, w.v10, w.v11, w.v12, w.v13, 0, 1]

/-- State received by the `LtImm_is_sltu` row. -/
def LtImm_is_sltu_state_receive (w : Chips.LtImm.LtImm_is_sltu.W) : List F :=
  [w.v4, w.v5 + w.v6 * 65536, w.v0, w.v1]

/-- State sent by the `LtImm_is_sltu` row. -/
def LtImm_is_sltu_state_send (w : Chips.LtImm.LtImm_is_sltu.W) : List F :=
  [w.v4, 5 + w.v5 + w.v6 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `LtImm_is_sltu` row, with their multiplicities. -/
def LtImm_is_sltu_memory_sends (w : Chips.LtImm.LtImm_is_sltu.W) :
    List (F × List F) :=
  [(1, [w.v4, w.v27, w.v8, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v4, w.v22, w.v7, w.v14, w.v15, w.v16, w.v17])]

/-- Memory tuples produced by the `LtImm_is_sltu` row, with their multiplicities. -/
def LtImm_is_sltu_memory_receives (w : Chips.LtImm.LtImm_is_sltu.W) :
    List (F × List F) :=
  [(1, [w.v4, 2 + w.v5 + w.v6 * 65536, w.v8, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v4, 3 + w.v5 + w.v6 * 65536, w.v7, w.v18, w.v19, w.v20, w.v21])]

/-- Instruction sent on the Program bus by the `ShiftLeftImm` row. -/
def ShiftLeftImm_fetch (w : Chips.ShiftLeftImm.ShiftLeftImm.W) : List F :=
  [w.v0, 9, w.v24, w.v25, 0, 0, 0, w.v26, 0, 0, 0, w.v27, 0, 1]

/-- State received by the `ShiftLeftImm` row. -/
def ShiftLeftImm_state_receive (w : Chips.ShiftLeftImm.ShiftLeftImm.W) : List F :=
  [w.v21, w.v22 + w.v23 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftLeftImm` row. -/
def ShiftLeftImm_state_send (w : Chips.ShiftLeftImm.ShiftLeftImm.W) : List F :=
  [w.v21, 5 + w.v22 + w.v23 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftLeftImm` row, with their multiplicities. -/
def ShiftLeftImm_memory_sends (w : Chips.ShiftLeftImm.ShiftLeftImm.W) :
    List (F × List F) :=
  [(1, [w.v21, w.v41, w.v25, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v21, w.v36, w.v24, w.v28, w.v29, w.v30, w.v31])]

/-- Memory tuples produced by the `ShiftLeftImm` row, with their multiplicities. -/
def ShiftLeftImm_memory_receives (w : Chips.ShiftLeftImm.ShiftLeftImm.W) :
    List (F × List F) :=
  [(1, [w.v21, 2 + w.v22 + w.v23 * 65536, w.v25, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v21, 3 + w.v22 + w.v23 * 65536, w.v24, w.v32, w.v33, w.v34, w.v35])]

/-- Instruction sent on the Program bus by the `ShiftRightImm_is_ror` row. -/
def ShiftRightImm_is_ror_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) : List F :=
  [w.v0, 12, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- State received by the `ShiftRightImm_is_ror` row. -/
def ShiftRightImm_is_ror_state_receive (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRightImm_is_ror` row. -/
def ShiftRightImm_is_ror_state_send (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRightImm_is_ror` row, with their multiplicities. -/
def ShiftRightImm_is_ror_memory_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRightImm_is_ror` row, with their multiplicities. -/
def ShiftRightImm_is_ror_memory_receives (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `ShiftRightImm_is_sra` row. -/
def ShiftRightImm_is_sra_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) : List F :=
  [w.v0, 11, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- State received by the `ShiftRightImm_is_sra` row. -/
def ShiftRightImm_is_sra_state_receive (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRightImm_is_sra` row. -/
def ShiftRightImm_is_sra_state_send (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRightImm_is_sra` row, with their multiplicities. -/
def ShiftRightImm_is_sra_memory_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRightImm_is_sra` row, with their multiplicities. -/
def ShiftRightImm_is_sra_memory_receives (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `ShiftRightImm_is_srl` row. -/
def ShiftRightImm_is_srl_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) : List F :=
  [w.v0, 10, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- State received by the `ShiftRightImm_is_srl` row. -/
def ShiftRightImm_is_srl_state_receive (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) : List F :=
  [w.v59, w.v60 + w.v61 * 65536, w.v0, w.v1]

/-- State sent by the `ShiftRightImm_is_srl` row. -/
def ShiftRightImm_is_srl_state_send (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) : List F :=
  [w.v59, 5 + w.v60 + w.v61 * 65536, w.v1, 4 + w.v1]

/-- Memory tuples consumed by the `ShiftRightImm_is_srl` row, with their multiplicities. -/
def ShiftRightImm_is_srl_memory_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) :
    List (F × List F) :=
  [(1, [w.v59, w.v79, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, w.v74, w.v62, w.v66, w.v67, w.v68, w.v69])]

/-- Memory tuples produced by the `ShiftRightImm_is_srl` row, with their multiplicities. -/
def ShiftRightImm_is_srl_memory_receives (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) :
    List (F × List F) :=
  [(1, [w.v59, 2 + w.v60 + w.v61 * 65536, w.v63, w.v75, w.v76, w.v77, w.v78]),
   (1, [w.v59, 3 + w.v60 + w.v61 * 65536, w.v62, w.v70, w.v71, w.v72, w.v73])]

/-- Instruction sent on the Program bus by the `Branch_is_beq` row. -/
def Branch_is_beq_fetch (w : Chips.Branch.Branch_is_beq.W) : List F :=
  [w.v24, 21, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_beq` row. -/
def Branch_is_beq_state_receive (w : Chips.Branch.Branch_is_beq.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_beq` row. -/
def Branch_is_beq_state_send (w : Chips.Branch.Branch_is_beq.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_beq` row, with their multiplicities. -/
def Branch_is_beq_memory_sends (w : Chips.Branch.Branch_is_beq.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_beq` row, with their multiplicities. -/
def Branch_is_beq_memory_receives (w : Chips.Branch.Branch_is_beq.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Branch_is_bgez` row. -/
def Branch_is_bgez_fetch (w : Chips.Branch.Branch_is_bgez.W) : List F :=
  [w.v24, 22, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_bgez` row. -/
def Branch_is_bgez_state_receive (w : Chips.Branch.Branch_is_bgez.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_bgez` row. -/
def Branch_is_bgez_state_send (w : Chips.Branch.Branch_is_bgez.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_bgez` row, with their multiplicities. -/
def Branch_is_bgez_memory_sends (w : Chips.Branch.Branch_is_bgez.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_bgez` row, with their multiplicities. -/
def Branch_is_bgez_memory_receives (w : Chips.Branch.Branch_is_bgez.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Branch_is_bgtz` row. -/
def Branch_is_bgtz_fetch (w : Chips.Branch.Branch_is_bgtz.W) : List F :=
  [w.v24, 23, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_bgtz` row. -/
def Branch_is_bgtz_state_receive (w : Chips.Branch.Branch_is_bgtz.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_bgtz` row. -/
def Branch_is_bgtz_state_send (w : Chips.Branch.Branch_is_bgtz.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_bgtz` row, with their multiplicities. -/
def Branch_is_bgtz_memory_sends (w : Chips.Branch.Branch_is_bgtz.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_bgtz` row, with their multiplicities. -/
def Branch_is_bgtz_memory_receives (w : Chips.Branch.Branch_is_bgtz.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Branch_is_blez` row. -/
def Branch_is_blez_fetch (w : Chips.Branch.Branch_is_blez.W) : List F :=
  [w.v24, 24, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_blez` row. -/
def Branch_is_blez_state_receive (w : Chips.Branch.Branch_is_blez.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_blez` row. -/
def Branch_is_blez_state_send (w : Chips.Branch.Branch_is_blez.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_blez` row, with their multiplicities. -/
def Branch_is_blez_memory_sends (w : Chips.Branch.Branch_is_blez.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_blez` row, with their multiplicities. -/
def Branch_is_blez_memory_receives (w : Chips.Branch.Branch_is_blez.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Branch_is_bltz` row. -/
def Branch_is_bltz_fetch (w : Chips.Branch.Branch_is_bltz.W) : List F :=
  [w.v24, 25, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_bltz` row. -/
def Branch_is_bltz_state_receive (w : Chips.Branch.Branch_is_bltz.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_bltz` row. -/
def Branch_is_bltz_state_send (w : Chips.Branch.Branch_is_bltz.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_bltz` row, with their multiplicities. -/
def Branch_is_bltz_memory_sends (w : Chips.Branch.Branch_is_bltz.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_bltz` row, with their multiplicities. -/
def Branch_is_bltz_memory_receives (w : Chips.Branch.Branch_is_bltz.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Branch_is_bne` row. -/
def Branch_is_bne_fetch (w : Chips.Branch.Branch_is_bne.W) : List F :=
  [w.v24, 26, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `Branch_is_bne` row. -/
def Branch_is_bne_state_receive (w : Chips.Branch.Branch_is_bne.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]

/-- State sent by the `Branch_is_bne` row. -/
def Branch_is_bne_state_send (w : Chips.Branch.Branch_is_bne.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25 + w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216, w.v30 +
    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]

/-- Memory tuples consumed by the `Branch_is_bne` row, with their multiplicities. -/
def Branch_is_bne_memory_sends (w : Chips.Branch.Branch_is_bne.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `Branch_is_bne` row, with their multiplicities. -/
def Branch_is_bne_memory_receives (w : Chips.Branch.Branch_is_bne.W) :
    List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `Jump_is_jump` row. -/
def Jump_is_jump_fetch (w : Chips.Jump.Jump_is_jump.W) : List F :=
  [w.v34, 27, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- State received by the `Jump_is_jump` row. -/
def Jump_is_jump_state_receive (w : Chips.Jump.Jump_is_jump.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v34, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216]

/-- State sent by the `Jump_is_jump` row. -/
def Jump_is_jump_state_send (w : Chips.Jump.Jump_is_jump.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216, w.v40 +
    w.v41 * 256 + w.v42 * 65536 + w.v43 * 16777216]

/-- Memory tuples consumed by the `Jump_is_jump` row, with their multiplicities. -/
def Jump_is_jump_memory_sends (w : Chips.Jump.Jump_is_jump.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, w.v28, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, w.v33, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, w.v23, w.v3, w.v15, w.v16, w.v17, w.v18])]

/-- Memory tuples produced by the `Jump_is_jump` row, with their multiplicities. -/
def Jump_is_jump_memory_receives (w : Chips.Jump.Jump_is_jump.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v19, w.v20, w.v21, w.v22])]

/-- Instruction sent on the Program bus by the `Jump_is_jumpdirect` row. -/
def Jump_is_jumpdirect_fetch (w : Chips.Jump.Jump_is_jumpdirect.W) : List F :=
  [w.v34, 29, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- State received by the `Jump_is_jumpdirect` row. -/
def Jump_is_jumpdirect_state_receive (w : Chips.Jump.Jump_is_jumpdirect.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v34, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216]

/-- State sent by the `Jump_is_jumpdirect` row. -/
def Jump_is_jumpdirect_state_send (w : Chips.Jump.Jump_is_jumpdirect.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216, w.v40 +
    w.v41 * 256 + w.v42 * 65536 + w.v43 * 16777216]

/-- Memory tuples consumed by the `Jump_is_jumpdirect` row, with their multiplicities. -/
def Jump_is_jumpdirect_memory_sends (w : Chips.Jump.Jump_is_jumpdirect.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, w.v28, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, w.v33, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, w.v23, w.v3, w.v15, w.v16, w.v17, w.v18])]

/-- Memory tuples produced by the `Jump_is_jumpdirect` row, with their multiplicities. -/
def Jump_is_jumpdirect_memory_receives (w : Chips.Jump.Jump_is_jumpdirect.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v19, w.v20, w.v21, w.v22])]

/-- Instruction sent on the Program bus by the `Jump_is_jumpi` row. -/
def Jump_is_jumpi_fetch (w : Chips.Jump.Jump_is_jumpi.W) : List F :=
  [w.v34, 28, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- State received by the `Jump_is_jumpi` row. -/
def Jump_is_jumpi_state_receive (w : Chips.Jump.Jump_is_jumpi.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v34, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216]

/-- State sent by the `Jump_is_jumpi` row. -/
def Jump_is_jumpi_state_send (w : Chips.Jump.Jump_is_jumpi.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216, w.v40 +
    w.v41 * 256 + w.v42 * 65536 + w.v43 * 16777216]

/-- Memory tuples consumed by the `Jump_is_jumpi` row, with their multiplicities. -/
def Jump_is_jumpi_memory_sends (w : Chips.Jump.Jump_is_jumpi.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, w.v28, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, w.v33, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, w.v23, w.v3, w.v15, w.v16, w.v17, w.v18])]

/-- Memory tuples produced by the `Jump_is_jumpi` row, with their multiplicities. -/
def Jump_is_jumpi_memory_receives (w : Chips.Jump.Jump_is_jumpi.W) :
    List (F × List F) :=
  [(1 - w.v13, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v24, w.v25, w.v26, w.v27]),
   (1 - w.v14, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v8, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v19, w.v20, w.v21, w.v22])]

/-- Instruction sent on the Program bus by the `LoadWord_is_ll` row. -/
def LoadWord_is_ll_fetch (w : Chips.LoadWord.LoadWord_is_ll.W) : List F :=
  [w.v24, 38, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadWord_is_ll` row. -/
def LoadWord_is_ll_state_receive (w : Chips.LoadWord.LoadWord_is_ll.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadWord_is_ll` row. -/
def LoadWord_is_ll_state_send (w : Chips.LoadWord.LoadWord_is_ll.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadWord_is_ll` row, with their multiplicities. -/
def LoadWord_is_ll_memory_sends (w : Chips.LoadWord.LoadWord_is_ll.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadWord_is_ll` row, with their multiplicities. -/
def LoadWord_is_ll_memory_receives (w : Chips.LoadWord.LoadWord_is_ll.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `LoadWord_is_lw` row. -/
def LoadWord_is_lw_fetch (w : Chips.LoadWord.LoadWord_is_lw.W) : List F :=
  [w.v24, 35, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadWord_is_lw` row. -/
def LoadWord_is_lw_state_receive (w : Chips.LoadWord.LoadWord_is_lw.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadWord_is_lw` row. -/
def LoadWord_is_lw_state_send (w : Chips.LoadWord.LoadWord_is_lw.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadWord_is_lw` row, with their multiplicities. -/
def LoadWord_is_lw_memory_sends (w : Chips.LoadWord.LoadWord_is_lw.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadWord_is_lw` row, with their multiplicities. -/
def LoadWord_is_lw_memory_receives (w : Chips.LoadWord.LoadWord_is_lw.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `LoadNarrow_is_lb` row. -/
def LoadNarrow_is_lb_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) : List F :=
  [w.v24, 31, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadNarrow_is_lb` row. -/
def LoadNarrow_is_lb_state_receive (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadNarrow_is_lb` row. -/
def LoadNarrow_is_lb_state_send (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadNarrow_is_lb` row, with their multiplicities. -/
def LoadNarrow_is_lb_memory_sends (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadNarrow_is_lb` row, with their multiplicities. -/
def LoadNarrow_is_lb_memory_receives (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `LoadNarrow_is_lbu` row. -/
def LoadNarrow_is_lbu_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) : List F :=
  [w.v24, 32, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadNarrow_is_lbu` row. -/
def LoadNarrow_is_lbu_state_receive (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadNarrow_is_lbu` row. -/
def LoadNarrow_is_lbu_state_send (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadNarrow_is_lbu` row, with their multiplicities. -/
def LoadNarrow_is_lbu_memory_sends (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadNarrow_is_lbu` row, with their multiplicities. -/
def LoadNarrow_is_lbu_memory_receives (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `LoadNarrow_is_lh` row. -/
def LoadNarrow_is_lh_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) : List F :=
  [w.v24, 33, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadNarrow_is_lh` row. -/
def LoadNarrow_is_lh_state_receive (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadNarrow_is_lh` row. -/
def LoadNarrow_is_lh_state_send (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadNarrow_is_lh` row, with their multiplicities. -/
def LoadNarrow_is_lh_memory_sends (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadNarrow_is_lh` row, with their multiplicities. -/
def LoadNarrow_is_lh_memory_receives (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `LoadNarrow_is_lhu` row. -/
def LoadNarrow_is_lhu_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) : List F :=
  [w.v24, 34, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `LoadNarrow_is_lhu` row. -/
def LoadNarrow_is_lhu_state_receive (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `LoadNarrow_is_lhu` row. -/
def LoadNarrow_is_lhu_state_send (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `LoadNarrow_is_lhu` row, with their multiplicities. -/
def LoadNarrow_is_lhu_memory_sends (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `LoadNarrow_is_lhu` row, with their multiplicities. -/
def LoadNarrow_is_lhu_memory_receives (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `StoreWord_is_sc` row. -/
def StoreWord_is_sc_fetch (w : Chips.StoreWord.StoreWord_is_sc.W) : List F :=
  [w.v24, 44, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `StoreWord_is_sc` row. -/
def StoreWord_is_sc_state_receive (w : Chips.StoreWord.StoreWord_is_sc.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `StoreWord_is_sc` row. -/
def StoreWord_is_sc_state_send (w : Chips.StoreWord.StoreWord_is_sc.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `StoreWord_is_sc` row, with their multiplicities. -/
def StoreWord_is_sc_memory_sends (w : Chips.StoreWord.StoreWord_is_sc.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `StoreWord_is_sc` row, with their multiplicities. -/
def StoreWord_is_sc_memory_receives (w : Chips.StoreWord.StoreWord_is_sc.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `StoreWord_is_sw` row. -/
def StoreWord_is_sw_fetch (w : Chips.StoreWord.StoreWord_is_sw.W) : List F :=
  [w.v24, 41, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `StoreWord_is_sw` row. -/
def StoreWord_is_sw_state_receive (w : Chips.StoreWord.StoreWord_is_sw.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `StoreWord_is_sw` row. -/
def StoreWord_is_sw_state_send (w : Chips.StoreWord.StoreWord_is_sw.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `StoreWord_is_sw` row, with their multiplicities. -/
def StoreWord_is_sw_memory_sends (w : Chips.StoreWord.StoreWord_is_sw.W) :
    List (F × List F) :=
  [(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `StoreWord_is_sw` row, with their multiplicities. -/
def StoreWord_is_sw_memory_receives (w : Chips.StoreWord.StoreWord_is_sw.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `StoreNarrow_is_sb` row. -/
def StoreNarrow_is_sb_fetch (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) : List F :=
  [w.v24, 39, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `StoreNarrow_is_sb` row. -/
def StoreNarrow_is_sb_state_receive (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `StoreNarrow_is_sb` row. -/
def StoreNarrow_is_sb_state_send (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `StoreNarrow_is_sb` row, with their multiplicities. -/
def StoreNarrow_is_sb_memory_sends (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `StoreNarrow_is_sb` row, with their multiplicities. -/
def StoreNarrow_is_sb_memory_receives (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `StoreNarrow_is_sh` row. -/
def StoreNarrow_is_sh_fetch (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) : List F :=
  [w.v24, 40, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `StoreNarrow_is_sh` row. -/
def StoreNarrow_is_sh_state_receive (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `StoreNarrow_is_sh` row. -/
def StoreNarrow_is_sh_state_send (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `StoreNarrow_is_sh` row, with their multiplicities. -/
def StoreNarrow_is_sh_memory_sends (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `StoreNarrow_is_sh` row, with their multiplicities. -/
def StoreNarrow_is_sh_memory_receives (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `MemoryUnaligned_is_lwl` row. -/
def MemoryUnaligned_is_lwl_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) : List F :=
  [w.v24, 36, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `MemoryUnaligned_is_lwl` row. -/
def MemoryUnaligned_is_lwl_state_receive (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `MemoryUnaligned_is_lwl` row. -/
def MemoryUnaligned_is_lwl_state_send (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `MemoryUnaligned_is_lwl` row, with their multiplicities. -/
def MemoryUnaligned_is_lwl_memory_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `MemoryUnaligned_is_lwl` row, with their multiplicities. -/
def MemoryUnaligned_is_lwl_memory_receives (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `MemoryUnaligned_is_lwr` row. -/
def MemoryUnaligned_is_lwr_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) : List F :=
  [w.v24, 37, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `MemoryUnaligned_is_lwr` row. -/
def MemoryUnaligned_is_lwr_state_receive (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `MemoryUnaligned_is_lwr` row. -/
def MemoryUnaligned_is_lwr_state_send (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `MemoryUnaligned_is_lwr` row, with their multiplicities. -/
def MemoryUnaligned_is_lwr_memory_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `MemoryUnaligned_is_lwr` row, with their multiplicities. -/
def MemoryUnaligned_is_lwr_memory_receives (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `MemoryUnaligned_is_swl` row. -/
def MemoryUnaligned_is_swl_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) : List F :=
  [w.v24, 42, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `MemoryUnaligned_is_swl` row. -/
def MemoryUnaligned_is_swl_state_receive (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `MemoryUnaligned_is_swl` row. -/
def MemoryUnaligned_is_swl_state_send (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `MemoryUnaligned_is_swl` row, with their multiplicities. -/
def MemoryUnaligned_is_swl_memory_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `MemoryUnaligned_is_swl` row, with their multiplicities. -/
def MemoryUnaligned_is_swl_memory_receives (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

/-- Instruction sent on the Program bus by the `MemoryUnaligned_is_swr` row. -/
def MemoryUnaligned_is_swr_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) : List F :=
  [w.v24, 43, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- State received by the `MemoryUnaligned_is_swr` row. -/
def MemoryUnaligned_is_swr_state_receive (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v24, w.v25]

/-- State sent by the `MemoryUnaligned_is_swr` row. -/
def MemoryUnaligned_is_swr_state_send (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]

/-- Memory tuples consumed by the `MemoryUnaligned_is_swr` row, with their multiplicities. -/
def MemoryUnaligned_is_swr_memory_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) :
    List (F × List F) :=
  [(1, [w.v42, w.v43, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30, w.v34,
     w.v35, w.v36, w.v37]),
   (1, [w.v0, w.v23, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, w.v18, w.v3, w.v10, w.v11, w.v12, w.v13])]

/-- Memory tuples produced by the `MemoryUnaligned_is_swr` row, with their multiplicities. -/
def MemoryUnaligned_is_swr_memory_receives (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + w.v2 * 65536, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - w.v30,
     w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v14, w.v15, w.v16, w.v17])]

end ZirenDet.Step
