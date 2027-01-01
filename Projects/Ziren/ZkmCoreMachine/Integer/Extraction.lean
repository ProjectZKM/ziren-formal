-- Generated from the pinned Ziren AIR by Integer/check.py.
import ZirenDet.Chips.AddSubImm
import ZirenDet.Chips.BitwiseImm
import ZirenDet.Chips.LtImm
import ZirenDet.Chips.ShiftLeftImm
import ZirenDet.Chips.ShiftRight
import ZirenDet.Chips.ShiftRightImm
import ZirenDet.Chips.CloClz
import ZirenDet.Chips.CloClzClo
import ZirenDet.Chips.MovCond
import ZirenDet.Chips.Branch
import ZirenDet.Chips.Mul
import ZirenDet.Chips.DivRem
import ZirenDet.Chips.MiscInstrs
import ZirenDet.Chips.LoadWord
import ZirenDet.Chips.LoadNarrow
import ZirenDet.Chips.StoreWord
import ZirenDet.Chips.StoreNarrow
import ZirenDet.Chips.Jump
import ZirenDet.Chips.MemoryUnaligned


namespace ZirenDet.Bridge.Integer
open ZirenDet

/-- Instruction fetched by the `AddSubImm_is_add` row. -/
def AddSubImm_is_add_fetch (w : Chips.AddSubImm.AddSubImm_is_add.W) : List F :=
  [w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- Byte sends of the `AddSubImm_is_add` row with their multiplicities. -/
def AddSubImm_is_add_sends (w : Chips.AddSubImm.AddSubImm_is_add.W) :
    List (F × List F) :=
  [(1, [8, w.v7, 0, 0, 0]),
   (1, [10, w.v8, 0, 10, 0]),
   (1, [8, 1 + w.v7 + w.v8 * 65536 - w.v29, 0, 0, 0]),
   (1, [8, 2 + w.v7 + w.v8 * 65536 - w.v24, 0, 0, 0]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23])]

/-- Instruction fetched by the `AddSubImm_is_sub` row. -/
def AddSubImm_is_sub_fetch (w : Chips.AddSubImm.AddSubImm_is_sub.W) : List F :=
  [w.v0, 1, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- Byte sends of the `AddSubImm_is_sub` row with their multiplicities. -/
def AddSubImm_is_sub_sends (w : Chips.AddSubImm.AddSubImm_is_sub.W) :
    List (F × List F) :=
  [(1, [8, w.v7, 0, 0, 0]),
   (1, [10, w.v8, 0, 10, 0]),
   (1, [8, 1 + w.v7 + w.v8 * 65536 - w.v29, 0, 0, 0]),
   (1, [8, 2 + w.v7 + w.v8 * 65536 - w.v24, 0, 0, 0]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23])]

/-- Instruction fetched by the `BitwiseImm_is_and` row. -/
def BitwiseImm_is_and_fetch (w : Chips.BitwiseImm.BitwiseImm_is_and.W) : List F :=
  [w.v0, 15, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- Byte sends of the `BitwiseImm_is_and` row with their multiplicities. -/
def BitwiseImm_is_and_sends (w : Chips.BitwiseImm.BitwiseImm_is_and.W) :
    List (F × List F) :=
  [(w.v2, [0, w.v20, 0, w.v25, w.v11]),
   (w.v2, [0, w.v21, 0, w.v26, w.v12]),
   (w.v2, [0, w.v22, 0, w.v27, w.v13]),
   (w.v2, [0, w.v23, 0, w.v28, w.v14]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [10, w.v8, 0, 10, 0]),
   (1, [8, 1 + w.v7 + w.v8 * 65536 - w.v29, 0, 0, 0]),
   (1, [8, 2 + w.v7 + w.v8 * 65536 - w.v24, 0, 0, 0]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23])]

/-- Instruction fetched by the `BitwiseImm_is_or` row. -/
def BitwiseImm_is_or_fetch (w : Chips.BitwiseImm.BitwiseImm_is_or.W) : List F :=
  [w.v0, 16, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- Byte sends of the `BitwiseImm_is_or` row with their multiplicities. -/
def BitwiseImm_is_or_sends (w : Chips.BitwiseImm.BitwiseImm_is_or.W) :
    List (F × List F) :=
  [(w.v2, [1, w.v20, 0, w.v25, w.v11]),
   (w.v2, [1, w.v21, 0, w.v26, w.v12]),
   (w.v2, [1, w.v22, 0, w.v27, w.v13]),
   (w.v2, [1, w.v23, 0, w.v28, w.v14]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [10, w.v8, 0, 10, 0]),
   (1, [8, 1 + w.v7 + w.v8 * 65536 - w.v29, 0, 0, 0]),
   (1, [8, 2 + w.v7 + w.v8 * 65536 - w.v24, 0, 0, 0]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23])]

/-- Instruction fetched by the `BitwiseImm_is_xor` row. -/
def BitwiseImm_is_xor_fetch (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) : List F :=
  [w.v0, 17, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]

/-- Byte sends of the `BitwiseImm_is_xor` row with their multiplicities. -/
def BitwiseImm_is_xor_sends (w : Chips.BitwiseImm.BitwiseImm_is_xor.W) :
    List (F × List F) :=
  [(w.v2, [2, w.v20, 0, w.v25, w.v11]),
   (w.v2, [2, w.v21, 0, w.v26, w.v12]),
   (w.v2, [2, w.v22, 0, w.v27, w.v13]),
   (w.v2, [2, w.v23, 0, w.v28, w.v14]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [10, w.v8, 0, 10, 0]),
   (1, [8, 1 + w.v7 + w.v8 * 65536 - w.v29, 0, 0, 0]),
   (1, [8, 2 + w.v7 + w.v8 * 65536 - w.v24, 0, 0, 0]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23])]

/-- Instruction fetched by the `LtImm_is_slt` row. -/
def LtImm_is_slt_fetch (w : Chips.LtImm.LtImm_is_slt.W) : List F :=
  [w.v0, 13, w.v7, w.v8, 0, 0, 0, w.v9, w.v10, w.v11, w.v12, w.v13, 0, 1]

/-- Byte sends of the `LtImm_is_slt` row with their multiplicities. -/
def LtImm_is_slt_sends (w : Chips.LtImm.LtImm_is_slt.W) :
    List (F × List F) :=
  [(1, [0, w.v32, 0, w.v26, 127]),
   (1, [0, w.v33, 0, w.v12, 127]),
   (1, [6, w.v39, 0, w.v42, w.v43]),
   (1, [8, w.v5, 0, 0, 0]),
   (1, [10, w.v6, 0, 10, 0]),
   (1, [8, 1 + w.v5 + w.v6 * 65536 - w.v27, 0, 0, 0]),
   (1, [8, 2 + w.v5 + w.v6 * 65536 - w.v22, 0, 0, 0]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21])]

/-- Instruction fetched by the `LtImm_is_sltu` row. -/
def LtImm_is_sltu_fetch (w : Chips.LtImm.LtImm_is_sltu.W) : List F :=
  [w.v0, 14, w.v7, w.v8, 0, 0, 0, w.v9, w.v10, w.v11, w.v12, w.v13, 0, 1]

/-- Byte sends of the `LtImm_is_sltu` row with their multiplicities. -/
def LtImm_is_sltu_sends (w : Chips.LtImm.LtImm_is_sltu.W) :
    List (F × List F) :=
  [(1, [0, w.v32, 0, w.v26, 127]),
   (1, [0, w.v33, 0, w.v12, 127]),
   (1, [6, w.v39, 0, w.v42, w.v43]),
   (1, [8, w.v5, 0, 0, 0]),
   (1, [10, w.v6, 0, 10, 0]),
   (1, [8, 1 + w.v5 + w.v6 * 65536 - w.v27, 0, 0, 0]),
   (1, [8, 2 + w.v5 + w.v6 * 65536 - w.v22, 0, 0, 0]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21])]

/-- Instruction fetched by the `ShiftLeftImm` row. -/
def ShiftLeftImm_fetch (w : Chips.ShiftLeftImm.ShiftLeftImm.W) : List F :=
  [w.v0, 9, w.v24, w.v25, 0, 0, 0, w.v26, 0, 0, 0, w.v27, 0, 1]

/-- Byte sends of the `ShiftLeftImm` row with their multiplicities. -/
def ShiftLeftImm_sends (w : Chips.ShiftLeftImm.ShiftLeftImm.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v8, w.v9]),
   (1, [4, 0, 0, w.v10, w.v11]),
   (1, [4, 0, 0, w.v12, w.v13]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [8, w.v22, 0, 0, 0]),
   (1, [10, w.v23, 0, 10, 0]),
   (1, [8, 1 + w.v22 + w.v23 * 65536 - w.v41, 0, 0, 0]),
   (1, [8, 2 + w.v22 + w.v23 * 65536 - w.v36, 0, 0, 0]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35])]

/-- Instruction fetched by the `ShiftRight_is_ror` row. -/
def ShiftRight_is_ror_fetch (w : Chips.ShiftRight.ShiftRight_is_ror.W) : List F :=
  [w.v0, 12, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- Byte sends of the `ShiftRight_is_ror` row with their multiplicities. -/
def ShiftRight_is_ror_sends (w : Chips.ShiftRight.ShiftRight_is_ror.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, w.v60 + w.v61 * 65536 - w.v84, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `ShiftRight_is_sra` row. -/
def ShiftRight_is_sra_fetch (w : Chips.ShiftRight.ShiftRight_is_sra.W) : List F :=
  [w.v0, 11, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- Byte sends of the `ShiftRight_is_sra` row with their multiplicities. -/
def ShiftRight_is_sra_sends (w : Chips.ShiftRight.ShiftRight_is_sra.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, w.v60 + w.v61 * 65536 - w.v84, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `ShiftRight_is_srl` row. -/
def ShiftRight_is_srl_fetch (w : Chips.ShiftRight.ShiftRight_is_srl.W) : List F :=
  [w.v0, 10, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 0]

/-- Byte sends of the `ShiftRight_is_srl` row with their multiplicities. -/
def ShiftRight_is_srl_sends (w : Chips.ShiftRight.ShiftRight_is_srl.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, w.v60 + w.v61 * 65536 - w.v84, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `ShiftRightImm_is_ror` row. -/
def ShiftRightImm_is_ror_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) : List F :=
  [w.v0, 12, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- Byte sends of the `ShiftRightImm_is_ror` row with their multiplicities. -/
def ShiftRightImm_is_ror_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_ror.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `ShiftRightImm_is_sra` row. -/
def ShiftRightImm_is_sra_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) : List F :=
  [w.v0, 11, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- Byte sends of the `ShiftRightImm_is_sra` row with their multiplicities. -/
def ShiftRightImm_is_sra_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_sra.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `ShiftRightImm_is_srl` row. -/
def ShiftRightImm_is_srl_fetch (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) : List F :=
  [w.v0, 10, w.v62, w.v63, 0, 0, 0, w.v64, 0, 0, 0, w.v65, 0, 1]

/-- Byte sends of the `ShiftRightImm_is_srl` row with their multiplicities. -/
def ShiftRightImm_is_srl_sends (w : Chips.ShiftRightImm.ShiftRightImm_is_srl.W) :
    List (F × List F) :=
  [(1, [7, w.v46, 0, w.v78, 0]),
   (1, [5, w.v45, w.v37, w.v21, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v44, w.v36, w.v20, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v43, w.v35, w.v19, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v42, w.v34, w.v18, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v41, w.v33, w.v17, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v40, w.v32, w.v16, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v39, w.v31, w.v15, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [5, w.v38, w.v30, w.v14, w.v47 + w.v48 * 2 + w.v49 * 4]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [4, 0, 0, w.v22, w.v23]),
   (1, [4, 0, 0, w.v24, w.v25]),
   (1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (1, [4, 0, 0, w.v38, w.v39]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [8, w.v60, 0, 0, 0]),
   (1, [10, w.v61, 0, 10, 0]),
   (1, [8, 1 + w.v60 + w.v61 * 65536 - w.v79, 0, 0, 0]),
   (1, [8, 2 + w.v60 + w.v61 * 65536 - w.v74, 0, 0, 0]),
   (1, [4, 0, 0, w.v70, w.v71]),
   (1, [4, 0, 0, w.v72, w.v73])]

/-- Instruction fetched by the `CloClz_is_clz` row. -/
def CloClz_is_clz_fetch (w : Chips.CloClz.CloClz_is_clz.W) : List F :=
  [w.v0, 19, w.v69, w.v70, 0, 0, 0, w.v71, w.v72, w.v73, w.v74, w.v75, 0, 1]

/-- Byte sends of the `CloClz_is_clz` row with their multiplicities. -/
def CloClz_is_clz_sends (w : Chips.CloClz.CloClz_is_clz.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [6, 1, 0, w.v2, 33]),
   (1, [8, w.v67, 0, 0, 0]),
   (1, [10, w.v68, 0, 10, 0]),
   (1, [8, 1 + w.v67 + w.v68 * 65536 - w.v89, 0, 0, 0]),
   (1, [8, 2 + w.v67 + w.v68 * 65536 - w.v84, 0, 0, 0]),
   (1, [4, 0, 0, w.v80, w.v81]),
   (1, [4, 0, 0, w.v82, w.v83]),
   (1 - w.v10, [7, w.v55, 0, w.v9, 0]),
   (1 - w.v10, [5, w.v54, w.v46, w.v30, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v53, w.v45, w.v29, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v52, w.v44, w.v28, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v51, w.v43, w.v27, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v50, w.v42, w.v26, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v49, w.v41, w.v25, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v48, w.v40, w.v24, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v47, w.v39, w.v23, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [4, 0, 0, w.v23, w.v24]),
   (1 - w.v10, [4, 0, 0, w.v25, w.v26]),
   (1 - w.v10, [4, 0, 0, w.v27, w.v28]),
   (1 - w.v10, [4, 0, 0, w.v29, w.v30]),
   (1 - w.v10, [4, 0, 0, w.v31, w.v32]),
   (1 - w.v10, [4, 0, 0, w.v33, w.v34]),
   (1 - w.v10, [4, 0, 0, w.v35, w.v36]),
   (1 - w.v10, [4, 0, 0, w.v37, w.v38]),
   (1 - w.v10, [4, 0, 0, w.v39, w.v40]),
   (1 - w.v10, [4, 0, 0, w.v41, w.v42]),
   (1 - w.v10, [4, 0, 0, w.v43, w.v44]),
   (1 - w.v10, [4, 0, 0, w.v45, w.v46]),
   (1 - w.v10, [4, 0, 0, w.v47, w.v48]),
   (1 - w.v10, [4, 0, 0, w.v49, w.v50]),
   (1 - w.v10, [4, 0, 0, w.v51, w.v52]),
   (1 - w.v10, [4, 0, 0, w.v53, w.v54])]

/-- Instruction fetched by the `CloClzClo_is_clo` row. -/
def CloClzClo_is_clo_fetch (w : Chips.CloClzClo.CloClzClo_is_clo.W) : List F :=
  [w.v0, 20, w.v69, w.v70, 0, 0, 0, w.v71, w.v72, w.v73, w.v74, w.v75, 0, 1]

/-- Byte sends of the `CloClzClo_is_clo` row with their multiplicities. -/
def CloClzClo_is_clo_sends (w : Chips.CloClzClo.CloClzClo_is_clo.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [6, 1, 0, w.v2, 33]),
   (1, [8, w.v67, 0, 0, 0]),
   (1, [10, w.v68, 0, 10, 0]),
   (1, [8, 1 + w.v67 + w.v68 * 65536 - w.v89, 0, 0, 0]),
   (1, [8, 2 + w.v67 + w.v68 * 65536 - w.v84, 0, 0, 0]),
   (1, [4, 0, 0, w.v80, w.v81]),
   (1, [4, 0, 0, w.v82, w.v83]),
   (1 - w.v10, [7, w.v55, 0, w.v9, 0]),
   (1 - w.v10, [5, w.v54, w.v46, w.v30, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v53, w.v45, w.v29, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v52, w.v44, w.v28, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v51, w.v43, w.v27, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v50, w.v42, w.v26, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v49, w.v41, w.v25, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v48, w.v40, w.v24, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [5, w.v47, w.v39, w.v23, w.v56 + w.v57 * 2 + w.v58 * 4]),
   (1 - w.v10, [4, 0, 0, w.v23, w.v24]),
   (1 - w.v10, [4, 0, 0, w.v25, w.v26]),
   (1 - w.v10, [4, 0, 0, w.v27, w.v28]),
   (1 - w.v10, [4, 0, 0, w.v29, w.v30]),
   (1 - w.v10, [4, 0, 0, w.v31, w.v32]),
   (1 - w.v10, [4, 0, 0, w.v33, w.v34]),
   (1 - w.v10, [4, 0, 0, w.v35, w.v36]),
   (1 - w.v10, [4, 0, 0, w.v37, w.v38]),
   (1 - w.v10, [4, 0, 0, w.v39, w.v40]),
   (1 - w.v10, [4, 0, 0, w.v41, w.v42]),
   (1 - w.v10, [4, 0, 0, w.v43, w.v44]),
   (1 - w.v10, [4, 0, 0, w.v45, w.v46]),
   (1 - w.v10, [4, 0, 0, w.v47, w.v48]),
   (1 - w.v10, [4, 0, 0, w.v49, w.v50]),
   (1 - w.v10, [4, 0, 0, w.v51, w.v52]),
   (1 - w.v10, [4, 0, 0, w.v53, w.v54])]

/-- Instruction fetched by the `MovCond_is_meq` row. -/
def MovCond_is_meq_fetch (w : Chips.MovCond.MovCond_is_meq.W) : List F :=
  [w.v0, 50, w.v14, w.v15, w.v16, w.v17, w.v18, w.v19, w.v20, w.v21, w.v22, w.v23, w.v24, w.v25]

/-- Byte sends of the `MovCond_is_meq` row with their multiplicities. -/
def MovCond_is_meq_sends (w : Chips.MovCond.MovCond_is_meq.W) :
    List (F × List F) :=
  [(1, [8, w.v12, 0, 0, 0]),
   (1, [10, w.v13, 0, 10, 0]),
   (1 - w.v24, [8, 1 + w.v12 + w.v13 * 65536 - w.v39, 0, 0, 0]),
   (1 - w.v25, [8, w.v12 + w.v13 * 65536 - w.v44, 0, 0, 0]),
   (1, [8, 2 + w.v12 + w.v13 * 65536 - w.v34, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33])]

/-- Instruction fetched by the `MovCond_is_mne` row. -/
def MovCond_is_mne_fetch (w : Chips.MovCond.MovCond_is_mne.W) : List F :=
  [w.v0, 51, w.v14, w.v15, w.v16, w.v17, w.v18, w.v19, w.v20, w.v21, w.v22, w.v23, w.v24, w.v25]

/-- Byte sends of the `MovCond_is_mne` row with their multiplicities. -/
def MovCond_is_mne_sends (w : Chips.MovCond.MovCond_is_mne.W) :
    List (F × List F) :=
  [(1, [8, w.v12, 0, 0, 0]),
   (1, [10, w.v13, 0, 10, 0]),
   (1 - w.v24, [8, 1 + w.v12 + w.v13 * 65536 - w.v39, 0, 0, 0]),
   (1 - w.v25, [8, w.v12 + w.v13 * 65536 - w.v44, 0, 0, 0]),
   (1, [8, 2 + w.v12 + w.v13 * 65536 - w.v34, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33])]

/-- Instruction fetched by the `MovCond_is_wsbh` row. -/
def MovCond_is_wsbh_fetch (w : Chips.MovCond.MovCond_is_wsbh.W) : List F :=
  [w.v0, 52, w.v14, w.v15, w.v16, w.v17, w.v18, w.v19, w.v20, w.v21, w.v22, w.v23, w.v24, w.v25]

/-- Byte sends of the `MovCond_is_wsbh` row with their multiplicities. -/
def MovCond_is_wsbh_sends (w : Chips.MovCond.MovCond_is_wsbh.W) :
    List (F × List F) :=
  [(1, [8, w.v12, 0, 0, 0]),
   (1, [10, w.v13, 0, 10, 0]),
   (1 - w.v24, [8, 1 + w.v12 + w.v13 * 65536 - w.v39, 0, 0, 0]),
   (1 - w.v25, [8, w.v12 + w.v13 * 65536 - w.v44, 0, 0, 0]),
   (1, [8, 2 + w.v12 + w.v13 * 65536 - w.v34, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33])]

/-- Instruction fetched by the `Branch_is_beq` row. -/
def Branch_is_beq_fetch (w : Chips.Branch.Branch_is_beq.W) : List F :=
  [w.v24, 21, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_beq` row with their multiplicities. -/
def Branch_is_beq_sends (w : Chips.Branch.Branch_is_beq.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33])]

/-- Instruction fetched by the `Branch_is_bgez` row. -/
def Branch_is_bgez_fetch (w : Chips.Branch.Branch_is_bgez.W) : List F :=
  [w.v24, 22, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_bgez` row with their multiplicities. -/
def Branch_is_bgez_sends (w : Chips.Branch.Branch_is_bgez.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [7, w.v48, 0, w.v17, 0])]

/-- Instruction fetched by the `Branch_is_bgtz` row. -/
def Branch_is_bgtz_fetch (w : Chips.Branch.Branch_is_bgtz.W) : List F :=
  [w.v24, 23, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_bgtz` row with their multiplicities. -/
def Branch_is_bgtz_sends (w : Chips.Branch.Branch_is_bgtz.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [7, w.v48, 0, w.v17, 0])]

/-- Instruction fetched by the `Branch_is_blez` row. -/
def Branch_is_blez_fetch (w : Chips.Branch.Branch_is_blez.W) : List F :=
  [w.v24, 24, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_blez` row with their multiplicities. -/
def Branch_is_blez_sends (w : Chips.Branch.Branch_is_blez.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [7, w.v48, 0, w.v17, 0])]

/-- Instruction fetched by the `Branch_is_bltz` row. -/
def Branch_is_bltz_fetch (w : Chips.Branch.Branch_is_bltz.W) : List F :=
  [w.v24, 25, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_bltz` row with their multiplicities. -/
def Branch_is_bltz_sends (w : Chips.Branch.Branch_is_bltz.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [7, w.v48, 0, w.v17, 0])]

/-- Instruction fetched by the `Branch_is_bne` row. -/
def Branch_is_bne_fetch (w : Chips.Branch.Branch_is_bne.W) : List F :=
  [w.v24, 26, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `Branch_is_bne` row with their multiplicities. -/
def Branch_is_bne_sends (w : Chips.Branch.Branch_is_bne.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0]),
   (1 - w.v29, [6, 1, 0, w.v28, 127]),
   (1 - w.v34, [6, 1, 0, w.v33, 127]),
   (1, [4, 0, 0, w.v25, w.v26]),
   (1, [4, 0, 0, w.v27, w.v28]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33])]

/-- Instruction fetched by the `Mul_is_mul` row. -/
def Mul_is_mul_fetch (w : Chips.Mul.Mul_is_mul.W) : List F :=
  [w.v0, 2, w.v47, w.v48, 0, 0, 0, w.v49, 0, 0, 0, w.v50, 0, 0]

/-- Byte sends of the `Mul_is_mul` row with their multiplicities. -/
def Mul_is_mul_sends (w : Chips.Mul.Mul_is_mul.W) :
    List (F × List F) :=
  [(1, [7, w.v22, 0, w.v63, 0]),
   (1, [7, w.v23, 0, w.v68, 0]),
   (1, [8, w.v6, 0, 0, 0]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [8, w.v8, 0, 0, 0]),
   (1, [8, w.v9, 0, 0, 0]),
   (1, [8, w.v10, 0, 0, 0]),
   (1, [8, w.v11, 0, 0, 0]),
   (1, [8, w.v12, 0, 0, 0]),
   (1, [8, w.v13, 0, 0, 0]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, 1 + w.v45 + w.v46 * 65536 - w.v64, 0, 0, 0]),
   (1, [8, w.v45 + w.v46 * 65536 - w.v69, 0, 0, 0]),
   (1, [8, 2 + w.v45 + w.v46 * 65536 - w.v59, 0, 0, 0]),
   (1, [4, 0, 0, w.v55, w.v56]),
   (1, [4, 0, 0, w.v57, w.v58]),
   (w.v43, [8, w.v41, 0, 0, 0]),
   (w.v43, [10, w.v42, 0, 10, 0]),
   (w.v43, [4, 0, 0, w.v30, w.v31]),
   (w.v43, [4, 0, 0, w.v32, w.v33]),
   (w.v43, [4, 0, 0, w.v34, w.v35]),
   (w.v43, [4, 0, 0, w.v36, w.v37])]

/-- Instruction fetched by the `Mul_is_mult` row. -/
def Mul_is_mult_fetch (w : Chips.Mul.Mul_is_mult.W) : List F :=
  [w.v0, 3, w.v47, w.v48, 0, 0, 0, w.v49, 0, 0, 0, w.v50, 0, 0]

/-- Byte sends of the `Mul_is_mult` row with their multiplicities. -/
def Mul_is_mult_sends (w : Chips.Mul.Mul_is_mult.W) :
    List (F × List F) :=
  [(1, [7, w.v22, 0, w.v63, 0]),
   (1, [7, w.v23, 0, w.v68, 0]),
   (1, [8, w.v6, 0, 0, 0]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [8, w.v8, 0, 0, 0]),
   (1, [8, w.v9, 0, 0, 0]),
   (1, [8, w.v10, 0, 0, 0]),
   (1, [8, w.v11, 0, 0, 0]),
   (1, [8, w.v12, 0, 0, 0]),
   (1, [8, w.v13, 0, 0, 0]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, 1 + w.v45 + w.v46 * 65536 - w.v64, 0, 0, 0]),
   (1, [8, w.v45 + w.v46 * 65536 - w.v69, 0, 0, 0]),
   (1, [8, 2 + w.v45 + w.v46 * 65536 - w.v59, 0, 0, 0]),
   (1, [4, 0, 0, w.v55, w.v56]),
   (1, [4, 0, 0, w.v57, w.v58]),
   (w.v43, [8, w.v41, 0, 0, 0]),
   (w.v43, [10, w.v42, 0, 10, 0]),
   (w.v43, [4, 0, 0, w.v30, w.v31]),
   (w.v43, [4, 0, 0, w.v32, w.v33]),
   (w.v43, [4, 0, 0, w.v34, w.v35]),
   (w.v43, [4, 0, 0, w.v36, w.v37])]

/-- Instruction fetched by the `Mul_is_multu` row. -/
def Mul_is_multu_fetch (w : Chips.Mul.Mul_is_multu.W) : List F :=
  [w.v0, 4, w.v47, w.v48, 0, 0, 0, w.v49, 0, 0, 0, w.v50, 0, 0]

/-- Byte sends of the `Mul_is_multu` row with their multiplicities. -/
def Mul_is_multu_sends (w : Chips.Mul.Mul_is_multu.W) :
    List (F × List F) :=
  [(1, [7, w.v22, 0, w.v63, 0]),
   (1, [7, w.v23, 0, w.v68, 0]),
   (1, [8, w.v6, 0, 0, 0]),
   (1, [8, w.v7, 0, 0, 0]),
   (1, [8, w.v8, 0, 0, 0]),
   (1, [8, w.v9, 0, 0, 0]),
   (1, [8, w.v10, 0, 0, 0]),
   (1, [8, w.v11, 0, 0, 0]),
   (1, [8, w.v12, 0, 0, 0]),
   (1, [8, w.v13, 0, 0, 0]),
   (1, [4, 0, 0, w.v14, w.v15]),
   (1, [4, 0, 0, w.v16, w.v17]),
   (1, [4, 0, 0, w.v18, w.v19]),
   (1, [4, 0, 0, w.v20, w.v21]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, 1 + w.v45 + w.v46 * 65536 - w.v64, 0, 0, 0]),
   (1, [8, w.v45 + w.v46 * 65536 - w.v69, 0, 0, 0]),
   (1, [8, 2 + w.v45 + w.v46 * 65536 - w.v59, 0, 0, 0]),
   (1, [4, 0, 0, w.v55, w.v56]),
   (1, [4, 0, 0, w.v57, w.v58]),
   (w.v43, [8, w.v41, 0, 0, 0]),
   (w.v43, [10, w.v42, 0, 10, 0]),
   (w.v43, [4, 0, 0, w.v30, w.v31]),
   (w.v43, [4, 0, 0, w.v32, w.v33]),
   (w.v43, [4, 0, 0, w.v34, w.v35]),
   (w.v43, [4, 0, 0, w.v36, w.v37])]

/-- Instruction fetched by the `DivRem_is_div` row. -/
def DivRem_is_div_fetch (w : Chips.DivRem.DivRem_is_div.W) : List F :=
  [w.v0, 5, w.v93, w.v94, 0, 0, 0, w.v95, 0, 0, 0, w.v96, 0, 0]

/-- Byte sends of the `DivRem_is_div` row with their multiplicities. -/
def DivRem_is_div_sends (w : Chips.DivRem.DivRem_is_div.W) :
    List (F × List F) :=
  [(1, [7, w.v38, 0, w.v5, 0]),
   (1, [7, w.v39, 0, w.v114, 0]),
   (1, [8, w.v22, 0, 0, 0]),
   (1, [8, w.v23, 0, 0, 0]),
   (1, [8, w.v24, 0, 0, 0]),
   (1, [8, w.v25, 0, 0, 0]),
   (1, [8, w.v26, 0, 0, 0]),
   (1, [8, w.v27, 0, 0, 0]),
   (1, [8, w.v28, 0, 0, 0]),
   (1, [8, w.v29, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (w.v144, [4, 0, 0, w.v111, w.v112]),
   (w.v144, [4, 0, 0, w.v113, w.v114]),
   (w.v144, [4, 0, 0, w.v14, w.v15]),
   (w.v144, [4, 0, 0, w.v16, w.v17]),
   (w.v144, [4, 0, 0, w.v42, w.v43]),
   (w.v144, [4, 0, 0, w.v44, w.v45]),
   (w.v143, [4, 0, 0, w.v6, w.v7]),
   (w.v143, [4, 0, 0, w.v8, w.v9]),
   (w.v143, [4, 0, 0, w.v10, w.v11]),
   (w.v143, [4, 0, 0, w.v12, w.v13]),
   (w.v143, [4, 0, 0, w.v46, w.v47]),
   (w.v143, [4, 0, 0, w.v48, w.v49]),
   (w.v145, [0, w.v50, 0, w.v13, 127]),
   (w.v145, [0, w.v51, 0, w.v21, 127]),
   (w.v145, [6, w.v52, 0, w.v59, w.v60]),
   (1, [7, w.v139, 0, w.v109, 0]),
   (1, [7, w.v141, 0, w.v114, 0]),
   (1, [7, w.v140, 0, w.v9, 0]),
   (1, [4, 0, 0, w.v2, w.v3]),
   (1, [4, 0, 0, w.v4, w.v5]),
   (1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [8, w.v91, 0, 0, 0]),
   (1, [10, w.v92, 0, 10, 0]),
   (1, [8, 1 + w.v91 + w.v92 * 65536 - w.v110, 0, 0, 0]),
   (1, [8, w.v91 + w.v92 * 65536 - w.v115, 0, 0, 0]),
   (1, [8, 2 + w.v91 + w.v92 * 65536 - w.v105, 0, 0, 0]),
   (1, [4, 0, 0, w.v101, w.v102]),
   (1, [4, 0, 0, w.v103, w.v104]),
   (1, [8, w.v157, 0, 0, 0]),
   (1, [10, w.v158, 0, 10, 0]),
   (1, [4, 0, 0, w.v146, w.v147]),
   (1, [4, 0, 0, w.v148, w.v149]),
   (1, [4, 0, 0, w.v150, w.v151]),
   (1, [4, 0, 0, w.v152, w.v153])]

/-- Instruction fetched by the `DivRem_is_divu` row. -/
def DivRem_is_divu_fetch (w : Chips.DivRem.DivRem_is_divu.W) : List F :=
  [w.v0, 6, w.v93, w.v94, 0, 0, 0, w.v95, 0, 0, 0, w.v96, 0, 0]

/-- Byte sends of the `DivRem_is_divu` row with their multiplicities. -/
def DivRem_is_divu_sends (w : Chips.DivRem.DivRem_is_divu.W) :
    List (F × List F) :=
  [(1, [7, w.v38, 0, w.v5, 0]),
   (1, [7, w.v39, 0, w.v114, 0]),
   (1, [8, w.v22, 0, 0, 0]),
   (1, [8, w.v23, 0, 0, 0]),
   (1, [8, w.v24, 0, 0, 0]),
   (1, [8, w.v25, 0, 0, 0]),
   (1, [8, w.v26, 0, 0, 0]),
   (1, [8, w.v27, 0, 0, 0]),
   (1, [8, w.v28, 0, 0, 0]),
   (1, [8, w.v29, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (w.v144, [4, 0, 0, w.v111, w.v112]),
   (w.v144, [4, 0, 0, w.v113, w.v114]),
   (w.v144, [4, 0, 0, w.v14, w.v15]),
   (w.v144, [4, 0, 0, w.v16, w.v17]),
   (w.v144, [4, 0, 0, w.v42, w.v43]),
   (w.v144, [4, 0, 0, w.v44, w.v45]),
   (w.v143, [4, 0, 0, w.v6, w.v7]),
   (w.v143, [4, 0, 0, w.v8, w.v9]),
   (w.v143, [4, 0, 0, w.v10, w.v11]),
   (w.v143, [4, 0, 0, w.v12, w.v13]),
   (w.v143, [4, 0, 0, w.v46, w.v47]),
   (w.v143, [4, 0, 0, w.v48, w.v49]),
   (w.v145, [0, w.v50, 0, w.v13, 127]),
   (w.v145, [0, w.v51, 0, w.v21, 127]),
   (w.v145, [6, w.v52, 0, w.v59, w.v60]),
   (1, [7, w.v139, 0, w.v109, 0]),
   (1, [7, w.v141, 0, w.v114, 0]),
   (1, [7, w.v140, 0, w.v9, 0]),
   (1, [4, 0, 0, w.v2, w.v3]),
   (1, [4, 0, 0, w.v4, w.v5]),
   (1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [8, w.v91, 0, 0, 0]),
   (1, [10, w.v92, 0, 10, 0]),
   (1, [8, 1 + w.v91 + w.v92 * 65536 - w.v110, 0, 0, 0]),
   (1, [8, w.v91 + w.v92 * 65536 - w.v115, 0, 0, 0]),
   (1, [8, 2 + w.v91 + w.v92 * 65536 - w.v105, 0, 0, 0]),
   (1, [4, 0, 0, w.v101, w.v102]),
   (1, [4, 0, 0, w.v103, w.v104]),
   (1, [8, w.v157, 0, 0, 0]),
   (1, [10, w.v158, 0, 10, 0]),
   (1, [4, 0, 0, w.v146, w.v147]),
   (1, [4, 0, 0, w.v148, w.v149]),
   (1, [4, 0, 0, w.v150, w.v151]),
   (1, [4, 0, 0, w.v152, w.v153])]

/-- Instruction fetched by the `DivRem_is_mod` row. -/
def DivRem_is_mod_fetch (w : Chips.DivRem.DivRem_is_mod.W) : List F :=
  [w.v0, 7, w.v93, w.v94, 0, 0, 0, w.v95, 0, 0, 0, w.v96, 0, 0]

/-- Byte sends of the `DivRem_is_mod` row with their multiplicities. -/
def DivRem_is_mod_sends (w : Chips.DivRem.DivRem_is_mod.W) :
    List (F × List F) :=
  [(1, [7, w.v38, 0, w.v5, 0]),
   (1, [7, w.v39, 0, w.v114, 0]),
   (1, [8, w.v22, 0, 0, 0]),
   (1, [8, w.v23, 0, 0, 0]),
   (1, [8, w.v24, 0, 0, 0]),
   (1, [8, w.v25, 0, 0, 0]),
   (1, [8, w.v26, 0, 0, 0]),
   (1, [8, w.v27, 0, 0, 0]),
   (1, [8, w.v28, 0, 0, 0]),
   (1, [8, w.v29, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (w.v144, [4, 0, 0, w.v111, w.v112]),
   (w.v144, [4, 0, 0, w.v113, w.v114]),
   (w.v144, [4, 0, 0, w.v14, w.v15]),
   (w.v144, [4, 0, 0, w.v16, w.v17]),
   (w.v144, [4, 0, 0, w.v42, w.v43]),
   (w.v144, [4, 0, 0, w.v44, w.v45]),
   (w.v143, [4, 0, 0, w.v6, w.v7]),
   (w.v143, [4, 0, 0, w.v8, w.v9]),
   (w.v143, [4, 0, 0, w.v10, w.v11]),
   (w.v143, [4, 0, 0, w.v12, w.v13]),
   (w.v143, [4, 0, 0, w.v46, w.v47]),
   (w.v143, [4, 0, 0, w.v48, w.v49]),
   (w.v145, [0, w.v50, 0, w.v13, 127]),
   (w.v145, [0, w.v51, 0, w.v21, 127]),
   (w.v145, [6, w.v52, 0, w.v59, w.v60]),
   (1, [7, w.v139, 0, w.v109, 0]),
   (1, [7, w.v141, 0, w.v114, 0]),
   (1, [7, w.v140, 0, w.v9, 0]),
   (1, [4, 0, 0, w.v2, w.v3]),
   (1, [4, 0, 0, w.v4, w.v5]),
   (1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [8, w.v91, 0, 0, 0]),
   (1, [10, w.v92, 0, 10, 0]),
   (1, [8, 1 + w.v91 + w.v92 * 65536 - w.v110, 0, 0, 0]),
   (1, [8, w.v91 + w.v92 * 65536 - w.v115, 0, 0, 0]),
   (1, [8, 2 + w.v91 + w.v92 * 65536 - w.v105, 0, 0, 0]),
   (1, [4, 0, 0, w.v101, w.v102]),
   (1, [4, 0, 0, w.v103, w.v104])]

/-- Instruction fetched by the `DivRem_is_modu` row. -/
def DivRem_is_modu_fetch (w : Chips.DivRem.DivRem_is_modu.W) : List F :=
  [w.v0, 8, w.v93, w.v94, 0, 0, 0, w.v95, 0, 0, 0, w.v96, 0, 0]

/-- Byte sends of the `DivRem_is_modu` row with their multiplicities. -/
def DivRem_is_modu_sends (w : Chips.DivRem.DivRem_is_modu.W) :
    List (F × List F) :=
  [(1, [7, w.v38, 0, w.v5, 0]),
   (1, [7, w.v39, 0, w.v114, 0]),
   (1, [8, w.v22, 0, 0, 0]),
   (1, [8, w.v23, 0, 0, 0]),
   (1, [8, w.v24, 0, 0, 0]),
   (1, [8, w.v25, 0, 0, 0]),
   (1, [8, w.v26, 0, 0, 0]),
   (1, [8, w.v27, 0, 0, 0]),
   (1, [8, w.v28, 0, 0, 0]),
   (1, [8, w.v29, 0, 0, 0]),
   (1, [4, 0, 0, w.v30, w.v31]),
   (1, [4, 0, 0, w.v32, w.v33]),
   (1, [4, 0, 0, w.v34, w.v35]),
   (1, [4, 0, 0, w.v36, w.v37]),
   (w.v144, [4, 0, 0, w.v111, w.v112]),
   (w.v144, [4, 0, 0, w.v113, w.v114]),
   (w.v144, [4, 0, 0, w.v14, w.v15]),
   (w.v144, [4, 0, 0, w.v16, w.v17]),
   (w.v144, [4, 0, 0, w.v42, w.v43]),
   (w.v144, [4, 0, 0, w.v44, w.v45]),
   (w.v143, [4, 0, 0, w.v6, w.v7]),
   (w.v143, [4, 0, 0, w.v8, w.v9]),
   (w.v143, [4, 0, 0, w.v10, w.v11]),
   (w.v143, [4, 0, 0, w.v12, w.v13]),
   (w.v143, [4, 0, 0, w.v46, w.v47]),
   (w.v143, [4, 0, 0, w.v48, w.v49]),
   (w.v145, [0, w.v50, 0, w.v13, 127]),
   (w.v145, [0, w.v51, 0, w.v21, 127]),
   (w.v145, [6, w.v52, 0, w.v59, w.v60]),
   (1, [7, w.v139, 0, w.v109, 0]),
   (1, [7, w.v141, 0, w.v114, 0]),
   (1, [7, w.v140, 0, w.v9, 0]),
   (1, [4, 0, 0, w.v2, w.v3]),
   (1, [4, 0, 0, w.v4, w.v5]),
   (1, [4, 0, 0, w.v6, w.v7]),
   (1, [4, 0, 0, w.v8, w.v9]),
   (1, [8, w.v91, 0, 0, 0]),
   (1, [10, w.v92, 0, 10, 0]),
   (1, [8, 1 + w.v91 + w.v92 * 65536 - w.v110, 0, 0, 0]),
   (1, [8, w.v91 + w.v92 * 65536 - w.v115, 0, 0, 0]),
   (1, [8, 2 + w.v91 + w.v92 * 65536 - w.v105, 0, 0, 0]),
   (1, [4, 0, 0, w.v101, w.v102]),
   (1, [4, 0, 0, w.v103, w.v104])]

/-- Instruction fetched by the `MiscInstrs_is_ext` row. -/
def MiscInstrs_is_ext_fetch (w : Chips.MiscInstrs.MiscInstrs_is_ext.W) : List F :=
  [w.v34, 53, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_ext` row with their multiplicities. -/
def MiscInstrs_is_ext_sends (w : Chips.MiscInstrs.MiscInstrs_is_ext.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [4, 0, 0, w.v355, w.v356]),
   (1, [4, 0, 0, w.v357, w.v358]),
   (1, [4, 0, 0, w.v359, w.v360]),
   (1, [4, 0, 0, w.v361, w.v362]),
   (1, [7, w.v411, 0, w.v49, 0]),
   (1, [5, w.v410, w.v402, w.v386, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v409, w.v401, w.v385, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v408, w.v400, w.v384, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v407, w.v399, w.v383, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v406, w.v398, w.v382, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v405, w.v397, w.v381, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v404, w.v396, w.v380, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [5, w.v403, w.v395, w.v379, w.v412 + w.v413 * 2 + w.v414 * 4]),
   (1, [4, 0, 0, w.v379, w.v380]),
   (1, [4, 0, 0, w.v381, w.v382]),
   (1, [4, 0, 0, w.v383, w.v384]),
   (1, [4, 0, 0, w.v385, w.v386]),
   (1, [4, 0, 0, w.v387, w.v388]),
   (1, [4, 0, 0, w.v389, w.v390]),
   (1, [4, 0, 0, w.v391, w.v392]),
   (1, [4, 0, 0, w.v393, w.v394]),
   (1, [4, 0, 0, w.v395, w.v396]),
   (1, [4, 0, 0, w.v397, w.v398]),
   (1, [4, 0, 0, w.v399, w.v400]),
   (1, [4, 0, 0, w.v401, w.v402]),
   (1, [4, 0, 0, w.v403, w.v404]),
   (1, [4, 0, 0, w.v405, w.v406]),
   (1, [4, 0, 0, w.v407, w.v408]),
   (1, [4, 0, 0, w.v409, w.v410]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [6, 1, 0, w.v44 + w.v45, 32])]

/-- Instruction fetched by the `MiscInstrs_is_ins` row. -/
def MiscInstrs_is_ins_fetch (w : Chips.MiscInstrs.MiscInstrs_is_ins.W) : List F :=
  [w.v34, 45, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_ins` row with their multiplicities. -/
def MiscInstrs_is_ins_sends (w : Chips.MiscInstrs.MiscInstrs_is_ins.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v137, 0, w.v43, 0]),
   (1, [5, w.v136, w.v128, w.v112, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v135, w.v127, w.v111, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v134, w.v126, w.v110, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v133, w.v125, w.v109, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v132, w.v124, w.v108, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v131, w.v123, w.v107, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v130, w.v122, w.v106, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [5, w.v129, w.v121, w.v105, w.v138 + w.v139 * 2 + w.v140 * 4]),
   (1, [4, 0, 0, w.v105, w.v106]),
   (1, [4, 0, 0, w.v107, w.v108]),
   (1, [4, 0, 0, w.v109, w.v110]),
   (1, [4, 0, 0, w.v111, w.v112]),
   (1, [4, 0, 0, w.v113, w.v114]),
   (1, [4, 0, 0, w.v115, w.v116]),
   (1, [4, 0, 0, w.v117, w.v118]),
   (1, [4, 0, 0, w.v119, w.v120]),
   (1, [4, 0, 0, w.v121, w.v122]),
   (1, [4, 0, 0, w.v123, w.v124]),
   (1, [4, 0, 0, w.v125, w.v126]),
   (1, [4, 0, 0, w.v127, w.v128]),
   (1, [4, 0, 0, w.v129, w.v130]),
   (1, [4, 0, 0, w.v131, w.v132]),
   (1, [4, 0, 0, w.v133, w.v134]),
   (1, [4, 0, 0, w.v135, w.v136]),
   (1, [7, w.v190, 0, w.v116, 0]),
   (1, [5, w.v189, w.v181, w.v165, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v188, w.v180, w.v164, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v187, w.v179, w.v163, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v186, w.v178, w.v162, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v185, w.v177, w.v161, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v184, w.v176, w.v160, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v183, w.v175, w.v159, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [5, w.v182, w.v174, w.v158, w.v191 + w.v192 * 2 + w.v193 * 4]),
   (1, [4, 0, 0, w.v158, w.v159]),
   (1, [4, 0, 0, w.v160, w.v161]),
   (1, [4, 0, 0, w.v162, w.v163]),
   (1, [4, 0, 0, w.v164, w.v165]),
   (1, [4, 0, 0, w.v166, w.v167]),
   (1, [4, 0, 0, w.v168, w.v169]),
   (1, [4, 0, 0, w.v170, w.v171]),
   (1, [4, 0, 0, w.v172, w.v173]),
   (1, [4, 0, 0, w.v174, w.v175]),
   (1, [4, 0, 0, w.v176, w.v177]),
   (1, [4, 0, 0, w.v178, w.v179]),
   (1, [4, 0, 0, w.v180, w.v181]),
   (1, [4, 0, 0, w.v182, w.v183]),
   (1, [4, 0, 0, w.v184, w.v185]),
   (1, [4, 0, 0, w.v186, w.v187]),
   (1, [4, 0, 0, w.v188, w.v189]),
   (1, [7, w.v243, 0, w.v169, 0]),
   (1, [5, w.v242, w.v234, w.v218, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v241, w.v233, w.v217, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v240, w.v232, w.v216, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v239, w.v231, w.v215, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v238, w.v230, w.v214, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v237, w.v229, w.v213, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v236, w.v228, w.v212, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [5, w.v235, w.v227, w.v211, w.v244 + w.v245 * 2 + w.v246 * 4]),
   (1, [4, 0, 0, w.v211, w.v212]),
   (1, [4, 0, 0, w.v213, w.v214]),
   (1, [4, 0, 0, w.v215, w.v216]),
   (1, [4, 0, 0, w.v217, w.v218]),
   (1, [4, 0, 0, w.v219, w.v220]),
   (1, [4, 0, 0, w.v221, w.v222]),
   (1, [4, 0, 0, w.v223, w.v224]),
   (1, [4, 0, 0, w.v225, w.v226]),
   (1, [4, 0, 0, w.v227, w.v228]),
   (1, [4, 0, 0, w.v229, w.v230]),
   (1, [4, 0, 0, w.v231, w.v232]),
   (1, [4, 0, 0, w.v233, w.v234]),
   (1, [4, 0, 0, w.v235, w.v236]),
   (1, [4, 0, 0, w.v237, w.v238]),
   (1, [4, 0, 0, w.v239, w.v240]),
   (1, [4, 0, 0, w.v241, w.v242]),
   (1, [4, 0, 0, w.v269, w.v270]),
   (1, [4, 0, 0, w.v271, w.v272]),
   (1, [4, 0, 0, w.v273, w.v274]),
   (1, [4, 0, 0, w.v275, w.v276]),
   (1, [4, 0, 0, w.v219, w.v220]),
   (1, [4, 0, 0, w.v221, w.v222]),
   (1, [4, 0, 0, w.v46, w.v47]),
   (1, [4, 0, 0, w.v48, w.v49]),
   (1, [4, 0, 0, w.v281, w.v282]),
   (1, [4, 0, 0, w.v283, w.v284]),
   (1, [7, w.v329, 0, w.v284, 0]),
   (1, [5, w.v328, w.v320, w.v304, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v327, w.v319, w.v303, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v326, w.v318, w.v302, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v325, w.v317, w.v301, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v324, w.v316, w.v300, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v323, w.v315, w.v299, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v322, w.v314, w.v298, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [5, w.v321, w.v313, w.v297, w.v330 + w.v331 * 2 + w.v332 * 4]),
   (1, [4, 0, 0, w.v297, w.v298]),
   (1, [4, 0, 0, w.v299, w.v300]),
   (1, [4, 0, 0, w.v301, w.v302]),
   (1, [4, 0, 0, w.v303, w.v304]),
   (1, [4, 0, 0, w.v305, w.v306]),
   (1, [4, 0, 0, w.v307, w.v308]),
   (1, [4, 0, 0, w.v309, w.v310]),
   (1, [4, 0, 0, w.v311, w.v312]),
   (1, [4, 0, 0, w.v313, w.v314]),
   (1, [4, 0, 0, w.v315, w.v316]),
   (1, [4, 0, 0, w.v317, w.v318]),
   (1, [4, 0, 0, w.v319, w.v320]),
   (1, [4, 0, 0, w.v321, w.v322]),
   (1, [4, 0, 0, w.v323, w.v324]),
   (1, [4, 0, 0, w.v325, w.v326]),
   (1, [4, 0, 0, w.v327, w.v328]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [6, 1, 0, w.v44, 1 + w.v45]),
   (1, [6, 1, 0, w.v45, 32])]

/-- Instruction fetched by the `MiscInstrs_is_madd` row. -/
def MiscInstrs_is_madd_fetch (w : Chips.MiscInstrs.MiscInstrs_is_madd.W) : List F :=
  [w.v34, 48, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_madd` row with their multiplicities. -/
def MiscInstrs_is_madd_sends (w : Chips.MiscInstrs.MiscInstrs_is_madd.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v89, 0, w.v27, 0]),
   (1, [7, w.v90, 0, w.v32, 0]),
   (1, [8, w.v73, 0, 0, 0]),
   (1, [8, w.v74, 0, 0, 0]),
   (1, [8, w.v75, 0, 0, 0]),
   (1, [8, w.v76, 0, 0, 0]),
   (1, [8, w.v77, 0, 0, 0]),
   (1, [8, w.v78, 0, 0, 0]),
   (1, [8, w.v79, 0, 0, 0]),
   (1, [8, w.v80, 0, 0, 0]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v56, w.v57]),
   (1, [4, 0, 0, w.v58, w.v59]),
   (1, [4, 0, 0, w.v52, w.v53]),
   (1, [4, 0, 0, w.v54, w.v55]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [4, 0, 0, w.v46, w.v47]),
   (1, [4, 0, 0, w.v48, w.v49]),
   (1, [4, 0, 0, w.v50, w.v51]),
   (1, [8, w.v71, 0, 0, 0]),
   (1, [10, w.v72, 0, 10, 0]),
   (1, [4, 0, 0, w.v60, w.v61]),
   (1, [4, 0, 0, w.v62, w.v63]),
   (1, [4, 0, 0, w.v64, w.v65]),
   (1, [4, 0, 0, w.v66, w.v67])]

/-- Instruction fetched by the `MiscInstrs_is_maddu` row. -/
def MiscInstrs_is_maddu_fetch (w : Chips.MiscInstrs.MiscInstrs_is_maddu.W) : List F :=
  [w.v34, 46, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_maddu` row with their multiplicities. -/
def MiscInstrs_is_maddu_sends (w : Chips.MiscInstrs.MiscInstrs_is_maddu.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v89, 0, w.v27, 0]),
   (1, [7, w.v90, 0, w.v32, 0]),
   (1, [8, w.v73, 0, 0, 0]),
   (1, [8, w.v74, 0, 0, 0]),
   (1, [8, w.v75, 0, 0, 0]),
   (1, [8, w.v76, 0, 0, 0]),
   (1, [8, w.v77, 0, 0, 0]),
   (1, [8, w.v78, 0, 0, 0]),
   (1, [8, w.v79, 0, 0, 0]),
   (1, [8, w.v80, 0, 0, 0]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v56, w.v57]),
   (1, [4, 0, 0, w.v58, w.v59]),
   (1, [4, 0, 0, w.v52, w.v53]),
   (1, [4, 0, 0, w.v54, w.v55]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [4, 0, 0, w.v46, w.v47]),
   (1, [4, 0, 0, w.v48, w.v49]),
   (1, [4, 0, 0, w.v50, w.v51]),
   (1, [8, w.v71, 0, 0, 0]),
   (1, [10, w.v72, 0, 10, 0]),
   (1, [4, 0, 0, w.v60, w.v61]),
   (1, [4, 0, 0, w.v62, w.v63]),
   (1, [4, 0, 0, w.v64, w.v65]),
   (1, [4, 0, 0, w.v66, w.v67])]

/-- Instruction fetched by the `MiscInstrs_is_msub` row. -/
def MiscInstrs_is_msub_fetch (w : Chips.MiscInstrs.MiscInstrs_is_msub.W) : List F :=
  [w.v34, 49, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_msub` row with their multiplicities. -/
def MiscInstrs_is_msub_sends (w : Chips.MiscInstrs.MiscInstrs_is_msub.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v89, 0, w.v27, 0]),
   (1, [7, w.v90, 0, w.v32, 0]),
   (1, [8, w.v73, 0, 0, 0]),
   (1, [8, w.v74, 0, 0, 0]),
   (1, [8, w.v75, 0, 0, 0]),
   (1, [8, w.v76, 0, 0, 0]),
   (1, [8, w.v77, 0, 0, 0]),
   (1, [8, w.v78, 0, 0, 0]),
   (1, [8, w.v79, 0, 0, 0]),
   (1, [8, w.v80, 0, 0, 0]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v56, w.v57]),
   (1, [4, 0, 0, w.v58, w.v59]),
   (1, [4, 0, 0, w.v52, w.v53]),
   (1, [4, 0, 0, w.v54, w.v55]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [4, 0, 0, w.v46, w.v47]),
   (1, [4, 0, 0, w.v48, w.v49]),
   (1, [4, 0, 0, w.v50, w.v51]),
   (1, [8, w.v71, 0, 0, 0]),
   (1, [10, w.v72, 0, 10, 0]),
   (1, [4, 0, 0, w.v60, w.v61]),
   (1, [4, 0, 0, w.v62, w.v63]),
   (1, [4, 0, 0, w.v64, w.v65]),
   (1, [4, 0, 0, w.v66, w.v67])]

/-- Instruction fetched by the `MiscInstrs_is_msubu` row. -/
def MiscInstrs_is_msubu_fetch (w : Chips.MiscInstrs.MiscInstrs_is_msubu.W) : List F :=
  [w.v34, 47, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_msubu` row with their multiplicities. -/
def MiscInstrs_is_msubu_sends (w : Chips.MiscInstrs.MiscInstrs_is_msubu.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v89, 0, w.v27, 0]),
   (1, [7, w.v90, 0, w.v32, 0]),
   (1, [8, w.v73, 0, 0, 0]),
   (1, [8, w.v74, 0, 0, 0]),
   (1, [8, w.v75, 0, 0, 0]),
   (1, [8, w.v76, 0, 0, 0]),
   (1, [8, w.v77, 0, 0, 0]),
   (1, [8, w.v78, 0, 0, 0]),
   (1, [8, w.v79, 0, 0, 0]),
   (1, [8, w.v80, 0, 0, 0]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v81, w.v82]),
   (1, [4, 0, 0, w.v83, w.v84]),
   (1, [4, 0, 0, w.v85, w.v86]),
   (1, [4, 0, 0, w.v87, w.v88]),
   (1, [4, 0, 0, w.v56, w.v57]),
   (1, [4, 0, 0, w.v58, w.v59]),
   (1, [4, 0, 0, w.v52, w.v53]),
   (1, [4, 0, 0, w.v54, w.v55]),
   (1, [4, 0, 0, w.v44, w.v45]),
   (1, [4, 0, 0, w.v46, w.v47]),
   (1, [4, 0, 0, w.v48, w.v49]),
   (1, [4, 0, 0, w.v50, w.v51]),
   (1, [8, w.v71, 0, 0, 0]),
   (1, [10, w.v72, 0, 10, 0]),
   (1, [4, 0, 0, w.v60, w.v61]),
   (1, [4, 0, 0, w.v62, w.v63]),
   (1, [4, 0, 0, w.v64, w.v65]),
   (1, [4, 0, 0, w.v66, w.v67])]

/-- Instruction fetched by the `MiscInstrs_is_sext` row. -/
def MiscInstrs_is_sext_fetch (w : Chips.MiscInstrs.MiscInstrs_is_sext.W) : List F :=
  [w.v34, 55, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_sext` row with their multiplicities. -/
def MiscInstrs_is_sext_sends (w : Chips.MiscInstrs.MiscInstrs_is_sext.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1, [7, w.v44, 0, w.v45, 0])]

/-- Instruction fetched by the `MiscInstrs_is_teq` row. -/
def MiscInstrs_is_teq_fetch (w : Chips.MiscInstrs.MiscInstrs_is_teq.W) : List F :=
  [w.v34, 54, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `MiscInstrs_is_teq` row with their multiplicities. -/
def MiscInstrs_is_teq_sends (w : Chips.MiscInstrs.MiscInstrs_is_teq.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22])]

/-- Instruction fetched by the `LoadWord_is_ll` row. -/
def LoadWord_is_ll_fetch (w : Chips.LoadWord.LoadWord_is_ll.W) : List F :=
  [w.v24, 38, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadWord_is_ll` row with their multiplicities. -/
def LoadWord_is_ll_sends (w : Chips.LoadWord.LoadWord_is_ll.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `LoadWord_is_lw` row. -/
def LoadWord_is_lw_fetch (w : Chips.LoadWord.LoadWord_is_lw.W) : List F :=
  [w.v24, 35, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadWord_is_lw` row with their multiplicities. -/
def LoadWord_is_lw_sends (w : Chips.LoadWord.LoadWord_is_lw.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `LoadNarrow_is_lb` row. -/
def LoadNarrow_is_lb_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) : List F :=
  [w.v24, 31, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadNarrow_is_lb` row with their multiplicities. -/
def LoadNarrow_is_lb_sends (w : Chips.LoadNarrow.LoadNarrow_is_lb.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [7, w.v53, 0, w.v52, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `LoadNarrow_is_lbu` row. -/
def LoadNarrow_is_lbu_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) : List F :=
  [w.v24, 32, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadNarrow_is_lbu` row with their multiplicities. -/
def LoadNarrow_is_lbu_sends (w : Chips.LoadNarrow.LoadNarrow_is_lbu.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `LoadNarrow_is_lh` row. -/
def LoadNarrow_is_lh_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) : List F :=
  [w.v24, 33, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadNarrow_is_lh` row with their multiplicities. -/
def LoadNarrow_is_lh_sends (w : Chips.LoadNarrow.LoadNarrow_is_lh.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [7, w.v53, 0, w.v52, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `LoadNarrow_is_lhu` row. -/
def LoadNarrow_is_lhu_fetch (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) : List F :=
  [w.v24, 34, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `LoadNarrow_is_lhu` row with their multiplicities. -/
def LoadNarrow_is_lhu_sends (w : Chips.LoadNarrow.LoadNarrow_is_lhu.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `StoreWord_is_sc` row. -/
def StoreWord_is_sc_fetch (w : Chips.StoreWord.StoreWord_is_sc.W) : List F :=
  [w.v24, 44, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `StoreWord_is_sc` row with their multiplicities. -/
def StoreWord_is_sc_sends (w : Chips.StoreWord.StoreWord_is_sc.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `StoreWord_is_sw` row. -/
def StoreWord_is_sw_fetch (w : Chips.StoreWord.StoreWord_is_sw.W) : List F :=
  [w.v24, 41, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `StoreWord_is_sw` row with their multiplicities. -/
def StoreWord_is_sw_sends (w : Chips.StoreWord.StoreWord_is_sw.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v41, 0, 0, 0]),
   (1, [10, w.v42, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `StoreNarrow_is_sb` row. -/
def StoreNarrow_is_sb_fetch (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) : List F :=
  [w.v24, 39, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `StoreNarrow_is_sb` row with their multiplicities. -/
def StoreNarrow_is_sb_sends (w : Chips.StoreNarrow.StoreNarrow_is_sb.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `StoreNarrow_is_sh` row. -/
def StoreNarrow_is_sh_fetch (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) : List F :=
  [w.v24, 40, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `StoreNarrow_is_sh` row with their multiplicities. -/
def StoreNarrow_is_sh_sends (w : Chips.StoreNarrow.StoreNarrow_is_sh.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `Jump_is_jump` row. -/
def Jump_is_jump_fetch (w : Chips.Jump.Jump_is_jump.W) : List F :=
  [w.v34, 27, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `Jump_is_jump` row with their multiplicities. -/
def Jump_is_jump_sends (w : Chips.Jump.Jump_is_jump.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1 - w.v49, [6, 1, 0, w.v22, 127]),
   (1 - w.v39, [6, 1, 0, w.v38, 127]),
   (1 - w.v44, [6, 1, 0, w.v43, 127])]

/-- Instruction fetched by the `Jump_is_jumpdirect` row. -/
def Jump_is_jumpdirect_fetch (w : Chips.Jump.Jump_is_jumpdirect.W) : List F :=
  [w.v34, 29, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `Jump_is_jumpdirect` row with their multiplicities. -/
def Jump_is_jumpdirect_sends (w : Chips.Jump.Jump_is_jumpdirect.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1 - w.v49, [6, 1, 0, w.v22, 127]),
   (1 - w.v39, [6, 1, 0, w.v38, 127]),
   (1 - w.v44, [6, 1, 0, w.v43, 127]),
   (1, [4, 0, 0, w.v35, w.v36]),
   (1, [4, 0, 0, w.v37, w.v38]),
   (1, [4, 0, 0, w.v40, w.v41]),
   (1, [4, 0, 0, w.v42, w.v43])]

/-- Instruction fetched by the `Jump_is_jumpi` row. -/
def Jump_is_jumpi_fetch (w : Chips.Jump.Jump_is_jumpi.W) : List F :=
  [w.v34, 28, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11, w.v12, w.v13, w.v14]

/-- Byte sends of the `Jump_is_jumpi` row with their multiplicities. -/
def Jump_is_jumpi_sends (w : Chips.Jump.Jump_is_jumpi.W) :
    List (F × List F) :=
  [(1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1 - w.v13, [8, 1 + w.v1 + w.v2 * 65536 - w.v28, 0, 0, 0]),
   (1 - w.v14, [8, w.v1 + w.v2 * 65536 - w.v33, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [4, 0, 0, w.v19, w.v20]),
   (1, [4, 0, 0, w.v21, w.v22]),
   (1 - w.v49, [6, 1, 0, w.v22, 127]),
   (1 - w.v39, [6, 1, 0, w.v38, 127]),
   (1 - w.v44, [6, 1, 0, w.v43, 127])]

/-- Instruction fetched by the `MemoryUnaligned_is_lwl` row. -/
def MemoryUnaligned_is_lwl_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) : List F :=
  [w.v24, 36, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `MemoryUnaligned_is_lwl` row with their multiplicities. -/
def MemoryUnaligned_is_lwl_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwl.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `MemoryUnaligned_is_lwr` row. -/
def MemoryUnaligned_is_lwr_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) : List F :=
  [w.v24, 37, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `MemoryUnaligned_is_lwr` row with their multiplicities. -/
def MemoryUnaligned_is_lwr_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_lwr.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `MemoryUnaligned_is_swl` row. -/
def MemoryUnaligned_is_swl_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) : List F :=
  [w.v24, 42, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `MemoryUnaligned_is_swl` row with their multiplicities. -/
def MemoryUnaligned_is_swl_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swl.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

/-- Instruction fetched by the `MemoryUnaligned_is_swr` row. -/
def MemoryUnaligned_is_swr_fetch (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) : List F :=
  [w.v24, 43, w.v3, w.v4, 0, 0, 0, w.v5, w.v6, w.v7, w.v8, w.v9, 0, 1]

/-- Byte sends of the `MemoryUnaligned_is_swr` row with their multiplicities. -/
def MemoryUnaligned_is_swr_sends (w : Chips.MemoryUnaligned.MemoryUnaligned_is_swr.W) :
    List (F × List F) :=
  [(1, [4, 0, 0, w.v26, w.v27]),
   (1, [4, 0, 0, w.v28, w.v29]),
   (1 - w.v31, [6, 1, 0, w.v29, 127]),
   (w.v33, [6, 1, 0, 35, w.v26]),
   (1, [0, w.v30, 0, w.v26, 3]),
   (1, [8, w.v45, 0, 0, 0]),
   (1, [10, w.v46, 0, 10, 0]),
   (1, [8, w.v1, 0, 0, 0]),
   (1, [10, w.v2, 0, 10, 0]),
   (1, [8, 1 + w.v1 + w.v2 * 65536 - w.v23, 0, 0, 0]),
   (1, [8, 2 + w.v1 + w.v2 * 65536 - w.v18, 0, 0, 0])]

end ZirenDet.Bridge.Integer
