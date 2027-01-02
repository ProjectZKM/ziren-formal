-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.U256Shl
import ZirenDet.Chips.U256Shr

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- `SyscallCode::U256_SHL.lookup_id()`. -/
def U256_SHL : F := 65616

/-- `SyscallCode::U256_SHR.lookup_id()`. -/
def U256_SHR : F := 65617

/-- `SyscallCode::U256_SAR.lookup_id()`. -/
def U256_SAR : F := 65618

/-- The syscall message the `U256Shl_is_plain` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Shl_is_plain_call (w : Chips.U256Shl.U256Shl_is_plain.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SHL, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Shl_is_plain` row sends, with their multiplicities. -/
def U256Shl_is_plain_reads (w : Chips.U256Shl.U256Shl_is_plain.W) :
    List (F × List F) :=
  [(1, [w.v86, w.v87, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v14, w.v15, w.v2 * 4 + w.v3 * 65536, w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v95, w.v96, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v23, w.v24, w.v2 * 4 + w.v3 * 65536 + 4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v104, w.v105, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v32, w.v33, w.v2 * 4 + w.v3 * 65536 + 8, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v113, w.v114, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v41, w.v42, w.v2 * 4 + w.v3 * 65536 + 12, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v122, w.v123, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v50, w.v51, w.v2 * 4 + w.v3 * 65536 + 16, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v131, w.v132, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v59, w.v60, w.v2 * 4 + w.v3 * 65536 + 20, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v140, w.v141, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v68, w.v69, w.v2 * 4 + w.v3 * 65536 + 24, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v149, w.v150, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v77, w.v78, w.v2 * 4 + w.v3 * 65536 + 28, w.v73, w.v74, w.v75, w.v76])]

/-- New memory states the `U256Shl_is_plain` row receives, with their multiplicities. -/
def U256Shl_is_plain_writes (w : Chips.U256Shl.U256Shl_is_plain.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v264, w.v265, w.v266, w.v267]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v268, w.v269, w.v270, w.v271]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v272, w.v273, w.v274, w.v275]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v276, w.v277, w.v278, w.v279]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v280, w.v281, w.v282, w.v283]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v284, w.v285, w.v286, w.v287]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v288, w.v289, w.v290, w.v291])]

/-- The syscall message the `U256Shr_is_plain` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Shr_is_plain_call (w : Chips.U256Shr.U256Shr_is_plain.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SHR, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Shr_is_plain` row sends, with their multiplicities. -/
def U256Shr_is_plain_reads (w : Chips.U256Shr.U256Shr_is_plain.W) :
    List (F × List F) :=
  [(1, [w.v86, w.v87, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v14, w.v15, w.v2 * 4 + w.v3 * 65536, w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v95, w.v96, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v23, w.v24, w.v2 * 4 + w.v3 * 65536 + 4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v104, w.v105, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v32, w.v33, w.v2 * 4 + w.v3 * 65536 + 8, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v113, w.v114, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v41, w.v42, w.v2 * 4 + w.v3 * 65536 + 12, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v122, w.v123, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v50, w.v51, w.v2 * 4 + w.v3 * 65536 + 16, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v131, w.v132, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v59, w.v60, w.v2 * 4 + w.v3 * 65536 + 20, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v140, w.v141, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v68, w.v69, w.v2 * 4 + w.v3 * 65536 + 24, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v149, w.v150, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v77, w.v78, w.v2 * 4 + w.v3 * 65536 + 28, w.v73, w.v74, w.v75, w.v76])]

/-- New memory states the `U256Shr_is_plain` row receives, with their multiplicities. -/
def U256Shr_is_plain_writes (w : Chips.U256Shr.U256Shr_is_plain.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v264, w.v265, w.v266, w.v267]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v268, w.v269, w.v270, w.v271]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v272, w.v273, w.v274, w.v275]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v276, w.v277, w.v278, w.v279]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v280, w.v281, w.v282, w.v283]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v284, w.v285, w.v286, w.v287]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v288, w.v289, w.v290, w.v291])]

/-- The syscall message the `U256Shr_is_sar` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Shr_is_sar_call (w : Chips.U256Shr.U256Shr_is_sar.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SAR, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Shr_is_sar` row sends, with their multiplicities. -/
def U256Shr_is_sar_reads (w : Chips.U256Shr.U256Shr_is_sar.W) :
    List (F × List F) :=
  [(1, [w.v86, w.v87, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v14, w.v15, w.v2 * 4 + w.v3 * 65536, w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v95, w.v96, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v23, w.v24, w.v2 * 4 + w.v3 * 65536 + 4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v104, w.v105, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v32, w.v33, w.v2 * 4 + w.v3 * 65536 + 8, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v113, w.v114, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v41, w.v42, w.v2 * 4 + w.v3 * 65536 + 12, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v122, w.v123, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v50, w.v51, w.v2 * 4 + w.v3 * 65536 + 16, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v131, w.v132, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v59, w.v60, w.v2 * 4 + w.v3 * 65536 + 20, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v140, w.v141, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v68, w.v69, w.v2 * 4 + w.v3 * 65536 + 24, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v149, w.v150, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v77, w.v78, w.v2 * 4 + w.v3 * 65536 + 28, w.v73, w.v74, w.v75, w.v76])]

/-- New memory states the `U256Shr_is_sar` row receives, with their multiplicities. -/
def U256Shr_is_sar_writes (w : Chips.U256Shr.U256Shr_is_sar.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v264, w.v265, w.v266, w.v267]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v268, w.v269, w.v270, w.v271]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v272, w.v273, w.v274, w.v275]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v276, w.v277, w.v278, w.v279]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v280, w.v281, w.v282, w.v283]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v284, w.v285, w.v286, w.v287]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v288, w.v289, w.v290, w.v291])]

end ZirenDet.Bridge.Precompile
