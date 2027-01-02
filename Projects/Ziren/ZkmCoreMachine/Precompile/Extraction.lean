-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.U256AddSub
import ZirenDet.Chips.U256Bitwise
import ZirenDet.Chips.U256Compare
import ZirenDet.Chips.U256Copy
import ZirenDet.Chips.U256RevCopy
import ZirenDet.Chips.U256Set
import ZirenDet.Chips.U256Swap

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- `SyscallCode::U256_COPY.lookup_id()`. -/
def U256_COPY : F := 65600

/-- `SyscallCode::U256_SWAP.lookup_id()`. -/
def U256_SWAP : F := 65601

/-- `SyscallCode::U256_SET.lookup_id()`. -/
def U256_SET : F := 65602

/-- `SyscallCode::U256_REVCOPY.lookup_id()`. -/
def U256_REVCOPY : F := 65603

/-- `SyscallCode::U256_ADD.lookup_id()`. -/
def U256_ADD : F := 65604

/-- `SyscallCode::U256_SUB.lookup_id()`. -/
def U256_SUB : F := 65605

/-- `SyscallCode::U256_AND.lookup_id()`. -/
def U256_AND : F := 65606

/-- `SyscallCode::U256_OR.lookup_id()`. -/
def U256_OR : F := 65607

/-- `SyscallCode::U256_XOR.lookup_id()`. -/
def U256_XOR : F := 65608

/-- `SyscallCode::U256_NOT.lookup_id()`. -/
def U256_NOT : F := 65609

/-- `SyscallCode::U256_LT.lookup_id()`. -/
def U256_LT : F := 65610

/-- `SyscallCode::U256_GT.lookup_id()`. -/
def U256_GT : F := 65611

/-- `SyscallCode::U256_SLT.lookup_id()`. -/
def U256_SLT : F := 65612

/-- `SyscallCode::U256_SGT.lookup_id()`. -/
def U256_SGT : F := 65613

/-- `SyscallCode::U256_EQ.lookup_id()`. -/
def U256_EQ : F := 65614

/-- `SyscallCode::U256_ISZERO.lookup_id()`. -/
def U256_ISZERO : F := 65615

/-- The syscall message the `U256AddSub_is_add` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256AddSub_is_add_call (w : Chips.U256AddSub.U256AddSub_is_add.W) : F × List F :=
  (1, [w.v0, w.v1, U256_ADD, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256AddSub_is_add` row sends, with their multiplicities. -/
def U256AddSub_is_add_reads (w : Chips.U256AddSub.U256AddSub_is_add.W) :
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

/-- New memory states the `U256AddSub_is_add` row receives, with their multiplicities. -/
def U256AddSub_is_add_writes (w : Chips.U256AddSub.U256AddSub_is_add.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v162, w.v163, w.v164, w.v165]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v166, w.v167, w.v168, w.v169]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v174, w.v175, w.v176, w.v177]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v178, w.v179, w.v180, w.v181]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v182, w.v183, w.v184, w.v185])]

/-- The syscall message the `U256AddSub_is_sub` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256AddSub_is_sub_call (w : Chips.U256AddSub.U256AddSub_is_sub.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SUB, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256AddSub_is_sub` row sends, with their multiplicities. -/
def U256AddSub_is_sub_reads (w : Chips.U256AddSub.U256AddSub_is_sub.W) :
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

/-- New memory states the `U256AddSub_is_sub` row receives, with their multiplicities. -/
def U256AddSub_is_sub_writes (w : Chips.U256AddSub.U256AddSub_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v82, w.v83, w.v84, w.v85]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v91, w.v92, w.v93, w.v94]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v100, w.v101, w.v102, w.v103]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v162, w.v163, w.v164, w.v165]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v166, w.v167, w.v168, w.v169]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v174, w.v175, w.v176, w.v177]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v178, w.v179, w.v180, w.v181]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v182, w.v183, w.v184, w.v185])]

/-- The syscall message the `U256Bitwise_is_and` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Bitwise_is_and_call (w : Chips.U256Bitwise.U256Bitwise_is_and.W) : F × List F :=
  (1, [w.v0, w.v1, U256_AND, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Bitwise_is_and` row sends, with their multiplicities. -/
def U256Bitwise_is_and_reads (w : Chips.U256Bitwise.U256Bitwise_is_and.W) :
    List (F × List F) :=
  [(1, [w.v88, w.v89, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v16, w.v17, w.v2 * 4 + w.v3 * 65536, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v97, w.v98, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v25, w.v26, w.v2 * 4 + w.v3 * 65536 + 4, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v106, w.v107, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v34, w.v35, w.v2 * 4 + w.v3 * 65536 + 8, w.v30, w.v31, w.v32, w.v33]),
   (1, [w.v115, w.v116, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v43, w.v44, w.v2 * 4 + w.v3 * 65536 + 12, w.v39, w.v40, w.v41, w.v42]),
   (1, [w.v124, w.v125, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v52, w.v53, w.v2 * 4 + w.v3 * 65536 + 16, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v133, w.v134, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v61, w.v62, w.v2 * 4 + w.v3 * 65536 + 20, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v142, w.v143, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v70, w.v71, w.v2 * 4 + w.v3 * 65536 + 24, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v151, w.v152, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v79, w.v80, w.v2 * 4 + w.v3 * 65536 + 28, w.v75, w.v76, w.v77, w.v78])]

/-- New memory states the `U256Bitwise_is_and` row receives, with their multiplicities. -/
def U256Bitwise_is_and_writes (w : Chips.U256Bitwise.U256Bitwise_is_and.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v156, w.v157, w.v158, w.v159]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v160, w.v161, w.v162, w.v163]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v164, w.v165, w.v166, w.v167]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v184, w.v185, w.v186, w.v187])]

/-- The syscall message the `U256Bitwise_is_or` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Bitwise_is_or_call (w : Chips.U256Bitwise.U256Bitwise_is_or.W) : F × List F :=
  (1, [w.v0, w.v1, U256_OR, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Bitwise_is_or` row sends, with their multiplicities. -/
def U256Bitwise_is_or_reads (w : Chips.U256Bitwise.U256Bitwise_is_or.W) :
    List (F × List F) :=
  [(1, [w.v88, w.v89, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v16, w.v17, w.v2 * 4 + w.v3 * 65536, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v97, w.v98, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v25, w.v26, w.v2 * 4 + w.v3 * 65536 + 4, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v106, w.v107, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v34, w.v35, w.v2 * 4 + w.v3 * 65536 + 8, w.v30, w.v31, w.v32, w.v33]),
   (1, [w.v115, w.v116, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v43, w.v44, w.v2 * 4 + w.v3 * 65536 + 12, w.v39, w.v40, w.v41, w.v42]),
   (1, [w.v124, w.v125, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v52, w.v53, w.v2 * 4 + w.v3 * 65536 + 16, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v133, w.v134, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v61, w.v62, w.v2 * 4 + w.v3 * 65536 + 20, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v142, w.v143, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v70, w.v71, w.v2 * 4 + w.v3 * 65536 + 24, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v151, w.v152, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v79, w.v80, w.v2 * 4 + w.v3 * 65536 + 28, w.v75, w.v76, w.v77, w.v78])]

/-- New memory states the `U256Bitwise_is_or` row receives, with their multiplicities. -/
def U256Bitwise_is_or_writes (w : Chips.U256Bitwise.U256Bitwise_is_or.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v156, w.v157, w.v158, w.v159]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v160, w.v161, w.v162, w.v163]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v164, w.v165, w.v166, w.v167]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v184, w.v185, w.v186, w.v187])]

/-- The syscall message the `U256Bitwise_is_xor` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Bitwise_is_xor_call (w : Chips.U256Bitwise.U256Bitwise_is_xor.W) : F × List F :=
  (1, [w.v0, w.v1, U256_XOR, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Bitwise_is_xor` row sends, with their multiplicities. -/
def U256Bitwise_is_xor_reads (w : Chips.U256Bitwise.U256Bitwise_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v88, w.v89, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v16, w.v17, w.v2 * 4 + w.v3 * 65536, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v97, w.v98, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v25, w.v26, w.v2 * 4 + w.v3 * 65536 + 4, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v106, w.v107, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v34, w.v35, w.v2 * 4 + w.v3 * 65536 + 8, w.v30, w.v31, w.v32, w.v33]),
   (1, [w.v115, w.v116, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v43, w.v44, w.v2 * 4 + w.v3 * 65536 + 12, w.v39, w.v40, w.v41, w.v42]),
   (1, [w.v124, w.v125, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v52, w.v53, w.v2 * 4 + w.v3 * 65536 + 16, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v133, w.v134, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v61, w.v62, w.v2 * 4 + w.v3 * 65536 + 20, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v142, w.v143, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v70, w.v71, w.v2 * 4 + w.v3 * 65536 + 24, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v151, w.v152, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v79, w.v80, w.v2 * 4 + w.v3 * 65536 + 28, w.v75, w.v76, w.v77, w.v78])]

/-- New memory states the `U256Bitwise_is_xor` row receives, with their multiplicities. -/
def U256Bitwise_is_xor_writes (w : Chips.U256Bitwise.U256Bitwise_is_xor.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v156, w.v157, w.v158, w.v159]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v160, w.v161, w.v162, w.v163]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v164, w.v165, w.v166, w.v167]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v138, w.v139, w.v140, w.v141]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v147, w.v148, w.v149, w.v150]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v184, w.v185, w.v186, w.v187])]

/-- The syscall message the `U256Bitwise_is_not` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Bitwise_is_not_call (w : Chips.U256Bitwise.U256Bitwise_is_not.W) : F × List F :=
  (1, [w.v0, w.v1, U256_NOT, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Bitwise_is_not` row sends, with their multiplicities. -/
def U256Bitwise_is_not_reads (w : Chips.U256Bitwise.U256Bitwise_is_not.W) :
    List (F × List F) :=
  [(1, [w.v16, w.v17, w.v2 * 4 + w.v3 * 65536, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v25, w.v26, w.v2 * 4 + w.v3 * 65536 + 4, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v34, w.v35, w.v2 * 4 + w.v3 * 65536 + 8, w.v30, w.v31, w.v32, w.v33]),
   (1, [w.v43, w.v44, w.v2 * 4 + w.v3 * 65536 + 12, w.v39, w.v40, w.v41, w.v42]),
   (1, [w.v52, w.v53, w.v2 * 4 + w.v3 * 65536 + 16, w.v48, w.v49, w.v50, w.v51]),
   (1, [w.v61, w.v62, w.v2 * 4 + w.v3 * 65536 + 20, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v70, w.v71, w.v2 * 4 + w.v3 * 65536 + 24, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v79, w.v80, w.v2 * 4 + w.v3 * 65536 + 28, w.v75, w.v76, w.v77, w.v78])]

/-- New memory states the `U256Bitwise_is_not` row receives, with their multiplicities. -/
def U256Bitwise_is_not_writes (w : Chips.U256Bitwise.U256Bitwise_is_not.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v156, w.v157, w.v158, w.v159]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v160, w.v161, w.v162, w.v163]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v164, w.v165, w.v166, w.v167]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v184, w.v185, w.v186, w.v187])]

/-- The syscall message the `U256Compare_is_lt` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_lt_call (w : Chips.U256Compare.U256Compare_is_lt.W) : F × List F :=
  (1, [w.v0, w.v1, U256_LT, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_lt` row sends, with their multiplicities. -/
def U256Compare_is_lt_reads (w : Chips.U256Compare.U256Compare_is_lt.W) :
    List (F × List F) :=
  [(1, [w.v90, w.v91, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v99, w.v100, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v108, w.v109, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v117, w.v118, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v126, w.v127, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v135, w.v136, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v144, w.v145, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v153, w.v154, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_lt` row receives, with their multiplicities. -/
def U256Compare_is_lt_writes (w : Chips.U256Compare.U256Compare_is_lt.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Compare_is_gt` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_gt_call (w : Chips.U256Compare.U256Compare_is_gt.W) : F × List F :=
  (1, [w.v0, w.v1, U256_GT, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_gt` row sends, with their multiplicities. -/
def U256Compare_is_gt_reads (w : Chips.U256Compare.U256Compare_is_gt.W) :
    List (F × List F) :=
  [(1, [w.v90, w.v91, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v99, w.v100, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v108, w.v109, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v117, w.v118, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v126, w.v127, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v135, w.v136, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v144, w.v145, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v153, w.v154, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_gt` row receives, with their multiplicities. -/
def U256Compare_is_gt_writes (w : Chips.U256Compare.U256Compare_is_gt.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Compare_is_slt` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_slt_call (w : Chips.U256Compare.U256Compare_is_slt.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SLT, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_slt` row sends, with their multiplicities. -/
def U256Compare_is_slt_reads (w : Chips.U256Compare.U256Compare_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v90, w.v91, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v99, w.v100, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v108, w.v109, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v117, w.v118, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v126, w.v127, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v135, w.v136, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v144, w.v145, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v153, w.v154, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_slt` row receives, with their multiplicities. -/
def U256Compare_is_slt_writes (w : Chips.U256Compare.U256Compare_is_slt.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Compare_is_sgt` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_sgt_call (w : Chips.U256Compare.U256Compare_is_sgt.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SGT, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_sgt` row sends, with their multiplicities. -/
def U256Compare_is_sgt_reads (w : Chips.U256Compare.U256Compare_is_sgt.W) :
    List (F × List F) :=
  [(1, [w.v90, w.v91, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v99, w.v100, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v108, w.v109, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v117, w.v118, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v126, w.v127, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v135, w.v136, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v144, w.v145, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v153, w.v154, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_sgt` row receives, with their multiplicities. -/
def U256Compare_is_sgt_writes (w : Chips.U256Compare.U256Compare_is_sgt.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Compare_is_eq` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_eq_call (w : Chips.U256Compare.U256Compare_is_eq.W) : F × List F :=
  (1, [w.v0, w.v1, U256_EQ, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_eq` row sends, with their multiplicities. -/
def U256Compare_is_eq_reads (w : Chips.U256Compare.U256Compare_is_eq.W) :
    List (F × List F) :=
  [(1, [w.v90, w.v91, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v99, w.v100, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v108, w.v109, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v117, w.v118, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v126, w.v127, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v135, w.v136, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v144, w.v145, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v153, w.v154, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_eq` row receives, with their multiplicities. -/
def U256Compare_is_eq_writes (w : Chips.U256Compare.U256Compare_is_eq.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v95, w.v96, w.v97, w.v98]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v104, w.v105, w.v106, w.v107]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v113, w.v114, w.v115, w.v116]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v140, w.v141, w.v142, w.v143]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Compare_is_iszero` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Compare_is_iszero_call (w : Chips.U256Compare.U256Compare_is_iszero.W) : F × List F :=
  (1, [w.v0, w.v1, U256_ISZERO, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Compare_is_iszero` row sends, with their multiplicities. -/
def U256Compare_is_iszero_reads (w : Chips.U256Compare.U256Compare_is_iszero.W) :
    List (F × List F) :=
  [(1, [w.v18, w.v19, w.v2 * 4 + w.v3 * 65536, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v27, w.v28, w.v2 * 4 + w.v3 * 65536 + 4, w.v23, w.v24, w.v25, w.v26]),
   (1, [w.v36, w.v37, w.v2 * 4 + w.v3 * 65536 + 8, w.v32, w.v33, w.v34, w.v35]),
   (1, [w.v45, w.v46, w.v2 * 4 + w.v3 * 65536 + 12, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v54, w.v55, w.v2 * 4 + w.v3 * 65536 + 16, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v63, w.v64, w.v2 * 4 + w.v3 * 65536 + 20, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v72, w.v73, w.v2 * 4 + w.v3 * 65536 + 24, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v81, w.v82, w.v2 * 4 + w.v3 * 65536 + 28, w.v77, w.v78, w.v79, w.v80])]

/-- New memory states the `U256Compare_is_iszero` row receives, with their multiplicities. -/
def U256Compare_is_iszero_writes (w : Chips.U256Compare.U256Compare_is_iszero.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v194, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Copy` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Copy_call (w : Chips.U256Copy.U256Copy.W) : F × List F :=
  (1, [w.v0, w.v1, U256_COPY, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Copy` row sends, with their multiplicities. -/
def U256Copy_reads (w : Chips.U256Copy.U256Copy.W) :
    List (F × List F) :=
  [(1, [w.v85, w.v86, w.v5 * 4 + w.v6 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v13, w.v14, w.v2 * 4 + w.v3 * 65536, w.v9, w.v10, w.v11, w.v12]),
   (1, [w.v94, w.v95, w.v5 * 4 + w.v6 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v22, w.v23, w.v2 * 4 + w.v3 * 65536 + 4, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v103, w.v104, w.v5 * 4 + w.v6 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v31, w.v32, w.v2 * 4 + w.v3 * 65536 + 8, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v112, w.v113, w.v5 * 4 + w.v6 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v40, w.v41, w.v2 * 4 + w.v3 * 65536 + 12, w.v36, w.v37, w.v38, w.v39]),
   (1, [w.v121, w.v122, w.v5 * 4 + w.v6 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v49, w.v50, w.v2 * 4 + w.v3 * 65536 + 16, w.v45, w.v46, w.v47, w.v48]),
   (1, [w.v130, w.v131, w.v5 * 4 + w.v6 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v58, w.v59, w.v2 * 4 + w.v3 * 65536 + 20, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v139, w.v140, w.v5 * 4 + w.v6 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v67, w.v68, w.v2 * 4 + w.v3 * 65536 + 24, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v148, w.v149, w.v5 * 4 + w.v6 * 65536 + 28, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v76, w.v77, w.v2 * 4 + w.v3 * 65536 + 28, w.v72, w.v73, w.v74, w.v75])]

/-- New memory states the `U256Copy` row receives, with their multiplicities. -/
def U256Copy_writes (w : Chips.U256Copy.U256Copy.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v144, w.v145, w.v146, w.v147])]

/-- The syscall message the `U256RevCopy` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256RevCopy_call (w : Chips.U256RevCopy.U256RevCopy.W) : F × List F :=
  (1, [w.v0, w.v1, U256_REVCOPY, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256RevCopy` row sends, with their multiplicities. -/
def U256RevCopy_reads (w : Chips.U256RevCopy.U256RevCopy.W) :
    List (F × List F) :=
  [(1, [w.v85, w.v86, w.v5 * 4 + w.v6 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v13, w.v14, w.v2 * 4 + w.v3 * 65536, w.v9, w.v10, w.v11, w.v12]),
   (1, [w.v94, w.v95, w.v5 * 4 + w.v6 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v22, w.v23, w.v2 * 4 + w.v3 * 65536 + 4, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v103, w.v104, w.v5 * 4 + w.v6 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v31, w.v32, w.v2 * 4 + w.v3 * 65536 + 8, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v112, w.v113, w.v5 * 4 + w.v6 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v40, w.v41, w.v2 * 4 + w.v3 * 65536 + 12, w.v36, w.v37, w.v38, w.v39]),
   (1, [w.v121, w.v122, w.v5 * 4 + w.v6 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v49, w.v50, w.v2 * 4 + w.v3 * 65536 + 16, w.v45, w.v46, w.v47, w.v48]),
   (1, [w.v130, w.v131, w.v5 * 4 + w.v6 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v58, w.v59, w.v2 * 4 + w.v3 * 65536 + 20, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v139, w.v140, w.v5 * 4 + w.v6 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v67, w.v68, w.v2 * 4 + w.v3 * 65536 + 24, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v148, w.v149, w.v5 * 4 + w.v6 * 65536 + 28, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v76, w.v77, w.v2 * 4 + w.v3 * 65536 + 28, w.v72, w.v73, w.v74, w.v75])]

/-- New memory states the `U256RevCopy` row receives, with their multiplicities. -/
def U256RevCopy_writes (w : Chips.U256RevCopy.U256RevCopy.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v147, w.v146, w.v145, w.v144]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v138, w.v137, w.v136, w.v135]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v129, w.v128, w.v127, w.v126]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v120, w.v119, w.v118, w.v117]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v111, w.v110, w.v109, w.v108]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v102, w.v101, w.v100, w.v99]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v93, w.v92, w.v91, w.v90]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v84, w.v83, w.v82, w.v81])]

/-- The syscall message the `U256Set` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Set_call (w : Chips.U256Set.U256Set.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SET, w.v2 * 4, w.v3, w.v5 + w.v6 * 256, w.v7 + w.v8 * 256, 0])

/-- Previous memory states the `U256Set` row sends, with their multiplicities. -/
def U256Set_reads (w : Chips.U256Set.U256Set.W) :
    List (F × List F) :=
  [(1, [w.v14, w.v15, w.v2 * 4 + w.v3 * 65536, w.v10, w.v11, w.v12, w.v13]),
   (1, [w.v23, w.v24, w.v2 * 4 + w.v3 * 65536 + 4, w.v19, w.v20, w.v21, w.v22]),
   (1, [w.v32, w.v33, w.v2 * 4 + w.v3 * 65536 + 8, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v41, w.v42, w.v2 * 4 + w.v3 * 65536 + 12, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v50, w.v51, w.v2 * 4 + w.v3 * 65536 + 16, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v59, w.v60, w.v2 * 4 + w.v3 * 65536 + 20, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v68, w.v69, w.v2 * 4 + w.v3 * 65536 + 24, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v77, w.v78, w.v2 * 4 + w.v3 * 65536 + 28, w.v73, w.v74, w.v75, w.v76])]

/-- New memory states the `U256Set` row receives, with their multiplicities. -/
def U256Set_writes (w : Chips.U256Set.U256Set.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v5, w.v6, w.v7, w.v8]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, 0, 0, 0, 0]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, 0, 0, 0, 0])]

/-- The syscall message the `U256Swap` row receives, with its multiplicity:
`[shard, clk, id, a0 low, a0 high, a1 low, a1 high, 0]`. -/
def U256Swap_call (w : Chips.U256Swap.U256Swap.W) : F × List F :=
  (1, [w.v0, w.v1, U256_SWAP, w.v2 * 4, w.v3, w.v5 * 4, w.v6, 0])

/-- Previous memory states the `U256Swap` row sends, with their multiplicities. -/
def U256Swap_reads (w : Chips.U256Swap.U256Swap.W) :
    List (F × List F) :=
  [(1, [w.v85, w.v86, w.v5 * 4 + w.v6 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v13, w.v14, w.v2 * 4 + w.v3 * 65536, w.v9, w.v10, w.v11, w.v12]),
   (1, [w.v94, w.v95, w.v5 * 4 + w.v6 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v22, w.v23, w.v2 * 4 + w.v3 * 65536 + 4, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v103, w.v104, w.v5 * 4 + w.v6 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v31, w.v32, w.v2 * 4 + w.v3 * 65536 + 8, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v112, w.v113, w.v5 * 4 + w.v6 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v40, w.v41, w.v2 * 4 + w.v3 * 65536 + 12, w.v36, w.v37, w.v38, w.v39]),
   (1, [w.v121, w.v122, w.v5 * 4 + w.v6 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v49, w.v50, w.v2 * 4 + w.v3 * 65536 + 16, w.v45, w.v46, w.v47, w.v48]),
   (1, [w.v130, w.v131, w.v5 * 4 + w.v6 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v58, w.v59, w.v2 * 4 + w.v3 * 65536 + 20, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v139, w.v140, w.v5 * 4 + w.v6 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v67, w.v68, w.v2 * 4 + w.v3 * 65536 + 24, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v148, w.v149, w.v5 * 4 + w.v6 * 65536 + 28, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v76, w.v77, w.v2 * 4 + w.v3 * 65536 + 28, w.v72, w.v73, w.v74, w.v75])]

/-- New memory states the `U256Swap` row receives, with their multiplicities. -/
def U256Swap_writes (w : Chips.U256Swap.U256Swap.W) :
    List (F × List F) :=
  [(1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536, w.v9, w.v10, w.v11, w.v12]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 4, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 4, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 8, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 8, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 12, w.v36, w.v37, w.v38, w.v39]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 12, w.v108, w.v109, w.v110, w.v111]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 16, w.v45, w.v46, w.v47, w.v48]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 16, w.v117, w.v118, w.v119, w.v120]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 20, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 20, w.v126, w.v127, w.v128, w.v129]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 24, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 24, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v0, w.v1 + 1, w.v5 * 4 + w.v6 * 65536 + 28, w.v72, w.v73, w.v74, w.v75]),
   (1, [w.v0, w.v1 + 1, w.v2 * 4 + w.v3 * 65536 + 28, w.v144, w.v145, w.v146, w.v147])]

end ZirenDet.Bridge.Precompile
