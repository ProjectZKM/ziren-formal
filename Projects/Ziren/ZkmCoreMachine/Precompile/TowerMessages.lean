-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.Bn254FpOpAssign
import ZirenDet.Chips.Bls12381FpOpAssign
import ZirenDet.Chips.Bn254Fp2AddSubAssign
import ZirenDet.Chips.Bn254Fp2MulAssign
import ZirenDet.Chips.Bls12831Fp2AddSubAssign
import ZirenDet.Chips.Bls12831Fp2MulAssign
import ZirenDet.Chips.Bn254FpOpAssignSub
import ZirenDet.Chips.Bls12381FpOpAssignSub

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- `SyscallCode::BN254_FP_ADD.lookup_id()`. -/
def BN254_FP_ADD : F := 65574

/-- `SyscallCode::BN254_FP_SUB.lookup_id()`. -/
def BN254_FP_SUB : F := 65575

/-- `SyscallCode::BN254_FP_MUL.lookup_id()`. -/
def BN254_FP_MUL : F := 65576

/-- `SyscallCode::BN254_FP2_ADD.lookup_id()`. -/
def BN254_FP2_ADD : F := 65577

/-- `SyscallCode::BN254_FP2_SUB.lookup_id()`. -/
def BN254_FP2_SUB : F := 65578

/-- `SyscallCode::BN254_FP2_MUL.lookup_id()`. -/
def BN254_FP2_MUL : F := 65579

/-- `SyscallCode::BLS12381_FP_ADD.lookup_id()`. -/
def BLS12381_FP_ADD : F := 65568

/-- `SyscallCode::BLS12381_FP_SUB.lookup_id()`. -/
def BLS12381_FP_SUB : F := 65569

/-- `SyscallCode::BLS12381_FP_MUL.lookup_id()`. -/
def BLS12381_FP_MUL : F := 65570

/-- `SyscallCode::BLS12381_FP2_ADD.lookup_id()`. -/
def BLS12381_FP2_ADD : F := 65571

/-- `SyscallCode::BLS12381_FP2_SUB.lookup_id()`. -/
def BLS12381_FP2_SUB : F := 65572

/-- `SyscallCode::BLS12381_FP2_MUL.lookup_id()`. -/
def BLS12381_FP2_MUL : F := 65573

/-- The syscall message the `Bn254FpOpAssign_is_add` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254FpOpAssign_is_add_call (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_add.W) : F × List F :=
  (1, [w.v1, w.v2, w.v4 * BN254_FP_SUB + BN254_FP_ADD, w.v6, w.v7])

/-- Previous memory states the `Bn254FpOpAssign_is_add` row sends, with their multiplicities. -/
def Bn254FpOpAssign_is_add_reads (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_add.W) :
    List (F × List F) :=
  [(1, [w.v122, w.v123, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v131, w.v132, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v140, w.v141, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v149, w.v150, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v158, w.v159, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v167, w.v168, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v176, w.v177, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v185, w.v186, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108])]

/-- New memory states the `Bn254FpOpAssign_is_add` row receives, with their multiplicities. -/
def Bn254FpOpAssign_is_add_writes (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_add.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112])]

/-- The syscall message the `Bn254FpOpAssign_is_mul` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254FpOpAssign_is_mul_call (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_mul.W) : F × List F :=
  (1, [w.v1, w.v2, w.v4 * BN254_FP_SUB + BN254_FP_MUL, w.v6, w.v7])

/-- Previous memory states the `Bn254FpOpAssign_is_mul` row sends, with their multiplicities. -/
def Bn254FpOpAssign_is_mul_reads (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_mul.W) :
    List (F × List F) :=
  [(1, [w.v122, w.v123, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v131, w.v132, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v140, w.v141, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v149, w.v150, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v158, w.v159, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v167, w.v168, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v176, w.v177, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v185, w.v186, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108])]

/-- New memory states the `Bn254FpOpAssign_is_mul` row receives, with their multiplicities. -/
def Bn254FpOpAssign_is_mul_writes (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_mul.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112])]

/-- The syscall message the `Bn254FpOpAssign_is_sub` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254FpOpAssign_is_sub_call (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_sub.W) : F × List F :=
  (1, [w.v1, w.v2, BN254_FP_SUB, w.v6, w.v7])

/-- Previous memory states the `Bn254FpOpAssign_is_sub` row sends, with their multiplicities. -/
def Bn254FpOpAssign_is_sub_reads (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v122, w.v123, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v131, w.v132, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v140, w.v141, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v149, w.v150, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v158, w.v159, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v167, w.v168, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v176, w.v177, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v185, w.v186, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108])]

/-- New memory states the `Bn254FpOpAssign_is_sub` row receives, with their multiplicities. -/
def Bn254FpOpAssign_is_sub_writes (w : Chips.Bn254FpOpAssign.Bn254FpOpAssign_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v127, w.v128, w.v129, w.v130]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112])]

/-- The syscall message the `Bls12381FpOpAssign_is_add` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381FpOpAssign_is_add_call (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_add.W) : F × List F :=
  (1, [w.v1, w.v2, w.v4 * BLS12381_FP_SUB + BLS12381_FP_ADD, w.v6, w.v7])

/-- Previous memory states the `Bls12381FpOpAssign_is_add` row sends, with their multiplicities. -/
def Bls12381FpOpAssign_is_add_reads (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_add.W) :
    List (F × List F) :=
  [(1, [w.v174, w.v175, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v183, w.v184, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v192, w.v193, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v201, w.v202, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v210, w.v211, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v219, w.v220, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v228, w.v229, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v237, w.v238, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v246, w.v247, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v255, w.v256, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v264, w.v265, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v273, w.v274, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108]),
   (1, [w.v126, w.v127, w.v6 + 32, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v139, w.v140, w.v6 + 36, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v152, w.v153, w.v6 + 40, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v165, w.v166, w.v6 + 44, w.v157, w.v158, w.v159, w.v160])]

/-- New memory states the `Bls12381FpOpAssign_is_add` row receives, with their multiplicities. -/
def Bls12381FpOpAssign_is_add_writes (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_add.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v1, w.v2, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v1, w.v2, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v1, w.v2, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v1, w.v2, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v1, w.v2 + 1, w.v6 + 32, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v1, w.v2 + 1, w.v6 + 36, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v1, w.v2 + 1, w.v6 + 40, w.v148, w.v149, w.v150, w.v151]),
   (1, [w.v1, w.v2 + 1, w.v6 + 44, w.v161, w.v162, w.v163, w.v164])]

/-- The syscall message the `Bls12381FpOpAssign_is_mul` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381FpOpAssign_is_mul_call (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_mul.W) : F × List F :=
  (1, [w.v1, w.v2, w.v4 * BLS12381_FP_SUB + BLS12381_FP_MUL, w.v6, w.v7])

/-- Previous memory states the `Bls12381FpOpAssign_is_mul` row sends, with their multiplicities. -/
def Bls12381FpOpAssign_is_mul_reads (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_mul.W) :
    List (F × List F) :=
  [(1, [w.v174, w.v175, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v183, w.v184, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v192, w.v193, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v201, w.v202, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v210, w.v211, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v219, w.v220, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v228, w.v229, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v237, w.v238, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v246, w.v247, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v255, w.v256, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v264, w.v265, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v273, w.v274, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108]),
   (1, [w.v126, w.v127, w.v6 + 32, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v139, w.v140, w.v6 + 36, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v152, w.v153, w.v6 + 40, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v165, w.v166, w.v6 + 44, w.v157, w.v158, w.v159, w.v160])]

/-- New memory states the `Bls12381FpOpAssign_is_mul` row receives, with their multiplicities. -/
def Bls12381FpOpAssign_is_mul_writes (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_mul.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v1, w.v2, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v1, w.v2, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v1, w.v2, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v1, w.v2, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v1, w.v2 + 1, w.v6 + 32, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v1, w.v2 + 1, w.v6 + 36, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v1, w.v2 + 1, w.v6 + 40, w.v148, w.v149, w.v150, w.v151]),
   (1, [w.v1, w.v2 + 1, w.v6 + 44, w.v161, w.v162, w.v163, w.v164])]

/-- The syscall message the `Bls12381FpOpAssign_is_sub` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381FpOpAssign_is_sub_call (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_sub.W) : F × List F :=
  (1, [w.v1, w.v2, BLS12381_FP_SUB, w.v6, w.v7])

/-- Previous memory states the `Bls12381FpOpAssign_is_sub` row sends, with their multiplicities. -/
def Bls12381FpOpAssign_is_sub_reads (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v174, w.v175, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v183, w.v184, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v192, w.v193, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v201, w.v202, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v210, w.v211, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v219, w.v220, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v228, w.v229, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v237, w.v238, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v246, w.v247, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v255, w.v256, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v264, w.v265, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v273, w.v274, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v22, w.v23, w.v6, w.v14, w.v15, w.v16, w.v17]),
   (1, [w.v35, w.v36, w.v6 + 4, w.v27, w.v28, w.v29, w.v30]),
   (1, [w.v48, w.v49, w.v6 + 8, w.v40, w.v41, w.v42, w.v43]),
   (1, [w.v61, w.v62, w.v6 + 12, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v74, w.v75, w.v6 + 16, w.v66, w.v67, w.v68, w.v69]),
   (1, [w.v87, w.v88, w.v6 + 20, w.v79, w.v80, w.v81, w.v82]),
   (1, [w.v100, w.v101, w.v6 + 24, w.v92, w.v93, w.v94, w.v95]),
   (1, [w.v113, w.v114, w.v6 + 28, w.v105, w.v106, w.v107, w.v108]),
   (1, [w.v126, w.v127, w.v6 + 32, w.v118, w.v119, w.v120, w.v121]),
   (1, [w.v139, w.v140, w.v6 + 36, w.v131, w.v132, w.v133, w.v134]),
   (1, [w.v152, w.v153, w.v6 + 40, w.v144, w.v145, w.v146, w.v147]),
   (1, [w.v165, w.v166, w.v6 + 44, w.v157, w.v158, w.v159, w.v160])]

/-- New memory states the `Bls12381FpOpAssign_is_sub` row receives, with their multiplicities. -/
def Bls12381FpOpAssign_is_sub_writes (w : Chips.Bls12381FpOpAssign.Bls12381FpOpAssign_is_sub.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v7, w.v170, w.v171, w.v172, w.v173]),
   (1, [w.v1, w.v2, w.v7 + 4, w.v179, w.v180, w.v181, w.v182]),
   (1, [w.v1, w.v2, w.v7 + 8, w.v188, w.v189, w.v190, w.v191]),
   (1, [w.v1, w.v2, w.v7 + 12, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v1, w.v2, w.v7 + 16, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v1, w.v2, w.v7 + 20, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v1, w.v2, w.v7 + 24, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v1, w.v2, w.v7 + 28, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v1, w.v2, w.v7 + 32, w.v242, w.v243, w.v244, w.v245]),
   (1, [w.v1, w.v2, w.v7 + 36, w.v251, w.v252, w.v253, w.v254]),
   (1, [w.v1, w.v2, w.v7 + 40, w.v260, w.v261, w.v262, w.v263]),
   (1, [w.v1, w.v2, w.v7 + 44, w.v269, w.v270, w.v271, w.v272]),
   (1, [w.v1, w.v2 + 1, w.v6, w.v18, w.v19, w.v20, w.v21]),
   (1, [w.v1, w.v2 + 1, w.v6 + 4, w.v31, w.v32, w.v33, w.v34]),
   (1, [w.v1, w.v2 + 1, w.v6 + 8, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2 + 1, w.v6 + 12, w.v57, w.v58, w.v59, w.v60]),
   (1, [w.v1, w.v2 + 1, w.v6 + 16, w.v70, w.v71, w.v72, w.v73]),
   (1, [w.v1, w.v2 + 1, w.v6 + 20, w.v83, w.v84, w.v85, w.v86]),
   (1, [w.v1, w.v2 + 1, w.v6 + 24, w.v96, w.v97, w.v98, w.v99]),
   (1, [w.v1, w.v2 + 1, w.v6 + 28, w.v109, w.v110, w.v111, w.v112]),
   (1, [w.v1, w.v2 + 1, w.v6 + 32, w.v122, w.v123, w.v124, w.v125]),
   (1, [w.v1, w.v2 + 1, w.v6 + 36, w.v135, w.v136, w.v137, w.v138]),
   (1, [w.v1, w.v2 + 1, w.v6 + 40, w.v148, w.v149, w.v150, w.v151]),
   (1, [w.v1, w.v2 + 1, w.v6 + 44, w.v161, w.v162, w.v163, w.v164])]

/-- The syscall message the `Bn254Fp2AddSubAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254Fp2AddSubAssign_call (w : Chips.Bn254Fp2AddSubAssign.Bn254Fp2AddSubAssign.W) : F × List F :=
  (1, [w.v1, w.v2, w.v3 * BN254_FP2_ADD + (1 - w.v3) * BN254_FP2_SUB, w.v4, w.v5])

/-- Previous memory states the `Bn254Fp2AddSubAssign` row sends, with their multiplicities. -/
def Bn254Fp2AddSubAssign_reads (w : Chips.Bn254Fp2AddSubAssign.Bn254Fp2AddSubAssign.W) :
    List (F × List F) :=
  [(1, [w.v224, w.v225, w.v5, w.v220, w.v221, w.v222, w.v223]),
   (1, [w.v233, w.v234, w.v5 + 4, w.v229, w.v230, w.v231, w.v232]),
   (1, [w.v242, w.v243, w.v5 + 8, w.v238, w.v239, w.v240, w.v241]),
   (1, [w.v251, w.v252, w.v5 + 12, w.v247, w.v248, w.v249, w.v250]),
   (1, [w.v260, w.v261, w.v5 + 16, w.v256, w.v257, w.v258, w.v259]),
   (1, [w.v269, w.v270, w.v5 + 20, w.v265, w.v266, w.v267, w.v268]),
   (1, [w.v278, w.v279, w.v5 + 24, w.v274, w.v275, w.v276, w.v277]),
   (1, [w.v287, w.v288, w.v5 + 28, w.v283, w.v284, w.v285, w.v286]),
   (1, [w.v296, w.v297, w.v5 + 32, w.v292, w.v293, w.v294, w.v295]),
   (1, [w.v305, w.v306, w.v5 + 36, w.v301, w.v302, w.v303, w.v304]),
   (1, [w.v314, w.v315, w.v5 + 40, w.v310, w.v311, w.v312, w.v313]),
   (1, [w.v323, w.v324, w.v5 + 44, w.v319, w.v320, w.v321, w.v322]),
   (1, [w.v332, w.v333, w.v5 + 48, w.v328, w.v329, w.v330, w.v331]),
   (1, [w.v341, w.v342, w.v5 + 52, w.v337, w.v338, w.v339, w.v340]),
   (1, [w.v350, w.v351, w.v5 + 56, w.v346, w.v347, w.v348, w.v349]),
   (1, [w.v359, w.v360, w.v5 + 60, w.v355, w.v356, w.v357, w.v358]),
   (1, [w.v20, w.v21, w.v4, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v33, w.v34, w.v4 + 4, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v46, w.v47, w.v4 + 8, w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v59, w.v60, w.v4 + 12, w.v51, w.v52, w.v53, w.v54]),
   (1, [w.v72, w.v73, w.v4 + 16, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v85, w.v86, w.v4 + 20, w.v77, w.v78, w.v79, w.v80]),
   (1, [w.v98, w.v99, w.v4 + 24, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v111, w.v112, w.v4 + 28, w.v103, w.v104, w.v105, w.v106]),
   (1, [w.v124, w.v125, w.v4 + 32, w.v116, w.v117, w.v118, w.v119]),
   (1, [w.v137, w.v138, w.v4 + 36, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v150, w.v151, w.v4 + 40, w.v142, w.v143, w.v144, w.v145]),
   (1, [w.v163, w.v164, w.v4 + 44, w.v155, w.v156, w.v157, w.v158]),
   (1, [w.v176, w.v177, w.v4 + 48, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v189, w.v190, w.v4 + 52, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v202, w.v203, w.v4 + 56, w.v194, w.v195, w.v196, w.v197]),
   (1, [w.v215, w.v216, w.v4 + 60, w.v207, w.v208, w.v209, w.v210])]

/-- New memory states the `Bn254Fp2AddSubAssign` row receives, with their multiplicities. -/
def Bn254Fp2AddSubAssign_writes (w : Chips.Bn254Fp2AddSubAssign.Bn254Fp2AddSubAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v5, w.v220, w.v221, w.v222, w.v223]),
   (1, [w.v1, w.v2, w.v5 + 4, w.v229, w.v230, w.v231, w.v232]),
   (1, [w.v1, w.v2, w.v5 + 8, w.v238, w.v239, w.v240, w.v241]),
   (1, [w.v1, w.v2, w.v5 + 12, w.v247, w.v248, w.v249, w.v250]),
   (1, [w.v1, w.v2, w.v5 + 16, w.v256, w.v257, w.v258, w.v259]),
   (1, [w.v1, w.v2, w.v5 + 20, w.v265, w.v266, w.v267, w.v268]),
   (1, [w.v1, w.v2, w.v5 + 24, w.v274, w.v275, w.v276, w.v277]),
   (1, [w.v1, w.v2, w.v5 + 28, w.v283, w.v284, w.v285, w.v286]),
   (1, [w.v1, w.v2, w.v5 + 32, w.v292, w.v293, w.v294, w.v295]),
   (1, [w.v1, w.v2, w.v5 + 36, w.v301, w.v302, w.v303, w.v304]),
   (1, [w.v1, w.v2, w.v5 + 40, w.v310, w.v311, w.v312, w.v313]),
   (1, [w.v1, w.v2, w.v5 + 44, w.v319, w.v320, w.v321, w.v322]),
   (1, [w.v1, w.v2, w.v5 + 48, w.v328, w.v329, w.v330, w.v331]),
   (1, [w.v1, w.v2, w.v5 + 52, w.v337, w.v338, w.v339, w.v340]),
   (1, [w.v1, w.v2, w.v5 + 56, w.v346, w.v347, w.v348, w.v349]),
   (1, [w.v1, w.v2, w.v5 + 60, w.v355, w.v356, w.v357, w.v358]),
   (1, [w.v1, w.v2 + 1, w.v4, w.v16, w.v17, w.v18, w.v19]),
   (1, [w.v1, w.v2 + 1, w.v4 + 4, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v1, w.v2 + 1, w.v4 + 8, w.v42, w.v43, w.v44, w.v45]),
   (1, [w.v1, w.v2 + 1, w.v4 + 12, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v1, w.v2 + 1, w.v4 + 16, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v1, w.v2 + 1, w.v4 + 20, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v1, w.v2 + 1, w.v4 + 24, w.v94, w.v95, w.v96, w.v97]),
   (1, [w.v1, w.v2 + 1, w.v4 + 28, w.v107, w.v108, w.v109, w.v110]),
   (1, [w.v1, w.v2 + 1, w.v4 + 32, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v1, w.v2 + 1, w.v4 + 36, w.v133, w.v134, w.v135, w.v136]),
   (1, [w.v1, w.v2 + 1, w.v4 + 40, w.v146, w.v147, w.v148, w.v149]),
   (1, [w.v1, w.v2 + 1, w.v4 + 44, w.v159, w.v160, w.v161, w.v162]),
   (1, [w.v1, w.v2 + 1, w.v4 + 48, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2 + 1, w.v4 + 52, w.v185, w.v186, w.v187, w.v188]),
   (1, [w.v1, w.v2 + 1, w.v4 + 56, w.v198, w.v199, w.v200, w.v201]),
   (1, [w.v1, w.v2 + 1, w.v4 + 60, w.v211, w.v212, w.v213, w.v214])]

/-- The syscall message the `Bn254Fp2MulAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254Fp2MulAssign_call (w : Chips.Bn254Fp2MulAssign.Bn254Fp2MulAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BN254_FP2_MUL, w.v3, w.v4])

/-- Previous memory states the `Bn254Fp2MulAssign` row sends, with their multiplicities. -/
def Bn254Fp2MulAssign_reads (w : Chips.Bn254Fp2MulAssign.Bn254Fp2MulAssign.W) :
    List (F × List F) :=
  [(1, [w.v223, w.v224, w.v4, w.v219, w.v220, w.v221, w.v222]),
   (1, [w.v232, w.v233, w.v4 + 4, w.v228, w.v229, w.v230, w.v231]),
   (1, [w.v241, w.v242, w.v4 + 8, w.v237, w.v238, w.v239, w.v240]),
   (1, [w.v250, w.v251, w.v4 + 12, w.v246, w.v247, w.v248, w.v249]),
   (1, [w.v259, w.v260, w.v4 + 16, w.v255, w.v256, w.v257, w.v258]),
   (1, [w.v268, w.v269, w.v4 + 20, w.v264, w.v265, w.v266, w.v267]),
   (1, [w.v277, w.v278, w.v4 + 24, w.v273, w.v274, w.v275, w.v276]),
   (1, [w.v286, w.v287, w.v4 + 28, w.v282, w.v283, w.v284, w.v285]),
   (1, [w.v295, w.v296, w.v4 + 32, w.v291, w.v292, w.v293, w.v294]),
   (1, [w.v304, w.v305, w.v4 + 36, w.v300, w.v301, w.v302, w.v303]),
   (1, [w.v313, w.v314, w.v4 + 40, w.v309, w.v310, w.v311, w.v312]),
   (1, [w.v322, w.v323, w.v4 + 44, w.v318, w.v319, w.v320, w.v321]),
   (1, [w.v331, w.v332, w.v4 + 48, w.v327, w.v328, w.v329, w.v330]),
   (1, [w.v340, w.v341, w.v4 + 52, w.v336, w.v337, w.v338, w.v339]),
   (1, [w.v349, w.v350, w.v4 + 56, w.v345, w.v346, w.v347, w.v348]),
   (1, [w.v358, w.v359, w.v4 + 60, w.v354, w.v355, w.v356, w.v357]),
   (1, [w.v19, w.v20, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v32, w.v33, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v45, w.v46, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v58, w.v59, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v71, w.v72, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v84, w.v85, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v97, w.v98, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v110, w.v111, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v123, w.v124, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v136, w.v137, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v149, w.v150, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v162, w.v163, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v175, w.v176, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v188, w.v189, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v201, w.v202, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v214, w.v215, w.v3 + 60, w.v206, w.v207, w.v208, w.v209])]

/-- New memory states the `Bn254Fp2MulAssign` row receives, with their multiplicities. -/
def Bn254Fp2MulAssign_writes (w : Chips.Bn254Fp2MulAssign.Bn254Fp2MulAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v4, w.v219, w.v220, w.v221, w.v222]),
   (1, [w.v1, w.v2, w.v4 + 4, w.v228, w.v229, w.v230, w.v231]),
   (1, [w.v1, w.v2, w.v4 + 8, w.v237, w.v238, w.v239, w.v240]),
   (1, [w.v1, w.v2, w.v4 + 12, w.v246, w.v247, w.v248, w.v249]),
   (1, [w.v1, w.v2, w.v4 + 16, w.v255, w.v256, w.v257, w.v258]),
   (1, [w.v1, w.v2, w.v4 + 20, w.v264, w.v265, w.v266, w.v267]),
   (1, [w.v1, w.v2, w.v4 + 24, w.v273, w.v274, w.v275, w.v276]),
   (1, [w.v1, w.v2, w.v4 + 28, w.v282, w.v283, w.v284, w.v285]),
   (1, [w.v1, w.v2, w.v4 + 32, w.v291, w.v292, w.v293, w.v294]),
   (1, [w.v1, w.v2, w.v4 + 36, w.v300, w.v301, w.v302, w.v303]),
   (1, [w.v1, w.v2, w.v4 + 40, w.v309, w.v310, w.v311, w.v312]),
   (1, [w.v1, w.v2, w.v4 + 44, w.v318, w.v319, w.v320, w.v321]),
   (1, [w.v1, w.v2, w.v4 + 48, w.v327, w.v328, w.v329, w.v330]),
   (1, [w.v1, w.v2, w.v4 + 52, w.v336, w.v337, w.v338, w.v339]),
   (1, [w.v1, w.v2, w.v4 + 56, w.v345, w.v346, w.v347, w.v348]),
   (1, [w.v1, w.v2, w.v4 + 60, w.v354, w.v355, w.v356, w.v357]),
   (1, [w.v1, w.v2 + 1, w.v3, w.v15, w.v16, w.v17, w.v18]),
   (1, [w.v1, w.v2 + 1, w.v3 + 4, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v1, w.v2 + 1, w.v3 + 8, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v1, w.v2 + 1, w.v3 + 12, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v1, w.v2 + 1, w.v3 + 16, w.v67, w.v68, w.v69, w.v70]),
   (1, [w.v1, w.v2 + 1, w.v3 + 20, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v1, w.v2 + 1, w.v3 + 24, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v1, w.v2 + 1, w.v3 + 28, w.v106, w.v107, w.v108, w.v109]),
   (1, [w.v1, w.v2 + 1, w.v3 + 32, w.v119, w.v120, w.v121, w.v122]),
   (1, [w.v1, w.v2 + 1, w.v3 + 36, w.v132, w.v133, w.v134, w.v135]),
   (1, [w.v1, w.v2 + 1, w.v3 + 40, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v1, w.v2 + 1, w.v3 + 44, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v1, w.v2 + 1, w.v3 + 48, w.v171, w.v172, w.v173, w.v174]),
   (1, [w.v1, w.v2 + 1, w.v3 + 52, w.v184, w.v185, w.v186, w.v187]),
   (1, [w.v1, w.v2 + 1, w.v3 + 56, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v1, w.v2 + 1, w.v3 + 60, w.v210, w.v211, w.v212, w.v213])]

/-- The syscall message the `Bls12831Fp2AddSubAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12831Fp2AddSubAssign_call (w : Chips.Bls12831Fp2AddSubAssign.Bls12831Fp2AddSubAssign.W) : F × List F :=
  (1, [w.v1, w.v2, w.v3 * BLS12381_FP2_ADD + (1 - w.v3) * BLS12381_FP2_SUB, w.v4, w.v5])

/-- Previous memory states the `Bls12831Fp2AddSubAssign` row sends, with their multiplicities. -/
def Bls12831Fp2AddSubAssign_reads (w : Chips.Bls12831Fp2AddSubAssign.Bls12831Fp2AddSubAssign.W) :
    List (F × List F) :=
  [(1, [w.v328, w.v329, w.v5, w.v324, w.v325, w.v326, w.v327]),
   (1, [w.v337, w.v338, w.v5 + 4, w.v333, w.v334, w.v335, w.v336]),
   (1, [w.v346, w.v347, w.v5 + 8, w.v342, w.v343, w.v344, w.v345]),
   (1, [w.v355, w.v356, w.v5 + 12, w.v351, w.v352, w.v353, w.v354]),
   (1, [w.v364, w.v365, w.v5 + 16, w.v360, w.v361, w.v362, w.v363]),
   (1, [w.v373, w.v374, w.v5 + 20, w.v369, w.v370, w.v371, w.v372]),
   (1, [w.v382, w.v383, w.v5 + 24, w.v378, w.v379, w.v380, w.v381]),
   (1, [w.v391, w.v392, w.v5 + 28, w.v387, w.v388, w.v389, w.v390]),
   (1, [w.v400, w.v401, w.v5 + 32, w.v396, w.v397, w.v398, w.v399]),
   (1, [w.v409, w.v410, w.v5 + 36, w.v405, w.v406, w.v407, w.v408]),
   (1, [w.v418, w.v419, w.v5 + 40, w.v414, w.v415, w.v416, w.v417]),
   (1, [w.v427, w.v428, w.v5 + 44, w.v423, w.v424, w.v425, w.v426]),
   (1, [w.v436, w.v437, w.v5 + 48, w.v432, w.v433, w.v434, w.v435]),
   (1, [w.v445, w.v446, w.v5 + 52, w.v441, w.v442, w.v443, w.v444]),
   (1, [w.v454, w.v455, w.v5 + 56, w.v450, w.v451, w.v452, w.v453]),
   (1, [w.v463, w.v464, w.v5 + 60, w.v459, w.v460, w.v461, w.v462]),
   (1, [w.v472, w.v473, w.v5 + 64, w.v468, w.v469, w.v470, w.v471]),
   (1, [w.v481, w.v482, w.v5 + 68, w.v477, w.v478, w.v479, w.v480]),
   (1, [w.v490, w.v491, w.v5 + 72, w.v486, w.v487, w.v488, w.v489]),
   (1, [w.v499, w.v500, w.v5 + 76, w.v495, w.v496, w.v497, w.v498]),
   (1, [w.v508, w.v509, w.v5 + 80, w.v504, w.v505, w.v506, w.v507]),
   (1, [w.v517, w.v518, w.v5 + 84, w.v513, w.v514, w.v515, w.v516]),
   (1, [w.v526, w.v527, w.v5 + 88, w.v522, w.v523, w.v524, w.v525]),
   (1, [w.v535, w.v536, w.v5 + 92, w.v531, w.v532, w.v533, w.v534]),
   (1, [w.v20, w.v21, w.v4, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v33, w.v34, w.v4 + 4, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v46, w.v47, w.v4 + 8, w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v59, w.v60, w.v4 + 12, w.v51, w.v52, w.v53, w.v54]),
   (1, [w.v72, w.v73, w.v4 + 16, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v85, w.v86, w.v4 + 20, w.v77, w.v78, w.v79, w.v80]),
   (1, [w.v98, w.v99, w.v4 + 24, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v111, w.v112, w.v4 + 28, w.v103, w.v104, w.v105, w.v106]),
   (1, [w.v124, w.v125, w.v4 + 32, w.v116, w.v117, w.v118, w.v119]),
   (1, [w.v137, w.v138, w.v4 + 36, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v150, w.v151, w.v4 + 40, w.v142, w.v143, w.v144, w.v145]),
   (1, [w.v163, w.v164, w.v4 + 44, w.v155, w.v156, w.v157, w.v158]),
   (1, [w.v176, w.v177, w.v4 + 48, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v189, w.v190, w.v4 + 52, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v202, w.v203, w.v4 + 56, w.v194, w.v195, w.v196, w.v197]),
   (1, [w.v215, w.v216, w.v4 + 60, w.v207, w.v208, w.v209, w.v210]),
   (1, [w.v228, w.v229, w.v4 + 64, w.v220, w.v221, w.v222, w.v223]),
   (1, [w.v241, w.v242, w.v4 + 68, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v254, w.v255, w.v4 + 72, w.v246, w.v247, w.v248, w.v249]),
   (1, [w.v267, w.v268, w.v4 + 76, w.v259, w.v260, w.v261, w.v262]),
   (1, [w.v280, w.v281, w.v4 + 80, w.v272, w.v273, w.v274, w.v275]),
   (1, [w.v293, w.v294, w.v4 + 84, w.v285, w.v286, w.v287, w.v288]),
   (1, [w.v306, w.v307, w.v4 + 88, w.v298, w.v299, w.v300, w.v301]),
   (1, [w.v319, w.v320, w.v4 + 92, w.v311, w.v312, w.v313, w.v314])]

/-- New memory states the `Bls12831Fp2AddSubAssign` row receives, with their multiplicities. -/
def Bls12831Fp2AddSubAssign_writes (w : Chips.Bls12831Fp2AddSubAssign.Bls12831Fp2AddSubAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v5, w.v324, w.v325, w.v326, w.v327]),
   (1, [w.v1, w.v2, w.v5 + 4, w.v333, w.v334, w.v335, w.v336]),
   (1, [w.v1, w.v2, w.v5 + 8, w.v342, w.v343, w.v344, w.v345]),
   (1, [w.v1, w.v2, w.v5 + 12, w.v351, w.v352, w.v353, w.v354]),
   (1, [w.v1, w.v2, w.v5 + 16, w.v360, w.v361, w.v362, w.v363]),
   (1, [w.v1, w.v2, w.v5 + 20, w.v369, w.v370, w.v371, w.v372]),
   (1, [w.v1, w.v2, w.v5 + 24, w.v378, w.v379, w.v380, w.v381]),
   (1, [w.v1, w.v2, w.v5 + 28, w.v387, w.v388, w.v389, w.v390]),
   (1, [w.v1, w.v2, w.v5 + 32, w.v396, w.v397, w.v398, w.v399]),
   (1, [w.v1, w.v2, w.v5 + 36, w.v405, w.v406, w.v407, w.v408]),
   (1, [w.v1, w.v2, w.v5 + 40, w.v414, w.v415, w.v416, w.v417]),
   (1, [w.v1, w.v2, w.v5 + 44, w.v423, w.v424, w.v425, w.v426]),
   (1, [w.v1, w.v2, w.v5 + 48, w.v432, w.v433, w.v434, w.v435]),
   (1, [w.v1, w.v2, w.v5 + 52, w.v441, w.v442, w.v443, w.v444]),
   (1, [w.v1, w.v2, w.v5 + 56, w.v450, w.v451, w.v452, w.v453]),
   (1, [w.v1, w.v2, w.v5 + 60, w.v459, w.v460, w.v461, w.v462]),
   (1, [w.v1, w.v2, w.v5 + 64, w.v468, w.v469, w.v470, w.v471]),
   (1, [w.v1, w.v2, w.v5 + 68, w.v477, w.v478, w.v479, w.v480]),
   (1, [w.v1, w.v2, w.v5 + 72, w.v486, w.v487, w.v488, w.v489]),
   (1, [w.v1, w.v2, w.v5 + 76, w.v495, w.v496, w.v497, w.v498]),
   (1, [w.v1, w.v2, w.v5 + 80, w.v504, w.v505, w.v506, w.v507]),
   (1, [w.v1, w.v2, w.v5 + 84, w.v513, w.v514, w.v515, w.v516]),
   (1, [w.v1, w.v2, w.v5 + 88, w.v522, w.v523, w.v524, w.v525]),
   (1, [w.v1, w.v2, w.v5 + 92, w.v531, w.v532, w.v533, w.v534]),
   (1, [w.v1, w.v2 + 1, w.v4, w.v16, w.v17, w.v18, w.v19]),
   (1, [w.v1, w.v2 + 1, w.v4 + 4, w.v29, w.v30, w.v31, w.v32]),
   (1, [w.v1, w.v2 + 1, w.v4 + 8, w.v42, w.v43, w.v44, w.v45]),
   (1, [w.v1, w.v2 + 1, w.v4 + 12, w.v55, w.v56, w.v57, w.v58]),
   (1, [w.v1, w.v2 + 1, w.v4 + 16, w.v68, w.v69, w.v70, w.v71]),
   (1, [w.v1, w.v2 + 1, w.v4 + 20, w.v81, w.v82, w.v83, w.v84]),
   (1, [w.v1, w.v2 + 1, w.v4 + 24, w.v94, w.v95, w.v96, w.v97]),
   (1, [w.v1, w.v2 + 1, w.v4 + 28, w.v107, w.v108, w.v109, w.v110]),
   (1, [w.v1, w.v2 + 1, w.v4 + 32, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v1, w.v2 + 1, w.v4 + 36, w.v133, w.v134, w.v135, w.v136]),
   (1, [w.v1, w.v2 + 1, w.v4 + 40, w.v146, w.v147, w.v148, w.v149]),
   (1, [w.v1, w.v2 + 1, w.v4 + 44, w.v159, w.v160, w.v161, w.v162]),
   (1, [w.v1, w.v2 + 1, w.v4 + 48, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2 + 1, w.v4 + 52, w.v185, w.v186, w.v187, w.v188]),
   (1, [w.v1, w.v2 + 1, w.v4 + 56, w.v198, w.v199, w.v200, w.v201]),
   (1, [w.v1, w.v2 + 1, w.v4 + 60, w.v211, w.v212, w.v213, w.v214]),
   (1, [w.v1, w.v2 + 1, w.v4 + 64, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v1, w.v2 + 1, w.v4 + 68, w.v237, w.v238, w.v239, w.v240]),
   (1, [w.v1, w.v2 + 1, w.v4 + 72, w.v250, w.v251, w.v252, w.v253]),
   (1, [w.v1, w.v2 + 1, w.v4 + 76, w.v263, w.v264, w.v265, w.v266]),
   (1, [w.v1, w.v2 + 1, w.v4 + 80, w.v276, w.v277, w.v278, w.v279]),
   (1, [w.v1, w.v2 + 1, w.v4 + 84, w.v289, w.v290, w.v291, w.v292]),
   (1, [w.v1, w.v2 + 1, w.v4 + 88, w.v302, w.v303, w.v304, w.v305]),
   (1, [w.v1, w.v2 + 1, w.v4 + 92, w.v315, w.v316, w.v317, w.v318])]

/-- The syscall message the `Bls12831Fp2MulAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12831Fp2MulAssign_call (w : Chips.Bls12831Fp2MulAssign.Bls12831Fp2MulAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BLS12381_FP2_MUL, w.v3, w.v4])

/-- Previous memory states the `Bls12831Fp2MulAssign` row sends, with their multiplicities. -/
def Bls12831Fp2MulAssign_reads (w : Chips.Bls12831Fp2MulAssign.Bls12831Fp2MulAssign.W) :
    List (F × List F) :=
  [(1, [w.v327, w.v328, w.v4, w.v323, w.v324, w.v325, w.v326]),
   (1, [w.v336, w.v337, w.v4 + 4, w.v332, w.v333, w.v334, w.v335]),
   (1, [w.v345, w.v346, w.v4 + 8, w.v341, w.v342, w.v343, w.v344]),
   (1, [w.v354, w.v355, w.v4 + 12, w.v350, w.v351, w.v352, w.v353]),
   (1, [w.v363, w.v364, w.v4 + 16, w.v359, w.v360, w.v361, w.v362]),
   (1, [w.v372, w.v373, w.v4 + 20, w.v368, w.v369, w.v370, w.v371]),
   (1, [w.v381, w.v382, w.v4 + 24, w.v377, w.v378, w.v379, w.v380]),
   (1, [w.v390, w.v391, w.v4 + 28, w.v386, w.v387, w.v388, w.v389]),
   (1, [w.v399, w.v400, w.v4 + 32, w.v395, w.v396, w.v397, w.v398]),
   (1, [w.v408, w.v409, w.v4 + 36, w.v404, w.v405, w.v406, w.v407]),
   (1, [w.v417, w.v418, w.v4 + 40, w.v413, w.v414, w.v415, w.v416]),
   (1, [w.v426, w.v427, w.v4 + 44, w.v422, w.v423, w.v424, w.v425]),
   (1, [w.v435, w.v436, w.v4 + 48, w.v431, w.v432, w.v433, w.v434]),
   (1, [w.v444, w.v445, w.v4 + 52, w.v440, w.v441, w.v442, w.v443]),
   (1, [w.v453, w.v454, w.v4 + 56, w.v449, w.v450, w.v451, w.v452]),
   (1, [w.v462, w.v463, w.v4 + 60, w.v458, w.v459, w.v460, w.v461]),
   (1, [w.v471, w.v472, w.v4 + 64, w.v467, w.v468, w.v469, w.v470]),
   (1, [w.v480, w.v481, w.v4 + 68, w.v476, w.v477, w.v478, w.v479]),
   (1, [w.v489, w.v490, w.v4 + 72, w.v485, w.v486, w.v487, w.v488]),
   (1, [w.v498, w.v499, w.v4 + 76, w.v494, w.v495, w.v496, w.v497]),
   (1, [w.v507, w.v508, w.v4 + 80, w.v503, w.v504, w.v505, w.v506]),
   (1, [w.v516, w.v517, w.v4 + 84, w.v512, w.v513, w.v514, w.v515]),
   (1, [w.v525, w.v526, w.v4 + 88, w.v521, w.v522, w.v523, w.v524]),
   (1, [w.v534, w.v535, w.v4 + 92, w.v530, w.v531, w.v532, w.v533]),
   (1, [w.v19, w.v20, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v32, w.v33, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v45, w.v46, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v58, w.v59, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v71, w.v72, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v84, w.v85, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v97, w.v98, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v110, w.v111, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v123, w.v124, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v136, w.v137, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v149, w.v150, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v162, w.v163, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v175, w.v176, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v188, w.v189, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v201, w.v202, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v214, w.v215, w.v3 + 60, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v227, w.v228, w.v3 + 64, w.v219, w.v220, w.v221, w.v222]),
   (1, [w.v240, w.v241, w.v3 + 68, w.v232, w.v233, w.v234, w.v235]),
   (1, [w.v253, w.v254, w.v3 + 72, w.v245, w.v246, w.v247, w.v248]),
   (1, [w.v266, w.v267, w.v3 + 76, w.v258, w.v259, w.v260, w.v261]),
   (1, [w.v279, w.v280, w.v3 + 80, w.v271, w.v272, w.v273, w.v274]),
   (1, [w.v292, w.v293, w.v3 + 84, w.v284, w.v285, w.v286, w.v287]),
   (1, [w.v305, w.v306, w.v3 + 88, w.v297, w.v298, w.v299, w.v300]),
   (1, [w.v318, w.v319, w.v3 + 92, w.v310, w.v311, w.v312, w.v313])]

/-- New memory states the `Bls12831Fp2MulAssign` row receives, with their multiplicities. -/
def Bls12831Fp2MulAssign_writes (w : Chips.Bls12831Fp2MulAssign.Bls12831Fp2MulAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v4, w.v323, w.v324, w.v325, w.v326]),
   (1, [w.v1, w.v2, w.v4 + 4, w.v332, w.v333, w.v334, w.v335]),
   (1, [w.v1, w.v2, w.v4 + 8, w.v341, w.v342, w.v343, w.v344]),
   (1, [w.v1, w.v2, w.v4 + 12, w.v350, w.v351, w.v352, w.v353]),
   (1, [w.v1, w.v2, w.v4 + 16, w.v359, w.v360, w.v361, w.v362]),
   (1, [w.v1, w.v2, w.v4 + 20, w.v368, w.v369, w.v370, w.v371]),
   (1, [w.v1, w.v2, w.v4 + 24, w.v377, w.v378, w.v379, w.v380]),
   (1, [w.v1, w.v2, w.v4 + 28, w.v386, w.v387, w.v388, w.v389]),
   (1, [w.v1, w.v2, w.v4 + 32, w.v395, w.v396, w.v397, w.v398]),
   (1, [w.v1, w.v2, w.v4 + 36, w.v404, w.v405, w.v406, w.v407]),
   (1, [w.v1, w.v2, w.v4 + 40, w.v413, w.v414, w.v415, w.v416]),
   (1, [w.v1, w.v2, w.v4 + 44, w.v422, w.v423, w.v424, w.v425]),
   (1, [w.v1, w.v2, w.v4 + 48, w.v431, w.v432, w.v433, w.v434]),
   (1, [w.v1, w.v2, w.v4 + 52, w.v440, w.v441, w.v442, w.v443]),
   (1, [w.v1, w.v2, w.v4 + 56, w.v449, w.v450, w.v451, w.v452]),
   (1, [w.v1, w.v2, w.v4 + 60, w.v458, w.v459, w.v460, w.v461]),
   (1, [w.v1, w.v2, w.v4 + 64, w.v467, w.v468, w.v469, w.v470]),
   (1, [w.v1, w.v2, w.v4 + 68, w.v476, w.v477, w.v478, w.v479]),
   (1, [w.v1, w.v2, w.v4 + 72, w.v485, w.v486, w.v487, w.v488]),
   (1, [w.v1, w.v2, w.v4 + 76, w.v494, w.v495, w.v496, w.v497]),
   (1, [w.v1, w.v2, w.v4 + 80, w.v503, w.v504, w.v505, w.v506]),
   (1, [w.v1, w.v2, w.v4 + 84, w.v512, w.v513, w.v514, w.v515]),
   (1, [w.v1, w.v2, w.v4 + 88, w.v521, w.v522, w.v523, w.v524]),
   (1, [w.v1, w.v2, w.v4 + 92, w.v530, w.v531, w.v532, w.v533]),
   (1, [w.v1, w.v2 + 1, w.v3, w.v15, w.v16, w.v17, w.v18]),
   (1, [w.v1, w.v2 + 1, w.v3 + 4, w.v28, w.v29, w.v30, w.v31]),
   (1, [w.v1, w.v2 + 1, w.v3 + 8, w.v41, w.v42, w.v43, w.v44]),
   (1, [w.v1, w.v2 + 1, w.v3 + 12, w.v54, w.v55, w.v56, w.v57]),
   (1, [w.v1, w.v2 + 1, w.v3 + 16, w.v67, w.v68, w.v69, w.v70]),
   (1, [w.v1, w.v2 + 1, w.v3 + 20, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v1, w.v2 + 1, w.v3 + 24, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v1, w.v2 + 1, w.v3 + 28, w.v106, w.v107, w.v108, w.v109]),
   (1, [w.v1, w.v2 + 1, w.v3 + 32, w.v119, w.v120, w.v121, w.v122]),
   (1, [w.v1, w.v2 + 1, w.v3 + 36, w.v132, w.v133, w.v134, w.v135]),
   (1, [w.v1, w.v2 + 1, w.v3 + 40, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v1, w.v2 + 1, w.v3 + 44, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v1, w.v2 + 1, w.v3 + 48, w.v171, w.v172, w.v173, w.v174]),
   (1, [w.v1, w.v2 + 1, w.v3 + 52, w.v184, w.v185, w.v186, w.v187]),
   (1, [w.v1, w.v2 + 1, w.v3 + 56, w.v197, w.v198, w.v199, w.v200]),
   (1, [w.v1, w.v2 + 1, w.v3 + 60, w.v210, w.v211, w.v212, w.v213]),
   (1, [w.v1, w.v2 + 1, w.v3 + 64, w.v223, w.v224, w.v225, w.v226]),
   (1, [w.v1, w.v2 + 1, w.v3 + 68, w.v236, w.v237, w.v238, w.v239]),
   (1, [w.v1, w.v2 + 1, w.v3 + 72, w.v249, w.v250, w.v251, w.v252]),
   (1, [w.v1, w.v2 + 1, w.v3 + 76, w.v262, w.v263, w.v264, w.v265]),
   (1, [w.v1, w.v2 + 1, w.v3 + 80, w.v275, w.v276, w.v277, w.v278]),
   (1, [w.v1, w.v2 + 1, w.v3 + 84, w.v288, w.v289, w.v290, w.v291]),
   (1, [w.v1, w.v2 + 1, w.v3 + 88, w.v301, w.v302, w.v303, w.v304]),
   (1, [w.v1, w.v2 + 1, w.v3 + 92, w.v314, w.v315, w.v316, w.v317])]

end ZirenDet.Bridge.Precompile
