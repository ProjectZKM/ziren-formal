-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.Secp256k1AddAssign
import ZirenDet.Chips.Secp256k1DoubleAssign
import ZirenDet.Chips.Secp256r1AddAssign
import ZirenDet.Chips.Secp256r1DoubleAssign
import ZirenDet.Chips.Bn254AddAssign
import ZirenDet.Chips.Bn254DoubleAssign
import ZirenDet.Chips.Bls12381AddAssign
import ZirenDet.Chips.Bls12381DoubleAssign
import ZirenDet.Chips.Secp256k1Decompress
import ZirenDet.Chips.Bls12381Decompress
import ZirenDet.Chips.Secp256r1Decompress

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- `SyscallCode::SECP256K1_ADD.lookup_id()`. -/
def SECP256K1_ADD : F := 65546

/-- `SyscallCode::SECP256K1_DOUBLE.syscall_id()`. -/
def SECP256K1_DOUBLE : F := 11

/-- `SyscallCode::SECP256K1_DECOMPRESS.syscall_id()`. -/
def SECP256K1_DECOMPRESS : F := 12

/-- `SyscallCode::SECP256R1_ADD.lookup_id()`. -/
def SECP256R1_ADD : F := 65580

/-- `SyscallCode::SECP256R1_DOUBLE.syscall_id()`. -/
def SECP256R1_DOUBLE : F := 45

/-- `SyscallCode::SECP256R1_DECOMPRESS.syscall_id()`. -/
def SECP256R1_DECOMPRESS : F := 46

/-- `SyscallCode::BN254_ADD.lookup_id()`. -/
def BN254_ADD : F := 65550

/-- `SyscallCode::BN254_DOUBLE.syscall_id()`. -/
def BN254_DOUBLE : F := 15

/-- `SyscallCode::BLS12381_ADD.lookup_id()`. -/
def BLS12381_ADD : F := 65566

/-- `SyscallCode::BLS12381_DOUBLE.syscall_id()`. -/
def BLS12381_DOUBLE : F := 31

/-- `SyscallCode::BLS12381_DECOMPRESS.syscall_id()`. -/
def BLS12381_DECOMPRESS : F := 28

/-- The syscall message the `Secp256k1AddAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256k1AddAssign_call (w : Chips.Secp256k1AddAssign.Secp256k1AddAssign.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256K1_ADD, w.v3, w.v4])

/-- Previous memory states the `Secp256k1AddAssign` row sends, with their multiplicities. -/
def Secp256k1AddAssign_reads (w : Chips.Secp256k1AddAssign.Secp256k1AddAssign.W) :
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

/-- New memory states the `Secp256k1AddAssign` row receives, with their multiplicities. -/
def Secp256k1AddAssign_writes (w : Chips.Secp256k1AddAssign.Secp256k1AddAssign.W) :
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

/-- The syscall message the `Secp256k1DoubleAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256k1DoubleAssign_call (w : Chips.Secp256k1DoubleAssign.Secp256k1DoubleAssign.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256K1_DOUBLE, w.v3, 0])

/-- Previous memory states the `Secp256k1DoubleAssign` row sends, with their multiplicities. -/
def Secp256k1DoubleAssign_reads (w : Chips.Secp256k1DoubleAssign.Secp256k1DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v15, w.v16, w.v3, w.v7, w.v8, w.v9, w.v10]),
   (1, [w.v28, w.v29, w.v3 + 4, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v41, w.v42, w.v3 + 8, w.v33, w.v34, w.v35, w.v36]),
   (1, [w.v54, w.v55, w.v3 + 12, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v67, w.v68, w.v3 + 16, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v80, w.v81, w.v3 + 20, w.v72, w.v73, w.v74, w.v75]),
   (1, [w.v93, w.v94, w.v3 + 24, w.v85, w.v86, w.v87, w.v88]),
   (1, [w.v106, w.v107, w.v3 + 28, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v119, w.v120, w.v3 + 32, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v132, w.v133, w.v3 + 36, w.v124, w.v125, w.v126, w.v127]),
   (1, [w.v145, w.v146, w.v3 + 40, w.v137, w.v138, w.v139, w.v140]),
   (1, [w.v158, w.v159, w.v3 + 44, w.v150, w.v151, w.v152, w.v153]),
   (1, [w.v171, w.v172, w.v3 + 48, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v184, w.v185, w.v3 + 52, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v197, w.v198, w.v3 + 56, w.v189, w.v190, w.v191, w.v192]),
   (1, [w.v210, w.v211, w.v3 + 60, w.v202, w.v203, w.v204, w.v205])]

/-- New memory states the `Secp256k1DoubleAssign` row receives, with their multiplicities. -/
def Secp256k1DoubleAssign_writes (w : Chips.Secp256k1DoubleAssign.Secp256k1DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v206, w.v207, w.v208, w.v209])]

/-- The syscall message the `Secp256r1AddAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256r1AddAssign_call (w : Chips.Secp256r1AddAssign.Secp256r1AddAssign.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256R1_ADD, w.v3, w.v4])

/-- Previous memory states the `Secp256r1AddAssign` row sends, with their multiplicities. -/
def Secp256r1AddAssign_reads (w : Chips.Secp256r1AddAssign.Secp256r1AddAssign.W) :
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

/-- New memory states the `Secp256r1AddAssign` row receives, with their multiplicities. -/
def Secp256r1AddAssign_writes (w : Chips.Secp256r1AddAssign.Secp256r1AddAssign.W) :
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

/-- The syscall message the `Secp256r1DoubleAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256r1DoubleAssign_call (w : Chips.Secp256r1DoubleAssign.Secp256r1DoubleAssign.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256R1_DOUBLE, w.v3, 0])

/-- Previous memory states the `Secp256r1DoubleAssign` row sends, with their multiplicities. -/
def Secp256r1DoubleAssign_reads (w : Chips.Secp256r1DoubleAssign.Secp256r1DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v15, w.v16, w.v3, w.v7, w.v8, w.v9, w.v10]),
   (1, [w.v28, w.v29, w.v3 + 4, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v41, w.v42, w.v3 + 8, w.v33, w.v34, w.v35, w.v36]),
   (1, [w.v54, w.v55, w.v3 + 12, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v67, w.v68, w.v3 + 16, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v80, w.v81, w.v3 + 20, w.v72, w.v73, w.v74, w.v75]),
   (1, [w.v93, w.v94, w.v3 + 24, w.v85, w.v86, w.v87, w.v88]),
   (1, [w.v106, w.v107, w.v3 + 28, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v119, w.v120, w.v3 + 32, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v132, w.v133, w.v3 + 36, w.v124, w.v125, w.v126, w.v127]),
   (1, [w.v145, w.v146, w.v3 + 40, w.v137, w.v138, w.v139, w.v140]),
   (1, [w.v158, w.v159, w.v3 + 44, w.v150, w.v151, w.v152, w.v153]),
   (1, [w.v171, w.v172, w.v3 + 48, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v184, w.v185, w.v3 + 52, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v197, w.v198, w.v3 + 56, w.v189, w.v190, w.v191, w.v192]),
   (1, [w.v210, w.v211, w.v3 + 60, w.v202, w.v203, w.v204, w.v205])]

/-- New memory states the `Secp256r1DoubleAssign` row receives, with their multiplicities. -/
def Secp256r1DoubleAssign_writes (w : Chips.Secp256r1DoubleAssign.Secp256r1DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v206, w.v207, w.v208, w.v209])]

/-- The syscall message the `Bn254AddAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254AddAssign_call (w : Chips.Bn254AddAssign.Bn254AddAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BN254_ADD, w.v3, w.v4])

/-- Previous memory states the `Bn254AddAssign` row sends, with their multiplicities. -/
def Bn254AddAssign_reads (w : Chips.Bn254AddAssign.Bn254AddAssign.W) :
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

/-- New memory states the `Bn254AddAssign` row receives, with their multiplicities. -/
def Bn254AddAssign_writes (w : Chips.Bn254AddAssign.Bn254AddAssign.W) :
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

/-- The syscall message the `Bn254DoubleAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bn254DoubleAssign_call (w : Chips.Bn254DoubleAssign.Bn254DoubleAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BN254_DOUBLE, w.v3, 0])

/-- Previous memory states the `Bn254DoubleAssign` row sends, with their multiplicities. -/
def Bn254DoubleAssign_reads (w : Chips.Bn254DoubleAssign.Bn254DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v15, w.v16, w.v3, w.v7, w.v8, w.v9, w.v10]),
   (1, [w.v28, w.v29, w.v3 + 4, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v41, w.v42, w.v3 + 8, w.v33, w.v34, w.v35, w.v36]),
   (1, [w.v54, w.v55, w.v3 + 12, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v67, w.v68, w.v3 + 16, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v80, w.v81, w.v3 + 20, w.v72, w.v73, w.v74, w.v75]),
   (1, [w.v93, w.v94, w.v3 + 24, w.v85, w.v86, w.v87, w.v88]),
   (1, [w.v106, w.v107, w.v3 + 28, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v119, w.v120, w.v3 + 32, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v132, w.v133, w.v3 + 36, w.v124, w.v125, w.v126, w.v127]),
   (1, [w.v145, w.v146, w.v3 + 40, w.v137, w.v138, w.v139, w.v140]),
   (1, [w.v158, w.v159, w.v3 + 44, w.v150, w.v151, w.v152, w.v153]),
   (1, [w.v171, w.v172, w.v3 + 48, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v184, w.v185, w.v3 + 52, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v197, w.v198, w.v3 + 56, w.v189, w.v190, w.v191, w.v192]),
   (1, [w.v210, w.v211, w.v3 + 60, w.v202, w.v203, w.v204, w.v205])]

/-- New memory states the `Bn254DoubleAssign` row receives, with their multiplicities. -/
def Bn254DoubleAssign_writes (w : Chips.Bn254DoubleAssign.Bn254DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v206, w.v207, w.v208, w.v209])]

/-- The syscall message the `Bls12381AddAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381AddAssign_call (w : Chips.Bls12381AddAssign.Bls12381AddAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BLS12381_ADD, w.v3, w.v4])

/-- Previous memory states the `Bls12381AddAssign` row sends, with their multiplicities. -/
def Bls12381AddAssign_reads (w : Chips.Bls12381AddAssign.Bls12381AddAssign.W) :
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

/-- New memory states the `Bls12381AddAssign` row receives, with their multiplicities. -/
def Bls12381AddAssign_writes (w : Chips.Bls12381AddAssign.Bls12381AddAssign.W) :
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

/-- The syscall message the `Bls12381DoubleAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381DoubleAssign_call (w : Chips.Bls12381DoubleAssign.Bls12381DoubleAssign.W) : F × List F :=
  (1, [w.v1, w.v2, BLS12381_DOUBLE, w.v3, 0])

/-- Previous memory states the `Bls12381DoubleAssign` row sends, with their multiplicities. -/
def Bls12381DoubleAssign_reads (w : Chips.Bls12381DoubleAssign.Bls12381DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v15, w.v16, w.v3, w.v7, w.v8, w.v9, w.v10]),
   (1, [w.v28, w.v29, w.v3 + 4, w.v20, w.v21, w.v22, w.v23]),
   (1, [w.v41, w.v42, w.v3 + 8, w.v33, w.v34, w.v35, w.v36]),
   (1, [w.v54, w.v55, w.v3 + 12, w.v46, w.v47, w.v48, w.v49]),
   (1, [w.v67, w.v68, w.v3 + 16, w.v59, w.v60, w.v61, w.v62]),
   (1, [w.v80, w.v81, w.v3 + 20, w.v72, w.v73, w.v74, w.v75]),
   (1, [w.v93, w.v94, w.v3 + 24, w.v85, w.v86, w.v87, w.v88]),
   (1, [w.v106, w.v107, w.v3 + 28, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v119, w.v120, w.v3 + 32, w.v111, w.v112, w.v113, w.v114]),
   (1, [w.v132, w.v133, w.v3 + 36, w.v124, w.v125, w.v126, w.v127]),
   (1, [w.v145, w.v146, w.v3 + 40, w.v137, w.v138, w.v139, w.v140]),
   (1, [w.v158, w.v159, w.v3 + 44, w.v150, w.v151, w.v152, w.v153]),
   (1, [w.v171, w.v172, w.v3 + 48, w.v163, w.v164, w.v165, w.v166]),
   (1, [w.v184, w.v185, w.v3 + 52, w.v176, w.v177, w.v178, w.v179]),
   (1, [w.v197, w.v198, w.v3 + 56, w.v189, w.v190, w.v191, w.v192]),
   (1, [w.v210, w.v211, w.v3 + 60, w.v202, w.v203, w.v204, w.v205]),
   (1, [w.v223, w.v224, w.v3 + 64, w.v215, w.v216, w.v217, w.v218]),
   (1, [w.v236, w.v237, w.v3 + 68, w.v228, w.v229, w.v230, w.v231]),
   (1, [w.v249, w.v250, w.v3 + 72, w.v241, w.v242, w.v243, w.v244]),
   (1, [w.v262, w.v263, w.v3 + 76, w.v254, w.v255, w.v256, w.v257]),
   (1, [w.v275, w.v276, w.v3 + 80, w.v267, w.v268, w.v269, w.v270]),
   (1, [w.v288, w.v289, w.v3 + 84, w.v280, w.v281, w.v282, w.v283]),
   (1, [w.v301, w.v302, w.v3 + 88, w.v293, w.v294, w.v295, w.v296]),
   (1, [w.v314, w.v315, w.v3 + 92, w.v306, w.v307, w.v308, w.v309])]

/-- New memory states the `Bls12381DoubleAssign` row receives, with their multiplicities. -/
def Bls12381DoubleAssign_writes (w : Chips.Bls12381DoubleAssign.Bls12381DoubleAssign.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3, w.v11, w.v12, w.v13, w.v14]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v24, w.v25, w.v26, w.v27]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v37, w.v38, w.v39, w.v40]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v50, w.v51, w.v52, w.v53]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v63, w.v64, w.v65, w.v66]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v76, w.v77, w.v78, w.v79]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v102, w.v103, w.v104, w.v105]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v115, w.v116, w.v117, w.v118]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v128, w.v129, w.v130, w.v131]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v141, w.v142, w.v143, w.v144]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v154, w.v155, w.v156, w.v157]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v167, w.v168, w.v169, w.v170]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v180, w.v181, w.v182, w.v183]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v193, w.v194, w.v195, w.v196]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v206, w.v207, w.v208, w.v209]),
   (1, [w.v1, w.v2, w.v3 + 64, w.v219, w.v220, w.v221, w.v222]),
   (1, [w.v1, w.v2, w.v3 + 68, w.v232, w.v233, w.v234, w.v235]),
   (1, [w.v1, w.v2, w.v3 + 72, w.v245, w.v246, w.v247, w.v248]),
   (1, [w.v1, w.v2, w.v3 + 76, w.v258, w.v259, w.v260, w.v261]),
   (1, [w.v1, w.v2, w.v3 + 80, w.v271, w.v272, w.v273, w.v274]),
   (1, [w.v1, w.v2, w.v3 + 84, w.v284, w.v285, w.v286, w.v287]),
   (1, [w.v1, w.v2, w.v3 + 88, w.v297, w.v298, w.v299, w.v300]),
   (1, [w.v1, w.v2, w.v3 + 92, w.v310, w.v311, w.v312, w.v313])]

/-- The syscall message the `Secp256k1Decompress` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256k1Decompress_call (w : Chips.Secp256k1Decompress.Secp256k1Decompress.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256K1_DECOMPRESS, w.v3, w.v7])

/-- Previous memory states the `Secp256k1Decompress` row sends, with their multiplicities. -/
def Secp256k1Decompress_reads (w : Chips.Secp256k1Decompress.Secp256k1Decompress.W) :
    List (F × List F) :=
  [(1, [w.v12, w.v13, w.v3 + 32, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v21, w.v22, w.v3 + 36, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v30, w.v31, w.v3 + 40, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v39, w.v40, w.v3 + 44, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v48, w.v49, w.v3 + 48, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v57, w.v58, w.v3 + 52, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v66, w.v67, w.v3 + 56, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v75, w.v76, w.v3 + 60, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v88, w.v89, w.v3, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v101, w.v102, w.v3 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v114, w.v115, w.v3 + 8, w.v106, w.v107, w.v108, w.v109]),
   (1, [w.v127, w.v128, w.v3 + 12, w.v119, w.v120, w.v121, w.v122]),
   (1, [w.v140, w.v141, w.v3 + 16, w.v132, w.v133, w.v134, w.v135]),
   (1, [w.v153, w.v154, w.v3 + 20, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v166, w.v167, w.v3 + 24, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v179, w.v180, w.v3 + 28, w.v171, w.v172, w.v173, w.v174])]

/-- New memory states the `Secp256k1Decompress` row receives, with their multiplicities. -/
def Secp256k1Decompress_writes (w : Chips.Secp256k1Decompress.Secp256k1Decompress.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3 + 32, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v1, w.v2, w.v3, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v97, w.v98, w.v99, w.v100]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v110, w.v111, w.v112, w.v113]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v123, w.v124, w.v125, w.v126]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v162, w.v163, w.v164, w.v165]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v175, w.v176, w.v177, w.v178])]

/-- The syscall message the `Bls12381Decompress` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Bls12381Decompress_call (w : Chips.Bls12381Decompress.Bls12381Decompress.W) : F × List F :=
  (1, [w.v1, w.v2, BLS12381_DECOMPRESS, w.v3, w.v7])

/-- Previous memory states the `Bls12381Decompress` row sends, with their multiplicities. -/
def Bls12381Decompress_reads (w : Chips.Bls12381Decompress.Bls12381Decompress.W) :
    List (F × List F) :=
  [(1, [w.v12, w.v13, w.v3 + 48, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v21, w.v22, w.v3 + 52, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v30, w.v31, w.v3 + 56, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v39, w.v40, w.v3 + 60, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v48, w.v49, w.v3 + 64, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v57, w.v58, w.v3 + 68, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v66, w.v67, w.v3 + 72, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v75, w.v76, w.v3 + 76, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v84, w.v85, w.v3 + 80, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v93, w.v94, w.v3 + 84, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v102, w.v103, w.v3 + 88, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v111, w.v112, w.v3 + 92, w.v107, w.v108, w.v109, w.v110]),
   (1, [w.v124, w.v125, w.v3, w.v116, w.v117, w.v118, w.v119]),
   (1, [w.v137, w.v138, w.v3 + 4, w.v129, w.v130, w.v131, w.v132]),
   (1, [w.v150, w.v151, w.v3 + 8, w.v142, w.v143, w.v144, w.v145]),
   (1, [w.v163, w.v164, w.v3 + 12, w.v155, w.v156, w.v157, w.v158]),
   (1, [w.v176, w.v177, w.v3 + 16, w.v168, w.v169, w.v170, w.v171]),
   (1, [w.v189, w.v190, w.v3 + 20, w.v181, w.v182, w.v183, w.v184]),
   (1, [w.v202, w.v203, w.v3 + 24, w.v194, w.v195, w.v196, w.v197]),
   (1, [w.v215, w.v216, w.v3 + 28, w.v207, w.v208, w.v209, w.v210]),
   (1, [w.v228, w.v229, w.v3 + 32, w.v220, w.v221, w.v222, w.v223]),
   (1, [w.v241, w.v242, w.v3 + 36, w.v233, w.v234, w.v235, w.v236]),
   (1, [w.v254, w.v255, w.v3 + 40, w.v246, w.v247, w.v248, w.v249]),
   (1, [w.v267, w.v268, w.v3 + 44, w.v259, w.v260, w.v261, w.v262])]

/-- New memory states the `Bls12381Decompress` row receives, with their multiplicities. -/
def Bls12381Decompress_writes (w : Chips.Bls12381Decompress.Bls12381Decompress.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3 + 48, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v1, w.v2, w.v3 + 64, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2, w.v3 + 68, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v1, w.v2, w.v3 + 72, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v1, w.v2, w.v3 + 76, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v1, w.v2, w.v3 + 80, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v1, w.v2, w.v3 + 84, w.v89, w.v90, w.v91, w.v92]),
   (1, [w.v1, w.v2, w.v3 + 88, w.v98, w.v99, w.v100, w.v101]),
   (1, [w.v1, w.v2, w.v3 + 92, w.v107, w.v108, w.v109, w.v110]),
   (1, [w.v1, w.v2, w.v3, w.v120, w.v121, w.v122, w.v123]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v133, w.v134, w.v135, w.v136]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v146, w.v147, w.v148, w.v149]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v159, w.v160, w.v161, w.v162]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v172, w.v173, w.v174, w.v175]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v185, w.v186, w.v187, w.v188]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v198, w.v199, w.v200, w.v201]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v211, w.v212, w.v213, w.v214]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v224, w.v225, w.v226, w.v227]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v237, w.v238, w.v239, w.v240]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v250, w.v251, w.v252, w.v253]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v263, w.v264, w.v265, w.v266])]

/-- The syscall message the `Secp256r1Decompress` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def Secp256r1Decompress_call (w : Chips.Secp256r1Decompress.Secp256r1Decompress.W) : F × List F :=
  (1, [w.v1, w.v2, SECP256R1_DECOMPRESS, w.v3, w.v7])

/-- Previous memory states the `Secp256r1Decompress` row sends, with their multiplicities. -/
def Secp256r1Decompress_reads (w : Chips.Secp256r1Decompress.Secp256r1Decompress.W) :
    List (F × List F) :=
  [(1, [w.v12, w.v13, w.v3 + 32, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v21, w.v22, w.v3 + 36, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v30, w.v31, w.v3 + 40, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v39, w.v40, w.v3 + 44, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v48, w.v49, w.v3 + 48, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v57, w.v58, w.v3 + 52, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v66, w.v67, w.v3 + 56, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v75, w.v76, w.v3 + 60, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v88, w.v89, w.v3, w.v80, w.v81, w.v82, w.v83]),
   (1, [w.v101, w.v102, w.v3 + 4, w.v93, w.v94, w.v95, w.v96]),
   (1, [w.v114, w.v115, w.v3 + 8, w.v106, w.v107, w.v108, w.v109]),
   (1, [w.v127, w.v128, w.v3 + 12, w.v119, w.v120, w.v121, w.v122]),
   (1, [w.v140, w.v141, w.v3 + 16, w.v132, w.v133, w.v134, w.v135]),
   (1, [w.v153, w.v154, w.v3 + 20, w.v145, w.v146, w.v147, w.v148]),
   (1, [w.v166, w.v167, w.v3 + 24, w.v158, w.v159, w.v160, w.v161]),
   (1, [w.v179, w.v180, w.v3 + 28, w.v171, w.v172, w.v173, w.v174])]

/-- New memory states the `Secp256r1Decompress` row receives, with their multiplicities. -/
def Secp256r1Decompress_writes (w : Chips.Secp256r1Decompress.Secp256r1Decompress.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3 + 32, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v17, w.v18, w.v19, w.v20]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v26, w.v27, w.v28, w.v29]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v35, w.v36, w.v37, w.v38]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v44, w.v45, w.v46, w.v47]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v53, w.v54, w.v55, w.v56]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v62, w.v63, w.v64, w.v65]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v71, w.v72, w.v73, w.v74]),
   (1, [w.v1, w.v2, w.v3, w.v84, w.v85, w.v86, w.v87]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v97, w.v98, w.v99, w.v100]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v110, w.v111, w.v112, w.v113]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v123, w.v124, w.v125, w.v126]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v136, w.v137, w.v138, w.v139]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v149, w.v150, w.v151, w.v152]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v162, w.v163, w.v164, w.v165]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v175, w.v176, w.v177, w.v178])]

end ZirenDet.Bridge.Precompile
