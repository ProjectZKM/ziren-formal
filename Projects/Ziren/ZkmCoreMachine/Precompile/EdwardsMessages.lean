-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.EdAddAssign
import ZirenDet.Chips.EdDecompress

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- `SyscallCode::ED_ADD.lookup_id()`. -/
def ED_ADD : F := 65543

/-- `SyscallCode::ED_DECOMPRESS.syscall_id()`. -/
def ED_DECOMPRESS : F := 8

/-- The syscall message the `EdAddAssign` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def EdAddAssign_call (w : Chips.EdAddAssign.EdAddAssign.W) : F × List F :=
  (1, [w.v1, w.v2, ED_ADD, w.v3, w.v4])

/-- Previous memory states the `EdAddAssign` row sends, with their multiplicities. -/
def EdAddAssign_reads (w : Chips.EdAddAssign.EdAddAssign.W) :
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

/-- New memory states the `EdAddAssign` row receives, with their multiplicities. -/
def EdAddAssign_writes (w : Chips.EdAddAssign.EdAddAssign.W) :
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

/-- The syscall message the `EdDecompress` row receives, with its multiplicity:
`[shard, clk, id, a0, a1]`. -/
def EdDecompress_call (w : Chips.EdDecompress.EdDecompress.W) : F × List F :=
  (1, [w.v1, w.v2, ED_DECOMPRESS, w.v3, w.v7])

/-- Previous memory states the `EdDecompress` row sends, with their multiplicities. -/
def EdDecompress_reads (w : Chips.EdDecompress.EdDecompress.W) :
    List (F × List F) :=
  [(1, [w.v16, w.v17, w.v3, w.v8, w.v9, w.v10, w.v11]),
   (1, [w.v29, w.v30, w.v3 + 4, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v42, w.v43, w.v3 + 8, w.v34, w.v35, w.v36, w.v37]),
   (1, [w.v55, w.v56, w.v3 + 12, w.v47, w.v48, w.v49, w.v50]),
   (1, [w.v68, w.v69, w.v3 + 16, w.v60, w.v61, w.v62, w.v63]),
   (1, [w.v81, w.v82, w.v3 + 20, w.v73, w.v74, w.v75, w.v76]),
   (1, [w.v94, w.v95, w.v3 + 24, w.v86, w.v87, w.v88, w.v89]),
   (1, [w.v107, w.v108, w.v3 + 28, w.v99, w.v100, w.v101, w.v102]),
   (1, [w.v116, w.v117, w.v3 + 32, w.v112, w.v113, w.v114, w.v115]),
   (1, [w.v125, w.v126, w.v3 + 36, w.v121, w.v122, w.v123, w.v124]),
   (1, [w.v134, w.v135, w.v3 + 40, w.v130, w.v131, w.v132, w.v133]),
   (1, [w.v143, w.v144, w.v3 + 44, w.v139, w.v140, w.v141, w.v142]),
   (1, [w.v152, w.v153, w.v3 + 48, w.v148, w.v149, w.v150, w.v151]),
   (1, [w.v161, w.v162, w.v3 + 52, w.v157, w.v158, w.v159, w.v160]),
   (1, [w.v170, w.v171, w.v3 + 56, w.v166, w.v167, w.v168, w.v169]),
   (1, [w.v179, w.v180, w.v3 + 60, w.v175, w.v176, w.v177, w.v178])]

/-- New memory states the `EdDecompress` row receives, with their multiplicities. -/
def EdDecompress_writes (w : Chips.EdDecompress.EdDecompress.W) :
    List (F × List F) :=
  [(1, [w.v1, w.v2, w.v3, w.v12, w.v13, w.v14, w.v15]),
   (1, [w.v1, w.v2, w.v3 + 4, w.v25, w.v26, w.v27, w.v28]),
   (1, [w.v1, w.v2, w.v3 + 8, w.v38, w.v39, w.v40, w.v41]),
   (1, [w.v1, w.v2, w.v3 + 12, w.v51, w.v52, w.v53, w.v54]),
   (1, [w.v1, w.v2, w.v3 + 16, w.v64, w.v65, w.v66, w.v67]),
   (1, [w.v1, w.v2, w.v3 + 20, w.v77, w.v78, w.v79, w.v80]),
   (1, [w.v1, w.v2, w.v3 + 24, w.v90, w.v91, w.v92, w.v93]),
   (1, [w.v1, w.v2, w.v3 + 28, w.v103, w.v104, w.v105, w.v106]),
   (1, [w.v1, w.v2, w.v3 + 32, w.v112, w.v113, w.v114, w.v115]),
   (1, [w.v1, w.v2, w.v3 + 36, w.v121, w.v122, w.v123, w.v124]),
   (1, [w.v1, w.v2, w.v3 + 40, w.v130, w.v131, w.v132, w.v133]),
   (1, [w.v1, w.v2, w.v3 + 44, w.v139, w.v140, w.v141, w.v142]),
   (1, [w.v1, w.v2, w.v3 + 48, w.v148, w.v149, w.v150, w.v151]),
   (1, [w.v1, w.v2, w.v3 + 52, w.v157, w.v158, w.v159, w.v160]),
   (1, [w.v1, w.v2, w.v3 + 56, w.v166, w.v167, w.v168, w.v169]),
   (1, [w.v1, w.v2, w.v3 + 60, w.v175, w.v176, w.v177, w.v178])]

end ZirenDet.Bridge.Precompile
