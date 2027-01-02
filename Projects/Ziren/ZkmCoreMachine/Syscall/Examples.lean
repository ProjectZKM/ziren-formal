import Mathlib.Tactic.FinCases
import Projects.Ziren.ZkmCoreMachine.Syscall.Commit

/-! Tests. Four rows that satisfy the constraints of the chip, each with a state, a Program
table and public values for which the premises of the row theorems hold. They show that the
premises do not contradict each other for HALT, COMMIT, COMMIT_DEFERRED_PROOFS and a call with
the table byte set. A fifth test holds the seventeen SYSCALL rows of a shard that commits sixteen
zero words and halts, and shows the same for the premises of `halt_commits`. They say nothing
about any other row. -/

set_option maxRecDepth 100000

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step
open ZirenDet.Bridge.Alu (Encodes encodes_limbs)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)

/-- Register reads that return the code and the two arguments satisfy the register premise. -/
theorem holds_of {s : Isa.State} {w : Row} (e3 : w.v3 = ((2 : ℕ) : F))
    (e4 : w.v4 = ((4 : ℕ) : F)) (e5 : w.v5 = ((5 : ℕ) : F))
    (code : Encodes [w.v7, w.v8, w.v9, w.v10] (s.reg 2))
    (arg0 : Encodes [w.v16, w.v17, w.v18, w.v19] (s.reg 4))
    (arg1 : Encodes [w.v21, w.v22, w.v23, w.v24] (s.reg 5)) :
    ∀ m ∈ memorySends w, Holds s m := by
  intro m hm
  unfold memorySends at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals
    intro _ sh t a v eq n hn ha
    simp only [List.cons.injEq] at eq
    obtain ⟨-, -, rfl, rfl⟩ := eq
  · obtain rfl : n = 4 := natCast_inj (by omega) (by omega) (ha.symm.trans e4)
    rw [show register s 4 = s.reg 4 from register_fin s 4]
    exact arg0
  · obtain rfl : n = 5 := natCast_inj (by omega) (by omega) (ha.symm.trans e5)
    rw [show register s 5 = s.reg 5 from register_fin s 5]
    exact arg1
  · obtain rfl : n = 2 := natCast_inj (by omega) (by omega) (ha.symm.trans e3)
    rw [show register s 2 = s.reg 2 from register_fin s 2]
    exact code

/-- A table with one SYSCALL. -/
theorem single (pc : ℕ) : Table [encode pc form] :=
  fun _ member _ _ _ => ⟨pc, List.mem_singleton.mp member⟩

/-- A row of HALT with the exit code 7. -/
def haltRow : Row :=
  { v0 := 1, v1 := 8, v2 := 0, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 0, v8 := 0, v9 := 0, v10 :=
    0, v11 := 0, v12 := 0, v13 := 0, v14 := 0, v15 := 8, v16 := 7, v17 := 0, v18 := 0, v19 := 0, v20
    := 8, v21 := 0, v22 := 0, v23 := 0, v24 := 0, v25 := 8, v26 := 4194304, v27 := 0, v28 := 0, v29
    := 4194308, v30 := 1, v31 := 0, v32 := 0, v33 := 1, v34 := 0, v35 := 0, v36 := 0, v37 := 0, v38
    := 0, v39 := 1420470955, v40 := 0, v41 := 150925039, v42 := 0, v43 := 0, v44 := 1, v45 :=
    2055936000, v46 := 0, v47 := 133169152, v48 := 0, v49 := 1557054701, v50 := 0, v51 := 532676608,
    v52 := 0, v53 := 1847791056, v54 := 0, v55 := 237723445, v56 := 0, v57 := 1065353216, v58 := 0,
    v59 := 1104810743, v60 := 0, v61 := 1, v62 := 0, v63 := 0, v64 := 0, v65 := 0, v66 := 0, v67 :=
    0, v68 := 0, v69 := 0, v70 := 0, v71 := 0, v72 := 0, v73 := 1, v74 := 0, v154 := 0, v155 := 0,
    v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 :=
    0, v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173
    := 0, v174 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0,
    v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 :=
    0, v191 := 0, v192 := 0, v193 := 0, v196 := 7, v403 := 13, v404 := 4, v405 := 0, v406 := 0, v407
    := 0, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0,
    v416 := 0, v417 := 0, v418 := 0, v419 := 0, v420 := 0, v421 := 0, v422 := 8, v423 := 16, v424 :=
    0, v425 := 0, v426 := 0, v427 := 0 }

def haltState : Isa.State :=
  { pc := 4194304, nextPc := 4194308, hi := 0, lo := 0, mem := Isa.Mem.empty, trapped := false,
    gpr := fun r => if r = 2 then 0 else if r = 4 then 7 else if r = 5 then 0 else 0 }

def haltValues : ℕ → F := fun i =>
  if i = 42 then 7 else 0

/-- Test. The premises hold for a row of HALT. -/
theorem halt_example :
    Premises [encode 4194304 form] haltState haltRow ∧
      Reads haltValues haltRow := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun running => absurd (show Halts (haltState.reg 2) by decide) running, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

/-- A row of COMMIT that commits the word 3 of the digest. -/
def commitRow : Row :=
  { v0 := 1, v1 := 4464, v2 := 1, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 16, v8 := 0, v9 := 0,
    v10 := 0, v11 := 16, v12 := 0, v13 := 0, v14 := 0, v15 := 70000, v16 := 3, v17 := 0, v18 := 0,
    v19 := 0, v20 := 70000, v21 := 1, v22 := 2, v23 := 3, v24 := 4, v25 := 70000, v26 := 4194304,
    v27 := 4194308, v28 := 0, v29 := 4194308, v30 := 0, v31 := 0, v32 := 0, v33 := 1, v34 := 16, v35
    := 16, v36 := 0, v37 := 0, v38 := 0, v39 := 1147303464, v40 := 0, v41 := 1835831882, v42 := 0,
    v43 := 1997537281, v44 := 0, v45 := 990803677, v46 := 0, v47 := 0, v48 := 1, v49 := 1491494503,
    v50 := 0, v51 := 1242912086, v52 := 0, v53 := 1155316377, v54 := 0, v55 := 2064711101, v56 := 0,
    v57 := 456579950, v58 := 0, v59 := 968502924, v60 := 0, v61 := 1, v62 := 0, v63 := 0, v64 := 0,
    v65 := 1, v66 := 0, v67 := 0, v68 := 0, v69 := 0, v70 := 1, v71 := 0, v72 := 0, v73 := 0, v74 :=
    0, v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162
    := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 1, v167 := 2, v168 := 3, v169 := 4, v170 := 0,
    v171 := 0, v172 := 0, v173 := 0, v174 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 :=
    0, v180 := 0, v181 := 0, v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188
    := 0, v189 := 0, v190 := 0, v191 := 0, v192 := 0, v193 := 0, v196 := 0, v403 := 70005, v404 :=
    4194312, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0,
    v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0, v419 := 0, v420 := 0, v421 :=
    4, v422 := 70000, v423 := 3, v424 := 0, v425 := 0, v426 := 0, v427 := 0 }

def commitState : Isa.State :=
  { pc := 4194304, nextPc := 4194308, hi := 0, lo := 0, mem := Isa.Mem.empty, trapped := false,
    gpr := fun r => if r = 2 then 16 else if r = 4 then 3 else if r = 5 then 67305985 else 0 }

def commitValues : ℕ → F := fun i =>
  if i = 12 then 1 else if i = 13 then 2 else if i = 14 then 3 else if i = 15 then 4 else 0

/-- Test. The premises hold for a row of COMMIT. -/
theorem commit_example :
    Premises [encode 4194304 form] commitState commitRow ∧
      Reads commitValues commitRow := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun _ => by decide, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

/-- A row of COMMIT_DEFERRED_PROOFS that commits the element 5 of the digest. -/
def deferredRow : Row :=
  { v0 := 1, v1 := 13, v2 := 0, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 26, v8 := 0, v9 := 0, v10
    := 0, v11 := 26, v12 := 0, v13 := 0, v14 := 0, v15 := 13, v16 := 5, v17 := 0, v18 := 0, v19 :=
    0, v20 := 13, v21 := 21, v22 := 205, v23 := 91, v24 := 7, v25 := 13, v26 := 4194304, v27 :=
    4194308, v28 := 0, v29 := 4194308, v30 := 0, v31 := 0, v32 := 0, v33 := 1, v34 := 26, v35 := 26,
    v36 := 0, v37 := 0, v38 := 0, v39 := 1389591152, v40 := 0, v41 := 1364050380, v42 := 0, v43 :=
    573651732, v44 := 0, v45 := 604373365, v46 := 0, v47 := 639211930, v48 := 0, v49 := 0, v50 := 1,
    v51 := 1646454971, v52 := 0, v53 := 1655013834, v54 := 0, v55 := 404439647, v56 := 0, v57 :=
    621456043, v58 := 0, v59 := 2130706432, v60 := 0, v61 := 1, v62 := 0, v63 := 0, v64 := 0, v65 :=
    0, v66 := 0, v67 := 1, v68 := 0, v69 := 0, v70 := 1, v71 := 0, v72 := 0, v73 := 0, v74 := 1,
    v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 :=
    0, v163 := 0, v164 := 0, v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171
    := 0, v172 := 0, v173 := 0, v174 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0,
    v180 := 0, v181 := 0, v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 :=
    0, v189 := 0, v190 := 0, v191 := 123456789, v192 := 0, v193 := 0, v196 := 0, v403 := 18, v404 :=
    4194312, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0,
    v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0, v419 := 0, v420 := 0, v421 :=
    14, v422 := 13, v423 := 13, v424 := 0, v425 := 0, v426 := 0, v427 := 0 }

def deferredState : Isa.State :=
  { pc := 4194304, nextPc := 4194308, hi := 0, lo := 0, mem := Isa.Mem.empty, trapped := false,
    gpr := fun r => if r = 2 then 26 else if r = 4 then 5 else if r = 5 then 123456789 else 0 }

def deferredValues : ℕ → F := fun i =>
  if i = 37 then 123456789 else 0

/-- Test. The premises hold for a row of COMMIT_DEFERRED_PROOFS. -/
theorem deferred_example :
    Premises [encode 4194304 form] deferredState deferredRow ∧
      Reads deferredValues deferredRow := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun _ => by decide, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

/-- A row of the call `0x30010005`, which has the table byte set. -/
def tableRow : Row :=
  { v0 := 2, v1 := 13, v2 := 0, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 5, v8 := 0, v9 := 1, v10
    := 48, v11 := 5, v12 := 0, v13 := 1, v14 := 48, v15 := 13, v16 := 0, v17 := 16, v18 := 0, v19 :=
    0, v20 := 13, v21 := 0, v22 := 0, v23 := 0, v24 := 0, v25 := 13, v26 := 4194304, v27 := 4194308,
    v28 := 48, v29 := 4194308, v30 := 0, v31 := 0, v32 := 0, v33 := 1, v34 := 3145733, v35 := 5, v36
    := 0, v37 := 1, v38 := 48, v39 := 1065353217, v40 := 0, v41 := 788814722, v42 := 0, v43 :=
    1278423860, v44 := 0, v45 := 2080465772, v46 := 0, v47 := 968502924, v48 := 0, v49 :=
    1116084322, v50 := 0, v51 := 1, v52 := 0, v53 := 406278769, v54 := 0, v55 := 17980645, v56 := 0,
    v57 := 710235478, v58 := 0, v59 := 484251462, v60 := 0, v61 := 0, v62 := 0, v63 := 0, v64 := 0,
    v65 := 0, v66 := 0, v67 := 0, v68 := 0, v69 := 0, v70 := 0, v71 := 0, v72 := 0, v73 := 1, v74 :=
    1, v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162
    := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0,
    v171 := 0, v172 := 0, v173 := 0, v174 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 :=
    0, v180 := 0, v181 := 0, v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188
    := 0, v189 := 0, v190 := 0, v191 := 0, v192 := 0, v193 := 0, v196 := 0, v403 := 66, v404 :=
    4194312, v405 := 2, v406 := 13, v407 := 3145733, v408 := 4096, v409 := 0, v410 := 0, v411 := 0,
    v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0, v419 := 0, v420 :=
    0, v421 := 0, v422 := 13, v423 := 0, v424 := 0, v425 := 0, v426 := 0, v427 := 0 }

def tableState : Isa.State :=
  { pc := 4194304, nextPc := 4194308, hi := 0, lo := 0, mem := Isa.Mem.empty, trapped := false,
    gpr := fun r => if r = 2 then 805371909 else if r = 4 then 4096 else if r = 5 then 0 else 0 }

def tableValues : ℕ → F := fun _ => 0

/-- Test. The premises hold for a row of a call with the table byte set. -/
theorem table_example :
    Premises [encode 4194304 form] tableState tableRow ∧
      Reads tableValues tableRow := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun _ => by decide, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

/-- A digit of the one-hot index `i`. -/
def digit (i k : Fin 8) : F := if i = k then 1 else 0

/-- A COMMIT of the word `i` with the value zero that the chain counts. -/
def zeroCommit (i : Fin 8) : Row :=
  { v0 := 1, v1 := 4464, v2 := 1, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 16, v8 := 0, v9 := 0,
    v10 := 0, v11 := 16, v12 := 0, v13 := 0, v14 := 0, v15 := 70000, v16 := (i.val : ℕ), v17 := 0,
    v18 := 0, v19 := 0, v20 := 70000, v21 := 0, v22 := 0, v23 := 0, v24 := 0, v25 := 70000, v26 :=
    4194304, v27 := 4194308, v28 := 0, v29 := 4194308, v30 := 0, v31 := 0, v32 := 0, v33 := 1, v34
    := 16, v35 := 16, v36 := 0, v37 := 0, v38 := 0, v39 := 1147303464, v40 := 0, v41 := 1835831882,
    v42 := 0, v43 := 1997537281, v44 := 0, v45 := 990803677, v46 := 0, v47 := 0, v48 := 1, v49 :=
    1491494503, v50 := 0, v51 := 1242912086, v52 := 0, v53 := 1155316377, v54 := 0, v55 :=
    2064711101, v56 := 0, v57 := 456579950, v58 := 0, v59 := 968502924, v60 := 0, v61 := 1, v62 :=
    digit i 0, v63 := digit i 1, v64 := digit i 2, v65 := digit i 3, v66 := digit i 4, v67 := digit i 5, v68 :=
    digit i 6, v69 := digit i 7, v70 := 1, v71 := 0, v72 := 0, v73 := 0, v74 := 0, v154 := 0, v155 := 0,
    v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 :=
    0, v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173
    := 0, v174 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0,
    v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 :=
    0, v191 := 0, v192 := 0, v193 := 0, v196 := 0, v403 := 70005, v404 := 4194312, v405 := 0, v406
    := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0,
    v415 := 0, v416 := 0, v417 := 0, v418 := 0, v419 := 0, v420 := 0, v421 := (i.val + 1 : ℕ), v422
    := 70000, v423 := (i.val + 0 : ℕ), v424 := 0, v425 := 0, v426 := 0, v427 := 0 }

def zeroCommitState (i : Fin 8) : Isa.State :=
  { commitState with gpr := fun r => if r = 2 then 16 else if r = 4 then BitVec.ofNat 32 i.val
    else 0 }

/-- A COMMIT_DEFERRED_PROOFS of the element `i` with the value zero that the chain counts. -/
def zeroDeferred (i : Fin 8) : Row :=
  { v0 := 1, v1 := 13, v2 := 0, v3 := 2, v4 := 4, v5 := 5, v6 := 0, v7 := 26, v8 := 0, v9 := 0, v10
    := 0, v11 := 26, v12 := 0, v13 := 0, v14 := 0, v15 := 13, v16 := (i.val : ℕ), v17 := 0, v18 :=
    0, v19 := 0, v20 := 13, v21 := 0, v22 := 0, v23 := 0, v24 := 0, v25 := 13, v26 := 4194304, v27
    := 4194308, v28 := 0, v29 := 4194308, v30 := 0, v31 := 0, v32 := 0, v33 := 1, v34 := 26, v35 :=
    26, v36 := 0, v37 := 0, v38 := 0, v39 := 1389591152, v40 := 0, v41 := 1364050380, v42 := 0, v43
    := 573651732, v44 := 0, v45 := 604373365, v46 := 0, v47 := 639211930, v48 := 0, v49 := 0, v50 :=
    1, v51 := 1646454971, v52 := 0, v53 := 1655013834, v54 := 0, v55 := 404439647, v56 := 0, v57 :=
    621456043, v58 := 0, v59 := 2130706432, v60 := 0, v61 := 1, v62 := digit i 0, v63 := digit i 1, v64
    := digit i 2, v65 := digit i 3, v66 := digit i 4, v67 := digit i 5, v68 := digit i 6, v69 := digit i 7, v70
    := 1, v71 := 0, v72 := 0, v73 := 0, v74 := 1, v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158
    := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 0,
    v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0, v174 := 0, v175 :=
    0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0, v183 := 0, v184
    := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0, v191 := 0, v192 := 0,
    v193 := 0, v196 := 0, v403 := 18, v404 := 4194312, v405 := 0, v406 := 0, v407 := 0, v408 := 0,
    v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 :=
    0, v418 := 0, v419 := 0, v420 := 0, v421 := (i.val + 9 : ℕ), v422 := 13, v423 := (i.val + 8 :
    ℕ), v424 := 0, v425 := 0, v426 := 0, v427 := 0 }

def zeroDeferredState (i : Fin 8) : Isa.State :=
  { deferredState with gpr := fun r => if r = 2 then 26 else if r = 4 then BitVec.ofNat 32 i.val
    else 0 }

/-- A HALT with the exit code zero. -/
def zeroHalt : Row := { haltRow with v16 := 0, v196 := 0 }

def zeroHaltState : Isa.State := { haltState with gpr := fun _ => 0 }

theorem zero_commit (i : Fin 8) :
    Premises [encode 4194304 form] (zeroCommitState i) (zeroCommit i) ∧
      Reads (fun _ => 0) (zeroCommit i) := by
  fin_cases i <;>
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun _ => by decide, by decide⟩, ?_⟩
  all_goals first
    | (unfold Reads; decide)
    | (unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
       repeat' apply And.intro
       all_goals decide)

theorem zero_deferred (i : Fin 8) :
    Premises [encode 4194304 form] (zeroDeferredState i) (zeroDeferred i) ∧
      Reads (fun _ => 0) (zeroDeferred i) := by
  fin_cases i <;>
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun _ => by decide, by decide⟩, ?_⟩
  all_goals first
    | (unfold Reads; decide)
    | (unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
       repeat' apply And.intro
       all_goals decide)

theorem zero_halt : Premises [encode 4194304 form] zeroHaltState zeroHalt ∧
    Reads (fun _ => 0) zeroHalt := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun running => absurd (show Halts (zeroHaltState.reg 2) by decide) running, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

/-- Equal numbers of every tuple balance a short bus. -/
theorem balanced_of_perm {α : Type} [DecidableEq α] {a b : List α} (same : a.Perm b)
    (short : a.length < 2130706433) : Ziren.Lookup.Balanced a b := fun key => by
  have le : a.count key ≤ a.length := List.count_le_length
  rw [← same.count_eq key]
  exact ⟨rfl, by omega, by omega⟩

/-- The SYSCALL rows of a shard that commits every digest word and halts. -/
def zeroShard : List (Row × Isa.State) :=
  (List.finRange 8).map (fun i => (zeroCommit i, zeroCommitState i)) ++
    (List.finRange 8).map (fun i => (zeroDeferred i, zeroDeferredState i)) ++
    [(zeroHalt, zeroHaltState)]

/-- Test. The premises of `halt_digests` hold together for the seventeen rows. -/
theorem chain_example :
    (∀ c ∈ zeroShard, Premises [encode 4194304 form] c.2 c.1 ∧ Reads (fun _ => 0) c.1) ∧
      Ziren.Lookup.Balanced (chainOf chainSend zeroShard) (chainOf chainReceive zeroShard) ∧
      (zeroHalt, zeroHaltState) ∈ zeroShard ∧ Halts (zeroHaltState.reg 2) := by
  refine ⟨fun c hc => ?_, ?_, ?_, by decide⟩
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
        exact zero_commit i
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
        exact zero_deferred i
    · rw [List.mem_singleton.mp hc]
      exact zero_halt
  · exact balanced_of_perm (by decide +kernel) (by decide +kernel)
  · exact List.mem_append_right _ List.mem_cons_self

end ZirenDet.Syscall
