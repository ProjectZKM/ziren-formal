-- Generated from the pinned Ziren AIR by Syscall/check.py.
import ZirenDet.Chips.SyscallInstrs

namespace ZirenDet.Syscall
open ZirenDet

/-- The witness of a real row of the `SyscallInstrs` chip. -/
abbrev Row := Chips.SyscallInstrs.SyscallInstrs.W

/-- Instruction sent on the Program bus. -/
def fetch (w : Row) : List F :=
  [w.v26, 30, w.v3, w.v4, 0, 0, 0, w.v5, 0, 0, 0, w.v6, 0, 0]

/-- State received by the row. -/
def stateReceive (w : Row) : List F :=
  [w.v0, w.v1 + w.v2 * 65536, w.v26, w.v29]

/-- State sent by the row. -/
def stateSend (w : Row) : List F :=
  [w.v0, 5 + w.v1 + w.v2 * 65536 + w.v28, w.v27, 4 + w.v27]

/-- Memory tuples consumed by the row, with their multiplicities. -/
def memorySends (w : Row) : List (F × List F) :=
  [(1, [w.v0, w.v20, w.v4, w.v16, w.v17, w.v18, w.v19]),
   (1, [w.v0, w.v25, w.v5, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v0, w.v15, w.v3, w.v7, w.v8, w.v9, w.v10])]

/-- Memory tuples produced by the row, with their multiplicities. -/
def memoryReceives (w : Row) : List (F × List F) :=
  [(1, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v16, w.v17, w.v18, w.v19]),
   (1, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v5, w.v21, w.v22, w.v23, w.v24]),
   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v11, w.v12, w.v13, w.v14])]

/-- The tuple sent on the Syscall bus, with its multiplicity. -/
def syscallSend (w : Row) : F × List F :=
  (w.v9 + w.v31, [w.v0, w.v1 + w.v2 * 65536, w.v7 + w.v8 * 256, w.v16 + w.v17 * 256, w.v18 + w.v19
    * 256, w.v21 + w.v22 * 256, w.v23 + w.v24 * 256, w.v31])

/-- The tuple sent on the SyscallResult bus, with its multiplicity. -/
def resultSend (w : Row) : F × List F :=
  (w.v31, [w.v0, w.v1 + w.v2 * 65536, w.v35 + w.v36 * 256, w.v37 + w.v38 * 256, w.v16 + w.v17 *
    256, w.v18 + w.v19 * 256, w.v21 + w.v22 * 256, w.v23 + w.v24 * 256])

/-! Positions in the public values of a shard. -/

/-- The four byte positions of each word of the committed value digest. -/
def committedValueDigest : List (List ℕ) :=
  [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15], [16, 17, 18, 19], [20, 21, 22,
    23], [24, 25, 26, 27], [28, 29, 30, 31]]

/-- The positions of the deferred proofs digest. -/
def deferredProofsDigest : List ℕ := [32, 33, 34, 35, 36, 37, 38, 39]

def startPc : ℕ := 40

def nextPc : ℕ := 41

def exitCode : ℕ := 42

def shard : ℕ := 43

def executionShard : ℕ := 44

def initialTimestamp : ℕ := 173

def lastTimestamp : ℕ := 174

def startNextPc : ℕ := 175

def nextNextPc : ℕ := 176

/-- The public values that the constraints of the row mention are those of `pv`. -/
def Reads (pv : ℕ → F) (w : Row) : Prop :=
  pv 0 = w.v152 ∧ pv 1 = w.v153 ∧ pv 2 = w.v154 ∧ pv 3 = w.v155 ∧ pv 4 = w.v156 ∧ pv 5 = w.v157 ∧
    pv 6 = w.v158 ∧ pv 7 = w.v159 ∧ pv 8 = w.v160 ∧ pv 9 = w.v161 ∧ pv 10 = w.v162 ∧ pv 11 =
    w.v163 ∧ pv 12 = w.v164 ∧ pv 13 = w.v165 ∧ pv 14 = w.v166 ∧ pv 15 = w.v167 ∧ pv 16 = w.v168 ∧
    pv 17 = w.v169 ∧ pv 18 = w.v170 ∧ pv 19 = w.v171 ∧ pv 20 = w.v172 ∧ pv 21 = w.v173 ∧ pv 22 =
    w.v174 ∧ pv 23 = w.v175 ∧ pv 24 = w.v176 ∧ pv 25 = w.v177 ∧ pv 26 = w.v178 ∧ pv 27 = w.v179 ∧
    pv 28 = w.v180 ∧ pv 29 = w.v181 ∧ pv 30 = w.v182 ∧ pv 31 = w.v183 ∧ pv 32 = w.v184 ∧ pv 33 =
    w.v185 ∧ pv 34 = w.v186 ∧ pv 35 = w.v187 ∧ pv 36 = w.v188 ∧ pv 37 = w.v189 ∧ pv 38 = w.v190 ∧
    pv 39 = w.v191 ∧ pv 42 = w.v194

/-- The State tuple that `eval_public_values` sends for the shard. -/
def initial (pv : ℕ → F) : List F := [pv 44, pv 173, pv 40, pv 175]

/-- The State tuple that `eval_public_values` receives for the shard. -/
def final (pv : ℕ → F) : List F := [pv 44, pv 174, pv 41, pv 176]

end ZirenDet.Syscall
