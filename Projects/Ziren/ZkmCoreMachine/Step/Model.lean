import Projects.Ziren.ZkmCoreMachine.Lookup.Interactions
import Projects.Ziren.ZkmCoreMachine.Alu.Word

/-! The Program table of a MIPS program, and the machine state that an instruction row receives,
reads and sends. The table is a reviewed transcription of `generate_preprocessed_trace`
(`crates/core/machine/src/program/mod.rs`, lines 63 to 88) and `InstructionCols::populate`
(`crates/core/machine/src/instruction.rs`, lines 37 to 46) at the pinned revision. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.Alu (Encodes)

/-- The four byte limbs of a 32-bit operand, least significant first. -/
def limbs (n : ℕ) : List F :=
  [((n % 256 : ℕ) : F), ((n / 256 % 256 : ℕ) : F), ((n / 65536 % 256 : ℕ) : F),
    ((n / 16777216 % 256 : ℕ) : F)]

def flag (b : Bool) : F := if b then 1 else 0

/-- The Program tuple of the instruction `i` at address `pc`: the address, the opcode, the first
operand, the limbs of the other two, the register-zero flag and the two immediate flags. -/
def encode (pc : ℕ) (i : Isa.Internal) : List F :=
  [(pc : F), (i.opcode : F), (i.opA : F)] ++ limbs i.opB ++ limbs i.opC ++
    [flag (i.opA == 0), flag i.immB, flag i.immC]

/-- A padding row of the preprocessed trace. -/
def padding : List F := List.replicate 14 0

/-- `T` holds Program tuples of `p`. Each tuple is a padding row or encodes some instruction at
the address of a word of `p`, and that instruction is the executor form of the word whenever the
ISA model decodes the word. -/
def Table (p : Isa.Program) (T : List (List F)) : Prop :=
  ∀ m ∈ T, m = padding ∨ ∃ k w j, p.words[k]? = some w ∧ m = encode (p.code.toNat + 4 * k) j ∧
    ∀ i, Isa.decode w = some i → j = Isa.toInternal i

/-- Program lookup. With balanced counts, a tuple that a row sends is one that the Program chip
receives, and the chip receives table rows only. -/
theorem program_lookup {T sent received : List (List F)} (rows : ∀ m ∈ received, m ∈ T)
    (balanced : Ziren.Lookup.Balanced sent received) {m : List F} (h : m ∈ sent) : m ∈ T :=
  rows m ((Ziren.Lookup.exact_budget balanced).mem_iff.mp h)

/-- The register with the executor index `n`. LO is 32 and HI is 33. -/
def register (s : Isa.State) (n : ℕ) : Isa.W :=
  if h : n < 32 then s.reg ⟨n, h⟩ else if n = 32 then s.lo else if n = 33 then s.hi else 0

/-- An active Memory tuple of a register carries the value that the register has in `s`. -/
def Holds (s : Isa.State) (m : F × List F) : Prop :=
  m.1 = 1 → ∀ sh t a : F, ∀ v : List F, m.2 = sh :: t :: a :: v →
    ∀ n : ℕ, n < 34 → a = (n : F) → Encodes v (register s n)

/-- A State tuple carries the two program counters of `s`. -/
def At (s : Isa.State) (m : List F) : Prop :=
  ∃ sh t pc next : F, m = [sh, t, pc, next] ∧ pc.val = s.pc.toNat ∧ next.val = s.nextPc.toNat

/-- The premises on the program, its table and the two states around one row. The program fits
below the field modulus, the ISA model steps from `s` to `s'`, the program counter of `s` is
not zero and the address after its delay slot is a canonical field element. -/
structure Context (p : Isa.Program) (T : List (List F)) (s s' : Isa.State) : Prop where
  table : Table p T
  small : p.code.toNat + 4 * p.words.length ≤ 2130706433
  step : Isa.step p s = some s'
  start : s.pc ≠ 0
  room : s.nextPc.toNat + 4 < 2130706433

/-- The register accesses of a row that reads `rs` and `rt` and writes `rd`. The row returns
both operands unchanged and leaves in `rd` the value that the register has in `s'`. -/
def Accesses (s' : Isa.State) (rd rs rt : ℕ) (sends receives : List (F × List F)) : Prop :=
  ∃ sh tb tc ta tb' tc' ta' : F, ∃ b c old a : List F,
    sends = [(1, sh :: tb :: (rs : F) :: b), (1, sh :: tc :: (rt : F) :: c),
      (1, sh :: ta :: (rd : F) :: old)] ∧
    receives = [(1, sh :: tb' :: (rs : F) :: b), (1, sh :: tc' :: (rt : F) :: c),
      (1, sh :: ta' :: (rd : F) :: a)] ∧
    Encodes a (register s' rd)

/-- One row performs the step from `s` to `s'` of a register-form instruction with the executor
opcode `op`. The word at `s.pc` decodes to an instruction with that opcode, the row reads and
writes the registers that the instruction names, it sends the program counters of `s'`, and
`s'` differs from `s` in the program counters and the destination register only. -/
def RegisterStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rd rs rt : Fin 32, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧ Isa.toInternal i = ⟨op, rd, rs, rt, false, false⟩ ∧
    Accesses s' rd rs rt sends receives ∧ (∀ n : ℕ, n < 34 → n ≠ rd.val → register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

/-- Write the register with the executor index `n`. -/
def write (s : Isa.State) (n : ℕ) (v : Isa.W) : Isa.State :=
  if h : n < 32 then s.setReg ⟨n, h⟩ v else if n = 32 then { s with lo := v }
  else if n = 33 then { s with hi := v } else s

/-- The register accesses of a row that reads `rs` and writes `rd`. -/
def ImmediateAccesses (s' : Isa.State) (rd rs : ℕ) (sends receives : List (F × List F)) : Prop :=
  ∃ sh tb ta tb' ta' : F, ∃ b old a : List F,
    sends = [(1, sh :: tb :: (rs : F) :: b), (1, sh :: ta :: (rd : F) :: old)] ∧
    receives = [(1, sh :: tb' :: (rs : F) :: b), (1, sh :: ta' :: (rd : F) :: a)] ∧
    Encodes a (register s' rd)

/-- One row performs the step from `s` to `s'` of an immediate-form instruction with the
executor opcode `op`. The registers are general registers, LO or HI. -/
def ImmediateStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rd rs imm : ℕ, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧ Isa.toInternal i = ⟨op, rd, rs, imm, false, true⟩ ∧
    rd < 34 ∧ rs < 34 ∧ ImmediateAccesses s' rd rs sends receives ∧
    (∀ n : ℕ, n < 34 → n ≠ rd → register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

end ZirenDet.Step
