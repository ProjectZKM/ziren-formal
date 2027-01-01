module

public import ToCompPoly.Fields.KoalaBear.Quintic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Instructions of the recursion machine as relations on addressed memory. -/
namespace Spec.Ziren.Machine

/-- The unit of recursion memory, five base field coordinates. -/
abbrev Block (K : Type) := Fin 5 → K

/-- A base field value occupies the first coordinate. -/
def single {K : Type} [Zero K] (x : K) : Block K := ![x, 0, 0, 0, 0]

/-- One entry of the memory argument. -/
structure Access (K : Type) where
  addr : K
  val : Block K
  mult : K

/-- `assert` is the division emitted by equality and inequality assertions. -/
inductive Arith where
  | add | sub | mul | div | assert
  deriving DecidableEq, Repr

inductive ChipName where
  | memoryConst | memoryVar | baseAlu | extAlu | poseidon2Wide | select | ext2Felt
  | prefixSumChecks | publicValues
  deriving DecidableEq, Repr

/-- One entry of a chip's preprocessed table. Operands are addresses. A
prefix-sum instruction expands to one `prefix` per bit, a hint to one `hint`
per output and the commitment to one `commit` per digest word. -/
inductive Op (K : Type) where
  | base (o : Arith) (out in1 in2 mult : K)
  | ext (o : Arith) (out in1 in2 mult : K)
  | select (bit out1 out2 in1 in2 mult1 mult2 : K)
  | write (addr : K) (val : Block K) (mult : K)
  | read (addr : K) (val : Block K) (mult : K)
  | hint (addr mult : K)
  | limbs (input : K) (out : Fin 5 → K × K)
  | prefix (x y acc next nextMult felt feltNext feltMult : K)
  | commit (i : Fin 8) (addr : K)
  | permute (input : Fin 16 → K) (out : Fin 16 → K × K)

abbrev Base := KoalaBear.Field

/-- The element of the extension by `X ^ 5 + X ^ 2 - 1` stored in a block. -/
noncomputable def element (b : Block Base) : KoalaBear.Ext5 := KoalaBear.ofQuinticCoeffs (List.ofFn b)

/-- The constraint on a result. A quotient is characterized by its product,
which leaves it free when both operands are zero. -/
def Arith.holds {E : Type} [Ring E] (o : Arith) (x y z : E) : Prop :=
  match o with
  | .add => z = x + y
  | .sub => z = x - y
  | .mul => z = x * y
  | .div | .assert => y * z = x

/-- A plain division whose result is never read is not constrained. -/
def Arith.live {K : Type} [Zero K] (o : Arith) (mult : K) : Prop := o = .div → mult ≠ 0

/-- The accesses `reads` and `writes` perform the instruction. The digest of
the public values is `pv` and `perm` is the permutation of the hash chip. -/
def Op.run (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (op : Op Base) (reads writes : List (Access Base)) : Prop :=
  match op with
  | .base o out in1 in2 mult => ∃ x y z : Base,
      reads = [⟨in1, single x, 1⟩, ⟨in2, single y, 1⟩] ∧ writes = [⟨out, single z, mult⟩] ∧
      (o.live mult → o.holds x y z)
  | .ext o out in1 in2 mult => ∃ x y z : Block Base,
      reads = [⟨in1, x, 1⟩, ⟨in2, y, 1⟩] ∧ writes = [⟨out, z, mult⟩] ∧
      (o.live mult → o.holds (element x) (element y) (element z))
  | .select bit out1 out2 in1 in2 mult1 mult2 => ∃ b x y : Base,
      reads = [⟨bit, single b, 1⟩, ⟨in1, single x, 1⟩, ⟨in2, single y, 1⟩] ∧
      writes = [⟨out1, single (b * y + (1 - b) * x), mult1⟩, ⟨out2, single (b * x + (1 - b) * y), mult2⟩] ∧
      (b = 0 ∨ b = 1)
  | .write addr val mult => reads = [] ∧ writes = [⟨addr, val, mult⟩]
  | .read addr val mult => reads = [⟨addr, val, mult⟩] ∧ writes = []
  | .hint addr mult => ∃ x : Block Base, reads = [] ∧ writes = [⟨addr, x, mult⟩]
  | .limbs input out => ∃ x : Block Base, reads = [⟨input, x, 1⟩] ∧
      writes = List.ofFn fun i => ⟨(out i).1, single (x i), (out i).2⟩
  | .prefix x y acc next nextMult felt feltNext feltMult =>
      ∃ (b f : Base) (c a a' : Block Base),
        reads = [⟨x, single b, 1⟩, ⟨y, c, 1⟩, ⟨acc, a, 1⟩, ⟨felt, single f, 1⟩] ∧
        writes = [⟨next, a', nextMult⟩, ⟨feltNext, single (b + 2 * f), feltMult⟩] ∧
        (b = 0 ∨ b = 1) ∧
        element a' = element a * (if b = 0 then 1 - element c else element c)
  | .commit i addr => reads = [⟨addr, single (pv i), 1⟩] ∧ writes = []
  | .permute input out => ∃ s : Fin 16 → Base,
      reads = List.ofFn (fun i => ⟨input i, single (s i), 1⟩) ∧
      writes = List.ofFn fun i => ⟨(out i).1, single (perm s i), (out i).2⟩

/-- The instruction holds on a memory. A read with multiplicity zero carries no
constraint. -/
def Op.holds (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (mem : Base → Block Base) (op : Op Base) : Prop :=
  ∃ reads writes, op.run perm pv reads writes ∧
    (∀ a ∈ reads, a.mult ≠ 0 → mem a.addr = a.val) ∧ ∀ a ∈ writes, mem a.addr = a.val

/-- Addresses written by an instruction. -/
def Op.outputs {K : Type} : Op K → List K
  | .base _ out _ _ _ | .ext _ out _ _ _ => [out]
  | .select _ out1 out2 _ _ _ _ => [out1, out2]
  | .write addr _ _ | .hint addr _ => [addr]
  | .read .. | .commit .. => []
  | .limbs _ out => List.ofFn fun i => (out i).1
  | .prefix _ _ _ next _ _ feltNext _ => [next, feltNext]
  | .permute _ out => List.ofFn fun i => (out i).1

/-- Number of reads counted by the memory argument. -/
def Op.demand : Op Base → Nat
  | .base .. | .ext .. => 2
  | .select .. => 3
  | .write .. | .hint .. => 0
  | .read _ _ mult => mult.val
  | .commit .. | .limbs .. => 1
  | .prefix .. => 4
  | .permute .. => 16

def Op.chip {K : Type} : Op K → ChipName
  | .base .. => .baseAlu
  | .ext .. => .extAlu
  | .select .. => .select
  | .write .. | .read .. => .memoryConst
  | .hint .. => .memoryVar
  | .limbs .. => .ext2Felt
  | .prefix .. => .prefixSumChecks
  | .commit .. => .publicValues
  | .permute .. => .poseidon2Wide

/-- Total multiplicity of an address and value. -/
def weight (xs : List (Access Base)) (k : Base × Block Base) : Base :=
  (xs.map fun x => if (x.addr, x.val) = k then x.mult else 0).sum

end Spec.Ziren.Machine
