module

public import Projects.Ziren.ZkmRecursionCore.Generated.Chips
public import Projects.Ziren.ZkmRecursionCore.Generated.Hash
public import Projects.Ziren.ZkmRecursionCore.Generated.Encoding

@[expose] public section

/-! Rows of the recursion chips. Each definition selects a generated one. -/
namespace zkm_recursion_core
open Spec.Ziren.Machine

/-- Entries of a preprocessed row. -/
def capacity : ChipName → Nat
  | .baseAlu | .extAlu => 4
  | .memoryConst | .memoryVar => 2
  | _ => 1

/-- Preprocessed cells of one entry. -/
def cells : Op Base → List Base
  | .base o out in1 in2 mult => encoding.baseRow o out in1 in2 mult
  | .ext o out in1 in2 mult => encoding.extRow o out in1 in2 mult
  | .select bit out1 out2 in1 in2 m1 m2 => encoding.selectRow bit out1 out2 in1 in2 m1 m2
  | .write addr val mult => encoding.constRow true addr val mult
  | .read addr val mult => encoding.constRow false addr val mult
  | .hint addr mult => encoding.hintRow addr mult
  | .limbs input out => encoding.limbsRow input out
  | .prefix x y acc next nm felt fn fm => encoding.prefixRow x y acc next nm felt fn fm
  | .commit i addr => encoding.commitRow i addr
  | .permute input out => encoding.hashRow input out

def constraints : ChipName → (Nat → Base) → (Nat → Base) → (Nat → Base) → List Base
  | .baseAlu => chips.BaseAlu.constraints
  | .extAlu => chips.ExtAlu.constraints
  | .select => chips.Select.constraints
  | .memoryConst => chips.MemoryConst.constraints
  | .memoryVar => chips.MemoryVar.constraints
  | .ext2Felt => chips.Ext2Felt.constraints
  | .prefixSumChecks => chips.PrefixSumChecks.constraints
  | .publicValues => chips.PublicValues.constraints
  | .poseidon2Wide => chips.Poseidon2Wide.constraints

def sends : ChipName → (Nat → Base) → (Nat → Base) → List (Access Base)
  | .baseAlu => chips.BaseAlu.sends
  | .extAlu => chips.ExtAlu.sends
  | .select => chips.Select.sends
  | .memoryConst => chips.MemoryConst.sends
  | .memoryVar => chips.MemoryVar.sends
  | .ext2Felt => chips.Ext2Felt.sends
  | .prefixSumChecks => chips.PrefixSumChecks.sends
  | .publicValues => chips.PublicValues.sends
  | .poseidon2Wide => chips.Poseidon2Wide.sends

def receives : ChipName → (Nat → Base) → (Nat → Base) → List (Access Base)
  | .baseAlu => chips.BaseAlu.receives
  | .extAlu => chips.ExtAlu.receives
  | .select => chips.Select.receives
  | .memoryConst => chips.MemoryConst.receives
  | .memoryVar => chips.MemoryVar.receives
  | .ext2Felt => chips.Ext2Felt.receives
  | .prefixSumChecks => chips.PrefixSumChecks.receives
  | .publicValues => chips.PublicValues.receives
  | .poseidon2Wide => chips.Poseidon2Wide.receives

/-- One row. The preprocessed cells are fixed by its instructions and the main
columns are chosen by the prover. -/
structure Row where
  chip : ChipName
  ops : List (Op Base)
  main : Nat → Base

/-- Entries fill a row in order. The remaining cells are zero. -/
def Row.fixed (r : Row) : Nat → Base := fun i => (r.ops.flatMap cells).getD i 0

/-- The row belongs to its chip and satisfies every constraint. -/
structure Row.Valid (pv : Nat → Base) (r : Row) : Prop where
  own : ∀ op ∈ r.ops, op.chip = r.chip
  fits : r.ops.length ≤ capacity r.chip
  zero : ∀ x ∈ constraints r.chip r.fixed r.main pv, x = 0

/-- Net contribution to the memory argument. -/
def Row.net (r : Row) (k : Base × Block Base) : Base :=
  weight (sends r.chip r.fixed r.main) k - weight (receives r.chip r.fixed r.main) k

/-- The sums of all sent and received multiplicities agree for each address and value. -/
def Balanced (rows : List Row) : Prop := ∀ k, (rows.map fun r => r.net k).sum = 0

/-- Digest words of the public values. -/
def digest (pv : Nat → Base) : Fin 8 → Base := fun i => pv (encoding.digestSlot + i)

end zkm_recursion_core
