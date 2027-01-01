module

public import Projects.Ziren.ZkmRecursionCore.Model.Tables
public import Projects.Ziren.ZkmRecursionCore.Generated.Folded

@[expose] public section

/-!
Constraint folding of the zerocheck, by chip.

This is a reviewed hand model of the pinned sources and is not extracted. The
native verifier evaluates the constraints of a chip on its opened row with
[`eval_constraints_shard_host`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/constraint_folder.rs#L155-L183)
and on the zero row with
[`compute_padded_row_adjustment_shard_host`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/constraint_folder.rs#L188-L215).
Its [folder](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/constraint_folder.rs#L83-L86)
starts at zero and replaces the accumulator by its product with the folding
challenge plus the next constraint. The definitions below select the generated
constraints and the generated results of the recursive folder for each chip.
-/
namespace zkm_recursion_core
open Spec.Ziren.Machine

variable {K : Type} [Field K]

/-- The accumulator of the native folder after the constraints `cs`. -/
def fold (α : K) (cs : List K) : K := cs.foldl (fun acc c => acc * α + c) 0

/-- The constraints of a chip over any field. -/
def constraintsOver : ChipName → (Nat → K) → (Nat → K) → (Nat → K) → List K
  | .baseAlu => chips.BaseAlu.constraints
  | .extAlu => chips.ExtAlu.constraints
  | .select => chips.Select.constraints
  | .memoryConst => chips.MemoryConst.constraints
  | .memoryVar => chips.MemoryVar.constraints
  | .ext2Felt => chips.Ext2Felt.constraints
  | .prefixSumChecks => chips.PrefixSumChecks.constraints
  | .publicValues => chips.PublicValues.constraints
  | .poseidon2Wide => chips.Poseidon2Wide.constraints

/-- The value that the recursive verifier computes for the opened row. -/
def folded.air : ChipName → K → (Nat → K) → (Nat → K) → (Nat → K) → K
  | .baseAlu => folded.BaseAlu.air
  | .extAlu => folded.ExtAlu.air
  | .select => folded.Select.air
  | .memoryConst => folded.MemoryConst.air
  | .memoryVar => folded.MemoryVar.air
  | .ext2Felt => folded.Ext2Felt.air
  | .prefixSumChecks => folded.PrefixSumChecks.air
  | .publicValues => folded.PublicValues.air
  | .poseidon2Wide => folded.Poseidon2Wide.air

/-- The value that the recursive verifier computes for the zero row. -/
def folded.padding : ChipName → K → (Nat → K) → K
  | .baseAlu => folded.BaseAlu.padding
  | .extAlu => folded.ExtAlu.padding
  | .select => folded.Select.padding
  | .memoryConst => folded.MemoryConst.padding
  | .memoryVar => folded.MemoryVar.padding
  | .ext2Felt => folded.Ext2Felt.padding
  | .prefixSumChecks => folded.PrefixSumChecks.padding
  | .publicValues => folded.PublicValues.padding
  | .poseidon2Wide => folded.Poseidon2Wide.padding

/-- Preprocessed and main columns of a chip. -/
def folded.widths : ChipName → Nat × Nat
  | .baseAlu => (folded.BaseAlu.prepWidth, folded.BaseAlu.mainWidth)
  | .extAlu => (folded.ExtAlu.prepWidth, folded.ExtAlu.mainWidth)
  | .select => (folded.Select.prepWidth, folded.Select.mainWidth)
  | .memoryConst => (folded.MemoryConst.prepWidth, folded.MemoryConst.mainWidth)
  | .memoryVar => (folded.MemoryVar.prepWidth, folded.MemoryVar.mainWidth)
  | .ext2Felt => (folded.Ext2Felt.prepWidth, folded.Ext2Felt.mainWidth)
  | .prefixSumChecks => (folded.PrefixSumChecks.prepWidth, folded.PrefixSumChecks.mainWidth)
  | .publicValues => (folded.PublicValues.prepWidth, folded.PublicValues.mainWidth)
  | .poseidon2Wide => (folded.Poseidon2Wide.prepWidth, folded.Poseidon2Wide.mainWidth)

/-- The native evaluation of a chip on an opened row. -/
def nativeAir (c : ChipName) (α : K) (p m v : Nat → K) : K := fold α (constraintsOver c p m v)

/-- The native evaluation of a chip on the zero row. -/
def nativePadding (c : ChipName) (α : K) (v : Nat → K) : K :=
  fold α (constraintsOver c (fun _ => 0) (fun _ => 0) v)

end zkm_recursion_core
