module

public import Projects.Ziren.ZkmRecursionCore.Generated.Lookups
public import Projects.Ziren.ZkmRecursionCore.Model.LogUp

@[expose] public section

/-! The emitted fraction of a lookup, selected by its shape, and the lookups of the recursion
chips as the rows of the machine model state them. -/
namespace zkm_recursion_core.fraction
open Spec.Ziren.Machine zkm_recursion_core.lookups

variable {K : Type} [Field K]

/-- The fraction that the recursive verifier computes: the terms of the shape, with the table
it builds from the seeds. -/
def Lookup.recursive (α : K) (seeds : List K) (x : Lookup K) : K × K :=
  match shapes.lookup x.shape with
  | some t => let β := entry seeds (tables.getD seeds.length ([], []))
      (x.emitted α β t.1, x.emitted α β t.2)
  | none => (0, 0)

/-- The fraction that the native verifier computes. -/
def Lookup.native (α : K) (seeds : List K) (x : Lookup K) : K × K :=
  (x.numerator, x.denominator α seeds)

/-- The sent and the received accesses of a recursion chip over any field. -/
def sendsOver : ChipName → (Nat → K) → (Nat → K) → List (Access K)
  | .baseAlu => chips.BaseAlu.sends
  | .extAlu => chips.ExtAlu.sends
  | .select => chips.Select.sends
  | .memoryConst => chips.MemoryConst.sends
  | .memoryVar => chips.MemoryVar.sends
  | .ext2Felt => chips.Ext2Felt.sends
  | .prefixSumChecks => chips.PrefixSumChecks.sends
  | .publicValues => chips.PublicValues.sends
  | .poseidon2Wide => chips.Poseidon2Wide.sends

def receivesOver : ChipName → (Nat → K) → (Nat → K) → List (Access K)
  | .baseAlu => chips.BaseAlu.receives
  | .extAlu => chips.ExtAlu.receives
  | .select => chips.Select.receives
  | .memoryConst => chips.MemoryConst.receives
  | .memoryVar => chips.MemoryVar.receives
  | .ext2Felt => chips.Ext2Felt.receives
  | .prefixSumChecks => chips.PrefixSumChecks.receives
  | .publicValues => chips.PublicValues.receives
  | .poseidon2Wide => chips.Poseidon2Wide.receives

/-- Slots of a memory message, as in `zkm_recursion_core.slots`. -/
def message (x : Access K) : Nat → K
  | 0 => 1
  | 1 => x.addr
  | i + 2 => if h : i < 5 then x.val ⟨i, h⟩ else 0

end zkm_recursion_core.fraction
