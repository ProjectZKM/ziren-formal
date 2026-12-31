-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Bounds

@[expose] public section

namespace zkm_recursion_circuit.jagged
open zkm_recursion_circuit.machine

variable {F : Type} [Field F]

def cube (n : Nat) (x : F) : Prop :=
  ∃ bs : List F, digits (n + 1) x bs ∧
    let low := accumulate 0 1 (bs.take n)
    (x - low) * low = 0

def step (a b : F) : Prop :=
  let d := a - b
  d * (d - 1) = 0

def adjacent : List F → Prop
  | a :: b :: xs => step a b ∧ adjacent (b :: xs)
  | _ => True

def splitPadding (xs : List F) : Prop :=
  adjacent xs ∧ match xs with
    | a :: _ :: c :: rest => step a ((c :: rest).getLastD c)
    | _ => True

end zkm_recursion_circuit.jagged
