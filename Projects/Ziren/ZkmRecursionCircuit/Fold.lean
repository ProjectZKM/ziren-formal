module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Compose
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Shrink

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren

variable {F : Type} [Field F]

def reduceRow (H : HashWords F) (r : Row F) : Row F :=
  withDigest r (callerDigest H .reduce r)

/-- The structural driver for a nonempty ordered fold. All per-child tests
and register updates are arguments supplied by the extracted IR. -/
def runFold (summary : Row F → Summary F)
    (init : Digest F → Digest F → Digest F → Summary F → Prop)
    (test : Digest F → Digest F → Digest F → Summary F → Summary F → Prop)
    (start : Digest F → F → Summary F → Summary F)
    (step : Digest F → F → Summary F → Summary F → Summary F)
    (H : HashWords F) (k : Digest F) (flag : F)
    (out : Summary F) : List (Row F) → Prop
  | [] => False
  | p :: ps =>
    init k (H (reduceWords p)) (stored p) (summary p) ∧
    foldRest (fun a q => test k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => step k flag a (summary q)) out (start k flag (summary p)) ps

end zkm_recursion_circuit.machine
