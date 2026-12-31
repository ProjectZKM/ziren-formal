-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Area
public import Projects.Ziren.ZkmRecursionCircuit.Model.Heights

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged

def scan (a : Base) : List Base → List Base → Base → Prop
  | [], [], out => a = out
  | x :: xs, p :: ps, out => a = p ∧ scan (a + x) xs ps out
  | _, _, _ => False

def checkAreas (n : Nat) (committed : Nat) (a : Base) : List Layout → Base → Prop
  | [], last => a = last
  | r :: rs, last =>
    let next := committed + r.stripes * 2^n
    ∃ out, scan a r.heights r.offsets out ∧ out = (next : Base) ∧ checkAreas n next out rs last

def decodeEnd (bs : List Base) : Base :=
  bs.foldl (fun a x => x + 2 * a) 0

end zkm_recursion_circuit.jagged
