-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Sumcheck

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren

variable {E : Type} [Field E]

def horner (x : E) (cs : List E) : E :=
  cs.reverse.foldl (fun acc c => acc * x + c) 0

def endpoints (cs : List E) : E := cs.headD 0 + cs.sum

def replay (rev : Bool) (point : List E) (y : E) (acc : List E) (claim : E) :
    List (Round E) → Prop
  | [] => acc = point ∧ claim = y
  | r :: rs =>
    endpoints r.coeffs = claim ∧ replay rev point y
      (if rev then r.alpha :: acc else acc ++ [r.alpha]) (horner r.alpha r.coeffs) rs

def verifySumcheck (rev : Bool) (claim y : E) (point : List E) (rs : List (Round E)) : Prop :=
  rs ≠ [] ∧ rs.length = point.length ∧ replay rev point y [] claim rs

def stride (i : Nat) : List E → E
  | [] => 0
  | c :: cs => (if 16 ∣ i then c else 0) + stride (i+1) cs

def verifySkip (claim y : E) (point : List E) (s : Round E) (rs : List (Round E)) : Prop :=
  point.length > 4 ∧ rs.length + 1 = point.length - 4 + 1 ∧
  s.coeffs.length = 61 ∧ (∀ r ∈ rs, r.coeffs.length = 5) ∧
  stride 0 s.coeffs * 16 = claim ∧
  replay true point y (List.replicate 4 s.alpha) (horner s.alpha s.coeffs) rs

end zkm_recursion_circuit.machine
