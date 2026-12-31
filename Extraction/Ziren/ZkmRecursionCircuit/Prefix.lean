-- Generated from the two pinned jagged prefix paths by scripts/complete.py.
module

public import Extraction.Ziren.ZkmRecursionCircuit.Area
public import Spec.Ziren.Logup

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged

variable {E : Type} [Field E]

def chipProduct (a : E) (xs : List (E × E)) : E :=
  xs.foldl (fun acc (x, y) => acc * (1 - (x + y) + x * y + x * y)) a

def chipCheck (cast : Base →+* E) (bs : List Base) (p : List E) (value : E) (offset : Base) : Prop :=
  bs.length = p.length ∧ 2 ≤ bs.length ∧ bs.length % 2 = 0 ∧
  (∀ x ∈ bs, x * (x - 1) = 0) ∧
  chipProduct 1 ((bs.map cast).zip p) = value ∧
  decodeEnd (bs.take (bs.length / 2)) = offset

def ratios (xs : List E) (p : List E) : E :=
  ((xs.zip p).map fun (x, y) => (1 - y) / (y + y - 1) + x).prod

def scale (p : List E) : E := (p.map fun y => y + y - 1).prod

def aggregatePrefix (p : List E) (columns : List (E × List E)) : E :=
  (columns.map (fun (w, xs) => w * ratios xs p)).sum * scale p

end zkm_recursion_circuit.jagged
