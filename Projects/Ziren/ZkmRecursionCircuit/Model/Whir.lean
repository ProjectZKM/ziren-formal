-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Model.Table

@[expose] public section

namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir zkm_recursion_circuit.logup
variable {E : Type} [Field E]

def batch (x : E) : E → E → List E → E
  | _, acc, [] => acc
  | coeff, acc, v :: vs => batch x (coeff * x) (acc + coeff * v) vs

def foldMessages (y : E) : E → List (Message E) → Prop
  | claim, [] => claim = y
  | claim, m :: ms =>
    m.a + m.a + m.b + m.c = claim ∧
    foldMessages y (m.a + m.b*m.challenge + m.c*m.challenge*m.challenge) ms

def monoExpand (ws : List E) (x : E) := ws ++ ws.map (· * x)

def monoEval (vs p : List E) :=
  (vs.zip (p.foldl monoExpand [1])).foldl (fun a (v,w) => a + v*w) 0

def termValue (n final : Nat) (fr poly : List E) (t : Term E) : E :=
  let k := t.vars - final
  let pairs := (t.point.take k).zip ((fr.drop (n - t.vars)).take k)
  let tail := t.point.drop k
  match t.kind with
  | .lagrange =>
    let eq := pairs.foldl (fun a (x,y) => a * (x*y + (1-x)*(1-y))) 1
    t.coeff * eq * evaluate poly tail
  | .monomial =>
    let prod := pairs.foldl (fun a (x,y) => a * (1-y+y*x)) 1
    t.coeff * prod * monoEval poly tail

def terminalCheck (n final : Nat) (fr poly : List E) (terms : List (Term E)) (claim : E) :=
  terms.foldl (fun a t => a + termValue n final fr poly t) 0 = claim

end zkm_recursion_circuit.whir
