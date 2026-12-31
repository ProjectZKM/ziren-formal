-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Skip
public import Projects.Ziren.ZkmRecursionCircuit.Model.Leaves

@[expose] public section

namespace zkm_recursion_circuit.skip
open Spec.Ziren.Logup zkm_recursion_circuit.logup

variable {E : Type} [Field E]

def square4 (z : E) : E :=
  let a := z * z
  let b := a * a
  let c := b * b
  c * c

def lagrange (ω z : E) (j : Nat) : E :=
  (square4 z - 1) * (ω ^ j * (16 : E)⁻¹) / (z - ω ^ j)

def table (ω z : E) := (List.range 16).map (lagrange ω z)

def suffix : List E → List E
  | [] => []
  | w :: ws =>
    let s := suffix ws
    (w + s.headD 0) :: s

def select (f : Nat → E) : List E → Nat → E
  | [] => f
  | b :: bs => select (fun i => f (2*i) + b * (f (2*i+1) - f (2*i))) bs

def skipGeq (ws hs xs lo : List E) : E :=
  let ρ := select (fun i => (suffix ws)[i]?.getD 0) lo.reverse 0
  fullGeq hs xs - (1 - ρ) * eqEval hs xs

def sharp (ws xs : List E) : E :=
  ((List.range 16).zip ws).foldl (fun a (j, w) =>
    a + xs.zipIdx.foldl (fun p (x, i) => p * if j.testBit i then x else 1 - x) 1 * w) 0

end zkm_recursion_circuit.skip
