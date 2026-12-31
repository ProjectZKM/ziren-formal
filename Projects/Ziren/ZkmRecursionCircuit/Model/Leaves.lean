-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Leaves
public import Projects.Ziren.ZkmRecursionCircuit.Model.Table

@[expose] public section

namespace zkm_recursion_circuit.logup
open Spec.Ziren.Logup

variable {E : Type} [Field E]

def fullGeq (degree point : List E) : E :=
  (degree.reverse.zip point.reverse).foldl
    (fun acc (h, x) => ((1 - x) * (1 - h) + x * h) * acc + x * (1 - h)) 1

def adjust (point : List E) (r : Lookup E) : E × E :=
  let a := fullGeq r.degree point
  let n := r.num - r.padNum * a
  (if r.send then n else -n, r.den + (1 - r.padDen) * a)

def resize (n : Nat) (xs : List E) (pad : E) :=
  xs.take n ++ List.replicate (n - xs.length) pad

def checkLeaves (k height : Nat) (s : State E) (row : List E) (es : List (Lookup E)) : Prop :=
  let p := s.point.take k
  let trace := s.point.drop k
  let ext := 0 :: trace.reverse
  let pairs := es.map (adjust ext)
  s.point.length = k + height ∧ trace.length = height ∧ row.length = trace.length ∧
  (∀ pair ∈ row.zip trace, pair.1 = pair.2) ∧
  (∀ e ∈ es, e.degree.length = ext.length) ∧
  s.num = evaluate (resize (2 ^ p.length) (pairs.map Prod.fst) 0) p ∧
  s.den = evaluate (resize (2 ^ p.length) (pairs.map Prod.snd) 1) p

def verifyOrdinary (k height : Nat) (t : Table E) (g : E) (rs : List (Layer E))
    (row : List E) (es : List (Lookup E)) : Prop :=
  rs.length + 1 = height ∧ t.globalChallenge = false ∧ t.digest = 0 ∧ t.flags = es.map Lookup.isGlobal ∧
  ∃ out, runTable k t g rs out ∧ checkLeaves k height out row es

end zkm_recursion_circuit.logup
