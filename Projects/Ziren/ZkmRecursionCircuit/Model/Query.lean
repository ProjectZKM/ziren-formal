-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Query
public import Projects.Ziren.ZkmRecursionCircuit.Model.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Generated.KeyPaths

@[expose] public section

namespace zkm_recursion_circuit.whir
open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_circuit.machine zkm_recursion_circuit.logup

def bindLeaf (H : HashWords Base) (C : CompressPair Base) (bits : List Bool)
    (path : List (Digest Base)) (words : List Base) (root : Digest Base) : Prop :=
  path.length = bits.length ∧
  ∀ i, (bits.zip path).foldl (selectChain C) (H words) i = root i

variable {E : Type} [Field E]

def expLoop : E → E → List Bool → E
  | z, _, [] => z
  | z, g, b :: bs => expLoop (z * ((if b then 1 else 0) * (g - 1) + 1)) (g*g) bs

def repeated : E → Nat → List E
  | _, 0 => []
  | x, n+1 => x :: repeated (x*x) n

def virtualLeaf (x : E) (width : Nat) (rows : List (List E)) : List E :=
  (List.range width).map fun i => batch x 1 0 (rows.map fun r => r[i]?.getD 0)

def checkFinal (g : E) (bits : List Bool) (n : Nat) (leaf challenges poly : List E) : Prop :=
  evaluate leaf challenges = monoEval poly (repeated (expLoop 1 g bits) n)

open Spec.Ziren.Whir

def verifyLeaf (h : Hashing E) (src : Source) (last : Bool) (width : Nat) (q : Query E) : Prop :=
  match src with
  | .initial roots counts =>
    counts.length = roots.length ∧ q.leaves.length = roots.length ∧
    ∀ t ∈ (roots.zip counts).zip q.leaves,
      t.2.rows.length = t.1.2 ∧ (last = false → ∀ r ∈ t.2.rows, r.length = width) ∧
      bindLeaf h.H h.C q.bits t.2.path t.2.rows.flatten t.1.1
  | .folded root =>
    match q.leaves with
    | [leaf] => leaf.values.length = width ∧
        bindLeaf h.H h.C q.bits leaf.path (leaf.values.flatMap h.limbs) root
    | _ => False

def foldQuery (h : Hashing E) (src : Source) (x : E) (challenges : List E) (q : Query E) :=
  let leaf := match src with
    | .initial .. =>
      virtualLeaf x (2^challenges.length) ((q.leaves.flatMap Leaf.rows).map (List.map h.cast))
    | .folded _ => q.leaves.flatMap Leaf.values
  evaluate leaf challenges

/-- Consume one contiguous group per query, including zero-stripe inputs. -/
def groupLeaves (k : Nat) : List (List Bool) → List (Leaf E) → List (Query E)
  | [], _ => []
  | b :: bs, ls => ⟨b, ls.take k⟩ :: groupLeaves k bs (ls.drop k)

def verifyQueries (h : Hashing E) (src : Source) (x : E) (g : Base) (n : Nat)
    (rs : List E) (poly : Option (List E)) (raw : Openings E)
    (out : List (E × List E)) : Prop :=
  let groups := groupLeaves src.stride raw.indices raw.leaves
  raw.leaves.length = raw.indices.length * src.stride ∧
  (∀ q ∈ groups, verifyLeaf h src poly.isSome (2^rs.length) q) ∧
  out = groups.map (fun q =>
    (foldQuery h src x rs q, repeated (h.cast (expLoop 1 g q.bits)) n)) ∧
  match poly with
  | none => True
  | some p => ∀ z ∈ out, z.1 = monoEval p z.2

end zkm_recursion_circuit.whir
