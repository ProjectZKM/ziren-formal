module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Binding

@[expose] public section

namespace Spec.Ziren.Whir
open Jagged

def index : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * index bs

def pathRoot (C : CompressPair Base) (bits : List Bool) (path : List (Digest Base))
    (leaf : Digest Base) :=
  (bits.zip path).reverse.foldr (parent C) leaf

def Authenticated (H : HashWords Base) (C : CompressPair Base) (bits : List Bool)
    (path : List (Digest Base)) (words : List Base) (root : Digest Base) : Prop :=
  path.length = bits.length ∧ pathRoot C bits path (H words) = root

variable {E : Type} [Field E]

def point (g : E) (bits : List Bool) (n : Nat) : List E :=
  (List.range n).map fun i => (g ^ index bits) ^ (2^i)

def virtual (x : E) (width : Nat) (rows : List (List E)) : List E :=
  (List.range width).map fun i => powers x 0 (rows.map fun r => r[i]?.getD 0)

def FinalQuery (g : E) (bits : List Bool) (n : Nat) (leaf challenges poly : List E) : Prop :=
  Logup.multilinear leaf challenges = expansion poly (point g bits n)

structure Hashing (E : Type) [Field E] where
  H : HashWords Base
  C : CompressPair Base
  cast : Base →+* E
  limbs : E → List Base

inductive Source where
  | initial (roots : List (Digest Base)) (counts : List Nat)
  | folded (root : Digest Base)

structure Leaf (E : Type) where
  rows : List (List Base)
  values : List E
  path : List (Digest Base)

structure Query (E : Type) where
  bits : List Bool
  leaves : List (Leaf E)

def Valid (h : Hashing E) (src : Source) (last : Bool) (width : Nat) (q : Query E) : Prop :=
  match src with
  | .initial roots counts =>
    roots.length = counts.length ∧ q.leaves.length = roots.length ∧
    ∀ t ∈ (roots.zip counts).zip q.leaves,
      t.2.rows.length = t.1.2 ∧ (last = false → ∀ r ∈ t.2.rows, r.length = width) ∧
      Authenticated h.H h.C q.bits t.2.path t.2.rows.flatten t.1.1
  | .folded root =>
    ∃ leaf, q.leaves = [leaf] ∧ leaf.values.length = width ∧
      Authenticated h.H h.C q.bits leaf.path (leaf.values.flatMap h.limbs) root

def values (h : Hashing E) (src : Source) (x : E) (width : Nat) (q : Query E) :=
  match src with
  | .initial .. => virtual x width ((q.leaves.flatMap Leaf.rows).map (List.map h.cast))
  | .folded _ => q.leaves.flatMap Leaf.values

def answer (h : Hashing E) (src : Source) (x : E) (challenges : List E) (q : Query E) :=
  Logup.multilinear (values h src x (2^challenges.length) q) challenges

/-- The opening buffer in the proof is flat, in sampled-index order. -/
structure Openings (E : Type) where
  indices : List (List Bool)
  leaves : List (Leaf E)

def Source.stride : Source → Nat
  | .initial roots _ => roots.length
  | .folded _ => 1

def Packed (src : Source) (raw : Openings E) (qs : List (Query E)) : Prop :=
  qs.map Query.bits = raw.indices ∧ qs.flatMap Query.leaves = raw.leaves ∧
  ∀ q ∈ qs, q.leaves.length = src.stride

/-- Each answer is paired with the point from the same sampled bits.
    Only the last round compares the answers with the revealed polynomial. -/
def Queries (h : Hashing E) (src : Source) (x : E) (g : Base) (n : Nat)
    (rs : List E) (poly : Option (List E)) (raw : Openings E)
    (out : List (E × List E)) : Prop :=
  ∃ qs, Packed src raw qs ∧
    (∀ q ∈ qs, Valid h src poly.isSome (2^rs.length) q) ∧
    out = qs.map (fun q => (answer h src x rs q, point (h.cast g) q.bits n)) ∧
    ∀ p, poly = some p → ∀ z ∈ out, z.1 = expansion p z.2

end Spec.Ziren.Whir
