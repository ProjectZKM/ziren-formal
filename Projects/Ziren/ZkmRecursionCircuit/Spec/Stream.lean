module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout

@[expose] public section
namespace Spec.Ziren.Whir.Stream
open Jagged

/-- One hinted word. Base and extension values occupy one word each. -/
inductive Word (E : Type) where
  | base (x : Base)
  | ext (x : E)

/-- The mirror proof shared by the host writer and the circuit reader. -/
structure Mirror (E : Type) where
  data : ProofData E
  evaluations : List (List E)

structure LeafShape where
  rows : List Nat
  values : Nat
  path : Nat

/-- Lengths only. The circuit is built from these, before the values are known. -/
structure Shape where
  messages : List Nat
  answers : List Nat
  roots : Nat
  openings : List (List LeafShape)
  poly : Nat
  last : Nat
  folding : Nat
  evaluations : List Nat

variable {E : Type}

def leafShape (l : Leaf E) : LeafShape := ⟨l.rows.map List.length, l.values.length, l.path.length⟩

def shape (m : Mirror E) : Shape where
  messages := m.data.messages.map List.length
  answers := m.data.ood.map List.length
  roots := m.data.roots.length
  openings := m.data.openings.map (List.map leafShape)
  poly := m.data.poly.length
  last := m.data.last.length
  folding := m.data.folding.length
  evaluations := m.evaluations.map List.length

/-- The loops of the reader and the writer, one per proof field. -/
inductive Slot where
  | messages | answers | roots | openings | poly | last | folding | finalWitness
  | evaluations | batchWitness

inductive LeafSlot where
  | rows | values | path

/-- A leaf of the host proof, with one opened row per committed matrix. -/
structure HostLeaf where
  matrices : List (List Base)
  path : List (Digest Base)

/-- The host proof before it is mirrored. Messages are coefficient vectors and
    each round commitment is a cap. -/
structure HostProof (E : Type) where
  messages : List (List (List E))
  answers : List (List E)
  caps : List (List (Digest Base))
  openings : List (List HostLeaf)
  poly : List E
  last : List (List E)
  folding : List Base
  finalWitness : Base
  evaluations : List (List E)
  batchWitness : Base

def triple (m : E × E × E) : List E := [m.1, m.2.1, m.2.2]

/-- Leaves of the first round keep their base rows. Later leaves hold extension
    values whose limbs, in order, are the concatenated host rows. -/
def LeafMirrors (limbs : E → List Base) (limit : Nat) (first : Bool) (h : HostLeaf) (l : Leaf E) :
    Prop :=
  l.path = h.path ∧
  if first then l.rows = h.matrices ∧ l.values = [] else
    l.rows = [] ∧ l.values.flatMap limbs = h.matrices.flatten ∧
    1 ≤ h.matrices.length ∧ h.matrices.length ≤ limit ∧ ∀ m ∈ h.matrices, m.length % 5 = 0

structure Mirrors (limbs : E → List Base) (limit : Nat) (h : HostProof E) (m : Mirror E) : Prop where
  messages : h.messages = m.data.messages.map (List.map triple)
  answers : m.data.ood = h.answers
  roots : h.caps = m.data.roots.map fun d => [d]
  count : h.openings.length = m.data.openings.length
  openings : ∀ i hs ls, h.openings[i]? = some hs → m.data.openings[i]? = some ls →
    List.Forall₂ (LeafMirrors limbs limit (i == 0)) hs ls
  poly : m.data.poly = h.poly
  last : h.last = m.data.last.map triple
  folding : m.data.folding = h.folding
  finalWitness : m.data.finalWitness = h.finalWitness
  evaluations : m.evaluations = h.evaluations
  batchWitness : m.data.batchWitness = h.batchWitness

end Spec.Ziren.Whir.Stream
