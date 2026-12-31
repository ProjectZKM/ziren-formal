module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Reduction

@[expose] public section

namespace Spec.Ziren.Jagged

abbrev OpenBatches (E : Type) := List (Digest Base) → List E → List (List E) → Prop

structure Stack (E : Type) where
  height : Nat
  batches : List (List E)
  samples : List E

variable {E : Type} [Field E]

def extension (s : Stack E) (p : List E) :=
  s.height + Nat.clog 2 s.batches.flatten.length - p.length

def Stacked (openBatches : OpenBatches E) (roots : List (Digest Base)) (s : Stack E)
    (p : List E) (value : E) : Prop :=
  let q := p ++ s.samples
  let batch := q.drop s.height
  let vs := s.batches.flatten
  let extra := s.samples.take (s.height - p.length)
  let padded := vs ++ List.replicate (2^batch.length - vs.length) 0
  s.samples.length = extension s p ∧
  Logup.multilinear padded batch = value * (extra.map (1 - ·)).prod ∧
  openBatches roots (q.take s.height) s.batches

end Spec.Ziren.Jagged
