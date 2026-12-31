module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Transcript

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir

def transcriptOrder : Order where
  initial := [.evaluations, .batchWork, .lambda, .discard]
  message := [.a, .b, .c, .work, .challenge]
  ood := [.point, .answer]
  layer := [.commitment, .samples, .queryWork, .queries, .rho]
  terminal := [.polynomial, .finalWork, .indices]

end zkm_recursion_circuit.whir
