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

def powStart : Nat := 0
def messageStep : Nat := 1
def queryStep : Nat := 1
def fallbackWidth : Nat := 0

end zkm_recursion_circuit.whir
