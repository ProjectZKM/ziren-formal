-- Generated from the pinned WHIR proof reader, writer and host conversion by whir_stream.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stream

@[expose] public section
namespace zkm_recursion_circuit.whir.stream
open Spec.Ziren.Whir.Stream

def readOrder : List Slot := [.messages, .answers, .roots, .openings, .poly, .last, .folding, .finalWitness, .evaluations, .batchWitness]
def readLeafOrder : List LeafSlot := [.rows, .values, .path]
def writeOrder : List Slot := [.messages, .answers, .roots, .openings, .poly, .last, .folding, .finalWitness, .evaluations, .batchWitness]
def writeLeafOrder : List LeafSlot := [.rows, .values, .path]

def messageLength : Nat := 3
def messageEntries : Nat × Nat × Nat := (0, 1, 2)
def capLength : Nat := 1
def capEntry : Nat := 0
def baseRound : Nat := 0
def leastMatrices : Nat := 1

end zkm_recursion_circuit.whir.stream
