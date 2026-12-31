-- Generated from the pinned WHIR verifier by whir_layout.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir

def finalLog (cfg : Config) (n : Nat) : Nat := n - (cfg.rounds.map RoundParams.fold).sum
def polyLength (final : Nat) : Nat := 1 <<< final
def startSamples : Nat := 0

def firstDomain (cfg : Config) (first : RoundParams) (n : Nat) : Nat := (n - first.fold) + cfg.startRate
def advance (folded : Nat) (c : RoundParams) : Nat := folded + c.fold
def remaining (n folded : Nat) : Nat := n - folded
def nextDomain (rem : Nat) (next c : RoundParams) : Nat := (rem - next.fold) + c.rate

def roundMessages (c : RoundParams) : Nat := c.fold
def roundSamples (c : RoundParams) : Nat := c.ood
def roundQueries (c : RoundParams) : Nat := c.queries
def lastQueries (cfg : Config) : Nat := cfg.finalQueries

def messageEntry (r : Nat) : Nat := r
def rootEntry (r : Nat) : Nat := r
def answerEntry (r : Nat) : Nat := r
def openingEntry (r : Nat) : Nat := r
def previousRoot (r : Nat) : Nat := r - 1
def finalOpening (rounds : Nat) : Nat := rounds - 1
def finalRoot (rounds : Nat) : Nat := rounds - 2

variable {E : Type}

def batchWork (cfg : Config) (p : ProofData E) : Work := ⟨cfg.batchPow, p.batchWitness⟩
def finalWork (cfg : Config) (p : ProofData E) : Work := ⟨cfg.finalPow, p.finalWitness⟩
def foldWidths (c : RoundParams) : List Nat := c.foldPow
def queryWidth (c : RoundParams) : Nat := c.queryPow

end zkm_recursion_circuit.whir
