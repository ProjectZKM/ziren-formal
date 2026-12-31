-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace zkm_recursion_circuit.machine

variable {F : Type} [Field F]

def accumulate (acc weight : F) : List F → F
  | [] => acc
  | b :: bs => accumulate (acc + b * weight) (weight * 2) bs

def digits (n : Nat) (x : F) (bs : List F) : Prop :=
  bs.length = n ∧ (∀ b ∈ bs, b * (b - 1) = 0) ∧ accumulate 0 1 bs = x

def slackChecks (x : F) : Prop := ∃ bs, digits 21 x bs

def shardChecks (x : F) : Prop := ∃ bs, digits 31 x bs ∧
  (∀ b ∈ bs.take 24, b * (bs.drop 24).reverse.prod = 0) ∧
  (∀ b ∈ bs.drop 16, b = 0)

end zkm_recursion_circuit.machine
