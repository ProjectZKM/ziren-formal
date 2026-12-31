module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Shard
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Zerocheck

open Spec.Ziren Spec.Ziren.Shard zkm_recursion_circuit.shard
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F E W : Type} [Field E]

private theorem prep_eq (height : Nat) (cs : List (Zero.Chip E))
    (shape : ∀ c ∈ cs, Zero.Shape height c) :
    (cs.filter fun c => c.prepWidth > 0).map Zero.Chip.prep =
      (cs.map Zero.Chip.prep).filter fun xs => !xs.isEmpty := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forall_mem_cons] at shape
    have len := shape.1.2.1
    have test : decide (c.prepWidth > 0) = !c.prep.isEmpty := by
      rw [← len]; cases c.prep <;> simp
    rw [List.filter_cons, List.map_cons, List.filter_cons]
    simp only [test, ← ih shape.2]
    split <;> simp

public theorem columns_eq (points : List Nat) (height : Nat) (cs : List (Zero.Chip E))
    (shape : ∀ c ∈ cs, Zero.Shape height c) :
    openingClaims points cs = columns points cs := by
  unfold openingClaims columns
  rw [prep_eq height cs shape]
  split_ifs <;> simp_all

public theorem shard_eq (ω : E) (root : IsPrimitiveRoot ω 16) (rest : Interfaces F E W) :
    checkShard ω rest = Accepted ω rest := by
  funext c preludeWords
  apply propext
  unfold checkShard Accepted
  dsimp only
  rw [ordinary_iff, zero_iff ω root _ _ _ _ _ rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun zero => ?_
  rw [columns_eq _ _ _ zero.2.2.1]

end Proofs.Ziren.ZkmRecursionCircuit
