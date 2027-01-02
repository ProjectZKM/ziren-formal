module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Table

open Spec.Ziren.Jagged zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

private theorem insert_eq (pre post : List E) (n : Nat) :
    insertZeros pre.length (pre ++ post) n = pre ++ List.replicate n 0 ++ post := by
  induction n generalizing post with
  | zero => simp [insertZeros]
  | succ n ih =>
    rw [insertZeros, List.take_left, List.drop_left, ih, List.replicate_succ']
    simp [List.append_assoc]

private theorem place_eq (pre : List E) (rs : List (Columns E)) :
    place pre.length rs (pre ++ rs.flatMap Columns.cells) = pre ++ entries rs := by
  induction rs generalizing pre with
  | nil => simp [place, entries]
  | cons r rs ih =>
    rw [place, List.flatMap_cons, ← List.append_assoc, ← List.length_append]
    dsimp only
    rw [ih, insert_eq]
    simp [entries, List.append_assoc]

public theorem columns_padded (rs : List (Columns E)) :
    place 0 rs (rs.flatMap Columns.cells) = entries rs := by
  simpa using place_eq [] rs

public theorem padded_size (vs : List E) :
    (padCube vs).length = 2 ^ Nat.clog 2 vs.length := by
  rw [padCube, List.length_append, List.length_replicate, Nat.add_sub_of_le]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

public theorem reduction_iff (links : Checks E) (row : List E) (rs : List (Columns E))
    (p : Reduction E) : verifyReduction links row rs p ↔ Equations links row rs p := by
  unfold verifyReduction Equations
  simp only [columns_padded, evaluate_eq, padCube, sumcheck_iff]
  rw [eq_comm (a := p.outer.claim), eq_comm (a := p.inner.value),
    eq_comm (a := p.outer.value), mul_comm p.expected p.inner.claim]

end Proofs.Ziren.ZkmRecursionCircuit
