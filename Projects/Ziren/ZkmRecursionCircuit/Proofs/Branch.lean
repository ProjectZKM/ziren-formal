module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Skip
open Spec.Ziren.Jagged Spec.Ziren.Logup zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

public theorem transition_eq (m : Memory) (b : Symbol4) :
    transitions m b = transition m b := by
  revert m b
  decide

variable {E : Type} [Field E]

private theorem weights_four (xs : List E) :
    fourWeights xs = zkm_recursion_circuit.logup.weights xs := by
  simp only [fourWeights, mul_sub, mul_one, zkm_recursion_circuit.logup.weights]
  rfl

private theorem coeff_eq (p : Inputs E) (i : Nat) (x : E) (b : Symbol4) :
    (fourWeights (coordinates p i x))[b.val]?.getD 0 =
      basis (coordinates p i x) (vertex b) := by
  have idx : (vertices 4)[b.val]? = some (vertex b) := by revert b; decide
  have len : (coordinates p i x).length = 4 := rfl
  rw [weights_four, weights_eq, List.getElem?_map, len, idx]
  rfl

public theorem layer_eq (p : Inputs E) (i : Nat) (x : E) (s : Scores E) :
    layer p i x s = weighted p i x s := by
  funext m
  unfold layer weighted
  simp only [transition_eq, coeff_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases transition m b with
  | none => simp
  | some j => simp [ite_mul]

public theorem high_eq (p : Inputs E) : highLayers p = upper p := by
  simp only [highLayers, upper, layer_eq, List.foldl_reverse]
  rfl

private theorem order (p : Inputs E) :
    (branches p).map (fun s => s 0) = (List.range 16).map (path p) := by
  let f := fun ss i => List.flatMap (fun s => [weighted p i 0 s, weighted p i 1 s]) ss
  have g : forkLayer p = f := by funext ss i; simp only [forkLayer, f, layer_eq]
  rw [branches, g, high_eq]
  unfold f path
  generalize weighted p = w
  rfl

private theorem dot (ws : List E) (ss : List (Scores E)) (a : E) :
    (ss.zip ws).foldl (fun acc (s, w) => acc + w * s 0) a =
      a + (((ss.map fun s => s 0).zip ws).map fun (v,w) => w * v).sum := by
  induction ss generalizing a ws with
  | nil => simp
  | cons s ss ih =>
    cases ws with
    | nil => simp
    | cons w ws => simp [ih, add_assoc]

public theorem branch_eq (ω : E) (root : IsPrimitiveRoot ω 16) (p : Inputs E)
    (off : (p.row.headD 0)^16 ≠ 1) : branchEval ω p = evaluation ω p := by
  rw [branchEval, dot, order, zero_add, table_eq ω _ root (by rwa [square_eq]),
      Spec.Ziren.Skip.basisTable, List.zip_map', List.map_map]
  rfl

end Proofs.Ziren.ZkmRecursionCircuit
