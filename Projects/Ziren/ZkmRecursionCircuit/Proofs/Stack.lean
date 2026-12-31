module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Stack
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Table

open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit
variable {E : Type} [Field E]

private theorem batch_dim (m : Nat) : batchDim m = Nat.clog 2 m := by
  unfold batchDim
  split
  · symm
    apply Nat.eq_zero_of_le_zero
    rwa [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_zero]
  · rfl

omit [Field E] in
public theorem stack_size (s : Stack E) (p : List E) (len : s.samples.length = extension s p) :
    ((p ++ s.samples).take s.height).length = s.height ∧
    s.batches.flatten.length ≤ 2^((p ++ s.samples).drop s.height).length := by
  rw [List.length_take, List.length_drop, List.length_append, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  unfold extension at len
  omega

private theorem adjust_fold (xs : List E) (y : E) :
    xs.foldl (fun v x => v * (1 - x)) y = y * (xs.map (1 - ·)).prod := by
  induction xs generalizing y with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

public theorem stack_adjust_eq (p extra : List E) (h : Nat) (y : E) :
    adjust p h (p ++ extra) y = y * ((extra.take (h - p.length)).map (1 - ·)).prod := by
  unfold adjust
  split
  · rw [List.drop_take, List.drop_left, adjust_fold]
  · simp [show h - p.length = 0 by omega]

public theorem stack_eq (op : OpenBatches E) (roots : List (Digest Base)) (s : Stack E) :
    verifyStack op roots s = Stacked op roots s := by
  funext p y
  apply propext
  unfold verifyStack Stacked
  simp only [batch_dim, ← List.length_flatten]
  refine and_congr_right fun h => ?_
  have size := (stack_size s p h).2
  rw [List.length_drop] at size
  rw [and_iff_right size, evaluate_eq, stack_adjust_eq, List.length_drop, eq_comm (a := y * _)]

end Proofs.Ziren.ZkmRecursionCircuit
