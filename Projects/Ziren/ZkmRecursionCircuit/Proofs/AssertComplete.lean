module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.AssertComplete
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Complete
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.SuccPred

open Spec.Ziren zkm_recursion_circuit.machine FeltAssertion
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F]

open BuilderIR

set_option maxRecDepth 4096 in
omit [Field F] in
private theorem replay (p : BoundaryValues F) (c : F) :
    (lower (completePorts p c) completeCode).2 =
      (completeIR p c).map Gate.compare := by
  rfl

public theorem complete_run (p : BoundaryValues F) (c : F) :
    (run (Expr.eval id ∘ completePorts p c) completeCode).2 =
      (assert_complete p c).map Gate.compare := by
  rw [lower_correct]
  simp only [replay, assert_complete, List.map_map]
  rfl

private theorem active (p : BoundaryValues F) :
    AllHold (assert_complete p 1) ↔ Complete p := by
  by_cases hw : p.global_pow_witness = 0 <;>
    simp [assert_complete, completeIR, BuilderIR.compareMap, BuilderIR.Expr.eval, AllHold, Complete, hw, sub_eq_zero, Fin.forall_fin_succ, and_assoc]

/-- The first emitted assertion forces the flag to be Boolean. -/
private theorem boolean (p : BoundaryValues F) (c : F)
    (h : AllHold (assert_complete p c)) : c = 0 ∨ c = 1 := by
  have bit : c * (c - 1) = 0 := by
    simpa only [Nat.cast_zero, Nat.cast_one] using
      (show c * (c - ((1 : Nat) : F)) = ((0 : Nat) : F) from h.1)
  simpa only [mul_eq_zero, sub_eq_zero] using bit

public theorem assert_complete_iff (p : BoundaryValues F) (c : F) :
    AllHold (assert_complete p c) ↔ c = 0 ∨ (c = 1 ∧ Complete p) := by
  constructor
  · intro h
    rcases boolean p c h with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, (active p).mp (hc ▸ h)⟩
  · rintro (rfl | ⟨rfl, hp⟩)
    · simp [assert_complete, completeIR, BuilderIR.compareMap, BuilderIR.Expr.eval, AllHold]
    · exact (active p).mpr hp

end Proofs.Ziren.ZkmRecursionCircuit
