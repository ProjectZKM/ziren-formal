module

public import CompPoly.Fields.KoalaBear.Basic
public import Proofs.Ziren.ZkmRecursionCircuit.Callers

open Spec.Ziren zkm_recursion_circuit.machine

namespace Formal

/-- Exact acceptance condition of the extracted local assertions in the
KoalaBear field. The caller supplies the completion flag. -/
public theorem assert_complete_iff (p : BoundaryValues KoalaBear.Field) (flag : KoalaBear.Field) :
    FeltAssertion.AllHold (assert_complete p flag) ↔
      flag = 0 ∨ (flag = 1 ∧ Complete p) :=
  Proofs.Ziren.ZkmRecursionCircuit.assert_complete_iff p flag

/-- The argument, the checked field and the committed field agree. The
statement mode publishes exactly the specified projection. -/
public theorem caller_commit (m : Caller) (p : Row KoalaBear.Field) :
    commit m p = published m p ∧ checkedFlag m p = p completionSlot ∧
      commit m p completionSlot = checkedFlag m p :=
  ⟨Proofs.Ziren.ZkmRecursionCircuit.commit_eq m p,
   Proofs.Ziren.ZkmRecursionCircuit.flag_eq m p⟩

/-- Exact condition for the local assertions together with a linked root guard. -/
public theorem root_complete_iff (m : Caller) (g : RootCheck) (p seen : Row KoalaBear.Field)
    (link : seen completionSlot = commit m p completionSlot) :
    FeltAssertion.AllHold (assert_complete (boundary p) (checkedFlag m p)) ∧ rootGuard g seen ↔
      checkedFlag m p = 1 ∧ Complete (boundary p) :=
  Proofs.Ziren.ZkmRecursionCircuit.root_complete_iff m g p seen link

end Formal
