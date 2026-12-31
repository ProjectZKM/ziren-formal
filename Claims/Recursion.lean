module

public import CompPoly.Fields.KoalaBear.Basic
public import Proofs.Ziren.ZkmRecursionCircuit.AssertComplete

open Spec.Ziren zkm_recursion_circuit.machine

namespace Formal

/-- Exact acceptance condition of the extracted local assertions in the
KoalaBear field. The caller supplies the completion flag. -/
public theorem assert_complete_iff (p : BoundaryValues KoalaBear.Field) (flag : KoalaBear.Field) :
    FeltAssertion.AllHold (assert_complete p flag) ↔
      flag = 0 ∨ (flag = 1 ∧ Complete p) :=
  Proofs.Ziren.ZkmRecursionCircuit.assert_complete_iff p flag

end Formal
