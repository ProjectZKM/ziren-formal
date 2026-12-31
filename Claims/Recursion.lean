module

public import CompPoly.Fields.KoalaBear.Basic
public import Proofs.Ziren.ZkmRecursionCircuit.Shrink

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

variable (H : HashWords KoalaBear.Field)

/-- The extracted Shrink tail implements the public-value specification. -/
public theorem shrink_iff (m : DigestMode) (key : Option (Digest KoalaBear.Field))
    (p q : Row KoalaBear.Field) :
    shrinkChecks H m key p ∧ q = shrinkCommit H m p ↔ Shrink H m key p q :=
  Proofs.Ziren.ZkmRecursionCircuit.shrink_iff H m key p q

/-- Every accepted output preserves the root statement and carries the
correct digest for its mode. -/
public theorem shrink_valid (m : DigestMode) (key : Option (Digest KoalaBear.Field))
    (p q : Row KoalaBear.Field) (h : shrinkChecks H m key p ∧ q = shrinkCommit H m p) :
    q completionSlot = 1 ∧ rootWords q = rootWords p ∧ stored q = H (outputWords m q) :=
  Proofs.Ziren.ZkmRecursionCircuit.shrink_valid H m key p q ((shrink_iff H m key p q).mp h)

/-- A consumer that recomputes the reduce digest sees the complete checked
row, conditional on digest transport and binding for these two inputs. -/
public theorem compose_shrink (m : DigestMode) (reduce : m ≠ .root)
    (key : Option (Digest KoalaBear.Field)) (p seen : Row KoalaBear.Field)
    (localChecks : FeltAssertion.AllHold (assert_complete (boundary p) (checkedFlag .reduce p)))
    (emitted : stored p = callerDigest H .reduce p)
    (digestLink : stored (commit .reduce p) = stored seen)
    (binding : H (reduceWords p) = H (reduceWords seen) → reduceWords p = reduceWords seen)
    (checks : shrinkChecks H m key seen) :
    seen = p ∧ checkedFlag .reduce p = 1 ∧ Complete (boundary p) ∧
      Shrink H m key p (shrinkCommit H m seen) :=
  Proofs.Ziren.ZkmRecursionCircuit.compose_shrink H m reduce key p seen
    localChecks emitted digestLink binding checks

end Formal
