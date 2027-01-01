module

public import Projects.Ziren.ZkmRecursionCore.Generated.Ends
public import Projects.Ziren.ZkmRecursionCore.Proofs.Digest
public import Projects.Ziren.ZkmRecursionCore.Proofs.Tails

@[expose] public section

/-! The extracted Compose programs of arity one, two and three end in the hash
of the public values and the completion checks at their own registers, and the
extracted Shrink program ends in the template of its end. -/
namespace Proofs.Ziren.ZkmRecursionCore
open zkm_recursion_core zkm_recursion_core.compiler

set_option maxRecDepth 100000 in
theorem compose1_digest :
    ends.compose1Digest = digestT.map (Ir.rename (ends.compose1DigestMap.getD · 0)) :=
  sameOps_eq (by decide +kernel)

set_option maxRecDepth 100000 in
theorem compose1_checks : tails.compose1 = tailOf (ends.compose1DigestMap.getD · 0) := by rfl

set_option maxRecDepth 100000 in
theorem compose2_digest :
    ends.compose2Digest = digestT.map (Ir.rename (ends.compose2DigestMap.getD · 0)) :=
  sameOps_eq (by decide +kernel)

set_option maxRecDepth 100000 in
theorem compose2_checks : tails.compose2 = tailOf (ends.compose2DigestMap.getD · 0) := by rfl

set_option maxRecDepth 100000 in
theorem compose3_digest :
    ends.compose3Digest = digestT.map (Ir.rename (ends.compose3DigestMap.getD · 0)) :=
  sameOps_eq (by decide +kernel)

set_option maxRecDepth 100000 in
theorem compose3_checks : tails.compose3 = tailOf (ends.compose3DigestMap.getD · 0) := by rfl

set_option maxRecDepth 100000 in
theorem shrink_ends :
    ends.shrinkEnd = shrinkT.map (Ir.rename (ends.shrinkEndMap.getD · 0)) :=
  sameOps_eq (by decide +kernel)

end Proofs.Ziren.ZkmRecursionCore
