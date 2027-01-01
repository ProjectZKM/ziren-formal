module

public import Projects.Ziren.ZkmRecursionCore.Generated.Members
public import Projects.Ziren.ZkmRecursionCore.Proofs.Member
public import Projects.Ziren.ZkmRecursionCore.Proofs.Ends

@[expose] public section

/-! The extracted Compose and Shrink programs hash the verifying key of each
child and check its path in the allow-list with the operations of the
templates at their own registers. The path check reads the digest of the key,
and its root is the root in the committed public values. -/
namespace Proofs.Ziren.ZkmRecursionCore
open zkm_recursion_core zkm_recursion_core.compiler

/-- The operations `key` and `walk` are the hash of a key at the registers `g`
and the path check at the registers `f`. The path check reads the digest of
the key, and its root registers are the registers `at', …, at' + 7` of `e`. -/
def Placed (key walk : List Ir) (g f e : List Nat) (at' : Nat) : Prop :=
  key = keyT.map (Ir.rename (g.getD · 0)) ∧ walk = merkleT.map (Ir.rename (f.getD · 0)) ∧
    (∀ i : Fin 8, g.getD (60 + i.val) 0 = f.getD (40 + i.val) 0) ∧
    ∀ i : Fin 8, f.getD (30 + i.val) 0 = e.getD (at' + i.val) 0

set_option maxRecDepth 100000 in
theorem compose1_member1 : Placed members.compose1Key1 members.compose1Member1
    members.compose1Key1Map members.compose1Member1Map ends.compose1DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem compose2_member1 : Placed members.compose2Key1 members.compose2Member1
    members.compose2Key1Map members.compose2Member1Map ends.compose2DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem compose2_member2 : Placed members.compose2Key2 members.compose2Member2
    members.compose2Key2Map members.compose2Member2Map ends.compose2DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem compose3_member1 : Placed members.compose3Key1 members.compose3Member1
    members.compose3Key1Map members.compose3Member1Map ends.compose3DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem compose3_member2 : Placed members.compose3Key2 members.compose3Member2
    members.compose3Key2Map members.compose3Member2Map ends.compose3DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem compose3_member3 : Placed members.compose3Key3 members.compose3Member3
    members.compose3Key3Map members.compose3Member3Map ends.compose3DigestMap 199 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem shrink_member1 : Placed members.shrinkKey1 members.shrinkMember1
    members.shrinkKey1Map members.shrinkMember1Map ends.shrinkEndMap 390 :=
  ⟨sameOps_eq (by decide +kernel), sameOps_eq (by decide +kernel), by decide +kernel,
    by decide +kernel⟩

end Proofs.Ziren.ZkmRecursionCore
