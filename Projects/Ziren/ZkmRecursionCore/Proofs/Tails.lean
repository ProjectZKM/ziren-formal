module

public import Projects.Ziren.ZkmRecursionCore.Generated.Tails
public import Projects.Ziren.ZkmRecursionCore.Proofs.Whole

@[expose] public section

/-! The extracted Compose programs of arity one, two and three end in the
completion checks and the commitment of the completion sample at their own registers. -/
namespace Proofs.Ziren.ZkmRecursionCore
open zkm_recursion_core zkm_recursion_core.compiler

set_option maxRecDepth 100000 in
theorem compose1_tail : tails.compose1 = tailOf (tails.compose1Map.getD · 0) := by rfl

set_option maxRecDepth 100000 in
theorem compose2_tail : tails.compose2 = tailOf (tails.compose2Map.getD · 0) := by rfl

set_option maxRecDepth 100000 in
theorem compose3_tail : tails.compose3 = tailOf (tails.compose3Map.getD · 0) := by rfl

end Proofs.Ziren.ZkmRecursionCore
