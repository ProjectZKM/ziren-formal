module

public import Projects.Ziren.ZkmRecursionCore.Generated.Folders
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folder

@[expose] public section

/-! The chips of the wrap machine, which the outer circuit verifies. -/
namespace Proofs.Ziren.ZkmRecursionCore.Folders
open zkm_recursion_core zkm_recursion_core.folders

theorem memoryConst : MemoryConst.Checked := by folder_checked
theorem memoryVar : MemoryVar.Checked := by folder_checked
theorem baseAlu : BaseAlu.Checked := by folder_checked
theorem extAlu : ExtAlu.Checked := by folder_checked
theorem poseidon2Wide : Poseidon2WideDeg9.Checked := by folder_checked
theorem select : Select.Checked := by folder_checked
theorem publicValues : PublicValues.Checked := by folder_checked

/-- The tables of every chip of the wrap machine pass the check. -/
theorem wrap_checked : ∀ x ∈ wrap, x.2.Checked := by
  simp only [wrap, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨memoryConst, memoryVar, baseAlu, extAlu, poseidon2Wide, select, publicValues⟩

end Proofs.Ziren.ZkmRecursionCore.Folders
