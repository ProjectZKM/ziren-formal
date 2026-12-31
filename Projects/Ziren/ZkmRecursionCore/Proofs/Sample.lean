module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Linked

@[expose] public section

/-! A compiled program that has satisfying rows: the premises of the lowering
theorems hold together. -/
namespace Proofs.Ziren.ZkmRecursionCore.Sample
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler

/-- A constant, a sum, and one assertion of each scalar kind. -/
def prog : List Ir := [.ImmF 1 2, .AddF 2 1 1, .AssertEqFI 2 4, .AssertNeF 1 2, .AssertEqF 2 2]

def ops : List (Op Nat) := [
  .write 0 ![2, 0, 0, 0, 0] 3, .write 4 ![4, 0, 0, 0, 0] 1, .write 5 ![0, 0, 0, 0, 0] 2,
  .write 8 ![1, 0, 0, 0, 0] 1, .base .add 1 0 0 4, .base .sub 2 1 4 1, .base .assert 3 2 5 0,
  .base .sub 6 0 1 1, .base .assert 7 8 6 0, .base .sub 9 1 1 1, .base .assert 10 9 5 0]

theorem compiled : reproduces prog ops = true := by decide +kernel

/-- One row for each instruction. -/
def frames (ops : List (Op Base)) : List Frame := ops.map fun op => (op.chip, [op])

theorem fits (ops : List (Op Base)) : ∀ f ∈ frames ops, f.Fits := by
  intro f hf
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp hf
  refine ⟨fun o ho => by rw [List.mem_singleton.mp ho], ?_⟩
  cases op <;> simp [Op.chip, capacity]

theorem instructions_frames (ops : List (Op Base)) : instructions (frames ops) = ops := by
  simp [instructions, frames, List.flatMap_map]

def memory (a : Base) : Block Base :=
  if a = 0 then single 2 else if a = 1 ∨ a = 4 then single 4 else if a = 6 then single (-2)
  else if a = 7 then single (-2)⁻¹ else if a = 8 then single 1 else single 0

theorem holds : ∀ op ∈ ops.map lift, op.holds hash (digest fun _ => 0) memory := by
  have m0 : memory 0 = single 2 := rfl
  have m1 : memory 1 = single 4 := rfl
  have m2 : memory 2 = single 0 := rfl
  have m3 : memory 3 = single 0 := rfl
  have m4 : memory 4 = single 4 := rfl
  have m5 : memory 5 = single 0 := rfl
  have m6 : memory 6 = single (-2) := rfl
  have m7 : memory 7 = single (-2)⁻¹ := rfl
  have m8 : memory 8 = single 1 := rfl
  have m9 : memory 9 = single 0 := rfl
  have m10 : memory 10 = single 0 := rfl
  simp only [ops, List.map_cons, List.map_nil, lift, List.forall_mem_cons, write_iff, base_iff,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  simp [single, Arith.holds, Arith.live]
  decide +kernel

/-- Satisfying, balanced rows exist for the compiled sample. -/
theorem rows_exist : ∃ out, compile prog = some out ∧
    out.state.log.length < KoalaBear.fieldSize ∧
    ∃ rows : List Row, (∀ r ∈ rows, r.Valid fun _ => 0) ∧ Balanced rows ∧
      (program rows).Perm out.program := by
  obtain ⟨out, h, same, few⟩ := reproduces_spec compiled
  have few : out.state.log.length < KoalaBear.fieldSize :=
    Nat.lt_trans few (by unfold KoalaBear.fieldSize; norm_num)
  have all : ∀ op ∈ out.program, op.holds hash (digest fun _ => 0) memory := by
    rw [Output.program, same]
    exact holds
  obtain ⟨rows, shape, valid, balanced⟩ :=
    (lowering_exact h few (fun _ => 0) (frames out.program) (fits _)
      (by rw [instructions_frames])).mpr ⟨memory, all⟩
  refine ⟨out, h, few, rows, valid, balanced, ?_⟩
  have : program rows = instructions (frames out.program) := by
    rw [← shape, program, instructions, List.flatMap_map]
  rw [this, instructions_frames]

end Proofs.Ziren.ZkmRecursionCore.Sample
