module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Existence

@[expose] public section

/-! A program with one entry in every chip of the compress machine. -/
namespace Proofs.Ziren.ZkmRecursionCore.Example
open Spec.Ziren.Machine zkm_recursion_core

/-- Addresses 0 to 3 hold 2, 1, 0 and a hint. Address 4 is committed. -/
def frames : List Frame := [
  (.memoryConst, [.write 0 (single 2) 20, .write 1 (single 1) 3]),
  (.memoryConst, [.write 2 (single 0) 1]),
  (.memoryVar, [.hint 3 4]),
  (.baseAlu, [.base .mul 4 0 0 1]),
  (.extAlu, [.ext .add 5 3 3 0]),
  (.select, [.select 1 6 7 0 0 0 0]),
  (.ext2Felt, [.limbs 3 fun i => (8 + (i.val : Base), 0)]),
  (.prefixSumChecks, [.prefix 1 3 1 13 0 2 14 0]),
  (.publicValues, [.commit 0 4]),
  (.poseidon2Wide, [.permute (fun _ => 0) fun i => (15 + (i.val : Base), 0)])]

def memory (a : Base) : Block Base :=
  if a = 0 then single 2 else if a = 1 then single 1 else if a = 4 then single 4
  else if a = 6 ∨ a = 7 then single 2 else if a = 14 then single 1
  else if 15 ≤ a.val then single (hash (fun _ => 2) (Fin.ofNat 16 (a.val - 15))) else single 0

def publicValues (i : Nat) : Base := if i = 240 then 4 else 0

theorem fits : ∀ f ∈ frames, f.Fits := by
  simp only [frames, List.forall_mem_cons, Frame.Fits]
  simp [Op.chip, capacity]

theorem once : ((instructions frames).flatMap Op.outputs).Nodup := by decide +kernel

theorem few : ((instructions frames).map Op.demand).sum < KoalaBear.fieldSize := by decide +kernel

theorem counted : Counted (instructions frames) := by
  intro a
  have scale (x m : Base) : (if x = a then m else 0) = m * if x = a then 1 else 0 := by
    split <;> simp
  simp [instructions, frames, entries, tally, List.ofFn_succ]
  simp only [scale _ (-1), scale _ 20, scale _ 3, scale _ 4]
  ring

theorem hashed (i : Fin 16) : memory (15 + (i.val : Base)) = single (hash (fun _ => 2) i) := by
  have cases' : ∀ i : Fin 16, (15 + (i.val : Base)) ≠ 0 ∧ (15 + (i.val : Base)) ≠ 1 ∧
      (15 + (i.val : Base)) ≠ 4 ∧ ¬ ((15 + (i.val : Base)) = 6 ∨ (15 + (i.val : Base)) = 7) ∧
      (15 + (i.val : Base)) ≠ 14 ∧ 15 ≤ (15 + (i.val : Base)).val ∧
      Fin.ofNat 16 ((15 + (i.val : Base)).val - 15) = i := by decide +kernel
  obtain ⟨h0, h1, h4, h6, h14, le, eq⟩ := cases' i
  rw [memory, ite_eq_right h0, ite_eq_right h1, ite_eq_right h4, ite_eq_right h6, ite_eq_right h14,
    ite_eq_left le, eq]

theorem holds : ∀ op ∈ instructions frames, op.holds hash (digest publicValues) memory := by
  have m0 : memory 0 = single 2 := rfl
  have m1 : memory 1 = single 1 := rfl
  have m2 : memory 2 = single 0 := rfl
  have m3 : memory 3 = single 0 := rfl
  have m4 : memory 4 = single 4 := rfl
  have m5 : memory 5 = single 0 := rfl
  have m6 : memory 6 = single 2 := rfl
  have m7 : memory 7 = single 2 := rfl
  have m13 : memory 13 = single 0 := rfl
  have m14 : memory 14 = single 1 := rfl
  simp only [instructions, frames, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons, write_iff, hint_free, base_iff, ext_iff,
    select_iff, limbs_iff, prefix_iff, commit_iff, permute_iff, m0, m1, m2, m3, m4, m5, m6, m7, m13,
    m14, hashed, element_single, map_zero]
  have four : (4 : Base) = 2 * 2 := by decide
  refine ⟨trivial, trivial, trivial, trivial, ⟨rfl, rfl, rfl, fun _ => four⟩, fun _ => (add_zero _).symm,
    ⟨rfl, rfl, rfl, by decide, by decide⟩, ?_, ⟨rfl, rfl, .inr rfl, ?_, by decide⟩, rfl,
    ⟨fun _ => rfl, fun _ => rfl⟩, by simp⟩
  · intro i
    fin_cases i <;> rfl
  · simp [single]

/-- The premises of the machine theorem hold together for this program. -/
theorem rows_exist : ∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
    (∀ r ∈ rows, r.Valid publicValues) ∧ Balanced rows :=
  (machine_iff publicValues frames fits counted once few).mpr ⟨memory, holds⟩

end Proofs.Ziren.ZkmRecursionCore.Example
