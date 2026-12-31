module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Prefix
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Area
import Mathlib.Tactic.Ring

open Spec.Ziren.Jagged Spec.Ziren.Logup zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

public theorem chip_eq (a : E) (xs : List (E × E)) :
    chipProduct a xs = a * (xs.map fun (x, y) => 1 - x - y + 2 * x * y).prod := by
  induction xs generalizing a with
  | nil => simp [chipProduct]
  | cons p xs ih =>
    unfold chipProduct at *
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    ring

public theorem prefix_chip (cast : Base →+* E) (bs : List Base) (p : List E) (v : E) (off : Base) :
    chipCheck cast bs p v off ↔
      bs.length = p.length ∧ 2 ≤ bs.length ∧ bs.length % 2 = 0 ∧
      (∀ x ∈ bs, x = 0 ∨ x = 1) ∧
      equality (bs.map cast) p = v ∧ binary (bs.take (bs.length / 2)).reverse = off := by
  simp only [chipCheck, digit_cases, chip_eq, one_mul, equality, end_eq]

public theorem factor_eq (x y : E) (h : y + y - 1 ≠ 0) :
    ((1 - y) / (y + y - 1) + x) * (y + y - 1) = 1 - x - y + 2*x*y := by
  rw [add_mul, div_mul_cancel₀ _ h]
  ring

public theorem ratios_eq (xs p : List E) (len : xs.length = p.length)
    (regular : ∀ y ∈ p, y + y - 1 ≠ 0) :
    ratios xs p * scale p = equality xs p := by
  induction xs generalizing p with
  | nil => cases p <;> simp_all [ratios, scale, equality]
  | cons x xs ih =>
    cases p with
    | nil => simp at len
    | cons y p =>
      rw [List.forall_mem_cons] at regular
      specialize ih p (by simpa using len) regular.2
      unfold ratios scale equality at *
      rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, List.prod_cons, mul_mul_mul_comm, ih, factor_eq x y regular.1]

public theorem prefix_shrink (p : List E) (columns : List (E × List E))
    (len : ∀ c ∈ columns, c.2.length = p.length)
    (regular : ∀ y ∈ p, y + y - 1 ≠ 0) :
    aggregatePrefix p columns = (columns.map (fun (w, xs) => w * equality xs p)).sum := by
  induction columns with
  | nil => simp [aggregatePrefix]
  | cons c cs ih =>
    obtain ⟨w, xs⟩ := c
    rw [List.forall_mem_cons] at len
    specialize ih len.2
    unfold aggregatePrefix at *
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul, ih, mul_assoc,
      ratios_eq xs p len.1 regular]

end Proofs.Ziren.ZkmRecursionCircuit
