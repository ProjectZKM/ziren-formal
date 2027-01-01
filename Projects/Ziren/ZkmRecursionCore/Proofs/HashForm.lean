module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Memory
public import ToCompPoly.Fields.KoalaBear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The linear layers of the specified permutation as matrices, and the diagonal
in the form of the pinned Plonky3 source. Plonky3 `poseidon2/src/external.rs`
describes the external layer as the circulant of `2 M, M, M, M` for the 4x4
matrix `M` with rows 2 3 1 1, 1 2 3 1, 1 1 2 3 and 3 1 1 2, and
`koala-bear/src/poseidon2.rs` lines 3 to 11 describe the internal layer as
`1 + Diag(V)` and list `V` for width 16. -/
namespace Proofs.Ziren.ZkmRecursionCore.Hash
open Spec.Ziren.Machine Spec.Ziren.Machine.Hash

variable {K : Type} [Field K]

/-- The 4x4 matrix of the external layer. -/
def block : Fin 4 → Fin 4 → Nat := ![![2, 3, 1, 1], ![1, 2, 3, 1], ![1, 1, 2, 3], ![3, 1, 1, 2]]

/-- The circulant of `2 M, M, M, M`: twice the block for two lanes of one group
of four and the block otherwise. -/
def outer (i j : Fin 16) : Nat :=
  (if i.val / 4 = j.val / 4 then 2 else 1) * block (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

/-- The entries of `outer`. -/
def outerTable : Fin 16 → Fin 16 → Nat :=
  ![![4, 6, 2, 2, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1],
    ![2, 4, 6, 2, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1],
    ![2, 2, 4, 6, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3],
    ![6, 2, 2, 4, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2],
    ![2, 3, 1, 1, 4, 6, 2, 2, 2, 3, 1, 1, 2, 3, 1, 1],
    ![1, 2, 3, 1, 2, 4, 6, 2, 1, 2, 3, 1, 1, 2, 3, 1],
    ![1, 1, 2, 3, 2, 2, 4, 6, 1, 1, 2, 3, 1, 1, 2, 3],
    ![3, 1, 1, 2, 6, 2, 2, 4, 3, 1, 1, 2, 3, 1, 1, 2],
    ![2, 3, 1, 1, 2, 3, 1, 1, 4, 6, 2, 2, 2, 3, 1, 1],
    ![1, 2, 3, 1, 1, 2, 3, 1, 2, 4, 6, 2, 1, 2, 3, 1],
    ![1, 1, 2, 3, 1, 1, 2, 3, 2, 2, 4, 6, 1, 1, 2, 3],
    ![3, 1, 1, 2, 3, 1, 1, 2, 6, 2, 2, 4, 3, 1, 1, 2],
    ![2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 4, 6, 2, 2],
    ![1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 2, 4, 6, 2],
    ![1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 2, 2, 4, 6],
    ![3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 6, 2, 2, 4]]

theorem outer_eq : ∀ i j, outer i j = outerTable i j := by decide

/-- The external layer multiplies by the circulant of `2 M, M, M, M`. -/
theorem external_apply (s : State K) (i : Fin 16) : external s i = ∑ j, (outer i j : K) * s j := by
  simp only [outer_eq]
  fin_cases i <;> simp [external, mix, outerTable, Fin.sum_univ_succ] <;> ring

/-- The internal layer multiplies by the all-ones matrix plus the diagonal. -/
theorem internal_apply (s : State K) (i : Fin 16) :
    internal s i = ∑ j, ((if i = j then (diagonal i : K) else 0) + 1) * s j := by
  simp only [internal, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The diagonal over KoalaBear is the vector that Plonky3 lists for width 16. -/
theorem diagonal_eq : (fun i => (diagonal i : Base)) =
    ![-2, 1, 2, 2⁻¹, 3, 4, -2⁻¹, -3, -4, (2 ^ 8)⁻¹, 8⁻¹, (2 ^ 24)⁻¹, -(2 ^ 8)⁻¹, -8⁻¹, -16⁻¹,
      -(2 ^ 24)⁻¹] := by
  have inv {a b : Base} (h : a * b = 1) : a = b⁻¹ := eq_inv_of_mul_eq_one_left h
  have neg {a b : Base} (h : -a * b = 1) : a = -b⁻¹ := by rw [← inv h, neg_neg]
  funext i
  fin_cases i
  · exact (by decide : ((2130706431 : Nat) : Base) = -2)
  · exact (by decide : ((1 : Nat) : Base) = 1)
  · exact (by decide : ((2 : Nat) : Base) = 2)
  · exact inv (by decide : ((1065353217 : Nat) : Base) * 2 = 1)
  · exact (by decide : ((3 : Nat) : Base) = 3)
  · exact (by decide : ((4 : Nat) : Base) = 4)
  · exact neg (by decide : -((1065353216 : Nat) : Base) * 2 = 1)
  · exact (by decide : ((2130706430 : Nat) : Base) = -3)
  · exact (by decide : ((2130706429 : Nat) : Base) = -4)
  · exact inv (by decide : ((2122383361 : Nat) : Base) * 2 ^ 8 = 1)
  · exact inv (by decide : ((1864368129 : Nat) : Base) * 8 = 1)
  · exact inv (by decide : ((2130706306 : Nat) : Base) * 2 ^ 24 = 1)
  · exact neg (by decide : -((8323072 : Nat) : Base) * 2 ^ 8 = 1)
  · exact neg (by decide : -((266338304 : Nat) : Base) * 8 = 1)
  · exact neg (by decide : -((133169152 : Nat) : Base) * 16 = 1)
  · exact neg (by decide : -((127 : Nat) : Base) * 2 ^ 24 = 1)

/-- Cubing is a bijection of KoalaBear, so degree 3 is a valid S-box degree. -/
theorem cube_bijective : Function.Bijective (cube : Base → Base) :=
  Finite.surjective_iff_bijective.mp fun x =>
    ⟨x ^ 1420470955, by rw [cube, ← pow_three']; exact KoalaBear.pow_1420470955_pow_three x⟩

end Proofs.Ziren.ZkmRecursionCore.Hash
