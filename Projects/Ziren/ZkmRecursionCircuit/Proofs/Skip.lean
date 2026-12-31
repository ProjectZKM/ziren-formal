module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Skip
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Leaves
import Mathlib.Tactic.Ring

open Spec.Ziren.Logup Spec.Ziren.Skip zkm_recursion_circuit.skip
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

public theorem square_eq (z : E) : square4 z = z ^ 16 := by unfold square4; ring

public theorem lagrange_eq (ω z : E) (root : IsPrimitiveRoot ω 16)
    (off : square4 z ≠ 1) (j : Nat) :
    z ≠ ω ^ j ∧ lagrange ω z j = polynomial ω z j := by
  have h : (ω ^ j) ^ 16 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
  rw [square_eq] at off
  have ne : z ≠ ω ^ j := by rintro rfl; exact off h
  refine ⟨ne, ?_⟩
  rw [lagrange, square_eq, div_eq_iff (sub_ne_zero.mpr ne), polynomial, mul_assoc,
      geom_sum₂_mul, h, div_eq_mul_inv, mul_comm]

public theorem table_eq (ω z : E) (root : IsPrimitiveRoot ω 16) (off : square4 z ≠ 1) :
    table ω z = basisTable ω z :=
  List.map_congr_left fun j _ => (lagrange_eq ω z root off j).2

public theorem cardinal (ω : E) (root : IsPrimitiveRoot ω 16) (unit : (16 : E) ≠ 0)
    (i j : Nat) (hi : i < 16) (hj : j < 16) :
    polynomial ω (ω ^ i) j = if i = j then 1 else 0 := by
  have h (a : Nat) : (ω ^ a) ^ 16 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
  rw [polynomial]
  split
  · next eq =>
    subst j
    have each : ∀ d ∈ Finset.range 16, (ω ^ i) ^ d * (ω ^ i) ^ (16 - 1 - d) = (ω ^ i) ^ 15 := by
      intro d hd
      rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hd; omega)]
    rw [Finset.sum_congr rfl each, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_assoc, div_mul_cancel₀ _ unit, ← pow_succ', h]
  · next ne =>
    have f := geom_sum₂_mul (ω ^ i) (ω ^ j) 16
    rw [h, h, sub_self] at f
    rw [(mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr (mt (root.pow_inj hi hj) ne)), mul_zero]

private theorem suffix_head (ws : List E) : (suffix ws).headD 0 = ws.sum := by
  induction ws with
  | nil => simp [suffix]
  | cons w ws ih => rw [suffix, List.sum_cons]; exact congrArg (w + ·) ih

public theorem suffix_eq (ws : List E) (i : Nat) :
    (suffix ws)[i]?.getD 0 = (ws.drop i).sum := by
  induction ws generalizing i with
  | nil => simp [suffix]
  | cons w ws ih =>
    cases i with
    | zero => rw [suffix, List.drop_zero, List.sum_cons]; exact congrArg (w + ·) (suffix_head ws)
    | succ i => simp [suffix, ih]

public theorem select_eq (f : Nat → E) (bs : List Bool) (i : Nat) :
    select f (bits E bs) i = f (2 ^ bs.length * i + digit bs) := by
  induction bs generalizing f with
  | nil => simp [select, bits, digit]
  | cons b bs ih =>
    change select f ((if b then 1 else 0) :: bits E bs) i = _
    rw [select, ih, digit, List.length_cons, pow_succ]
    cases b <;> simp <;> congr 1 <;> ring

public theorem boundary_eq (ws hs xs : List E) (lo : List Bool)
    (h : hs.length = xs.length) :
    skipGeq ws hs xs (bits E lo.reverse) = boundary ws hs xs lo := by
  have rev : (bits E lo.reverse).reverse = bits E lo := by simp [bits]
  simp only [skipGeq, rev, select_eq, mul_zero, zero_add, suffix_eq, geq_eq _ _ h, eq_eval, boundary]
  ring

private def word (j : Nat) := [j.testBit 3, j.testBit 2, j.testBit 1, j.testBit 0]

private theorem sharp_sum (a b c d : E) (js : List Nat) (ws : List E) (s : E) :
    (js.zip ws).foldl (fun t (j, w) =>
      t + [a,b,c,d].zipIdx.foldl (fun p (x, i) => p * if j.testBit i then x else 1 - x) 1 * w) s =
    s + ((ws.zip (js.map word)).map fun (w, bs) => w * basis [a,b,c,d] bs).sum := by
  induction js generalizing ws s with
  | nil => simp
  | cons j js ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      rw [List.zip_cons_cons, List.foldl_cons, ih, List.map_cons, List.zip_cons_cons,
          List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      let v (x : E) (i : Nat) := if j.testBit i then x else 1 - x
      change s + 1 * v a 0 * v b 1 * v c 2 * v d 3 * w =
        s + w * (v d 3 * (v c 2 * (v b 1 * (v a 0 * 1))))
      ring

public theorem sharp_eq (ws xs : List E) (len : xs.length = 4) : sharp ws xs = multilinear ws xs := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, xs = [a,b,c,d] := by
    match xs with
    | a :: b :: c :: d :: [] => exact ⟨a, b, c, d, rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at len
  have order : (List.range 16).map word = vertices 4 := by decide
  rw [sharp, sharp_sum, zero_add, order, multilinear, len]

end Proofs.Ziren.ZkmRecursionCircuit
