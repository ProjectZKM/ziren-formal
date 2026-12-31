module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Zerocheck
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Skip
import Mathlib.Tactic.Ring

open Spec.Ziren Spec.Ziren.Zero Spec.Ziren.Logup Spec.Ziren.Skip
open zkm_recursion_circuit.machine zkm_recursion_circuit.skip zkm_recursion_circuit.zerocheck
namespace Proofs.Ziren.ZkmRecursionCircuit
variable {E : Type} [Field E]
open scoped Classical

public theorem chip_iff (height : Nat) (c : Chip E) :
    checkChip height c ↔ Shape height c := by
  have head (hb : ∀ x ∈ c.degree, x = 0 ∨ x = 1) :
      c.degree.headD 0 = 0 ∨ c.degree.headD 0 = 1 := by
    cases hs : c.degree with
    | nil => exact .inl rfl
    | cons x xs => exact hb x (by simp [hs])
  simp only [checkChip, Shape, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨p, m, bits, top, l⟩
    exact ⟨m, p, l, bits, fun h x hx => (top x hx).resolve_right (by rw [h]; exact one_ne_zero)⟩
  · rintro ⟨m, p, l, bits, top⟩
    exact ⟨p, m, bits, fun x hx => (head bits).elim Or.inr (fun h => Or.inl (top h x hx)), l⟩

private theorem batch_pow (b : E) (i : Nat) (xs : List E) :
    batch b (b ^ i) xs = powers b i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [batch, powers, ← pow_succ, ih]

public theorem batch_eq (b : E) (xs : List E) : batch b b xs = powers b 1 xs := by
  simpa only [pow_one] using batch_pow b 1 xs

public theorem fold_eq_combine (x : E) (cs : List E) (extra : Option E) :
    foldClaims x cs extra = combine x cs extra := by
  rw [combine, ← eval_eq]
  cases extra <;> simp [horner, foldClaims]

private theorem low_bits (height : Nat) (c : Chip E) (h : Shape height c) :
    bits E ((low c).reverse.map fun x => decide (x = 1)).reverse =
      low c := by
  classical
  rw [← List.map_reverse, List.reverse_reverse, bits, List.map_map]
  conv => rhs; rw [← List.map_id (low c)]
  apply List.map_congr_left
  intro x hx
  rcases h.2.2.2.1 x (List.mem_of_mem_drop hx) with rfl | rfl <;> simp

private theorem max_le (n : Nat) (xs : List Nat) :
    n ≤ xs.foldl max n ∧ ∀ x ∈ xs, x ≤ xs.foldl max n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.forall_mem_cons]
    obtain ⟨h, t⟩ := ih (max n x)
    exact ⟨le_trans (le_max_left ..) h, le_trans (le_max_right ..) h, t⟩

public theorem term_eq (cap : Nat) (ws row hi : List E) (b : E) (c : Chip E)
    (h : Shape (hi.length + 4) c) (len : row.length = hi.length + 4)
    (width : c.mainWidth + c.prepWidth ≤ cap) :
    term cap ws row hi b c = contribution ws row hi b c := by
  have hh : (high c).length = (0 :: hi).length := by
    rw [high, List.length_take, h.2.2.1, List.length_cons]; omega
  have mask := boundary_eq ws (high c) (0 :: hi)
    ((low c).reverse.map fun x => decide (x = 1)) hh
  rw [low_bits _ c h] at mask
  have bound : (c.main ++ c.prep).length ≤ cap := by
    rw [List.length_append, h.1, h.2.1]; exact width
  rw [term, List.take_of_length_le bound, mask, sharp_eq _ _ (by rw [List.length_take, len]; omega), eq_eval, batch_eq,
      contribution, weight, Chip.opened]
  ring

public theorem zero_iff (ω : E) (root : IsPrimitiveRoot ω 16)
    (height cap : Nat) (row : List E) (cs : List (Chip E)) (p : Proof E)
    (size : cap = capacity cs) :
    verifyZero ω height cap row cs p ↔ Spec.Ziren.Zero.Ordinary ω height cap row cs p := by
  unfold verifyZero Spec.Ziren.Zero.Ordinary
  dsimp only
  simp only [skip_iff ω root, chip_iff, batch_eq, fold_eq_combine, Chip.full]
  refine and_congr_right fun hr => and_congr_right fun hp =>
    and_congr_right fun hc => and_congr_right fun hs => ?_
  let hi := (p.rounds.map Round.alpha).reverse
  have coords : p.point = hi ++ [p.first.alpha, p.first.alpha, p.first.alpha, p.first.alpha] :=
    hs.2.2.2.2.2.symm
  have dim : height = hi.length + 4 := by rw [← hp, coords]; simp
  have last : p.point.getLast?.getD 0 = p.first.alpha := by simp [coords]
  have front : p.point.take (p.point.length - 4) = hi := by
    rw [hp, dim, Nat.add_sub_cancel, coords, List.take_left]
  rw [front, last, square_eq]
  refine and_congr_right fun off => ?_
  rw [table_eq ω _ root (by rwa [square_eq])]
  have terms (ws : List E) :
      cs.map (term cap ws row hi p.batch) = cs.map (contribution ws row hi p.batch) := by
    apply List.map_congr_left
    intro c h
    apply term_eq cap ws row hi p.batch c (dim ▸ hc c h) (hr.trans dim)
    rw [size, capacity]
    exact (max_le 0 _).2 _ (List.mem_map.mpr ⟨c, h, rfl⟩)
  rw [terms]

end Proofs.Ziren.ZkmRecursionCircuit
