module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Sumcheck
import Mathlib.Tactic.Ring

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

private theorem expand (x : E) (d : Nat) (cs : List E) :
    powers x d cs = horner x cs * x^d := by
  induction cs generalizing d with
  | nil => simp [powers, horner]
  | cons c cs ih =>
    rw [powers, ih]
    have cons : horner x (c :: cs) = horner x cs * x + c := by simp [horner]
    rw [cons, pow_succ]
    ring

public theorem eval_eq (x : E) (cs : List E) : horner x cs = powers x 0 cs := by
  rw [expand]
  simp

private theorem endpoint_eq (cs : List E) :
    endpoints cs = powers 0 0 cs + powers 1 0 cs := by
  have one : horner 1 cs = cs.sum := by
    induction cs with
    | nil => simp [horner]
    | cons c cs ih =>
      have cons : horner 1 (c :: cs) = horner 1 cs * 1 + c := by simp [horner]
      simp [cons, ih, add_comm]
  rw [← eval_eq, ← eval_eq, one]
  cases cs <;> simp [endpoints, horner]

private theorem replay_iff (rev : Bool) (point : List E) (y : E)
    (acc : List E) (claim : E) (rs : List (Round E)) :
    replay rev point y acc claim rs ↔ RoundEquations y claim rs ∧
      (if rev then (rs.map Round.alpha).reverse ++ acc else acc ++ rs.map Round.alpha) = point := by
  induction rs generalizing acc claim with
  | nil => simp [replay, RoundEquations, and_comm]
  | cons r rs ih =>
    cases rev <;> simp [replay, RoundEquations, ih, endpoint_eq, eval_eq, and_assoc]

public theorem sumcheck_iff (rev : Bool) (claim y : E) (point : List E) (rs : List (Round E)) :
    verifySumcheck rev claim y point rs ↔ PartialSumcheck rev claim y point rs := by
  unfold verifySumcheck PartialSumcheck
  rw [replay_iff]
  simp only [List.append_nil, List.nil_append]
  refine and_congr_right fun _ => ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [← h.2]
  cases rev <;> simp

private theorem character_sum (ω : E) (primitive : IsPrimitiveRoot ω 16) (d : Nat) :
    (∑ i ∈ Finset.range 16, (ω^i)^d) = if 16 ∣ d then 16 else 0 := by
  have swap (i : Nat) : (ω^i)^d = (ω^d)^i := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [swap]
  split
  · next h => simp [(primitive.pow_eq_one_iff_dvd d).mpr h]
  · next h =>
    have ne : ω^d - 1 ≠ 0 := sub_ne_zero.mpr (mt (primitive.pow_eq_one_iff_dvd d).mp h)
    have eq := geom_sum_mul (ω^d) 16
    rw [← swap 16, primitive.pow_eq_one, one_pow, sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_right ne

public theorem skip_domain (ω : E) (primitive : IsPrimitiveRoot ω 16) (d : Nat) (cs : List E) :
    (∑ i ∈ Finset.range 16, powers (ω^i) d cs) = stride d cs * 16 := by
  induction cs generalizing d with
  | nil => simp [powers, stride]
  | cons c cs ih =>
    simp only [powers, Finset.sum_add_distrib, ← Finset.mul_sum, character_sum ω primitive,
      ih, stride, add_mul]
    split <;> simp

public theorem skip_iff (ω : E) (primitive : IsPrimitiveRoot ω 16)
    (claim y : E) (point : List E) (s : Round E) (rs : List (Round E)) :
    verifySkip claim y point s rs ↔ SkipSumcheck ω claim y point s rs := by
  unfold verifySkip SkipSumcheck
  rw [skip_domain ω primitive, replay_iff, eval_eq]
  simp only [ite_true]
  constructor
  · rintro ⟨h, count, size, widths, initial, rest, coords⟩
    exact ⟨size, by intro e; rw [e, List.length_nil] at count; omega,
      widths, initial, rest, coords⟩
  · rintro ⟨size, nonempty, widths, initial, rest, coords⟩
    have len : point.length = rs.length + 4 := by rw [← coords]; simp
    have pos := List.length_pos_iff.mpr nonempty
    exact ⟨by omega, by omega, size, widths, initial, rest, coords⟩

end Proofs.Ziren.ZkmRecursionCircuit
