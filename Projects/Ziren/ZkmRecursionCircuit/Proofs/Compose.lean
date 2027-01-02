module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Compose
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Shrink

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F]

open BuilderIR
attribute [local simp] BuilderIR.check Gate.map Gate.holds compareMap Expr.eval

private theorem gate (x y z : F) : x * (y - z) = 0 ↔ (x ≠ 0 → y = z) := by
  by_cases h : x = 0 <;> simp [h, sub_eq_zero]

private theorem sticky {n : Nat} (x y : Fin n → F) :
    (∀ i j, x i * (x j - y j) = 0) ↔ Stable x y := by
  simp only [gate, Stable]
  constructor
  · rintro h ⟨i, hi⟩
    exact funext fun j => h i j hi
  · exact fun h i j hi => congrFun (h ⟨i, hi⟩) j

private theorem bit_iff (x : F) : x * (1 - x) = 0 ↔ Bit x := by
  simp only [mul_eq_zero, sub_eq_zero, Bit, eq_comm (a := (1 : F))]

private theorem challenge (x : F) (a b : Digest F) :
    (∀ i, x * (a i - b i) = 0) ↔ (x ≠ 0 → a = b) := by
  by_cases hx : x = 0 <;> simp [hx, sub_eq_zero, funext_iff]

private theorem kept {n : Nat} (e : F) (x y : Fin n → F) :
    (∀ i, (1 - e + 0) * (x i - y i) = 0) ↔ (e ≠ 1 → x = y) := by
  rw [add_zero]
  by_cases h : e = 1
  · simp [h]
  · simp [h, sub_eq_zero, sub_ne_zero.mpr (Ne.symm h), funext_iff]

variable (k d source : Digest F) (flag : F)

private theorem first_iff (b : Summary F) : firstChecks k d source b ↔ First k d source b := by
  by_cases h : Bit b.execution
  · rcases h with h | h <;> simp [firstChecks, First, h, Bit, funext_iff]
  · unfold firstChecks First
    simp only [BuilderIR.check, Gate.map, Gate.holds, compareMap, Expr.eval, id_eq, Nat.cast_one, Nat.cast_zero]
    rw [bit_iff]
    simp [h]

private theorem step_iff (a b : Summary F) (ha : Bit a.execution) :
    stepChecks k d source a b ↔ Adjacent k d source a b := by
  unfold stepChecks Adjacent
  simp only [BuilderIR.check, Gate.map, Gate.holds, compareMap, Expr.eval, id_eq, Nat.cast_one, Nat.cast_zero]
  rw [sticky, sticky, kept, kept, challenge, gate, bit_iff]
  by_cases hb : Bit b.execution
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, Bit, funext_iff, sub_eq_zero, and_assoc]
  · simp [hb, funext_iff]

variable [DecidableEq F]

private theorem first_output (b : Summary F) (h : Bit b.execution) :
    firstOutput k flag b = beginSegment k flag b := by
  rcases h with h | h <;> simp [firstOutput, beginSegment, h]

private theorem step_output (a b : Summary F) (ha : Bit a.execution) (hb : Bit b.execution) :
    stepOutput k flag a b = joinSegments k flag a b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [stepOutput, joinSegments, ha, hb]

variable (H : HashWords F)

private theorem next_bit (a b : Summary F) (ha : Bit a.execution) (hb : Bit b.execution) :
    Bit (joinSegments k flag a b).execution := by
  rcases hb with hb | hb <;> simp [joinSegments, hb, ha, show Bit (1 : F) from Or.inr rfl]

private theorem fold_iff (out a : Summary F) (xs : List (Row F)) (ha : Bit a.execution) :
    foldRest (fun x p => stepChecks k (H (reduceWords p)) (stored p) x (summary p))
      (fun x p => stepOutput k flag x (summary p)) out a xs ↔
    foldRest (fun x p => Adjacent k (H (reduceWords p)) (stored p) x (summary p))
      (fun x p => joinSegments k flag x (summary p)) out a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [foldRest, step_iff _ _ _ _ _ ha]
    apply and_congr_right
    intro ok
    have hb : Bit (summary p).execution := ok.2.2.2.2.2.2.2.2.2.2.2.1
    rw [step_output k flag _ _ ha hb]
    exact ih _ (next_bit k flag _ _ ha hb)

public theorem compose_iff (out : Summary F) (xs : List (Row F)) :
    composeFold H k flag out xs ↔ Compose summary H k flag out xs := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    simp only [composeFold, runFold, Compose, first_iff]
    apply and_congr_right
    intro ok
    have hb : Bit (summary p).execution := ok.2.2.2.2.1
    rw [first_output k flag _ hb]
    exact fold_iff k flag H out _ ps hb

omit [DecidableEq F] in
private theorem final_flag (out a : Summary F) (xs : List (Row F)) (init : a.complete = flag)
    (ok : foldRest (fun x p => stepChecks k (H (reduceWords p)) (stored p) x (summary p))
      (fun x p => stepOutput k flag x (summary p)) out a xs) : out.complete = flag := by
  induction xs generalizing a with
  | nil =>
    change a = out at ok
    exact ok ▸ init
  | cons p ps ih => exact ih _ rfl ok.2

omit [DecidableEq F] in
private theorem fold_flag (out : Summary F) (xs : List (Row F))
    (ok : composeFold H k flag out xs) : out.complete = flag := by
  cases xs with
  | nil => exact False.elim ok
  | cons p ps => exact final_flag k flag H out _ ps rfl ok.2

omit [Field F] [DecidableEq F] in
private theorem emitted (r : Row F) :
    let p := withDigest r (callerDigest H .reduce r)
    stored p = callerDigest H .reduce p := by
  intro p
  have body : reduceWords p = reduceWords r := by
    unfold reduceWords slice
    apply congrArg List.ofFn
    funext i
    simp [p, withDigest, i.isLt]
  change stored p = H (reduceWords p)
  rw [body]
  funext i
  simp [p, stored, withDigest, show ¬ 240 + i.val < 240 by omega]
  rfl

/-- Functional composition across the reduce interface. The premises
concern verified child rows, digest transport and binding for this pair. -/
public theorem compress_shrink (m : DigestMode) (reduce : m ≠ .root)
    (xs : List (Row F)) (r seen : Row F)
    (fold : composeFold H k flag (summary r) xs)
    (checks : FeltAssertion.AllHold (assert_complete (boundary (reduceRow H r)) flag))
    (link : stored (commit .reduce (reduceRow H r)) = stored seen)
    (binding : H (reduceWords (reduceRow H r)) = H (reduceWords seen) →
      reduceWords (reduceRow H r) = reduceWords seen)
    (shrink : shrinkChecks H m (some k) seen) :
    flag = 1 ∧ Compose summary H k flag (summary r) xs ∧
    seen = reduceRow H r ∧ Complete (boundary seen) ∧
    Shrink H m (some k) seen (shrinkCommit H m seen) := by
  let p := reduceRow H r
  have sameFlag : checkedFlag .reduce p = flag := fold_flag k flag H _ xs fold
  have localChecks : FeltAssertion.AllHold (assert_complete (boundary p) (checkedFlag .reduce p)) :=
    sameFlag.symm ▸ checks
  obtain ⟨same, one, done, _⟩ := compose_shrink H m reduce (some k) p seen
    localChecks (emitted H r) link binding shrink
  exact ⟨sameFlag.symm.trans one, (compose_iff k flag H _ xs).mp fold, same,
    same.symm ▸ done, (shrink_iff H m (some k) seen _).mp ⟨shrink, rfl⟩⟩

end Proofs.Ziren.ZkmRecursionCircuit
