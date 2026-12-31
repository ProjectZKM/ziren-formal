module

import Mathlib.Data.List.OfFn
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Shrink
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Callers

open Spec.Ziren zkm_recursion_circuit.machine FeltAssertion
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} (H : HashWords F)

private theorem child_eq (m : DigestMode) (p : Row F) :
    childDigest H m p = H (childWords m p) := by cases m <;> rfl

private theorem parent_eq (m : DigestMode) (p : Row F) :
    parentDigest H m p = H (outputWords m p) := by cases m <;> rfl

private theorem restore (p : Row F) : withDigest p (stored p) = p := by
  funext i
  unfold withDigest stored
  split
  · rfl
  · apply congrArg p
    refine Fin.ext ?_
    change 240 + (i.val - 240) = i.val
    omega

variable [Field F]

private theorem checks_iff (m : DigestMode) (key : Option (Digest F)) (p : Row F) :
    shrinkChecks H m key p ↔ p completionSlot = 1 ∧ (∀ k, key = some k → k = keyRoot p) ∧
      stored p = H (childWords m p) := by
  simp only [shrinkChecks, child_eq, shrinkGuard, completionSlot, funext_iff, stored, keyRoot]

private theorem commit_correct (m : DigestMode) (p : Row F)
    (valid : stored p = H (childWords m p)) :
    shrinkCommit H m p = shrinkOutput H m p := by
  unfold shrinkCommit
  rw [parent_eq]
  cases m with
  | reduce | root =>
    simp only [outputWords, childWords, shrinkOutput] at *
    rw [← valid, restore]
  | reduceToRoot => rfl
  | statement =>
    funext i
    simp [outputWords, shrinkOutput, rootStatement, i.isLt]

public theorem shrink_iff (m : DigestMode) (key : Option (Digest F)) (p q : Row F) :
    shrinkChecks H m key p ∧ q = shrinkCommit H m p ↔ Shrink H m key p q := by
  rw [checks_iff]
  constructor
  · rintro ⟨⟨flag, vk, valid⟩, rfl⟩
    exact ⟨flag, vk, valid, commit_correct H m p valid⟩
  · rintro ⟨flag, vk, valid, rfl⟩
    exact ⟨⟨flag, vk, valid⟩, (commit_correct H m p valid).symm⟩

private theorem preserves_slice (p : Row F) (d : Digest F) (offset n : Nat)
    (bound : offset + n ≤ 240)
    (keep : ∀ i : Fin n, offset + i.val < 32 ∨
      (190 ≤ offset + i.val ∧ offset + i.val < 206) ∨ 237 ≤ offset + i.val) :
    slice (rootStatement (withDigest p d)) offset n (by omega) = slice p offset n (by omega) ∧
    slice (withDigest p d) offset n (by omega) = slice p offset n (by omega) := by
  constructor <;> apply congrArg List.ofFn <;> funext i
  · simp [rootStatement, keep i, withDigest, show offset + i.val < 240 by omega]
  · simp [withDigest, show offset + i.val < 240 by omega]

private theorem root_words (p : Row F) (d : Digest F) :
    rootWords (rootStatement (withDigest p d)) = rootWords p ∧
    rootWords (withDigest p d) = rootWords p := by
  have a := preserves_slice p d 190 8 (by decide) (by intro i; omega)
  have b := preserves_slice p d 0 32 (by decide) (by intro i; omega)
  have c := preserves_slice p d 239 1 (by decide) (by intro i; omega)
  have e := preserves_slice p d 198 8 (by decide) (by intro i; omega)
  simp only [rootWords, a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2, and_self]

private theorem written (p : Row F) (d : Digest F) :
    stored (rootStatement (withDigest p d)) = d ∧ stored (withDigest p d) = d := by
  constructor <;> funext i <;> simp [stored, rootStatement, withDigest,
    show 237 ≤ 240 + i.val by omega, show ¬ 240 + i.val < 240 by omega]

public theorem shrink_valid (m : DigestMode) (key : Option (Digest F)) (p q : Row F)
    (h : Shrink H m key p q) :
    q completionSlot = 1 ∧ rootWords q = rootWords p ∧ stored q = H (outputWords m q) := by
  obtain ⟨flag, _, valid, rfl⟩ := h
  have same := root_words p (H (rootWords p))
  have digest := written p (H (rootWords p))
  cases m with
  | root | reduce => exact ⟨flag, rfl, valid⟩
  | reduceToRoot => exact ⟨flag, same.2, digest.2.trans (congrArg H same.2.symm)⟩
  | statement => exact ⟨flag, same.1, digest.1.trans (congrArg H same.1.symm)⟩

omit [Field F] in
private theorem row_eq (p q : Row F) (body : reduceWords p = reduceWords q)
    (tail : stored p = stored q) : p = q := by
  unfold reduceWords slice at body
  have point := List.ofFn_inj.mp body
  funext i
  by_cases h : i.val < 240
  · have e := congrFun point ⟨i.val, h⟩
    simpa using e
  · have e := congrFun tail ⟨i.val - 240, by omega⟩
    simp only [stored] at e
    have idx : (⟨240 + (i.val - 240), by omega⟩ : Fin 248) = i := by
      refine Fin.ext ?_
      change 240 + (i.val - 240) = i.val
      omega
    rw [idx] at e
    exact e

/-- The binding premise concerns just the two actual reduce encodings.
A root digest alone does not supply this premise. -/
public theorem compose_shrink (m : DigestMode) (reduce : m ≠ .root)
    (key : Option (Digest F)) (p seen : Row F)
    (localChecks : AllHold (assert_complete (boundary p) (checkedFlag .reduce p)))
    (emitted : stored p = callerDigest H .reduce p)
    (digestLink : stored (commit .reduce p) = stored seen)
    (binding : H (reduceWords p) = H (reduceWords seen) → reduceWords p = reduceWords seen)
    (checks : shrinkChecks H m key seen) :
    seen = p ∧ checkedFlag .reduce p = 1 ∧ Complete (boundary p) ∧
      Shrink H m key p (shrinkCommit H m seen) := by
  have step := (shrink_iff H m key seen _).mp ⟨checks, rfl⟩
  have words : childWords m seen = reduceWords seen := by
    cases m <;> first | rfl | contradiction
  have valid := step.2.2.1
  rw [words] at valid
  have h : H (reduceWords p) = H (reduceWords seen) :=
    emitted.symm.trans (digestLink.trans valid)
  have same := row_eq p seen (binding h) digestLink
  subst seen
  have done := (root_complete_iff .reduce .shrink p p rfl).mp ⟨localChecks, checks.1⟩
  exact ⟨rfl, done.1, done.2, step⟩

end Proofs.Ziren.ZkmRecursionCircuit
