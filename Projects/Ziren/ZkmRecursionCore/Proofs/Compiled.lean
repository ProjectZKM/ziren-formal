module

public import Projects.Ziren.ZkmRecursionCore.Generated.Compiled
public import Projects.Ziren.ZkmRecursionCore.Proofs.Lowering

@[expose] public section

/-! The compiler model returns the instructions of the pinned compiler, with
its addresses and read counts, on a program with every accepted operation and
on the completion checks. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler

/-- Equality of instructions. Operand tuples are compared as lists, which the kernel evaluates. -/
def same : Op Nat → Op Nat → Bool
  | .base o a b c m, .base o' a' b' c' m' | .ext o a b c m, .ext o' a' b' c' m' =>
    decide (o = o') && a == a' && b == b' && c == c' && m == m'
  | .select a b c d e f g, .select a' b' c' d' e' f' g' =>
    a == a' && b == b' && c == c' && d == d' && e == e' && f == f' && g == g'
  | .write a v m, .write a' v' m' | .read a v m, .read a' v' m' =>
    a == a' && List.ofFn v == List.ofFn v' && m == m'
  | .hint a m, .hint a' m' => a == a' && m == m'
  | .limbs x o, .limbs x' o' => x == x' && List.ofFn o == List.ofFn o'
  | .prefix a b c d e f g h, .prefix a' b' c' d' e' f' g' h' =>
    a == a' && b == b' && c == c' && d == d' && e == e' && f == f' && g == g' && h == h'
  | .commit i a, .commit i' a' => i == i' && a == a'
  | .permute i o, .permute i' o' => List.ofFn i == List.ofFn i' && List.ofFn o == List.ofFn o'
  | _, _ => false

theorem same_eq {a b : Op Nat} (h : same a b = true) : a = b := by
  cases a <;> cases b <;>
    simp_all only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.ofFn_inj,
      Bool.false_eq_true]

def sameAll : List (Op Nat) → List (Op Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameAll as bs
  | _, _ => false

theorem sameAll_eq : ∀ {as bs : List (Op Nat)}, sameAll as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameAll, Bool.and_eq_true] at h
    rw [same_eq h.1, sameAll_eq h.2]
  | [], _ :: _, h => by simp [sameAll] at h
  | _ :: _, [], h => by simp [sameAll] at h

/-- The model returns `ops` after fewer than `2 ^ 30` counted reads. -/
def reproduces (prog : List Ir) (ops : List (Op Nat)) : Bool :=
  match compile prog with
  | some out => sameAll out.ops ops && decide (out.state.log.length < 2 ^ 30)
  | none => false

theorem reproduces_spec {prog : List Ir} {ops : List (Op Nat)} (h : reproduces prog ops = true) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧ out.state.log.length < 2 ^ 30 := by
  unfold reproduces at h
  split at h
  · next out e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨out, e, sameAll_eq h.1, h.2⟩
  · simp at h

set_option maxRecDepth 100000 in
theorem coverage_eq : reproduces compiled.coverageIr compiled.coverageOps = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem completion_eq : reproduces compiled.completionIr compiled.completionOps = true := by
  decide +kernel

end Proofs.Ziren.ZkmRecursionCore
