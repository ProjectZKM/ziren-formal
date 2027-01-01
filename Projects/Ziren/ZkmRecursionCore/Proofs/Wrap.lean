module

public import Projects.Ziren.ZkmRecursionCore.Generated.Wrap
public import Projects.Ziren.ZkmRecursionCore.Proofs.HashSample

@[expose] public section

/-! The hash chip of the wrap machine, which is built with degree 9, and further
evaluations of the host permutation. -/
namespace Proofs.Ziren.ZkmRecursionCore.Hash
open Spec.Ziren.Machine Spec.Ziren.Machine.Hash zkm_recursion_core.chips

variable {K : Type} [Field K]

def ninth (x : K) : K := x * x * x * x * x * x * x * x * x

set_option maxRecDepth 100000 in
/-- The two degrees differ in the first constraint, which compares a power of the
first column with itself. -/
theorem wrap_constraints_eq (p m v : Nat → K) :
    Poseidon2Wide9.constraints p m v = (ninth (m 0) - ninth (m 0)) :: (checks m).tail := by
  kernel_refl

/-- Both degrees have the same satisfying rows. -/
theorem wrap_iff (p m v : Nat → K) :
    (∀ x ∈ Poseidon2Wide9.constraints p m v, x = 0) ↔
      ∀ x ∈ Poseidon2Wide.constraints p m v, x = 0 := by
  rw [wrap_constraints_eq, constraints_eq, checks]
  simp only [List.tail_cons, List.forall_mem_cons, sub_self, true_and]

theorem wrap_sends (p m : Nat → K) : Poseidon2Wide9.sends p m = Poseidon2Wide.sends p m := rfl

omit [Field K] in
theorem wrap_receives (p m : Nat → K) :
    Poseidon2Wide9.receives p m = Poseidon2Wide.receives p m := rfl

set_option maxRecDepth 100000 in
/-- The permutation agrees with the host transcript on the further inputs. -/
theorem samples_eq : ∀ s ∈ samples,
    List.ofFn (permutation constants fun i => (s.1.getD i 0 : Base)) = s.2.map Nat.cast := by
  have h : samples.all (fun s => evaluate (fun t => decide (List.ofFn t = s.2.map Nat.cast))
      (rounds constants) (fun i => (s.1.getD i 0 : Base))) = true := by decide +kernel
  intro s hs
  have h := List.all_eq_true.mp h s hs
  rw [evaluate_eq] at h
  rw [rounds_eq]
  exact of_decide_eq_true h

end Proofs.Ziren.ZkmRecursionCore.Hash
