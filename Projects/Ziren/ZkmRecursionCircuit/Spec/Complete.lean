module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.BoundaryValues

@[expose] public section

namespace Spec.Ziren

/-- Boundary conditions for a completed segment. A nonzero proof-of-work
witness additionally binds the chain to the global challenge digest. -/
def Complete {F : Type} [Zero F] [One F] (p : BoundaryValues F) : Prop :=
  p.next_pc = 0 ∧
  p.start_shard = 1 ∧
  p.next_shard ≠ 1 ∧
  p.contains_execution_shard = 1 ∧
  p.start_execution_shard = 1 ∧
  (∀ i, p.start_reconstruct_deferred_digest i = 0) ∧
  (∀ i, p.end_reconstruct_deferred_digest i = p.deferred_proofs_digest i) ∧
  (∀ i, p.global_chain_start i = p.global_chain_end i ∧
    (p.global_pow_witness ≠ 0 → p.global_chain_start i = p.global_h_star i)) ∧
  (∀ i, p.global_sum i = 0)

end Spec.Ziren
