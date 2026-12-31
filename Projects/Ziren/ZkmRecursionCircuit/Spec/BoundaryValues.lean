module

@[expose] public section

namespace Spec.Ziren

/-- Projection of the public values read by the local completion checks.
The completion flag is a separate argument of the Rust builder. -/
structure BoundaryValues (F : Type) where
  next_pc : F
  start_shard : F
  next_shard : F
  contains_execution_shard : F
  start_execution_shard : F
  start_reconstruct_deferred_digest : Fin 8 → F
  end_reconstruct_deferred_digest : Fin 8 → F
  deferred_proofs_digest : Fin 8 → F
  global_chain_start : Fin 8 → F
  global_chain_end : Fin 8 → F
  global_h_star : Fin 8 → F
  global_pow_witness : F
  global_sum : Fin 5 → F

end Spec.Ziren
