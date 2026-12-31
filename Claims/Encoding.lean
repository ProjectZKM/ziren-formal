import Projects.Ziren.ZkmProver.Proofs
import Projects.ZirenMetis.MetisAggregation.Proofs

/-! Public encoding claims composed over a common byte specification. -/
open Aeneas Aeneas.Std Spec
open zkm_prover.utils metis_aggregation metis_da

namespace Formal

theorem range_correct (f l : DaPublicValues) :
    ∃ r, range_word f l = .ok r ∧ r.val =
      rangeBytes f.startHeight l.endHeight f.startExecutionTime l.endExecutionTime :=
  Proofs.ZirenMetis.MetisAggregation.range_correct f l

/-- Both implementations return exactly the eight big-endian words. -/
theorem key_agrees (k : Key) :
    ∃ out, words_to_bytes_be k = .ok out ∧ vkey_commitment k = .ok out ∧ out.val = keyBytes k := by
  obtain ⟨x, hx, ex⟩ := Proofs.Ziren.ZkmProver.words_correct k
  obtain ⟨y, hy, ey⟩ := Proofs.ZirenMetis.MetisAggregation.vkey_correct k
  have eq : x = y := Std.Array.ext x y (ex.trans ey.symm)
  exact ⟨x, hx, by rw [eq, hy], ex⟩

end Formal
