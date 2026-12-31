module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Challenger
public import ToCompPoly.Fields.KoalaBear.Quintic

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Challenger
open Spec.Ziren.Jagged KoalaBear Polynomial

/-- The power basis of the extension by `X ^ 5 + X ^ 2 - 1`. -/
noncomputable def quintic : Module.Basis (Fin 5) Base (AdjoinRoot quinticPoly) :=
  (AdjoinRoot.powerBasis' quinticPoly_monic).basis.reindex (finCongr quinticPoly_natDegree)

/-- The basis consists of the powers used by the pinned Rust field. -/
theorem quintic_power (i : Fin 5) : quintic i = AdjoinRoot.root quinticPoly ^ i.val := by
  simp only [quintic, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rfl

/-- The coordinates are the coefficients stored in ascending order. -/
theorem quintic_coeffs (cs : Fin 5 → Base) :
    coords quintic (ofQuinticCoeffs (List.ofFn cs)) = List.ofFn cs := by
  symm
  rw [← combine_iff, combine_sum]
  simp [Fin.sum_univ_five, quintic_power, ofQuinticCoeffs, CoeffList.toPoly, List.ofFn_succ,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  ring

end Proofs.Ziren.ZkmRecursionCircuit.Challenger
