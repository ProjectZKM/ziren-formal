import Projects.BitcoinStarkVerifier.WhirGc.Proofs
import Projects.Plonky3.P3Monty31.Proofs
import Plonky3Lean.Proofs.Field.KoalaBear.Constants

/-! Cross-implementation agreement for canonical and Montgomery representations. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open RustM Spec
open Plonky3Lean.Proofs.P3KoalaBear
open whir_gc.binary_tape
open Proofs.BitcoinStarkVerifier.WhirGc (operation)
open Proofs.Plonky3.P3Monty31 (monty canonicalOp)

namespace Formal

theorem monty_correct (op : KbOp) (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    monty (operation op) a b ⦃ c => Canonical c ∧
      toField c = fieldOp (operation op) (toField a) (toField b) ⦄ :=
  Proofs.Plonky3.P3Monty31.monty_correct (operation op) a b ha hb

theorem tape_correct (op : KbOp) (a b : Std.U128)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize) :
    op.apply a b ⦃ r => r.val < KoalaBear.fieldSize ∧
      (r.val : KoalaBear.Field) = fieldOp (operation op) a.val b.val ⦄ :=
  Proofs.BitcoinStarkVerifier.WhirGc.tape_correct op a b ha hb

/-- Simulation across two successful executions, including canonical output bounds. -/
theorem arithmetic_agrees (op : KbOp) (a b : Std.U128) (x y : Element)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize)
    (hx : Canonical x) (hy : Canonical y)
    (ax : (a.val : KoalaBear.Field) = toField x) (by' : (b.val : KoalaBear.Field) = toField y) :
    ∃ r z, op.apply a b = .ok r ∧ monty (operation op) x y = .ok z ∧
      r.val < KoalaBear.fieldSize ∧ Canonical z ∧ (r.val : KoalaBear.Field) = toField z := by
  obtain ⟨r, hr, hrc, hre⟩ := Plonky3Lean.Lib.spec_imp_exists (tape_correct op a b ha hb)
  obtain ⟨z, hz, hzc, hze⟩ := Plonky3Lean.Lib.spec_imp_exists (monty_correct op x y hx hy)
  exact ⟨r, z, hr, hz, hrc, hzc, by rw [hre, ax, by', hze]⟩

/-- No representation witness is required. Both computations on canonical inputs
return successfully and yield exactly the same natural number. -/
theorem canonical_agreement (op : KbOp) (a b : Std.U32)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize) :
    ∃ r v, op.apply (UScalar.cast .U128 a) (UScalar.cast .U128 b) = .ok r ∧
      canonicalOp (operation op) a b = .ok v ∧ r.val = v.val ∧ v.val < KoalaBear.fieldSize := by
  obtain ⟨x, ex, hx, hax⟩ := Plonky3Lean.Lib.spec_imp_exists (koala_bear.KoalaBear.new.toField a)
  obtain ⟨y, ey, hy, hby⟩ := Plonky3Lean.Lib.spec_imp_exists (koala_bear.KoalaBear.new.toField b)
  obtain ⟨r, z, er, ez, hr, _, he⟩ :=
    arithmetic_agrees op (UScalar.cast .U128 a) (UScalar.cast .U128 b) x y
      (by simpa using ha) (by simpa using hb) hx hy (by simp [hax]) (by simp [hby])
  obtain ⟨v, ev, hv, hvz⟩ :=
    Plonky3Lean.Lib.spec_imp_exists (koala_bear.KoalaBear.from_monty.toField z)
  refine ⟨r, v, er, by rw [canonicalOp, ex, bind_ok, ey, bind_ok, ez, bind_ok, ev], ?_, hv⟩
  have eq := congrArg ZMod.val (he.trans hvz.symm)
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hv] using eq

/-- **The two-adic generator table.** Plonky3's KoalaBear `TWO_ADIC_GENERATORS` is CompPoly's
    `KoalaBear.twoAdicGenerators`, entry for entry. `Formal.ziren_gen_order` proves the orders of
    that table in `KoalaBear.Ext5`. -/
theorem koalabear_two_adic_table :
    TwoAdicParams.TWO_ADIC_GENERATORS ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Plonky3Lean.Spec.KoalaBear.toField = KoalaBear.twoAdicGenerators ⦄ :=
  TwoAdicParams.TWO_ADIC_GENERATORS.eq_twoAdicGenerators

end Formal
