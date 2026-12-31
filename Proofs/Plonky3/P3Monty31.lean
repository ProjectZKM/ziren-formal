import Spec.Arithmetic
import Plonky3Lean.Proofs.Field.KoalaBear.Arith

/-! Instantiate the scalar Montgomery proofs with the KoalaBear parameters. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open RustM Spec
open Plonky3Lean.Proofs.P3KoalaBear
open p3_monty_31.monty_31.MontyField31.Insts

namespace Proofs.Plonky3.P3Monty31

noncomputable def monty (op : FieldOp) (a b : Element) : RustM Element :=
  match op with
  | .Add => CoreOpsArithAddMontyField31MontyField31.add MontyParams a b
  | .Sub => CoreOpsArithSubMontyField31MontyField31.sub MontyParams a b
  | .Mul => CoreOpsArithMulMontyField31MontyField31.mul MontyParams a b

theorem monty_correct (op : FieldOp) (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    monty op a b ⦃ c => Canonical c ∧ toField c = fieldOp op (toField a) (toField b) ⦄ := by
  cases op with
  | Add => exact koala_bear.KoalaBear.add.toField a b ha hb
  | Sub => exact koala_bear.KoalaBear.sub.toField a b ha hb
  | Mul => exact koala_bear.KoalaBear.mul.toField a b ha hb

/-- Run the P3 constructor, the arithmetic operation, and the canonical decoder.
This is the same sequence used by the native cross-check. -/
noncomputable def canonicalOp (op : FieldOp) (a b : Std.U32) : RustM Std.U32 := do
  let x ← p3_monty_31.monty_31.MontyField31.new MontyParams a
  let y ← p3_monty_31.monty_31.MontyField31.new MontyParams b
  let z ← monty op x y
  p3_monty_31.utils.from_monty MontyParams z.value

end Proofs.Plonky3.P3Monty31
