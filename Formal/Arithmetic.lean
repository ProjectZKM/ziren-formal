import Kernels.Extraction
import Plonky3Lean.Proofs.Field.KoalaBear.Arith

/-! Two encodings of the same field. The tape uses canonical integers. Ziren
and Metis use the Plonky3 Montgomery representation. The bridge compares the
decoded results, never the raw words of the Montgomery product. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open Plonky3Lean.Proofs.P3KoalaBear
open kernels
open p3_monty_31.monty_31.MontyField31.Insts
open RustM

namespace Formal

noncomputable def fieldOp (op : KbOp) (x y : KoalaBear.Field) : KoalaBear.Field :=
  match op with
  | .Add => x + y
  | .Sub => x - y
  | .Mul => x * y

noncomputable def monty (op : KbOp) (a b : Element) : RustM Element :=
  match op with
  | .Add => CoreOpsArithAddMontyField31MontyField31.add MontyParams a b
  | .Sub => CoreOpsArithSubMontyField31MontyField31.sub MontyParams a b
  | .Mul => CoreOpsArithMulMontyField31MontyField31.mul MontyParams a b

theorem monty_correct (op : KbOp) (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    monty op a b ⦃ c => Canonical c ∧ toField c = fieldOp op (toField a) (toField b) ⦄ := by
  cases op with
  | Add => exact koala_bear.KoalaBear.add.toField a b ha hb
  | Sub => exact koala_bear.KoalaBear.sub.toField a b ha hb
  | Mul => exact koala_bear.KoalaBear.mul.toField a b ha hb

private theorem prime : KB_PRIME.val = KoalaBear.fieldSize := by
  unfold KB_PRIME
  rfl

private theorem reduce (x : Std.U128) :
    x % KB_PRIME ⦃ r => r.val < KoalaBear.fieldSize ∧
      (r.val : KoalaBear.Field) = (x.val : KoalaBear.Field) ⦄ := by
  have hp : 0 < KoalaBear.fieldSize := by decide
  refine WP.spec_mono (UScalar.rem_spec x (y := KB_PRIME) (by rw [prime]; exact hp.ne')) ?_
  intro r hr
  change r.val = x.val % KB_PRIME.val at hr
  rw [hr, prime]
  exact ⟨Nat.mod_lt _ hp, ZMod.natCast_mod _ _⟩

/-- The checked Rust u128 operations succeed for every pair of canonical inputs. -/
theorem tape_correct (op : KbOp) (a b : Std.U128)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize) :
    op.apply a b ⦃ r => r.val < KoalaBear.fieldSize ∧
      (r.val : KoalaBear.Field) = fieldOp op a.val b.val ⦄ := by
  have hsize : KoalaBear.fieldSize = 2130706433 := rfl
  have hmax : UScalar.max .U128 = 340282366920938463463374607431768211455 := UScalar.max_UScalarTy_U128_eq.trans U128.max_eq
  cases op with
  | Add =>
    obtain ⟨c, hc, hv, _⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.add_bv_spec (x := a) (y := b) (by omega))
    change c.val = a.val + b.val at hv
    simp only [KbOp.apply, fieldOp, hc, bind_ok]
    refine WP.spec_mono (reduce c) ?_
    rintro r ⟨hr, he⟩
    exact ⟨hr, by rw [he, hv, Nat.cast_add]⟩
  | Sub =>
    obtain ⟨s, hs, hv, _⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.add_bv_spec (x := a) (y := KB_PRIME) (by rw [prime]; omega))
    change s.val = a.val + KB_PRIME.val at hv
    rw [prime] at hv
    obtain ⟨c, hc, hd, hle, _⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.sub_bv_spec (x := s) (y := b) (by omega))
    simp only [KbOp.apply, fieldOp, hs, hc, bind_ok]
    refine WP.spec_mono (reduce c) ?_
    rintro r ⟨hr, he⟩
    exact ⟨hr, by rw [he, hd, Nat.cast_sub hle, hv, Nat.cast_add, ZMod.natCast_self, add_zero]⟩
  | Mul =>
    have hprod := Nat.mul_lt_mul'' ha hb
    obtain ⟨c, hc, hv⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.mul_spec (x := a) (y := b)
        (by exact le_trans hprod.le (by rw [hsize, hmax]; decide)))
    change c.val = a.val * b.val at hv
    simp only [KbOp.apply, fieldOp, hc, bind_ok]
    refine WP.spec_mono (reduce c) ?_
    rintro r ⟨hr, he⟩
    exact ⟨hr, by rw [he, hv, Nat.cast_mul]⟩

/-- Simulation across two successful executions, including canonical output bounds. -/
theorem arithmetic_agrees (op : KbOp) (a b : Std.U128) (x y : Element)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize)
    (hx : Canonical x) (hy : Canonical y)
    (ax : (a.val : KoalaBear.Field) = toField x) (by' : (b.val : KoalaBear.Field) = toField y) :
    ∃ r z, op.apply a b = .ok r ∧ monty op x y = .ok z ∧
      r.val < KoalaBear.fieldSize ∧ Canonical z ∧ (r.val : KoalaBear.Field) = toField z := by
  obtain ⟨r, hr, hrc, hre⟩ := Plonky3Lean.Lib.spec_imp_exists (tape_correct op a b ha hb)
  obtain ⟨z, hz, hzc, hze⟩ := Plonky3Lean.Lib.spec_imp_exists (monty_correct op x y hx hy)
  exact ⟨r, z, hr, hz, hrc, hzc, by rw [hre, ax, by', hze]⟩

/-- Run the P3 constructor, the arithmetic operation, and the canonical decoder.
This is the same sequence used by the native cross-check. -/
noncomputable def canonicalOp (op : KbOp) (a b : Std.U32) : RustM Std.U32 := do
  let x ← p3_monty_31.monty_31.MontyField31.new MontyParams a
  let y ← p3_monty_31.monty_31.MontyField31.new MontyParams b
  let z ← monty op x y
  p3_monty_31.utils.from_monty MontyParams z.value

/-- No representation witness is required. Both computations on canonical inputs
return successfully and yield exactly the same natural number. -/
theorem canonical_agreement (op : KbOp) (a b : Std.U32)
    (ha : a.val < KoalaBear.fieldSize) (hb : b.val < KoalaBear.fieldSize) :
    ∃ r v, op.apply (UScalar.cast .U128 a) (UScalar.cast .U128 b) = .ok r ∧
      canonicalOp op a b = .ok v ∧ r.val = v.val ∧ v.val < KoalaBear.fieldSize := by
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

end Formal
