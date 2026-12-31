import Projects.BitcoinStarkVerifier.WhirGc.Generated
import Lib.Arithmetic
import Plonky3Lean.Lib.RustM

/-! Interpret the three tape instructions using the abstract field operations. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open RustM Spec
open whir_gc.binary_tape

namespace Proofs.BitcoinStarkVerifier.WhirGc

def operation (op : KbOp) : FieldOp :=
  match op with
  | .Add => .Add
  | .Sub => .Sub
  | .Mul => .Mul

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
      (r.val : KoalaBear.Field) = fieldOp (operation op) a.val b.val ⦄ := by
  have hsize : KoalaBear.fieldSize = 2130706433 := rfl
  have hmax : UScalar.max .U128 = 340282366920938463463374607431768211455 := UScalar.max_UScalarTy_U128_eq.trans U128.max_eq
  cases op with
  | Add =>
    obtain ⟨c, hc, hv, _⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.add_bv_spec (x := a) (y := b) (by omega))
    change c.val = a.val + b.val at hv
    simp only [KbOp.apply, operation, fieldOp, hc, bind_ok]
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
    simp only [KbOp.apply, operation, fieldOp, hs, hc, bind_ok]
    refine WP.spec_mono (reduce c) ?_
    rintro r ⟨hr, he⟩
    exact ⟨hr, by rw [he, hd, Nat.cast_sub hle, hv, Nat.cast_add, ZMod.natCast_self, add_zero]⟩
  | Mul =>
    have hprod := Nat.mul_lt_mul'' ha hb
    obtain ⟨c, hc, hv⟩ := Plonky3Lean.Lib.spec_imp_exists
      (UScalar.mul_spec (x := a) (y := b)
        (by exact le_trans hprod.le (by rw [hsize, hmax]; decide)))
    change c.val = a.val * b.val at hv
    simp only [KbOp.apply, operation, fieldOp, hc, bind_ok]
    refine WP.spec_mono (reduce c) ?_
    rintro r ⟨hr, he⟩
    exact ⟨hr, by rw [he, hv, Nat.cast_mul]⟩

end Proofs.BitcoinStarkVerifier.WhirGc
