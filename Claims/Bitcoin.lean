import Claims.Arithmetic
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Tape

/-! Checked execution of the live KoalaBear fragment of the Bitcoin tape. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape
open Proofs.BitcoinStarkVerifier.WhirGc (operation)
open Proofs.BitcoinStarkVerifier.WhirGc.Tape
open Proofs.Plonky3.P3Monty31 (canonicalOp)

namespace Formal

/-- This equivalence needs only the origin and width invariants of the two
words. In particular a narrow input still has to pass the low-word check. -/
theorem tape_operands (op : KbOp) (x y : Cell) (hx : x.Valid) (hy : y.Valid) :
    (dispatch op x.shape y.shape).Accepts x y ↔
      x.value.val < KoalaBear.fieldSize ∧ y.value.val < KoalaBear.fieldSize :=
  guards_iff op x y hx hy

private theorem narrow {x : Std.U128} (h : x.val < KoalaBear.fieldSize) :
    (UScalar.cast .U32 x).val = x.val ∧ UScalar.cast .U128 (UScalar.cast .U32 x) = x := by
  have hv := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (lt_trans h (by decide))
  exact ⟨hv, UScalar.eq_of_val_eq (by rw [U32.cast_U128_val_eq, hv])⟩

/-- An accepted trace preserves canonical results, and every arithmetic
result is the same integer obtained by canonical Plonky3 evaluation. -/
theorem tape_execution {g : Gates} {s t : List Cell} {es : List Event}
    (hg : Implements g) (hs : Valid s) (h : Run dispatch g s es t) :
    Valid t ∧ t = s ++ es.map Event.out ∧ ∀ e ∈ es, Sound e ∧
      ∃ v, canonicalOp (operation e.op) (UScalar.cast .U32 e.x.value)
        (UScalar.cast .U32 e.y.value) = .ok v ∧ e.out.value.val = v.val := by
  obtain ⟨ht, eq, sound⟩ := run_sound hg hs h
  refine ⟨ht, eq, ?_⟩
  intro e he
  have ok := sound e he
  obtain ⟨hx, x⟩ := narrow ok.1
  obtain ⟨hy, y⟩ := narrow ok.2.1
  obtain ⟨r, v, hr, hv, same, _⟩ :=
    canonical_agreement e.op (UScalar.cast .U32 e.x.value) (UScalar.cast .U32 e.y.value)
      (by rw [hx]; exact ok.1) (by rw [hy]; exact ok.2.1)
  rw [x, y, ok.2.2.2.2.1] at hr
  have ev := RustM.ok_injective hr
  exact ⟨ok, v, hv, by rwa [ev]⟩

end Formal
