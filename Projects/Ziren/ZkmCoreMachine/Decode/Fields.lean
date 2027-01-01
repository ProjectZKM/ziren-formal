import Projects.Ziren.ZkmCoreMachine.Decode.Generated
import Plonky3Lean.Lib.Slice
import Plonky3Lean.Lib.Scalar.Bits
import ZirenDet.Spec.Isa

/-! The operations of the extracted decoder on the fields of an instruction word. Each value that
`Instruction::decode_from` computes before its `match` is given as a natural number. The byte
lemmas up to `le_byte` follow `Plonky3Lean.Proofs.Hash.Blake3.Bytes`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM zkm_decode
open Plonky3Lean.Lib

namespace ZirenDet.Decode

/-- The `u32` of value `k`. -/
def u32n (k : ℕ) : Std.U32 := ⟨BitVec.ofNat 32 k⟩

theorem u32n_val {k : ℕ} (h : k < 2 ^ 32) : (u32n k).val = k := by
  show (BitVec.ofNat 32 k).toNat = k
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem eq_u32n {x : Std.U32} {k : ℕ} (h : k < 2 ^ 32) (hx : x.val = k) : x = u32n k :=
  UScalar.eq_of_val_eq (by rw [hx, u32n_val h])

theorem cast_usz_u32 (j : ℕ) (h : j < 2 ^ 32) : UScalar.cast .U32 (usz j) = u32n j :=
  eq_u32n h (by rw [UScalar.cast_val_eq, usz_val h]; exact Nat.mod_eq_of_lt h)

theorem u32n_mul {a b : ℕ} (h : a * b < 2 ^ 32) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (u32n a * u32n b : RustM Std.U32) = .ok (u32n (a * b)) := by
  have hmax : (u32n a).val * (u32n b).val ≤ UScalar.max .U32 := by
    rw [u32n_val ha, u32n_val hb]
    simp only [UScalar.max, UScalarTy.U32_numBits_eq]
    omega
  obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec hmax)
  rw [hz, eq_u32n (x := z) h (by rw [hv, u32n_val ha, u32n_val hb])]

theorem u32n_rem {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    (u32n a % u32n b : RustM Std.U32) = .ok (u32n (a % b)) := by
  obtain ⟨z, hz, hv⟩ := spec_imp_exists
    (UScalar.rem_spec (u32n a) (y := u32n b) (by rw [u32n_val hb]; exact h0))
  rw [hz, eq_u32n (x := z) (k := a % b) (by have := Nat.mod_le a b; omega)
    (by rw [hv, u32n_val ha, u32n_val hb])]

theorem u32n_shr (x : Std.U32) (k : ℕ) (hk : k < 32) :
    (x >>> u32n k : RustM Std.U32) = .ok ⟨x.bv >>> k⟩ := by
  show UScalar.shiftRight_UScalar x _ = _
  simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight, u32n_val (show k < 2 ^ 32 by omega)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show k < UScalarTy.U32.numBits from hk))]
  rfl

theorem le_byte (x : Std.U32) (j : ℕ) (hj : j < 4) :
    CoreModels.core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut x (usz j) =
      .ok (⟨x.bv.extractLsb' (8 * j) 8⟩, x) := by
  unfold CoreModels.core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  rw [show (8#u32 : Std.U32) = u32n 8 from eq_u32n (by norm_num) rfl,
    show (32#u32 : Std.U32) = u32n 32 from eq_u32n (by norm_num) rfl]
  simp only [lift_eq, bind_ok, cast_usz_u32 j (by omega), u32n_mul (show 8 * j < 2 ^ 32 by omega)
    (by norm_num) (by omega), u32n_rem (a := 8 * j) (b := 32) (by omega) (by norm_num) (by norm_num),
    Nat.mod_eq_of_lt (show 8 * j < 32 by omega), u32n_shr x (8 * j) (by omega)]
  have e : UScalar.cast .U8 (⟨x.bv >>> (8 * j)⟩ : Std.U32) = ⟨x.bv.extractLsb' (8 * j) 8⟩ := by
    show (⟨(x.bv >>> (8 * j)).setWidth 8⟩ : Std.U8) = _
    congr 1
  rw [e]

/-- The little-endian bytes of a word. -/
def leBytes (x : Std.U32) : Std.Array Std.U8 4#usize :=
  Std.Array.from ((List.range (4#usize : Std.Usize).val).map fun j => (⟨x.bv.extractLsb' (8 * j) 8⟩ : Std.U8)) (by simp)

theorem to_le_bytes_eq (x : Std.U32) : CoreModels.core.num.U32.to_le_bytes x = .ok (leBytes x) := by
  unfold CoreModels.core.num.U32.to_le_bytes
  rw [array_from_fn_eq 4#usize _ _ _ (fun j hj => le_byte x j hj)]
  rfl

theorem leBytes_first (x : Std.U32) :
    Array.index_usize (leBytes x) 0#usize = .ok (⟨x.bv.setWidth 8⟩ : Std.U8) := by
  rw [index_usize_eq _ _ (by simp [leBytes])]
  simp [leBytes]
  rfl

theorem shr26 (x : Std.U32) : (x >>> 26#i32 : RustM Std.U32) = .ok ⟨x.bv >>> 26⟩ := rfl
theorem shr16 (x : Std.U32) : (x >>> 16#i32 : RustM Std.U32) = .ok ⟨x.bv >>> 16⟩ := rfl
theorem shr21 (x : Std.U32) : (x >>> 21#i32 : RustM Std.U32) = .ok ⟨x.bv >>> 21⟩ := rfl
theorem shr11 (x : Std.U32) : (x >>> 11#i32 : RustM Std.U32) = .ok ⟨x.bv >>> 11⟩ := rfl
theorem shr6 (x : Std.U32) : (x >>> 6#i32 : RustM Std.U32) = .ok ⟨x.bv >>> 6⟩ := rfl
theorem and_bv (x y : Std.U32) : x &&& y = ⟨x.bv &&& y.bv⟩ := rfl
theorem bv_mk (b : BitVec 32) : Std.U32.bv (⟨b⟩ : Std.U32) = b := rfl

/-- The field of `len` bits at bit `lo` of a word. -/
def fld (w : BitVec 32) (lo len : ℕ) : ℕ := w.toNat / 2 ^ lo % 2 ^ len

theorem fld_lt (w : BitVec 32) (lo len : ℕ) : fld w lo len < 2 ^ len := Nat.mod_lt _ (by positivity)

/-- A field as a `u8` and as a `u32`. -/
def f8 (w : BitVec 32) (lo len : ℕ) : Std.U8 := ⟨BitVec.ofNat 8 (fld w lo len)⟩
def f32 (w : BitVec 32) (lo len : ℕ) : Std.U32 := ⟨BitVec.ofNat 32 (fld w lo len)⟩

theorem and_mask (n k : ℕ) : n &&& (2 ^ k - 1) = n % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod n k

theorem f8_val (w : BitVec 32) (lo len : ℕ) (h : len ≤ 8 := by norm_num) :
    (f8 w lo len).val = fld w lo len := by
  show (BitVec.ofNat 8 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (fld_lt w lo len) (Nat.pow_le_pow_right (by norm_num) h))

theorem f32_val (w : BitVec 32) (lo len : ℕ) (h : len ≤ 32 := by norm_num) :
    (f32 w lo len).val = fld w lo len := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (fld_lt w lo len) (Nat.pow_le_pow_right (by norm_num) h))

theorem f8_of_eq {w : BitVec 32} {lo len c : ℕ} (h : fld w lo len = c) :
    f8 w lo len = ⟨BitVec.ofNat 8 c⟩ := by rw [f8, h]

theorem f32_eq {w : BitVec 32} {lo len k : ℕ} (x : Std.U32) (hx : x.val = k) (h : len ≤ 32 := by norm_num) :
    f32 w lo len = x ↔ fld w lo len = k := by
  rw [← hx, ← f32_val w lo len h]
  exact ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩

theorem byte6 (w : BitVec 32) (lo : ℕ) :
    (⟨BitVec.setWidth 8 ((w >>> lo) &&& Std.U32.bv 63#u32)⟩ : Std.U8) = f8 w lo 6 := by
  apply UScalar.eq_of_val_eq
  rw [f8_val w lo 6]
  show (BitVec.setWidth 8 ((w >>> lo) &&& 63#32)).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, fld]
  have := and_mask (w.toNat / 2 ^ lo) 6
  norm_num at this ⊢
  rw [this]
  omega

theorem byte5 (w : BitVec 32) (lo : ℕ) :
    (⟨BitVec.setWidth 8 ((w >>> lo) &&& Std.U32.bv 31#u32)⟩ : Std.U8) = f8 w lo 5 := by
  apply UScalar.eq_of_val_eq
  rw [f8_val w lo 5]
  show (BitVec.setWidth 8 ((w >>> lo) &&& 31#32)).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, fld]
  have := and_mask (w.toNat / 2 ^ lo) 5
  norm_num at this ⊢
  rw [this]
  omega

theorem func6 (w : BitVec 32) :
    (⟨BitVec.setWidth 8 (w &&& Std.U32.bv 63#u32)⟩ : Std.U8) = f8 w 0 6 := by
  have h := byte6 w 0
  rwa [BitVec.ushiftRight_zero] at h

theorem low16 (w : BitVec 32) : (⟨w &&& Std.U32.bv 65535#u32⟩ : Std.U32) = f32 w 0 16 := by
  apply UScalar.eq_of_val_eq
  rw [f32_val w 0 16]
  show (w &&& 65535#32).toNat = _
  have := and_mask w.toNat 16
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, fld]
  norm_num at this ⊢
  exact this

theorem low26 (w : BitVec 32) : (⟨w &&& Std.U32.bv 67108863#u32⟩ : Std.U32) = f32 w 0 26 := by
  apply UScalar.eq_of_val_eq
  rw [f32_val w 0 26]
  show (w &&& 67108863#32).toNat = _
  have := and_mask w.toNat 26
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, fld]
  norm_num at this ⊢
  exact this

theorem widen (w : BitVec 32) (lo len : ℕ) (h : len ≤ 8 := by norm_num) :
    UScalar.cast .U32 (f8 w lo len) = f32 w lo len := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, f8_val w lo len h, f32_val w lo len (by omega)]
  have := fld_lt w lo len
  have : 2 ^ len ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)

theorem narrow (w : BitVec 32) (lo len : ℕ) (h : len ≤ 8 := by norm_num) :
    UScalar.cast .U8 (f32 w lo len) = f8 w lo len := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, f8_val w lo len h, f32_val w lo len (by omega)]
  have := fld_lt w lo len
  have : 2 ^ len ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U8_numBits_eq]; omega)

/-- Sign extension of a 16-bit value to 32 bits, on natural numbers. -/
def sext (n : ℕ) : ℕ := if n < 32768 then n else n + 4294901760

/-- The sign-extended immediate, the branch offset, the upper immediate, the jump target and the
bit-field operand of a word, as the decoder stores them. -/
def sx (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (sext (fld w 0 16))⟩
def br (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (sext (fld w 0 16) * 4)⟩
def lu (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (fld w 0 16 * 65536)⟩
def jt (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (fld w 0 26 * 4)⟩
def bf (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (fld w 11 5 * 32 + fld w 6 5)⟩
def sh5 (w : BitVec 32) : Std.U32 := ⟨BitVec.ofNat 32 (fld w 11 5 * 32)⟩

theorem sext_lt {n : ℕ} (h : n < 65536) : sext n < 4294967296 := by
  unfold sext
  split <;> omega

theorem sx_val (w : BitVec 32) : (sx w).val = sext (fld w 0 16) := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sext_lt (fld_lt w 0 16))

theorem br_val (w : BitVec 32) : (br w).val = sext (fld w 0 16) * 4 % 4294967296 := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]

theorem lu_val (w : BitVec 32) : (lu w).val = fld w 0 16 * 65536 := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have := fld_lt w 0 16
  exact Nat.mod_eq_of_lt (by omega)

theorem jt_val (w : BitVec 32) : (jt w).val = fld w 0 26 * 4 := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have := fld_lt w 0 26
  exact Nat.mod_eq_of_lt (by omega)

theorem bf_val (w : BitVec 32) : (bf w).val = fld w 11 5 * 32 + fld w 6 5 := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have := fld_lt w 11 5
  have := fld_lt w 6 5
  exact Nat.mod_eq_of_lt (by omega)

theorem sh5_val (w : BitVec 32) : (sh5 w).val = fld w 11 5 * 32 := by
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have := fld_lt w 11 5
  exact Nat.mod_eq_of_lt (by omega)

/-- `sign_extend::<16>` on the low half of a word. -/
theorem sign_extend_low (w : BitVec 32) : sign_extend 16#usize (f32 w 0 16) = .ok (sx w) := by
  have spec : sign_extend 16#usize (f32 w 0 16) ⦃ r => r.val = sext (fld w 0 16) ⦄ := by
    have n := fld_lt w 0 16
    have xv := f32_val w 0 16
    unfold sign_extend
    step*
    · have hs : U32.size = 4294967296 := by scalar_tac
      have e2 : i2.val = 16 := by omega
      rw [e2] at i3_post
      have e3 : i3.val = 65536 := by rw [i3_post, hs]; norm_num
      have e4 : i4.val = 65535 := by omega
      have es : signed.val = 65535 <<< 16 := by rw [signed_post, e4, hs]; norm_num
      have e5 : i5.val = 65536 := by rw [i5_post, hs]; norm_num
      have em : mask.val = 2 ^ 16 - 1 := by omega
      have e6 : i6.val = fld w 0 16 := by
        rw [i6_post, UScalar.val_and, em, and_mask, xv]
        exact Nat.mod_eq_of_lt n
      have ne : i1.val ≠ 0 := by
        intro h
        have : i1 = 0#u32 := UScalar.eq_of_val_eq h
        simp_all
      have ei : i.val = 15 := by omega
      rw [i1_post, ei, xv, Nat.shiftRight_eq_div_pow] at ne
      rw [UScalar.val_or, e6, es, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), sext,
        ite_eq_right (by omega)]
      norm_num
      omega
    · have hs : U32.size = 4294967296 := by scalar_tac
      have e5 : i5.val = 65536 := by rw [i5_post, hs]; norm_num
      have em : mask.val = 2 ^ 16 - 1 := by omega
      rename_i hc
      have eq : i1.val = 0 := by simpa using hc
      have ei : i.val = 15 := by omega
      rw [i1_post, ei, xv, Nat.shiftRight_eq_div_pow] at eq
      rw [UScalar.val_and, em, and_mask, xv, Nat.mod_eq_of_lt n, sext, ite_eq_left (by omega)]
  obtain ⟨r, hr, hv⟩ := spec_imp_exists spec
  exact hr.trans (congrArg _ (UScalar.eq_of_val_eq (hv.trans (sx_val w).symm)))


/-- The wrapping shift of the model of `overflowing_shl`. -/
theorem shl_val (x : Std.U32) (s : Std.U32) (k : ℕ) (hs : s.val = k) (hk : k < 32) :
    core.num.U32.overflowing_shl x s =
      .ok (⟨BitVec.ofNat 32 (x.val * 2 ^ k)⟩, false) := by
  unfold core.num.U32.overflowing_shl
  have e : Aeneas.Std.core.num.U32.wrapping_shl x s = ⟨BitVec.ofNat 32 (x.val * 2 ^ k)⟩ := by
    apply UScalar.eq_of_val_eq
    show (x.bv.shiftLeft (s.val % 32)).toNat = (BitVec.ofNat 32 (x.val * 2 ^ k)).toNat
    rw [hs, Nat.mod_eq_of_lt hk, BitVec.toNat_ofNat]
    show (x.bv <<< k).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  rw [e, hs]
  simp only [decide_eq_false (show ¬ 32 ≤ k by omega)]

theorem branch_offset (w : BitVec 32) :
    core.num.U32.overflowing_shl (sx w) 2#u32 = .ok (br w, false) := by
  rw [shl_val (sx w) 2#u32 2 rfl (by norm_num), sx_val]
  rfl

theorem upper (w : BitVec 32) :
    core.num.U32.overflowing_shl (sx w) 16#u32 = .ok (lu w, false) := by
  rw [shl_val (sx w) 16#u32 16 rfl (by norm_num), sx_val]
  have e : BitVec.ofNat 32 (sext (fld w 0 16) * 2 ^ 16) = BitVec.ofNat 32 (fld w 0 16 * 65536) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := fld_lt w 0 16
    unfold sext
    split <;> omega
  rw [e]
  rfl

theorem shl2 (w : BitVec 32) : (f32 w 0 26 <<< 2#i32 : RustM Std.U32) = .ok (jt w) := by
  have spec : (f32 w 0 26 <<< 2#i32 : RustM Std.U32) ⦃ r => r.val = fld w 0 26 * 4 ⦄ := by
    have := fld_lt w 0 26
    have xv := f32_val w 0 26
    step*
  obtain ⟨r, hr, hv⟩ := spec_imp_exists spec
  exact hr.trans (congrArg _ (UScalar.eq_of_val_eq (hv.trans (jt_val w).symm)))

theorem shl5 (w : BitVec 32) : (f32 w 11 5 <<< 5#i32 : RustM Std.U32) = .ok (sh5 w) := by
  have spec : (f32 w 11 5 <<< 5#i32 : RustM Std.U32) ⦃ r => r.val = fld w 11 5 * 32 ⦄ := by
    have := fld_lt w 11 5
    have xv := f32_val w 11 5
    step*
  obtain ⟨r, hr, hv⟩ := spec_imp_exists spec
  exact hr.trans (congrArg _ (UScalar.eq_of_val_eq (hv.trans (sh5_val w).symm)))

theorem field_operand (w : BitVec 32) : sh5 w ||| f32 w 6 5 = bf w := by
  have := fld_lt w 6 5
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, sh5_val, f32_val w 6 5, bf_val,
    show fld w 11 5 * 32 = fld w 11 5 <<< 5 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

theorem is0 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 0#u32 ↔ fld w lo 5 = 0 := f32_eq 0#u32 rfl
theorem is1 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 1#u32 ↔ fld w lo 5 = 1 := f32_eq 1#u32 rfl
theorem is2 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 2#u32 ↔ fld w lo 5 = 2 := f32_eq 2#u32 rfl
theorem is3 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 3#u32 ↔ fld w lo 5 = 3 := f32_eq 3#u32 rfl
theorem is16 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 16#u32 ↔ fld w lo 5 = 16 := f32_eq 16#u32 rfl
theorem is17 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 17#u32 ↔ fld w lo 5 = 17 := f32_eq 17#u32 rfl
theorem is24 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 24#u32 ↔ fld w lo 5 = 24 := f32_eq 24#u32 rfl
theorem is31 (w : BitVec 32) (lo : ℕ) : f32 w lo 5 = 31#u32 ↔ fld w lo 5 = 31 := f32_eq 31#u32 rfl

theorem mk_val (w : BitVec 32) : (⟨w⟩ : Std.U32).val = w.toNat := rfl

theorem f8_val5 (w : BitVec 32) (lo : ℕ) : (f8 w lo 5).val = fld w lo 5 := f8_val w lo 5
theorem f32_val5 (w : BitVec 32) (lo : ℕ) : (f32 w lo 5).val = fld w lo 5 := f32_val w lo 5
theorem f32_val16 (w : BitVec 32) : (f32 w 0 16).val = fld w 0 16 := f32_val w 0 16

/-! The same fields in the ISA model. -/

theorem field_eq (w : BitVec 32) (lo len : ℕ) : Isa.field w lo len = fld w lo len := by
  simp only [Isa.field, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, fld]

theorem reg_val (w : BitVec 32) (lo : ℕ) : (Isa.reg w lo).val = fld w lo 5 := field_eq w lo 5

theorem extract_val (w : BitVec 32) (lo len : ℕ) : (w.extractLsb' lo len).toNat = fld w lo len :=
  field_eq w lo len

theorem sextN_eq (w : BitVec 32) : Isa.sextN (w.extractLsb' 0 16) = sext (fld w 0 16) := by
  have n := fld_lt w 0 16
  have e := extract_val w 0 16
  unfold Isa.sextN Isa.sext16 sext
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, e]
  by_cases h : fld w 0 16 < 32768
  · rw [ite_eq_left h, decide_eq_false (by omega)]
    norm_num
    omega
  · rw [ite_eq_right h, decide_eq_true (by omega)]
    norm_num
    omega

theorem boffN_eq (w : BitVec 32) :
    Isa.boffN (w.extractLsb' 0 16) = sext (fld w 0 16) * 4 % 4294967296 := by
  have h := sextN_eq w
  simp only [Isa.sextN, Isa.sext16] at h
  simp only [Isa.boffN, Isa.boff, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]

/-! The forms in which `simp` leaves the fields of the ISA decoder. -/

theorem shr5N (w : BitVec 32) (lo : ℕ) : w.toNat >>> lo % 32 = fld w lo 5 := by
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem low16N (w : BitVec 32) : w.toNat % 65536 = fld w 0 16 := by
  simp [fld]

theorem upperN (w : BitVec 32) :
    BitVec.toNat (Isa.zext16 (w.extractLsb' 0 16)) <<< 16 % 4294967296 = fld w 0 16 * 65536 := by
  have n := fld_lt w 0 16
  have e := extract_val w 0 16
  simp only [Isa.zext16, Nat.shiftLeft_eq, BitVec.toNat_setWidth, BitVec.zeroExtend, e]
  omega

theorem targetN (w : BitVec 32) :
    (w.toNat % 67108864 % 4294967296) <<< 2 % 4294967296 = fld w 0 26 * 4 := by
  have n := fld_lt w 0 26
  have e : w.toNat % 67108864 = fld w 0 26 := by simp [fld]
  rw [e, Nat.shiftLeft_eq]
  omega

end ZirenDet.Decode
