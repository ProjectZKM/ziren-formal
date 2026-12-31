import Spec.Encoding
import Plonky3Lean.Proofs.Symmetric.Compression
import Plonky3Lean.Lib.Slice

/-! Array and slice lemmas shared by the two big-endian encoders. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Plonky3Lean Plonky3Lean.Proofs.Symmetric
open RustM Spec

namespace ByteWrites
noncomputable section

def blank : Bytes := Std.Array.from (List.replicate 32 0#u8) (by simp)
theorem init_ok :
    core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8 = .ok blank :=
  Lib.repeat_eq _ _ _ (fun _ => rfl) (by decide)

def window (buf : Bytes) (lo hi : Std.Usize) :=
  core.Array.Insts.CoreOpsIndexIndexMut.index_mut
    (core.Slice.Insts.CoreOpsIndexIndexMut
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8))
    buf { start := lo, «end» := hi }

theorem fromWindow (buf : Bytes) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8))
      buf { start := 24#usize } = window buf 24#usize 32#usize := by
  have he : Slice.len (Std.Array.to_slice buf) = 32#usize :=
    UScalar.eq_of_val_eq (by simp [Std.Array.to_slice])
  simp [window, core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_length, Std.Array.to_slice_mut, he]

theorem toWindow (buf : Bytes) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8))
      buf { «end» := 8#usize } = window buf 0#usize 8#usize := by rfl

/-- At the next aligned write, the initialized prefix grows by exactly the input bytes. -/
theorem extendPrefix {n : Std.Usize} (buf : Bytes) (lo hi : Std.Usize)
    (part : Std.Array Std.U8 n) (size : lo.val + n.val = hi.val) (bound : hi.val ≤ 32) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Bytes),
      window buf lo hi = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s (Std.Array.to_slice part)
        = .ok (Std.Array.to_slice part) ∧
      (back (Std.Array.to_slice part)).val.take hi.val = buf.val.take lo.val ++ part.val := by
  obtain ⟨s, back, e, len, post⟩ := array_index_mut_range buf lo hi (by omega) bound
  have hpart : (Std.Array.to_slice part).val.length = hi.val - lo.val := by
    simp [Std.Array.to_slice]; omega
  refine ⟨s, back, e, copy_from_slice_eq _ (fun _ => rfl) _ _ (len.trans hpart.symm), ?_⟩
  rw [post _ hpart]
  have hl : (buf.val.take lo.val ++ (Std.Array.to_slice part).val).length = hi.val := by
    have hbuf : buf.val.length = 32 := by simp
    rw [List.length_append, List.length_take, hpart]; omega
  rw [List.take_left' hl]
  simp [Std.Array.to_slice]

theorem asSlice {n : Std.Usize} (part : Std.Array Std.U8 n) :
    core.array.Array.as_slice part = .ok (Std.Array.to_slice part) := by rfl

theorem be64 (x : Std.U64) :
    core.num.U64.to_be_bytes x = .ok (Std.core.num.U64.to_be_bytes x) := by rfl

theorem be32 (x : Std.U32) :
    core.num.U32.to_be_bytes x = .ok (Std.core.num.U32.to_be_bytes x) := by rfl

/-- An in-bounds word write reads the designated key word and extends the byte prefix. -/
theorem writeWord (k : Key) (buf : Bytes) (i lo hi : Std.Usize)
    (lt : i.val < 8) (x : lo.val = i.val * 4) (y : hi.val = lo.val + 4) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Bytes),
      window buf lo hi = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s
        (Std.Array.to_slice (chunk k i)) = .ok (Std.Array.to_slice (chunk k i)) ∧
      Std.Array.index_usize k i = .ok (k.val[i.val]!) ∧
      (back (Std.Array.to_slice (chunk k i))).val.take hi.val =
        buf.val.take lo.val ++ (chunk k i).val := by
  obtain ⟨s,b,e,c,h⟩ := extendPrefix buf lo hi (chunk k i) (by simp; omega) (by omega)
  have idx := Lib.index_usize_eq' k i (by simpa using lt)
  exact ⟨s,b,e,c,idx,h⟩

end
end ByteWrites
