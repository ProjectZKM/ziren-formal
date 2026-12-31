import Kernels.Extraction
import Plonky3Lean.Proofs.Symmetric.Compression
import Plonky3Lean.Lib.Range
import Plonky3Lean.Lib.Slice

/-! Byte-level correspondence on the four-field projection of Metis DA public
values. The vkey function is the eight-copy specialization of the zip loop. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Plonky3Lean Plonky3Lean.Proofs.Symmetric
open RustM kernels

namespace Formal
noncomputable section

abbrev Bytes := Std.Array Std.U8 32#usize
abbrev Key := Std.Array Std.U32 8#usize

private def blank : Bytes := Std.Array.from (List.replicate 32 0#u8) (by simp)
private theorem init_ok :
    core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8 = .ok blank :=
  Lib.repeat_eq _ _ _ (fun _ => rfl) (by decide)

private def window (buf : Bytes) (lo hi : Std.Usize) :=
  core.Array.Insts.CoreOpsIndexIndexMut.index_mut
    (core.Slice.Insts.CoreOpsIndexIndexMut
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8))
    buf { start := lo, «end» := hi }

private theorem fromWindow (buf : Bytes) :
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

private theorem toWindow (buf : Bytes) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Std.U8))
      buf { «end» := 8#usize } = window buf 0#usize 8#usize := by rfl

/-- At the next aligned write, the initialized prefix grows by exactly the input bytes. -/
private theorem extendPrefix {n : Std.Usize} (buf : Bytes) (lo hi : Std.Usize)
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

private theorem asSlice {n : Std.Usize} (part : Std.Array Std.U8 n) :
    core.array.Array.as_slice part = .ok (Std.Array.to_slice part) := by rfl

private theorem be64 (x : Std.U64) :
    core.num.U64.to_be_bytes x = .ok (Std.core.num.U64.to_be_bytes x) := by rfl

private theorem be32 (x : Std.U32) :
    core.num.U32.to_be_bytes x = .ok (Std.core.num.U32.to_be_bytes x) := by rfl

def rangeBytes (f l : DaPublicValues) : List Std.U8 :=
  (Std.core.num.U64.to_be_bytes f.startHeight).val ++
  (Std.core.num.U64.to_be_bytes l.endHeight).val ++
  (Std.core.num.U64.to_be_bytes f.startExecutionTime).val ++
  (Std.core.num.U64.to_be_bytes l.endExecutionTime).val

theorem range_correct (f l : DaPublicValues) :
    ∃ r, range_word f l = .ok r ∧ r.val = rangeBytes f l := by
  let x := Std.core.num.U64.to_be_bytes f.startHeight
  let y := Std.core.num.U64.to_be_bytes l.endHeight
  let z := Std.core.num.U64.to_be_bytes f.startExecutionTime
  let w := Std.core.num.U64.to_be_bytes l.endExecutionTime
  obtain ⟨s,b,e,c,h⟩ := extendPrefix blank 0#usize 8#usize x rfl (by decide)
  obtain ⟨s1,b1,e1,c1,h1⟩ := extendPrefix (b (Std.Array.to_slice x)) 8#usize 16#usize y rfl (by decide)
  obtain ⟨s2,b2,e2,c2,h2⟩ := extendPrefix (b1 (Std.Array.to_slice y)) 16#usize 24#usize z rfl (by decide)
  obtain ⟨s3,b3,e3,c3,h3⟩ := extendPrefix (b2 (Std.Array.to_slice z)) 24#usize 32#usize w rfl le_rfl
  refine ⟨b3 (Std.Array.to_slice w), ?_, ?_⟩
  · unfold window at e e1 e2 e3
    simp [range_word, init_ok, bind_ok, toWindow, fromWindow, be64, asSlice,
      core.convert.From.Blanket.from, window, e, c, e1, c1, e2, c2, e3, c3, x, y, z, w]
  · rw [List.take_of_length_le (by simp) ] at h3
    rw [h3, h2, h1, h]
    simp [rangeBytes, x, y, z, w]


private theorem open_loop (k : Key) (it : core.ops.range.Range Std.Usize) (buf : Bytes) :
    words_to_bytes_be_loop it k buf = (do
      let r ← words_to_bytes_be_loop.body k it buf
      match r with
      | ControlFlow.cont (it', buf') => words_to_bytes_be_loop it' k buf'
      | ControlFlow.done x => RustM.ok x) := by
  conv => lhs; rw [words_to_bytes_be_loop, loop]
  apply congrArg
  funext r
  rcases r with ⟨it', buf'⟩ | x <;> rfl

private theorem stop (k : Key) (buf : Bytes) :
    words_to_bytes_be_loop { start := 8#usize, «end» := 8#usize } k buf = .ok buf := by
  rw [open_loop]
  simp [words_to_bytes_be_loop.body, core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    Lib.range_stop]

def chunk (k : Key) (i : Std.Usize) : Std.Array Std.U8 4#usize :=
  Std.core.num.U32.to_be_bytes (k.val[i.val]!)

/-- A Ziren iteration and a specialized Metis copy have the same effect on the buffer. -/
private theorem advance (k : Key) (buf : Bytes) (i j lo hi : Std.Usize)
    (lt : i.val < 8) (next : j.val = i.val + 1)
    (x : lo.val = i.val * 4) (y : hi.val = j.val * 4) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Bytes),
      window buf lo hi = .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s
        (Std.Array.to_slice (chunk k i)) = .ok (Std.Array.to_slice (chunk k i)) ∧
      Std.Array.index_usize k i = .ok (k.val[i.val]!) ∧
      (back (Std.Array.to_slice (chunk k i))).val.take hi.val =
        buf.val.take lo.val ++ (chunk k i).val ∧
      words_to_bytes_be_loop { start := i, «end» := 8#usize } k buf =
        words_to_bytes_be_loop { start := j, «end» := 8#usize } k
          (back (Std.Array.to_slice (chunk k i))) := by
  obtain ⟨s,b,e,c,h⟩ := extendPrefix buf lo hi (chunk k i) (by simp; omega) (by omega)
  have idx := Lib.index_usize_eq' k i (by simpa using lt)
  refine ⟨s,b,e,c,idx,h,?_⟩
  obtain ⟨i',ni,hi'⟩ := Lib.range_next_some i 8#usize lt
  have eq : i' = j := UScalar.eq_of_val_eq (hi'.trans next.symm)
  subst i'
  obtain ⟨j',ej,hj⟩ := usize_add_one i (by scalar_tac)
  have eq : j' = j := UScalar.eq_of_val_eq (hj.trans next.symm)
  subst j'
  obtain ⟨l,el,hl⟩ := usize_mul_ok i 4#usize (by scalar_tac)
  have eq : l = lo := UScalar.eq_of_val_eq (by simpa [x] using hl)
  subst l
  obtain ⟨r,er,hr⟩ := usize_mul_ok j 4#usize (by scalar_tac)
  have eq : r = hi := UScalar.eq_of_val_eq (by simpa [y] using hr)
  subst r
  unfold window at e
  simp [chunk] at c
  rw [open_loop]
  simp [words_to_bytes_be_loop.body, core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    ni, idx, be32, el, ej, er, e, asSlice, c, chunk]

def keyBytes (k : Key) : List Std.U8 :=
  (chunk k 0#usize).val ++
  (chunk k 1#usize).val ++
  (chunk k 2#usize).val ++
  (chunk k 3#usize).val ++
  (chunk k 4#usize).val ++
  (chunk k 5#usize).val ++
  (chunk k 6#usize).val ++
  (chunk k 7#usize).val

set_option maxHeartbeats 1600000 in
/-- All eight u32 words are represented, most significant byte first. -/
theorem key_agrees (k : Key) :
    ∃ out, words_to_bytes_be k = .ok out ∧ vkey_commitment k = .ok out ∧ out.val = keyBytes k := by
  obtain ⟨s0,b0,e0,c0,i0,h0,z0⟩ := advance k blank
    0#usize 1#usize 0#usize 4#usize (by decide) rfl rfl rfl
  obtain ⟨s1,b1,e1,c1,i1,h1,z1⟩ := advance k (b0 (Std.Array.to_slice (chunk k 0#usize)))
    1#usize 2#usize 4#usize 8#usize (by decide) rfl rfl rfl
  obtain ⟨s2,b2,e2,c2,i2,h2,z2⟩ := advance k (b1 (Std.Array.to_slice (chunk k 1#usize)))
    2#usize 3#usize 8#usize 12#usize (by decide) rfl rfl rfl
  obtain ⟨s3,b3,e3,c3,i3,h3,z3⟩ := advance k (b2 (Std.Array.to_slice (chunk k 2#usize)))
    3#usize 4#usize 12#usize 16#usize (by decide) rfl rfl rfl
  obtain ⟨s4,b4,e4,c4,i4,h4,z4⟩ := advance k (b3 (Std.Array.to_slice (chunk k 3#usize)))
    4#usize 5#usize 16#usize 20#usize (by decide) rfl rfl rfl
  obtain ⟨s5,b5,e5,c5,i5,h5,z5⟩ := advance k (b4 (Std.Array.to_slice (chunk k 4#usize)))
    5#usize 6#usize 20#usize 24#usize (by decide) rfl rfl rfl
  obtain ⟨s6,b6,e6,c6,i6,h6,z6⟩ := advance k (b5 (Std.Array.to_slice (chunk k 5#usize)))
    6#usize 7#usize 24#usize 28#usize (by decide) rfl rfl rfl
  obtain ⟨s7,b7,e7,c7,i7,h7,z7⟩ := advance k (b6 (Std.Array.to_slice (chunk k 6#usize)))
    7#usize 8#usize 28#usize 32#usize (by decide) rfl rfl rfl
  refine ⟨b7 (Std.Array.to_slice (chunk k 7#usize)), ?_, ?_, ?_⟩
  · rw [words_to_bytes_be, init_ok, bind_ok, z0, z1, z2, z3, z4, z5, z6, z7, stop]
  · unfold window at e0 e1 e2 e3 e4 e5 e6 e7
    simp [chunk] at e1 e2 e3 e4 e5 e6 e7 c0 c1 c2 c3 c4 c5 c6 c7
    simp [vkey_commitment, init_ok, be32, asSlice, core.convert.From.Blanket.from, chunk,
      e0, e1, e2, e3, e4, e5, e6, e7,
      i0, i1, i2, i3, i4, i5, i6, i7,
      c0, c1, c2, c3, c4, c5, c6, c7]
  · rw [List.take_of_length_le (by simp)] at h7
    rw [h7, h6, h5, h4, h3, h2, h1, h0]
    simp [keyBytes]

end
end Formal
