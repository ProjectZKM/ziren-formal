import Projects.ZirenMetis.MetisAggregation.Generated
import Lib.ByteWrites

/-! The projected DA range and the specialized key encoder in metis-aggregation. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Spec ByteWrites metis_aggregation metis_da

namespace Proofs.ZirenMetis.MetisAggregation
noncomputable section

theorem range_correct (f l : DaPublicValues) :
    ∃ r, range_word f l = .ok r ∧ r.val =
      rangeBytes f.startHeight l.endHeight f.startExecutionTime l.endExecutionTime := by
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
  · rw [List.take_of_length_le (by simp)] at h3
    rw [h3, h2, h1, h]
    simp [rangeBytes, x, y, z, w]

set_option maxHeartbeats 1600000 in
theorem vkey_correct (k : Key) :
    ∃ out, vkey_commitment k = .ok out ∧ out.val = keyBytes k := by
  obtain ⟨s0,b0,e0,c0,i0,h0⟩ := writeWord k blank
    0#usize 0#usize 4#usize (by decide) rfl rfl
  obtain ⟨s1,b1,e1,c1,i1,h1⟩ := writeWord k (b0 (Std.Array.to_slice (chunk k 0#usize)))
    1#usize 4#usize 8#usize (by decide) rfl rfl
  obtain ⟨s2,b2,e2,c2,i2,h2⟩ := writeWord k (b1 (Std.Array.to_slice (chunk k 1#usize)))
    2#usize 8#usize 12#usize (by decide) rfl rfl
  obtain ⟨s3,b3,e3,c3,i3,h3⟩ := writeWord k (b2 (Std.Array.to_slice (chunk k 2#usize)))
    3#usize 12#usize 16#usize (by decide) rfl rfl
  obtain ⟨s4,b4,e4,c4,i4,h4⟩ := writeWord k (b3 (Std.Array.to_slice (chunk k 3#usize)))
    4#usize 16#usize 20#usize (by decide) rfl rfl
  obtain ⟨s5,b5,e5,c5,i5,h5⟩ := writeWord k (b4 (Std.Array.to_slice (chunk k 4#usize)))
    5#usize 20#usize 24#usize (by decide) rfl rfl
  obtain ⟨s6,b6,e6,c6,i6,h6⟩ := writeWord k (b5 (Std.Array.to_slice (chunk k 5#usize)))
    6#usize 24#usize 28#usize (by decide) rfl rfl
  obtain ⟨s7,b7,e7,c7,i7,h7⟩ := writeWord k (b6 (Std.Array.to_slice (chunk k 6#usize)))
    7#usize 28#usize 32#usize (by decide) rfl rfl
  refine ⟨b7 (Std.Array.to_slice (chunk k 7#usize)), ?_, ?_⟩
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
end Proofs.ZirenMetis.MetisAggregation
