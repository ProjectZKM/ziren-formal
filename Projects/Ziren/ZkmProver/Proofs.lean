import Projects.Ziren.ZkmProver.Generated
import Lib.ByteWrites
import Plonky3Lean.Lib.Range

/-! The Ziren loop implements the big-endian key encoding. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Plonky3Lean Plonky3Lean.Proofs.Symmetric
open RustM Spec ByteWrites zkm_prover.utils

namespace Proofs.Ziren.ZkmProver
noncomputable section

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

/-- Advance the Rust range iterator and record the initialized prefix. -/
private theorem advance (k : Key) (buf : Bytes) (i j lo hi : Std.Usize)
    (lt : i.val < 8) (next : j.val = i.val + 1)
    (x : lo.val = i.val * 4) (y : hi.val = j.val * 4) :
    ∃ out : Bytes,
      out.val.take hi.val = buf.val.take lo.val ++ (chunk k i).val ∧
      words_to_bytes_be_loop { start := i, «end» := 8#usize } k buf =
        words_to_bytes_be_loop { start := j, «end» := 8#usize } k out := by
  obtain ⟨s,b,e,c,idx,h⟩ := writeWord k buf i lo hi lt x (by omega)
  refine ⟨b (Std.Array.to_slice (chunk k i)), h, ?_⟩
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

theorem words_correct (k : Key) :
    ∃ out, words_to_bytes_be k = .ok out ∧ out.val = keyBytes k := by
  obtain ⟨b0,h0,z0⟩ := advance k blank
    0#usize 1#usize 0#usize 4#usize (by decide) rfl rfl rfl
  obtain ⟨b1,h1,z1⟩ := advance k b0
    1#usize 2#usize 4#usize 8#usize (by decide) rfl rfl rfl
  obtain ⟨b2,h2,z2⟩ := advance k b1
    2#usize 3#usize 8#usize 12#usize (by decide) rfl rfl rfl
  obtain ⟨b3,h3,z3⟩ := advance k b2
    3#usize 4#usize 12#usize 16#usize (by decide) rfl rfl rfl
  obtain ⟨b4,h4,z4⟩ := advance k b3
    4#usize 5#usize 16#usize 20#usize (by decide) rfl rfl rfl
  obtain ⟨b5,h5,z5⟩ := advance k b4
    5#usize 6#usize 20#usize 24#usize (by decide) rfl rfl rfl
  obtain ⟨b6,h6,z6⟩ := advance k b5
    6#usize 7#usize 24#usize 28#usize (by decide) rfl rfl rfl
  obtain ⟨b7,h7,z7⟩ := advance k b6
    7#usize 8#usize 28#usize 32#usize (by decide) rfl rfl rfl
  refine ⟨b7, ?_, ?_⟩
  · rw [words_to_bytes_be, init_ok, bind_ok, z0, z1, z2, z3, z4, z5, z6, z7, stop]
  · rw [List.take_of_length_le (by simp)] at h7
    rw [h7, h6, h5, h4, h3, h2, h1, h0]
    simp [keyBytes]

end
end Proofs.Ziren.ZkmProver
