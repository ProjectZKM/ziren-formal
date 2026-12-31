import Projects.BitVMNode.Circuits.Generated
import Projects.BitVMNode.Circuits.Model
import Plonky3Lean.Lib.Range

/-! The Hax extraction of `check_hash_valid` agrees with the reviewed model:
it returns when the model says `true` and panics otherwise. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Plonky3Lean
open RustM header_chain

namespace BitVM.Circuits.Extracted
noncomputable section

abbrev Hash := Std.Array Std.U8 32#usize

/-- The byte values of a Rust array. -/
def bytes (a : Hash) : List Nat := a.val.map (·.val)

theorem open_loop (it : core.ops.range.Range Std.Usize) (hash target : Hash) :
    check_hash_valid_loop it hash target = (do
      let r ← check_hash_valid_loop.body hash target it
      match r with
      | ControlFlow.cont it' => check_hash_valid_loop it' hash target
      | ControlFlow.done x => RustM.ok x) := by
  conv => lhs; rw [check_hash_valid_loop, loop]
  apply congrArg
  funext r
  rcases r with it' | x <;> rfl

theorem index_ok (a : Hash) (i : Std.Usize) (h : i.val < 32) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; scalar_tac)) := by
  have hl : a.val.length = 32 := by have := a.property; scalar_tac
  simp [Array.index_usize, hl, h]

theorem loop_spec (hash target : Hash) : ∀ (k : Nat) (i : Std.Usize), i.val + k = 32 →
    check_hash_valid_loop { start := i, «end» := 32#usize } hash target =
      if Model.lexLe ((bytes hash).reverse.drop i.val) ((bytes target).drop i.val) then .ok ()
      else .fail .panic := by
  have hh : hash.val.length = 32 := by have := hash.property; scalar_tac
  have ht : target.val.length = 32 := by have := target.property; scalar_tac
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [open_loop]
    have hnone := Lib.range_next_none i 32#usize (by scalar_tac)
    have e1 : (bytes hash).reverse.drop i.val = [] := by simp [bytes, hh]; omega
    simp [check_hash_valid_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnone, e1, Model.lexLe]
  | succ k ih =>
    intro i hi
    have hlt : i.val < 32 := by omega
    obtain ⟨j, hnext, hj⟩ := Lib.range_next_some i 32#usize (by scalar_tac)
    have hsub : (31#usize - i) ⦃ z => z.val = 31 - i.val ⦄ := by step*
    obtain ⟨i1, e1, h1⟩ := Lib.spec_imp_exists hsub
    have hi1 : i1.val < 32 := by omega
    have eh : (bytes hash).reverse.drop i.val =
        (hash.val[i1.val]'(by omega)).val :: (bytes hash).reverse.drop (i.val + 1) := by
      rw [← List.getElem_cons_drop (by simp [bytes, hh]; omega)]
      congr 1
      simp [bytes, List.getElem_reverse, hh, h1]
    have et : (bytes target).drop i.val =
        (target.val[i.val]'(by omega)).val :: (bytes target).drop (i.val + 1) := by
      rw [← List.getElem_cons_drop (by simp [bytes, ht]; omega)]
      congr 1
      simp [bytes]
    rw [open_loop, eh, et, Model.lexLe]
    have := ih j (by omega)
    rw [hj] at this
    have hx1 := index_ok hash i1 hi1
    have hx2 := index_ok target i hlt
    by_cases c1 : hash.val[i1.val] < target.val[i.val]
    · have c1' : (hash.val[i1.val]).val < (target.val[i.val]).val := by scalar_tac
      simp [check_hash_valid_loop.body,
        core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, e1, hx1, hx2, c1']
    · by_cases c2 : hash.val[i1.val] > target.val[i.val]
      · have c2' : (target.val[i.val]).val < (hash.val[i1.val]).val := by scalar_tac
        have c1' : ¬ (hash.val[i1.val]).val < (target.val[i.val]).val := by omega
        have c3 : ¬ (hash.val[i1.val]).val ≤ (target.val[i.val]).val := by omega
        simp [check_hash_valid_loop.body,
          core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, e1, hx1, hx2,
          c1', c2', c3, massert]
      · have c1' : ¬ (hash.val[i1.val]).val < (target.val[i.val]).val := by scalar_tac
        have c2' : ¬ (target.val[i.val]).val < (hash.val[i1.val]).val := by scalar_tac
        have c3 : (hash.val[i1.val]).val ≤ (target.val[i.val]).val := by omega
        simp [check_hash_valid_loop.body,
          core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next, hnext, e1, hx1, hx2,
          c1', c2', c3, massert, this]

/-- The extracted `check_hash_valid` returns exactly when the model accepts,
and otherwise panics. It never diverges. -/
theorem check_hash_valid_eq (hash target : Hash) :
    check_hash_valid hash target =
      if Model.checkHashValid (bytes hash) (bytes target) then .ok () else .fail .panic := by
  have := loop_spec hash target 32 0#usize (by simp)
  rw [check_hash_valid, this]
  by_cases h : Model.lexLe (bytes hash).reverse (bytes target) = true <;>
    simp [Model.checkHashValid, h]

end
end BitVM.Circuits.Extracted
