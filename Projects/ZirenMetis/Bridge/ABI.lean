import Lib.Encoding

/-! Fixed-size, unsigned ABI fields. A bytes32 value is already one word. -/
open Aeneas Aeneas.Std Spec
namespace Metis.Bridge
noncomputable section

def uintWord (x : Std.U64) : Bytes :=
  .from (List.replicate 24 0#u8 ++ (Std.core.num.U64.to_be_bytes x).val) (by simp)

def boolWord (x : Bool) : Bytes := uintWord (if x then 1#u64 else 0#u64)

def serialize (ws : List Bytes) : List Std.U8 := ws.flatMap (·.val)

theorem byte_length (ws : List Bytes) : (serialize ws).length = ws.length * 32 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (w.val ++ serialize ws).length = (ws.length + 1) * 32
    rw [List.length_append, ih]
    have h : w.val.length = 32 := by simp
    omega

theorem serialize_injective : Function.Injective serialize := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil =>
    have h := congrArg List.length eq
    simpa [byte_length] using h
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := congrArg List.length eq
      simp [byte_length] at h
    | cons y ys =>
      change x.val ++ serialize xs = y.val ++ serialize ys at eq
      have e : x = y := Std.Array.ext x y (by
        have h := congrArg (List.take 32) eq
        simpa [List.take_append] using h)
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left eq))

@[simp] theorem uint_eq {x y : Std.U64} : uintWord x = uintWord y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  have e : (Std.core.num.U64.to_be_bytes x).val = (Std.core.num.U64.to_be_bytes y).val := by
    simpa [uintWord] using congrArg (·.val) h
  simp only [Std.core.num.U64.to_be_bytes, Std.Array.from_val] at e
  have le := congrArg (fun xs : List Std.U8 => (xs.map Std.U8.bv).reverse) e
  simp [BitVec.toBEBytes, List.map_map, Function.comp_def] at le
  have hn := congrArg (fun xs => (BitVec.fromLEBytes xs).toNat) le
  apply UScalar.eq_of_val_eq
  simpa [BitVec.fromLEBytes_toLEBytes] using hn

@[simp] theorem bool_eq {x y : Bool} : boolWord x = boolWord y ↔ x = y := by
  cases x <;> cases y <;> simp [boolWord]

end
end Metis.Bridge
