module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Area
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Heights
import Mathlib.Tactic.Ring

open Spec.Ziren.Jagged zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

private theorem offset_add (a x : Base) (xs : List Base) :
    offsets (a + x) xs = (offsets a xs).map (x + ·) := by
  induction xs with
  | nil => simp [offsets]
  | cons y ys ih =>
    simp only [offsets, ih, List.map_cons, List.map_map, List.cons.injEq, Function.comp_def]
    exact ⟨add_comm .., List.map_congr_left (by intros; ring)⟩

public theorem scan_iff (a : Base) (xs ps : List Base) (out : Base) :
    scan a xs ps out ↔ ps = offsets a xs ∧ a + xs.sum = out := by
  induction xs generalizing a ps with
  | nil => cases ps <;> simp [scan, offsets]
  | cons x xs ih =>
    cases ps with
    | nil => simp [scan, offsets]
    | cons p ps =>
      rw [scan, ih, offset_add, offsets, List.cons.injEq, List.sum_cons, add_assoc]
      exact ⟨fun ⟨e, t, v⟩ => ⟨⟨e.symm, t⟩, v⟩, fun ⟨⟨e, t⟩, v⟩ => ⟨e.symm, t, v⟩⟩

public theorem area_iff (n committed : Nat) (rs : List Layout) (last : Base) :
    checkAreas n committed committed rs last ↔ Aligned n committed rs last := by
  induction rs generalizing committed with
  | nil => rw [checkAreas, Aligned, eq_comm]
  | cons r rs ih =>
    rw [checkAreas, Aligned]
    constructor
    · rintro ⟨out, sc, rfl, more⟩
      obtain ⟨off, eq⟩ := (scan_iff ..).mp sc
      refine ⟨off, ?_, ?_⟩
      · rw [Nat.cast_add] at eq
        exact add_left_cancel eq
      · rw [eq]
        exact (ih _).mp more
    · rintro ⟨off, eq, more⟩
      have current : (committed : Base) + r.heights.sum =
          ((committed + r.stripes * 2^n : Nat) : Base) := by rw [Nat.cast_add, eq, Layout.area]
      refine ⟨_, (scan_iff ..).mpr ⟨off, current⟩, rfl, (ih _).mpr ?_⟩
      rwa [current] at more

private theorem decode_acc (bs : List Base) (a : Base) :
    bs.foldl (fun v x => x + 2 * v) a = binary bs.reverse + 2 ^ bs.length * a := by
  induction bs generalizing a with
  | nil => simp [binary]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, high_bit, List.length_reverse, List.length_cons, pow_succ]
    ring

public theorem end_eq (bs : List Base) : decodeEnd bs = binary bs.reverse := by
  simp [decodeEnd, decode_acc]

public theorem area_nat (n : Nat) (r : Layout)
    (lhs : (r.heights.map ZMod.val).sum < KoalaBear.fieldSize)
    (rhs : r.area n < KoalaBear.fieldSize)
    (eq : r.heights.sum = (r.area n : Base)) : (r.heights.map ZMod.val).sum = r.area n := by
  have casts : (((r.heights.map ZMod.val).sum : Nat) : Base) = (r.area n : Base) := by
    simpa [Nat.cast_sum, List.map_map, Function.comp_def] using eq
  exact (ZMod.val_natCast_of_lt lhs).symm.trans
    ((congrArg ZMod.val casts).trans (ZMod.val_natCast_of_lt rhs))

end Proofs.Ziren.ZkmRecursionCircuit
