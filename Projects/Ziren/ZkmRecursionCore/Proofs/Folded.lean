module

public import Projects.Ziren.ZkmRecursionCore.Model.Folded
public import Projects.Ziren.ZkmRecursionCore.Proofs.HashSample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCore.Folded
open Spec.Ziren.Machine Spec.Ziren.Machine.Hash zkm_recursion_core
open Proofs.Ziren.ZkmRecursionCore.Hash

variable {K : Type} [Field K]

set_option linter.unusedSimpArgs false

/-- Drop the zero and unit operations that the circuit builder emits. -/
macro "units" : tactic => `(tactic|
  simp -zeta only [add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub])

theorem ext2Felt (a : K) (p m v : Nat → K) :
    folded.Ext2Felt.air a p m v = fold a (chips.Ext2Felt.constraints p m v) := rfl

theorem memoryConst (a : K) (p m v : Nat → K) :
    folded.MemoryConst.air a p m v = fold a (chips.MemoryConst.constraints p m v) := rfl

theorem memoryVar (a : K) (p m v : Nat → K) :
    folded.MemoryVar.air a p m v = fold a (chips.MemoryVar.constraints p m v) := rfl

theorem baseAlu (a : K) (p m v : Nat → K) :
    folded.BaseAlu.air a p m v = fold a (chips.BaseAlu.constraints p m v) := by
  simp only [folded.BaseAlu.air, chips.BaseAlu.constraints, fold, List.foldl]
  units

set_option maxRecDepth 100000 in
theorem extAlu (a : K) (p m v : Nat → K) :
    folded.ExtAlu.air a p m v = fold a (chips.ExtAlu.constraints p m v) := by
  simp only [folded.ExtAlu.air, chips.ExtAlu.constraints, fold, List.foldl]
  units

theorem select (a : K) (p m v : Nat → K) :
    folded.Select.air a p m v = fold a (chips.Select.constraints p m v) := by
  simp only [folded.Select.air, chips.Select.constraints, fold, List.foldl]
  units

theorem publicValues (a : K) (p m v : Nat → K) :
    folded.PublicValues.air a p m v = fold a (chips.PublicValues.constraints p m v) := by
  simp only [folded.PublicValues.air, chips.PublicValues.constraints, fold, List.foldl]
  ring

theorem prefixSumChecks (a : K) (p m v : Nat → K) :
    folded.PrefixSumChecks.air a p m v = fold a (chips.PrefixSumChecks.constraints p m v) := by
  simp only [folded.PrefixSumChecks.air, chips.PrefixSumChecks.constraints, fold, List.foldl]
  ring

/-- The accumulator without its initial zero. -/
def horner (α : K) : List K → K
  | [] => 0
  | c :: cs => cs.foldl (fun acc c => acc * α + c) c

theorem fold_eq (α : K) (cs : List K) : fold α cs = horner α cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp only [fold, horner, List.foldl_cons, zero_mul, zero_add]

set_option maxRecDepth 100000 in
theorem poseidon2Wide (a : K) (p m v : Nat → K) :
    folded.Poseidon2Wide.air a p m v = fold a (chips.Poseidon2Wide.constraints p m v) := by
  rw [fold_eq]
  unfold folded.Poseidon2Wide.air chips.Poseidon2Wide.constraints
  units
  kernel_refl

theorem publicValues_padding (a : K) (v : Nat → K) :
    folded.PublicValues.padding a v =
      fold a (chips.PublicValues.constraints (fun _ => 0) (fun _ => 0) v) := by
  simp only [folded.PublicValues.padding, chips.PublicValues.constraints, fold, List.foldl]
  ring

/-! The hash chip on the zero row. Its constraints are constants of the base field. -/

section maps
variable {L : Type} [Field L] (φ : L →+* K)

theorem constants_map (r : Nat) (i : Fin 16) : φ (constants r i) = constants r i :=
  map_natCast φ _

theorem cube_map (x : L) : φ (cube x) = cube (φ x) := by simp only [cube, map_mul]

theorem layer_map (s : State L) (i : Fin 16) : φ (layer s i) = layer (fun j => φ (s j)) i := by
  fin_cases i <;> simp [layer, map_add]

theorem inner_map (k : L) (s : State L) (i : Fin 16) :
    φ (inner k s i) = inner (φ k) (fun j => φ (s j)) i := by
  fin_cases i <;> simp [inner, map_add, map_mul, map_ofNat]

theorem differences_map (x y : State L) :
    (differences x y).map φ = differences (fun i => φ (x i)) fun i => φ (y i) := by
  simp only [differences, List.map_ofFn, Function.comp_def, map_sub]

theorem outerChecks_map (m : Nat → L) (a b c : Nat) :
    (outerChecks m a b c).map φ = outerChecks (fun i => φ (m i)) a b c := by
  simp only [outerChecks, differences_map, layer_map, cube_map, map_add, constants_map]

theorem innerChecks_map (m : Nat → L) (s : State L) (r n : Nat) :
    (innerChecks m s r n).map φ = innerChecks (fun i => φ (m i)) (fun i => φ (s i)) r n := by
  induction n generalizing s r with
  | zero => simp only [innerChecks, differences_map, inner_map, cube_map, map_add, constants_map]
  | succ n ih =>
    simp only [innerChecks, List.map_cons, map_sub, inner_map, cube_map, map_add, constants_map, ih,
      apply_ite φ]

theorem checks_map (m : Nat → L) : (checks m).map φ = checks fun i => φ (m i) := by
  simp only [checks, List.map_cons, List.map_append, map_sub, map_mul, differences_map, layer_map,
    cube_map, map_add, constants_map, outerChecks_map, innerChecks_map]

end maps

section evaluation
variable {β : Type}

/-- Differences from the zero row, after the state is reduced to literals. -/
def zeroDiff (s : State Base) (k : List Base → β) : β :=
  settle s fun s => k (differences (fun _ => 0) s)

theorem zeroDiff_eq (s : State Base) (k : List Base → β) :
    zeroDiff s k = k (differences (fun _ => 0) s) := settle_eq s _

/-- The checks of the internal rounds on the zero row. -/
def zeroInner (k : List Base → β) : Nat → Nat → State Base → β
  | 0, r, s => zeroDiff (inner (cube (s 0 + constants (r + 4) 0)) s) k
  | n + 1, r, s => settle (inner (cube (s 0 + constants (r + 4) 0)) s) fun t =>
      zeroInner (fun l => k ((0 - t 0) :: l)) n (r + 1) fun i => if i = 0 then 0 else t i

theorem zeroInner_eq (k : List Base → β) (n r : Nat) (s : State Base) :
    zeroInner k n r s = k (innerChecks (fun _ => 0) s r n) := by
  induction n generalizing k r s with
  | zero => rw [zeroInner, zeroDiff_eq, innerChecks]
  | succ n ih => rw [zeroInner, settle_eq, ih, innerChecks]

def zeroOuter (c : Nat) (k : List Base → β) : β :=
  zeroDiff (layer fun i => cube ((0 : Base) + constants c i)) k

/-- All checks on the zero row, in the order of `checks`. -/
def zeroChecks (k : List Base → β) : β :=
  zeroDiff (layer fun i => cube (layer (fun _ => (0 : Base)) i + constants 0 i)) fun l0 =>
  zeroOuter 1 fun l1 => zeroOuter 2 fun l2 => zeroOuter 3 fun l3 => zeroOuter 24 fun l4 =>
  zeroOuter 25 fun l5 => zeroOuter 26 fun l6 => zeroOuter 27 fun l7 =>
  zeroInner (fun l8 => k ((0 * 0 * 0 - 0 * 0 * 0) ::
    (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8))) 19 0 fun _ => 0

theorem zeroChecks_eq (k : List Base → β) : zeroChecks k = k (checks fun _ => 0) := by
  simp only [zeroChecks, zeroOuter, zeroDiff_eq, zeroInner_eq]
  rfl

end evaluation

set_option maxRecDepth 100000 in
/-- The constraints of the hash chip on the zero row are the listed constants. -/
theorem zero_checks :
    checks (fun _ => (0 : Base)) = folded.Poseidon2Wide.zeroRow.map Nat.cast := by
  have h : zeroChecks (fun l => decide (l = folded.Poseidon2Wide.zeroRow.map Nat.cast)) = true := by
    decide +kernel
  rw [zeroChecks_eq] at h
  exact of_decide_eq_true h

theorem zero_constraints (φ : Base →+* K) (v : Nat → K) :
    chips.Poseidon2Wide.constraints (fun _ => (0 : K)) (fun _ => 0) v =
      folded.Poseidon2Wide.zeroRow.map Nat.cast := by
  have h := checks_map φ fun _ => (0 : Base)
  simp only [map_zero] at h
  rw [constraints_eq, ← h, zero_checks, List.map_map]
  simp only [Function.comp_def, map_natCast]

set_option maxRecDepth 100000 in
theorem poseidon2Wide_padding (φ : Base →+* K) (a : K) (v : Nat → K) :
    folded.Poseidon2Wide.padding a v =
      fold a (chips.Poseidon2Wide.constraints (fun _ => 0) (fun _ => 0) v) := by
  rw [zero_constraints φ]
  -- `simp only` exceeds the recursion limit when it unfolds the padding value itself.
  unfold folded.Poseidon2Wide.padding folded.Poseidon2Wide.zeroRow fold
  simp only [List.map, List.foldl, Nat.cast_ofNat, Nat.cast_zero]
  ring

/-- The recursive verifier computes the native folding of the constraints of every chip. -/
theorem air_eq (c : ChipName) (a : K) (p m v : Nat → K) :
    folded.air c a p m v = nativeAir c a p m v := by
  cases c
  · exact memoryConst a p m v
  · exact memoryVar a p m v
  · exact baseAlu a p m v
  · exact extAlu a p m v
  · exact poseidon2Wide a p m v
  · exact select a p m v
  · exact ext2Felt a p m v
  · exact prefixSumChecks a p m v
  · exact publicValues a p m v

set_option maxRecDepth 100000 in
/-- On the zero row, the recursive verifier computes the native folding as well. The constants
of the hash chip are compared in the base field. -/
theorem padding_eq (φ : Base →+* K) (c : ChipName) (a : K) (v : Nat → K) :
    folded.padding c a v = nativePadding c a v := by
  cases c
  · rfl
  · rfl
  · simp only [folded.padding, nativePadding, constraintsOver, folded.BaseAlu.padding,
      chips.BaseAlu.constraints, fold, List.foldl]; ring
  · simp only [folded.padding, nativePadding, constraintsOver, folded.ExtAlu.padding,
      chips.ExtAlu.constraints, fold, List.foldl]; ring
  · exact poseidon2Wide_padding φ a v
  · simp only [folded.padding, nativePadding, constraintsOver, folded.Select.padding,
      chips.Select.constraints, fold, List.foldl]; ring
  · rfl
  · simp only [folded.padding, nativePadding, constraintsOver, folded.PrefixSumChecks.padding,
      chips.PrefixSumChecks.constraints, fold, List.foldl]; ring
  · exact publicValues_padding a v

end Proofs.Ziren.ZkmRecursionCore.Folded
