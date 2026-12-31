module

public import Projects.Ziren.ZkmRecursionCore.Generated.Hash
public import Projects.Ziren.ZkmRecursionCore.Spec.Hash
import Mathlib.Tactic.Ring
import Lean

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCore.Hash
open Spec.Ziren.Machine Spec.Ziren.Machine.Hash zkm_recursion_core.chips

variable {K : Type} [Field K]

/-- The constants in the form read by the round function. -/
def constants (r : Nat) : State K := fun i => ((roundConstants.getD r []).getD i 0 : Nat)

/-- The external layer in the order of the operations of the pinned code. -/
def layer (s : State K) : State K :=
  let a := s 0 + s 1; let a' := s 2 + s 3
  let b := s 4 + s 5; let b' := s 6 + s 7
  let c := s 8 + s 9; let c' := s 10 + s 11
  let d := s 12 + s 13; let d' := s 14 + s 15
  let a0 := a + a' + s 1 + a; let a1 := a + a' + s 1 + (s 2 + s 2)
  let a2 := a + a' + s 3 + a'; let a3 := a + a' + s 3 + (s 0 + s 0)
  let b0 := b + b' + s 5 + b; let b1 := b + b' + s 5 + (s 6 + s 6)
  let b2 := b + b' + s 7 + b'; let b3 := b + b' + s 7 + (s 4 + s 4)
  let c0 := c + c' + s 9 + c; let c1 := c + c' + s 9 + (s 10 + s 10)
  let c2 := c + c' + s 11 + c'; let c3 := c + c' + s 11 + (s 8 + s 8)
  let d0 := d + d' + s 13 + d; let d1 := d + d' + s 13 + (s 14 + s 14)
  let d2 := d + d' + s 15 + d'; let d3 := d + d' + s 15 + (s 12 + s 12)
  let t0 := a0 + b0 + c0 + d0; let t1 := a1 + b1 + c1 + d1
  let t2 := a2 + b2 + c2 + d2; let t3 := a3 + b3 + c3 + d3
  ![a0 + t0, a1 + t1, a2 + t2, a3 + t3, b0 + t0, b1 + t1, b2 + t2, b3 + t3,
    c0 + t0, c1 + t1, c2 + t2, c3 + t3, d0 + t0, d1 + t1, d2 + t2, d3 + t3]

/-- The internal layer after the cube `k` replaced lane zero. -/
def inner (k : K) (s : State K) : State K :=
  let t := k + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 + s 7 + s 8 + s 9 + s 10 + s 11 + s 12 + s 13 +
    s 14 + s 15
  ![k * 2130706431 + t, s 1 + t, s 2 * 2 + t, s 3 * 1065353217 + t, s 4 * 3 + t, s 5 * 4 + t,
    s 6 * 1065353216 + t, s 7 * 2130706430 + t, s 8 * 2130706429 + t, s 9 * 2122383361 + t,
    s 10 * 1864368129 + t, s 11 * 2130706306 + t, s 12 * 8323072 + t, s 13 * 266338304 + t,
    s 14 * 133169152 + t, s 15 * 127 + t]

theorem layer_eq (s : State K) : layer s = external s := by
  funext i
  fin_cases i <;> simp [layer, external, mix] <;> ring

theorem inner_eq (s : State K) (c : K) :
    inner (cube (s 0 + c)) s = internalRound c s := by
  funext i
  fin_cases i <;> simp [inner, internalRound, internal, diagonal, Fin.sum_univ_succ] <;> ring

def differences (a b : State K) : List K := List.ofFn fun i => a i - b i

/-- Every internal round but the last stores lane zero in its own column. -/
def innerChecks (m : Nat → K) (s : State K) : Nat → Nat → List K
  | r, 0 => differences (fun i => m (64 + i)) (inner (cube (s 0 + constants (r + 4) 0)) s)
  | r, n + 1 =>
    let t := inner (cube (s 0 + constants (r + 4) 0)) s
    (m (144 + r) - t 0) :: innerChecks m (fun i => if i = 0 then m (144 + r) else t i) (r + 1) n

def outerChecks (m : Nat → K) (at' next c : Nat) : List K :=
  differences (fun i => m (next + i)) (layer fun i => cube (m (at' + i) + constants c i))

def checks (m : Nat → K) : List K :=
  (m 0 * m 0 * m 0 - m 0 * m 0 * m 0) ::
  (differences (fun i => m (16 + i))
      (layer fun i => cube (layer (fun j => m j) i + constants 0 i)) ++
    outerChecks m 16 32 1 ++ outerChecks m 32 48 2 ++ outerChecks m 48 128 3 ++
    outerChecks m 64 80 24 ++ outerChecks m 80 96 25 ++ outerChecks m 96 112 26 ++
    outerChecks m 112 163 27 ++ innerChecks m (fun i => m (128 + i)) 0 19)

open Lean Elab Tactic Meta in
/-- Close an equality by reflexivity in the kernel. -/
elab "kernel_refl" : tactic => liftMetaTactic fun g => do
  let some (ty, a, _) := (← g.getType).consumeMData.eq? | throwError "expected an equality"
  g.assign (← mkAppOptM ``Eq.refl #[ty, a])
  return []

set_option maxRecDepth 100000 in
theorem constraints_eq (p m v : Nat → K) : Poseidon2Wide.constraints p m v = checks m := by
  kernel_refl

theorem differences_iff (a b : State K) : (∀ c ∈ differences a b, c = 0) ↔ a = b := by
  simp only [differences, List.forall_mem_ofFn_iff, sub_eq_zero, funext_iff]

theorem outer_iff (m : Nat → K) (a b c : Nat) :
    (∀ x ∈ outerChecks m a b c, x = 0) ↔
      (fun i : Fin 16 => m (b + i)) = externalRound (constants c) fun i => m (a + i) := by
  rw [outerChecks, differences_iff, layer_eq, externalRound]

theorem inner_iff (m : Nat → K) (s : State K) (r n : Nat) :
    (∀ x ∈ innerChecks m s r n, x = 0) → (fun i : Fin 16 => m (64 + i)) =
      (List.range' r (n + 1)).foldl (fun s r => internalRound (constants (r + 4) 0) s) s := by
  induction n generalizing r s with
  | zero => simp [innerChecks, differences_iff, inner_eq]
  | succ n ih =>
    intro h
    simp only [innerChecks, List.forall_mem_cons, inner_eq] at h
    rw [List.range'_succ, List.foldl_cons, ih _ _ h.2]
    congr 1
    funext i
    split
    · subst i; exact sub_eq_zero.mp h.1
    · rfl

theorem permutation_eq (rc : Nat → State K) (s : State K) :
    permutation rc s = externalRound (rc 27) (externalRound (rc 26) (externalRound (rc 25)
      (externalRound (rc 24) ((List.range' 0 20).foldl (fun s r => internalRound (rc (r + 4) 0) s)
        (externalRound (rc 3) (externalRound (rc 2) (externalRound (rc 1)
          (externalRound (rc 0) (external s))))))))) := by
  unfold permutation
  rw [← List.range_eq_range', show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceAdd]

/-- The output columns of a satisfying row hold the permutation of its input columns. -/
theorem output_eq (p m v : Nat → K) (h : ∀ x ∈ Poseidon2Wide.constraints p m v, x = 0) :
    (fun i : Fin 16 => m (163 + i)) = permutation constants fun i => m i := by
  rw [constraints_eq, checks] at h
  simp only [List.forall_mem_cons, List.forall_mem_append, outer_iff, layer_eq, differences_iff] at h
  obtain ⟨_, ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h8 := inner_iff _ _ _ _ h8
  have h0 : (fun i : Fin 16 => m (16 + i)) = externalRound (constants 0) (external fun j => m j) := h0
  rw [permutation_eq, h7, h6, h5, h4, h8, h3, h2, h1, h0]

section trace
variable (s : State K)

/-- State after `n` internal rounds. -/
def middle (s : State K) (n : Nat) : State K :=
  (List.range' 0 n).foldl (fun s r => internalRound (constants (r + 4) 0) s) s

theorem middle_zero : middle s 0 = s := rfl

theorem middle_succ (n : Nat) :
    middle s (n + 1) = internalRound (constants (n + 4) 0) (middle s n) := by
  simp [middle, List.range'_1_concat]

/-- States of the row in column order, before the lanes of the internal rounds. -/
def states : List (State K) :=
  let a := externalRound (constants 0) (external s)
  let b := externalRound (constants 1) a
  let c := externalRound (constants 2) b
  let d := externalRound (constants 3) c
  let e := middle d 20
  let f := externalRound (constants 24) e
  let g := externalRound (constants 25) f
  let h := externalRound (constants 26) g
  [s, a, b, c, e, f, g, h, d]

/-- Main columns of the row for one input. -/
def row (i : Nat) : K :=
  let t := states s
  if i < 144 then t.getD (i / 16) 0 (Fin.ofNat 16 i)
  else if i < 163 then middle (t.getD 8 0) (i - 143) 0
  else externalRound (constants 27) (t.getD 7 0) (Fin.ofNat 16 (i - 163))

theorem row_state (b : Nat) (h : b < 9) : (fun i : Fin 16 => row s (16 * b + i)) = (states s).getD b 0 := by
  funext i
  have small : 16 * b + i.val < 144 := by omega
  have quotient : (16 * b + i.val) / 16 = b := by omega
  have lane : Fin.ofNat 16 (16 * b + i.val) = i := by ext; simp [Fin.ofNat]
  simp only [row, small, ↓reduceIte, quotient, lane]

theorem inner_checks (m : Nat → K) (d : State K) (n r : Nat) (hn : r + n = 19)
    (lanes : ∀ j < 19, m (144 + j) = middle d (j + 1) 0)
    (last : (fun i : Fin 16 => m (64 + i)) = middle d 20) :
    ∀ x ∈ innerChecks m (middle d r) r n, x = 0 := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = 19 := by omega
    rw [innerChecks, differences_iff, inner_eq, last, middle_succ]
  | succ n ih =>
    have replaced : (fun i : Fin 16 => if i = 0 then m (144 + r) else middle d (r + 1) i) =
        middle d (r + 1) := by
      funext i
      split
      · subst i; exact lanes r (by omega)
      · rfl
    simp only [innerChecks, List.forall_mem_cons, inner_eq, ← middle_succ, replaced]
    exact ⟨by rw [lanes r (by omega), sub_self], ih (r + 1) (by omega)⟩

attribute [local irreducible] constants externalRound middle external in
/-- Every input has a satisfying row. -/
theorem row_valid (p v : Nat → K) :
    (∀ x ∈ Poseidon2Wide.constraints p (row s) v, x = 0) ∧ ∀ i : Fin 16, row s i = s i := by
  have at' := row_state s
  have input : (fun i : Fin 16 => row s i) = s :=
    (funext fun i => by rw [Nat.mul_zero, Nat.zero_add] : _ = _).trans (at' 0 (by omega))
  refine ⟨?_, congrFun input⟩
  rw [constraints_eq, checks]
  simp only [List.forall_mem_cons, List.forall_mem_append, outer_iff, layer_eq, differences_iff]
  have last : (fun i : Fin 16 => row s (163 + i)) =
      externalRound (constants 27) ((states s).getD 7 0) := by
    funext i
    have lane : Fin.ofNat 16 (163 + i.val - 163) = i := by
      rw [Nat.add_sub_cancel_left]; ext; simp [Fin.ofNat]
    rw [row, ite_eq_right (by omega), ite_eq_right (by omega), lane]
  have h1 := at' 1 (by omega); have h2 := at' 2 (by omega); have h3 := at' 3 (by omega)
  have h4 := at' 4 (by omega); have h5 := at' 5 (by omega); have h6 := at' 6 (by omega)
  have h7 := at' 7 (by omega); have h8 := at' 8 (by omega)
  simp only [Nat.reduceMul] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨sub_self _, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [h1, show (fun j : Fin 16 => row s j.val) = s from input]
    exact (by rw [externalRound] : externalRound (constants 0) (external s) = _)
  · rw [h2, h1]; rfl
  · rw [h3, h2]; rfl
  · rw [h8, h3]; rfl
  · rw [h5, h4]; rfl
  · rw [h6, h5]; rfl
  · rw [h7, h6]; rfl
  · rw [last, h7]
  · rw [h8, ← middle_zero ((states s).getD 8 0)]
    refine inner_checks (row s) _ 19 0 rfl (fun j hj => ?_) h4
    rw [row, ite_eq_right (by omega), ite_eq_left (by omega), show 144 + j - 143 = j + 1 by omega]

end trace

end Proofs.Ziren.ZkmRecursionCore.Hash
