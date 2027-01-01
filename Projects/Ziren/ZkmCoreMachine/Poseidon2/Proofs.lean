module

public import Projects.Ziren.ZkmCoreMachine.Poseidon2.Generated
public import Projects.Ziren.ZkmRecursionCore.Proofs.Memory
import Mathlib.Tactic.Ring

@[expose] public section

/-! The Poseidon2 precompile chip of the core machine. A real row reads sixteen
words and writes sixteen words, and the written words are the permutation of
the words read, as field elements and, given the byte lookups, as integers. -/
namespace Proofs.Ziren.ZkmCoreMachine.Poseidon2
open Spec.Ziren.Core Spec.Ziren.Machine Spec.Ziren.Machine.Hash zkm_core_machine.chips
open Proofs.Ziren.ZkmRecursionCore.Hash

variable {K : Type} [Field K]

/-- The field element with the four little-endian limbs at columns `a` to `a + 3`. -/
def word (m : Nat → K) (a : Nat) : K :=
  ((m a + m (a + 1) * 256) + m (a + 2) * 65536) + m (a + 3) * 16777216

/-- First limb of the value word `i` before the row. -/
def before (i : Nat) : Nat := 344 + 13 * i

/-- First limb of the value word `i` after the row. -/
def after (i : Nat) : Nat := 348 + 13 * i

/-- The range check of one word with flag column `flag`, and the equation of
the state column `col` with the word. -/
def wordChecks (m : Nat → K) (col limbs flag : Nat) : List K :=
  [m flag * (m flag - 1), (m 584 - 1) * m flag, m flag * (m (limbs + 3) - 127),
    m flag * ((m limbs + m (limbs + 1)) + m (limbs + 2)), m 584 * (m col - word m limbs)]

/-- One external round with its S-box columns at `box`. -/
def outerChecks (m : Nat → K) (at' box next c : Nat) : List K :=
  differences (fun i => m (box + i)) (fun i => cube (m (at' + i) + constants c i)) ++
    differences (fun i => m (next + i)) (layer fun i => m (box + i))

/-- Every internal round stores its cube, and every round but the last stores lane zero. -/
def innerChecks (m : Nat → K) (s : State K) : Nat → Nat → List K
  | r, 0 => (m (307 + r) - cube (s 0 + constants (r + 4) 0)) ::
      differences (fun i => m (64 + i)) (inner (m (307 + r)) s)
  | r, n + 1 =>
    let t := inner (m (307 + r)) s
    (m (307 + r) - cube (s 0 + constants (r + 4) 0)) :: (m (144 + r) - t 0) ::
      innerChecks m (fun i => if i = 0 then m (144 + r) else t i) (r + 1) n

def hashChecks (m : Nat → K) : List K :=
  differences (fun i => m (179 + i)) (fun i => cube (layer (fun j => m j) i + constants 0 i)) ++
    differences (fun i => m (16 + i)) (layer fun i => m (179 + i)) ++
    outerChecks m 16 195 32 1 ++ outerChecks m 32 211 48 2 ++ outerChecks m 48 227 128 3 ++
    outerChecks m 64 243 80 24 ++ outerChecks m 80 259 96 25 ++ outerChecks m 96 275 112 26 ++
    outerChecks m 112 291 163 27 ++ innerChecks m (fun i => m (128 + i)) 0 19

set_option maxRecDepth 100000 in
/-- Constraints 96 to 406 are the rounds. -/
theorem hash_segment (p m v : Nat → K) :
    ((Poseidon2Permute.constraints p m v).drop 96).take 311 = hashChecks m := by
  kernel_refl

set_option maxRecDepth 100000 in
/-- Constraints 16 to 95 tie the input columns to the words before the row. -/
theorem before_segment (p m v : Nat → K) :
    ((Poseidon2Permute.constraints p m v).drop 16).take 80 =
      (List.range 16).flatMap fun i => wordChecks m i (before i) (552 + i) := by
  kernel_refl

set_option maxRecDepth 100000 in
/-- Constraints 407 to 486 tie the output columns to the words after the row. -/
theorem after_segment (p m v : Nat → K) :
    ((Poseidon2Permute.constraints p m v).drop 407).take 80 =
      (List.range 16).flatMap fun i => wordChecks m (163 + i) (after i) (568 + i) := by
  kernel_refl

theorem segment_zero {l : List K} {a n : Nat} (h : ∀ x ∈ l, x = 0) :
    ∀ x ∈ (l.drop a).take n, x = 0 :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem outer_iff (m : Nat → K) (a box b c : Nat) (h : ∀ x ∈ outerChecks m a box b c, x = 0) :
    (fun i : Fin 16 => m (b + i)) = externalRound (constants c) fun i => m (a + i) := by
  simp only [outerChecks, List.forall_mem_append, differences_iff] at h
  rw [h.2, h.1, layer_eq, externalRound]

theorem inner_iff (m : Nat → K) (s : State K) (r n : Nat) :
    (∀ x ∈ innerChecks m s r n, x = 0) → (fun i : Fin 16 => m (64 + i)) =
      (List.range' r (n + 1)).foldl (fun s r => internalRound (constants (r + 4) 0) s) s := by
  induction n generalizing r s with
  | zero =>
    intro h
    simp only [innerChecks, List.forall_mem_cons, differences_iff] at h
    rw [h.2, sub_eq_zero.mp h.1, inner_eq]
    simp
  | succ n ih =>
    intro h
    simp only [innerChecks, List.forall_mem_cons] at h
    rw [List.range'_succ, List.foldl_cons, ih _ _ h.2.2, ← inner_eq, ← sub_eq_zero.mp h.1]
    congr 1
    funext i
    split
    · subst i; exact sub_eq_zero.mp h.2.1
    · rfl

/-- The output columns of a satisfying row hold the permutation of its input columns. -/
theorem output_eq (p m v : Nat → K) (h : ∀ x ∈ Poseidon2Permute.constraints p m v, x = 0) :
    (fun i : Fin 16 => m (163 + i)) = permutation constants fun i => m i := by
  have h := segment_zero (a := 96) (n := 311) h
  rw [hash_segment, hashChecks] at h
  simp only [List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h8 := inner_iff _ _ _ _ h8
  have h1 := outer_iff _ _ _ _ _ h1; have h2 := outer_iff _ _ _ _ _ h2
  have h3 := outer_iff _ _ _ _ _ h3; have h4 := outer_iff _ _ _ _ _ h4
  have h5 := outer_iff _ _ _ _ _ h5; have h6 := outer_iff _ _ _ _ _ h6
  have h7 := outer_iff _ _ _ _ _ h7
  rw [differences_iff] at h0 h0'
  have h0 : (fun i : Fin 16 => m (16 + i)) = externalRound (constants 0) (external fun j => m j) := by
    rw [h0', h0, layer_eq, externalRound, layer_eq]
  rw [permutation_eq, h7, h6, h5, h4, h8, h3, h2, h1, h0]

/-- On a real row a state column equals its word. -/
theorem word_eq {m : Nat → K} {col limbs flag : Nat} (real : m 584 = 1)
    (h : ∀ x ∈ wordChecks m col limbs flag, x = 0) : m col = word m limbs := by
  have h := h _ (by simp [wordChecks] : m 584 * (m col - word m limbs) ∈ wordChecks m col limbs flag)
  rw [real, one_mul] at h
  exact sub_eq_zero.mp h

theorem flat_zero {l : List K} {f : Nat → List K} {a : Nat}
    (eq : (l.drop a).take 80 = (List.range 16).flatMap f) (h : ∀ x ∈ l, x = 0) (i : Fin 16) :
    ∀ x ∈ f i, x = 0 := fun x hx =>
  segment_zero (a := a) (n := 80) h x
    (eq ▸ List.mem_flatMap.mpr ⟨i, List.mem_range.mpr i.isLt, hx⟩)

/-- On a real satisfying row the words after the row are, as field elements, the
permutation of the words before it. -/
theorem words_eq (p m v : Nat → K) (h : ∀ x ∈ Poseidon2Permute.constraints p m v, x = 0)
    (real : m 584 = 1) :
    (fun i : Fin 16 => word m (after i)) = permutation constants fun i : Fin 16 => word m (before i) := by
  have ins : (fun i : Fin 16 => m i) = fun i : Fin 16 => word m (before i) :=
    funext fun i => word_eq real (flat_zero (before_segment p m v) h i)
  have outs : (fun i : Fin 16 => m (163 + i)) = fun i : Fin 16 => word m (after i) :=
    funext fun i => word_eq real (flat_zero (after_segment p m v) h i)
  rw [← outs, ← ins]
  exact output_eq p m v h

/-- Address of word `i`. -/
def address (m : Nat → K) (i : Nat) : K := if i = 0 then m 329 else m 329 + (4 * i : Nat)

/-- The lookups of one word: the timestamp difference, the bytes of both values
and the previous value at its earlier time. -/
def accessSends (m : Nat → K) (i : Nat) : List (Lookup K) :=
  [⟨.byte, [8, m (355 + 13 * i), 0, 0, 0], m 584⟩, ⟨.byte, [10, m (356 + 13 * i), 0, 10, 0], m 584⟩,
    ⟨.byte, [4, 0, 0, m (before i), m (before i + 1)], m 584⟩,
    ⟨.byte, [4, 0, 0, m (before i + 2), m (before i + 3)], m 584⟩,
    ⟨.byte, [4, 0, 0, m (after i), m (after i + 1)], m 584⟩,
    ⟨.byte, [4, 0, 0, m (after i + 2), m (after i + 3)], m 584⟩,
    ⟨.memory, [m (352 + 13 * i), m (353 + 13 * i), address m i, m (before i), m (before i + 1),
      m (before i + 2), m (before i + 3)], m 584⟩]

/-- The comparison of the top limb of a word with 127, sent unless the flag is set. -/
def topSend (m : Nat → K) (limbs flag : Nat) : Lookup K :=
  ⟨.byte, [6, 1, 0, m (limbs + 3), 127], m 584 + 2130706432 * m flag⟩

set_option maxRecDepth 100000 in
theorem top_segment (p m : Nat → K) :
    ((Poseidon2Permute.sends p m).drop 7).take 32 =
      (List.range 16).map (fun i => topSend m (before i) (552 + i)) ++
        (List.range 16).map fun i => topSend m (after i) (568 + i) := by
  kernel_refl

set_option maxRecDepth 100000 in
theorem access_segment (p m : Nat → K) :
    ((Poseidon2Permute.sends p m).drop 39).take 112 = (List.range 16).flatMap (accessSends m) := by
  kernel_refl

set_option maxRecDepth 100000 in
/-- The row receives the sixteen new words at its own time and the syscall. -/
theorem receives_eq (p m : Nat → K) :
    Poseidon2Permute.receives p m = (List.range 16).map (fun i => ⟨.memory,
      [m 327, m 328, address m i, m (after i), m (after i + 1), m (after i + 2), m (after i + 3)],
      m 584⟩) ++ [⟨.syscall, [m 327, m 328, 48, m 329, 0], m 584⟩] := by
  kernel_refl

set_option maxRecDepth 100000 in
/-- The memory sends are the sixteen previous words. -/
theorem memory_sends (p m : Nat → K) :
    (Poseidon2Permute.sends p m).filter (fun l => decide (l.bus = .memory)) =
      (List.range 16).map fun i => ⟨.memory, [m (352 + 13 * i), m (353 + 13 * i), address m i,
        m (before i), m (before i + 1), m (before i + 2), m (before i + 3)], m 584⟩ := by
  kernel_refl

section canonical

/-- What a row of the byte table implies for the two operations used here: both
operands of the byte range check are bytes, and a comparison with result one
has a smaller first operand. -/
def ByteFacts (l : List Base) : Prop :=
  (∀ b c, l = [4, 0, 0, b, c] → b.val < 256 ∧ c.val < 256) ∧
    ∀ b c, l = [6, 1, 0, b, c] → b.val < c.val

/-- The integer with the four little-endian limbs at columns `a` to `a + 3`. -/
def wordNat (m : Nat → Base) (a : Nat) : Nat :=
  (m a).val + (m (a + 1)).val * 256 + (m (a + 2)).val * 65536 + (m (a + 3)).val * 16777216

theorem word_cast (m : Nat → Base) (a : Nat) : ((wordNat m a : Nat) : Base) = word m a := by
  simp [wordNat, word]

/-- A range-checked word of bytes is below the characteristic. -/
theorem canonical {m : Nat → Base} {col limbs flag : Nat} (real : m 584 = 1)
    (h : ∀ x ∈ wordChecks m col limbs flag, x = 0)
    (b0 : (m limbs).val < 256) (b1 : (m (limbs + 1)).val < 256) (b2 : (m (limbs + 2)).val < 256)
    (b3 : (m (limbs + 3)).val < 256)
    (top : m 584 + 2130706432 * m flag ≠ 0 → (m (limbs + 3)).val < (127 : Base).val) :
    wordNat m limbs < 2130706433 := by
  simp only [wordChecks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at h
  obtain ⟨bool, -, high, low, -⟩ := h
  have small : (127 : Base).val = 127 := by decide
  rcases mul_eq_zero.mp bool with zero | one
  · have := top (by rw [real, zero]; decide)
    rw [small] at this
    unfold wordNat
    omega
  · have one : m flag = 1 := sub_eq_zero.mp one
    rw [one, one_mul] at high low
    have high : (m (limbs + 3)).val = 127 := by rw [sub_eq_zero.mp high, small]
    have sum : (((m limbs).val + (m (limbs + 1)).val + (m (limbs + 2)).val : Nat) : Base) = 0 := by
      simpa using low
    have sum := (ZMod.natCast_eq_zero_iff _ _).mp sum
    have : (m limbs).val + (m (limbs + 1)).val + (m (limbs + 2)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt sum (by unfold KoalaBear.fieldSize; omega)
    unfold wordNat
    omega

/-- On a real satisfying row whose byte lookups are rows of the byte table, the
words before and after the row are below the characteristic, and the integers
after the row are the canonical values of the permutation of the integers before. -/
theorem words_nat (p m v : Nat → Base) (h : ∀ x ∈ Poseidon2Permute.constraints p m v, x = 0)
    (real : m 584 = 1)
    (bytes : ∀ l ∈ Poseidon2Permute.sends p m, l.bus = .byte → l.mult ≠ 0 → ByteFacts l.values)
    (i : Fin 16) :
    wordNat m (before i) < 2130706433 ∧ wordNat m (after i) < 2130706433 ∧
      wordNat m (after i) =
        (permutation constants (fun j : Fin 16 => ((wordNat m (before j) : Nat) : Base)) i).val := by
  have sent {l : Lookup Base} (j : Fin 16) (hl : l ∈ accessSends m j) :
      l ∈ Poseidon2Permute.sends p m := by
    have inside : l ∈ (List.range 16).flatMap (accessSends m) :=
      List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, hl⟩
    rw [← access_segment p m] at inside
    exact List.mem_of_mem_drop (List.mem_of_mem_take inside)
  have pair {a b : Base} (j : Fin 16) (hl : (⟨.byte, [4, 0, 0, a, b], m 584⟩ : Lookup Base) ∈
      accessSends m j) : a.val < 256 ∧ b.val < 256 :=
    (bytes _ (sent j hl) rfl (by rw [real]; exact one_ne_zero)).1 a b rfl
  have tops {limbs flag : Nat} (hl : topSend m limbs flag ∈ Poseidon2Permute.sends p m) :
      m 584 + 2130706432 * m flag ≠ 0 → (m (limbs + 3)).val < (127 : Base).val :=
    fun live => (bytes _ hl rfl live).2 _ _ rfl
  have top (j : Fin 16) : topSend m (before j) (552 + j) ∈ Poseidon2Permute.sends p m ∧
      topSend m (after j) (568 + j) ∈ Poseidon2Permute.sends p m := by
    have inside {l : Lookup Base} (hl : l ∈ (List.range 16).map (fun i => topSend m (before i) (552 + i)) ++
        (List.range 16).map fun i => topSend m (after i) (568 + i)) :
        l ∈ Poseidon2Permute.sends p m := by
      rw [← top_segment p m] at hl
      exact List.mem_of_mem_drop (List.mem_of_mem_take hl)
    exact ⟨inside (List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)),
      inside (List.mem_append_right _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩))⟩
  have low (j : Fin 16) : wordNat m (before j) < 2130706433 ∧ wordNat m (after j) < 2130706433 := by
    have p0 := pair j (a := m (before j)) (b := m (before j + 1)) (by simp [accessSends])
    have p1 := pair j (a := m (before j + 2)) (b := m (before j + 3)) (by simp [accessSends])
    have p2 := pair j (a := m (after j)) (b := m (after j + 1)) (by simp [accessSends])
    have p3 := pair j (a := m (after j + 2)) (b := m (after j + 3)) (by simp [accessSends])
    exact ⟨canonical real (flat_zero (before_segment p m v) h j) p0.1 p0.2 p1.1 p1.2 (tops (top j).1),
      canonical real (flat_zero (after_segment p m v) h j) p2.1 p2.2 p3.1 p3.2 (tops (top j).2)⟩
  refine ⟨(low i).1, (low i).2, ?_⟩
  have eq := congrFun (words_eq p m v h real) i
  simp only [← word_cast] at eq
  rw [← eq, ZMod.val_natCast_of_lt (low i).2]

end canonical

end Proofs.Ziren.ZkmCoreMachine.Poseidon2
