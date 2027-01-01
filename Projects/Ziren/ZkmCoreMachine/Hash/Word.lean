import Mathlib.Tactic.LinearCombination
import Projects.Ziren.ZkmCoreMachine.Hash.Bytes

/-! The word operations of the hash chips on four little-endian limbs: rotation, shift,
bitwise operations and sums of two, four and five words. Each operation has the list of
its constraints and the list of its byte lookups, in the order of the extraction, and a
theorem on the words as natural numbers. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open BitVM.Circuits.Sha256 (rotr)

section Forms
variable {K : Type} [Field K]

/-- The byte lookups of a word at columns `a` with itself, two limbs at a time. -/
def pairSends (m : Nat → K) (sel : K) (a : Nat) : List (Lookup K) :=
  [⟨.byte, [4, 0, 0, m a, m (a + 1)], sel⟩, ⟨.byte, [4, 0, 0, m (a + 2), m (a + 3)], sel⟩]

/-- A bitwise operation with opcode `op` of the words at `a` and `b` into `v`. -/
def bitSends (m : Nat → K) (sel op : K) (a b v : Nat) : List (Lookup K) :=
  [⟨.byte, [op, m v, 0, m a, m b], sel⟩, ⟨.byte, [op, m (v + 1), 0, m (a + 1), m (b + 1)], sel⟩,
    ⟨.byte, [op, m (v + 2), 0, m (a + 2), m (b + 2)], sel⟩,
    ⟨.byte, [op, m (v + 3), 0, m (a + 3), m (b + 3)], sel⟩]

/-- Shifts of the limbs of the word at `a`, rotated by `B` limbs, by `k` bits. The result
is at `v`, the shifted limbs at `v + 4` and the lost bits at `v + 8`. -/
def rotateSends (m : Nat → K) (sel : K) (a v B : Nat) (k : K) : List (Lookup K) :=
  [⟨.byte, [5, m (v + 7), m (v + 11), m (a + (3 + B) % 4), k], sel⟩,
    ⟨.byte, [5, m (v + 6), m (v + 10), m (a + (2 + B) % 4), k], sel⟩,
    ⟨.byte, [5, m (v + 5), m (v + 9), m (a + (1 + B) % 4), k], sel⟩,
    ⟨.byte, [5, m (v + 4), m (v + 8), m (a + B % 4), k], sel⟩]

def rotateEqs (m : Nat → K) (v : Nat) (r : K) : List K :=
  [m (v + 2) - (m (v + 6) + m (v + 11) * r), m (v + 1) - (m (v + 5) + m (v + 10) * r),
    m v - (m (v + 4) + m (v + 9) * r), m (v + 3) - (m (v + 7) + m (v + 8) * r)]

/-- The same for a logical shift, whose missing limbs are zero. -/
def shiftSends (m : Nat → K) (sel : K) (a v B : Nat) (k : K) : List (Lookup K) :=
  [⟨.byte, [5, m (v + 7), m (v + 11), if 3 + B < 4 then m (a + (3 + B)) else 0, k], sel⟩,
    ⟨.byte, [5, m (v + 6), m (v + 10), if 2 + B < 4 then m (a + (2 + B)) else 0, k], sel⟩,
    ⟨.byte, [5, m (v + 5), m (v + 9), if 1 + B < 4 then m (a + (1 + B)) else 0, k], sel⟩,
    ⟨.byte, [5, m (v + 4), m (v + 8), if B < 4 then m (a + B) else 0, k], sel⟩]

def shiftEqs (m : Nat → K) (v : Nat) (r : K) : List K :=
  [m (v + 2) - (m (v + 6) + m (v + 11) * r), m (v + 1) - (m (v + 5) + m (v + 10) * r),
    m v - (m (v + 4) + m (v + 9) * r), m (v + 3) - m (v + 7)]

/-- The word at `v` is the complement of the word at `a`. -/
def notEqs (m : Nat → K) (sel : K) (a v : Nat) : List K :=
  [sel * (m v + m a - 255), sel * (m (v + 1) + m (a + 1) - 255),
    sel * (m (v + 2) + m (a + 2) - 255), sel * (m (v + 3) + m (a + 3) - 255)]

/-- The sum of two words with Boolean carries. -/
def addEqs (m : Nat → K) (sel : K) (a b v : Nat) : List K :=
  let c0 := (m a + m b - m v) * 2122383361
  let c1 := (m (a + 1) + m (b + 1) - m (v + 1) + c0) * 2122383361
  let c2 := (m (a + 2) + m (b + 2) - m (v + 2) + c1) * 2122383361
  let c3 := (m (a + 3) + m (b + 3) - m (v + 3) + c2) * 2122383361
  [sel * (c0 * (c0 - 1)), sel * (c1 * (c1 - 1)), sel * (c2 * (c2 - 1)), sel * (c3 * (c3 - 1)),
    sel * (sel * (sel - 1))]

def flagEqs (sel : K) (flags : List K) (sum : K) : List K :=
  flags.map (fun f => sel * (f * (f - 1))) ++ [sel * (sum - 1)]

/-- The sum of four words. The result is at `v`, the flags of carry `j` at
`v + 4 + 4 j` and the carries at `v + 20`. -/
def add4Eqs (m : Nat → K) (sel : K) (a b c d v : Nat) : List K :=
  (List.range 4).flatMap (fun i => flagEqs sel [m (v + 4 + i), m (v + 8 + i), m (v + 12 + i),
    m (v + 16 + i)] (m (v + 4 + i) + m (v + 8 + i) + m (v + 12 + i) + m (v + 16 + i))) ++
  (List.range 4).map (fun i => sel * (m (v + 20 + i) -
    (m (v + 8 + i) + m (v + 12 + i) * 2 + m (v + 16 + i) * 3))) ++
  [sel * (m (v + 20) * 256 - (m a + m b + m c + m d - m v)),
    sel * (m (v + 21) * 256 -
      (m (a + 1) + m (b + 1) + m (c + 1) + m (d + 1) - m (v + 1) + m (v + 20))),
    sel * (m (v + 22) * 256 -
      (m (a + 2) + m (b + 2) + m (c + 2) + m (d + 2) - m (v + 2) + m (v + 21))),
    sel * (m (v + 23) * 256 -
      (m (a + 3) + m (b + 3) + m (c + 3) + m (d + 3) - m (v + 3) + m (v + 22)))]

/-- The sum of five words. The carries are at `v + 24`. -/
def add5Eqs (m : Nat → K) (sel : K) (a b c d e v : Nat) : List K :=
  (List.range 4).flatMap (fun i => flagEqs sel [m (v + 4 + i), m (v + 8 + i), m (v + 12 + i),
    m (v + 16 + i), m (v + 20 + i)]
    (m (v + 4 + i) + m (v + 8 + i) + m (v + 12 + i) + m (v + 16 + i) + m (v + 20 + i))) ++
  (List.range 4).map (fun i => sel * (m (v + 24 + i) -
    (m (v + 8 + i) + m (v + 12 + i) * 2 + m (v + 16 + i) * 3 + m (v + 20 + i) * 4))) ++
  [sel * (m (v + 24) * 256 - (m a + m b + m c + m d + m e - m v)),
    sel * (m (v + 25) * 256 -
      (m (a + 1) + m (b + 1) + m (c + 1) + m (d + 1) + m (e + 1) - m (v + 1) + m (v + 24))),
    sel * (m (v + 26) * 256 -
      (m (a + 2) + m (b + 2) + m (c + 2) + m (d + 2) + m (e + 2) - m (v + 2) + m (v + 25))),
    sel * (m (v + 27) * 256 -
      (m (a + 3) + m (b + 3) + m (c + 3) + m (d + 3) + m (e + 3) - m (v + 3) + m (v + 26)))]

end Forms

/-- Every byte lookup of the list is a row of the byte table. -/
def Tabled (ls : List (Lookup Base)) : Prop := ∀ l ∈ ls, ByteRow l.values

/-- The word with little-endian limbs at columns `a` to `a + 3`. -/
def word (m : Nat → Base) (a : Nat) : Nat :=
  (m a).val + (m (a + 1)).val * 256 + (m (a + 2)).val * 65536 + (m (a + 3)).val * 16777216

/-- The four limbs are bytes. -/
structure Bytes (m : Nat → Base) (a : Nat) : Prop where
  b0 : (m a).val < 256
  b1 : (m (a + 1)).val < 256
  b2 : (m (a + 2)).val < 256
  b3 : (m (a + 3)).val < 256

variable {m : Nat → Base}

theorem word_lt {a : Nat} (h : Bytes m a) : word m a < 2 ^ 32 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold word
  omega

theorem pair_bytes {sel : Base} {a : Nat} (h : Tabled (pairSends m sel a)) : Bytes m a := by
  simp only [Tabled, pairSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h
  exact ⟨(byte_pair h.1).1, (byte_pair h.1).2, (byte_pair h.2).1, (byte_pair h.2).2⟩

/-- Split a bitwise operation at the lowest byte. -/
theorem xor_split (x y a b : Nat) (hx : x < 256) (hy : y < 256) :
    (x + a * 256) ^^^ (y + b * 256) = (x ^^^ y) + (a ^^^ b) * 256 := by
  have hz : x ^^^ y < 2 ^ 8 := Nat.xor_lt_two_pow hx hy
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, show x + a * 256 = 2 ^ 8 * a + x by omega,
    show y + b * 256 = 2 ^ 8 * b + y by omega,
    show (x ^^^ y) + (a ^^^ b) * 256 = 2 ^ 8 * (a ^^^ b) + (x ^^^ y) by omega,
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ hz]
  split <;> simp

theorem and_split (x y a b : Nat) (hx : x < 256) (hy : y < 256) :
    (x + a * 256) &&& (y + b * 256) = (x &&& y) + (a &&& b) * 256 := by
  have hz : x &&& y < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x + a * 256 = 2 ^ 8 * a + x by omega,
    show y + b * 256 = 2 ^ 8 * b + y by omega,
    show (x &&& y) + (a &&& b) * 256 = 2 ^ 8 * (a &&& b) + (x &&& y) by omega,
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ hz]
  split <;> simp

theorem nested (m : Nat → Base) (a : Nat) : word m a = (m a).val +
    ((m (a + 1)).val + ((m (a + 2)).val + (m (a + 3)).val * 256) * 256) * 256 := by
  unfold word
  omega

theorem xor_word {sel : Base} {a b v : Nat} (h : Tabled (bitSends m sel 2 a b v)) :
    Bytes m a ∧ Bytes m b ∧ Bytes m v ∧ word m v = word m a ^^^ word m b := by
  simp only [Tabled, bitSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 := byte_xor h0; have h1 := byte_xor h1; have h2 := byte_xor h2; have h3 := byte_xor h3
  have lt (x y : Nat) (hx : x < 2 ^ 8) (hy : y < 2 ^ 8) : x ^^^ y < 256 := Nat.xor_lt_two_pow hx hy
  refine ⟨⟨h0.1, h1.1, h2.1, h3.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1, h3.2.1⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h0.2.2]; exact lt _ _ h0.1 h0.2.1
  · rw [h1.2.2]; exact lt _ _ h1.1 h1.2.1
  · rw [h2.2.2]; exact lt _ _ h2.1 h2.2.1
  · rw [h3.2.2]; exact lt _ _ h3.1 h3.2.1
  · rw [nested, nested, nested, xor_split _ _ _ _ h0.1 h0.2.1, xor_split _ _ _ _ h1.1 h1.2.1,
      xor_split _ _ _ _ h2.1 h2.2.1, h0.2.2, h1.2.2, h2.2.2, h3.2.2]

theorem and_word {sel : Base} {a b v : Nat} (h : Tabled (bitSends m sel 0 a b v)) :
    Bytes m a ∧ Bytes m b ∧ Bytes m v ∧ word m v = word m a &&& word m b := by
  simp only [Tabled, bitSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 := byte_and h0; have h1 := byte_and h1; have h2 := byte_and h2; have h3 := byte_and h3
  have lt (x y : Nat) (hx : x < 256) : x &&& y < 256 := lt_of_le_of_lt Nat.and_le_left hx
  refine ⟨⟨h0.1, h1.1, h2.1, h3.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1, h3.2.1⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h0.2.2]; exact lt _ _ h0.1
  · rw [h1.2.2]; exact lt _ _ h1.1
  · rw [h2.2.2]; exact lt _ _ h2.1
  · rw [h3.2.2]; exact lt _ _ h3.1
  · rw [nested, nested, nested, and_split _ _ _ _ h0.1 h0.2.1, and_split _ _ _ _ h1.1 h1.2.1,
      and_split _ _ _ _ h2.1 h2.2.1, h0.2.2, h1.2.2, h2.2.2, h3.2.2]

/-- A rotation splits a word at bit `n`. -/
theorem rotr_eq (x n : Nat) (hx : x < 2 ^ 32) (hn : n ≤ 32) :
    rotr x n = x / 2 ^ n + x % 2 ^ n * 2 ^ (32 - n) := by
  have whole : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
  have low : x / 2 ^ n < 2 ^ (32 - n) := Nat.div_lt_of_lt_mul (whole ▸ hx)
  have high : (x <<< (32 - n)) % 2 ^ 32 = (x % 2 ^ n) <<< (32 - n) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, whole, Nat.mul_mod_mul_right]
  rw [rotr, high, Nat.shiftRight_eq_div_pow, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt low,
    Nat.shiftLeft_eq, Nat.add_comm]

/-- The equation of a limb with its shifted part and the bits of the limb above it. -/
theorem limb_eq {v s c r : Base} {k : Nat} {x y : Nat} (small : 0 < k ∧ k < 8)
    (hr : r = ((2 ^ (8 - k) : Nat) : Base)) (hx : x < 256) (hs : s.val = x / 2 ^ k)
    (hc : c.val = y % 2 ^ k) (h : v - (s + c * r) = 0) :
    v.val = x / 2 ^ k + y % 2 ^ k * 2 ^ (8 - k) ∧ v.val < 256 := by
  have bound : x / 2 ^ k + y % 2 ^ k * 2 ^ (8 - k) < 256 := by
    have : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    obtain ⟨h0, h8⟩ := small
    interval_cases k <;> omega
  have e : v = ((x / 2 ^ k + y % 2 ^ k * 2 ^ (8 - k) : Nat) : Base) := by
    rw [sub_eq_zero.mp h, hr, Nat.cast_add, Nat.cast_mul, ← hs, ← hc, cast_val, cast_val]
  rw [e, val_cast (by omega)]
  exact ⟨rfl, bound⟩

/-- The rotation distances of SHA-256. -/
def distances : List Nat := [2, 6, 7, 11, 13, 17, 18, 19, 22, 25]

/-- Rotating the limbs by `n / 8` and then their bits by `n % 8` rotates the word. -/
theorem rotate_nat {n : Nat} (hn : n ∈ distances) (x : Nat → Nat) (h0 : x 0 < 256)
    (h1 : x 1 < 256) (h2 : x 2 < 256) :
    (x ((0 + n / 8) % 4) / 2 ^ (n % 8) + x ((1 + n / 8) % 4) % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) +
      (x ((1 + n / 8) % 4) / 2 ^ (n % 8) + x ((2 + n / 8) % 4) % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) * 256 +
      (x ((2 + n / 8) % 4) / 2 ^ (n % 8) + x ((3 + n / 8) % 4) % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) * 65536 +
      (x ((3 + n / 8) % 4) / 2 ^ (n % 8) + x ((0 + n / 8) % 4) % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) *
        16777216 =
    (x 0 + x 1 * 256 + x 2 * 65536 + x 3 * 16777216) / 2 ^ n +
      (x 0 + x 1 * 256 + x 2 * 65536 + x 3 * 16777216) % 2 ^ n * 2 ^ (32 - n) := by
  simp only [distances, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceSub] <;> omega

theorem rotate_word {sel k r : Base} {a v B n : Nat} (hn : n ∈ distances) (hB : B = n / 8)
    (hk : k = ((n % 8 : Nat) : Base)) (hr : r = ((2 ^ (8 - n % 8) : Nat) : Base))
    (h : Tabled (rotateSends m sel a v B k)) (e : ∀ x ∈ rotateEqs m v r, x = 0) :
    Bytes m a ∧ Bytes m v ∧ word m v = rotr (word m a) n := by
  have small : 0 < n % 8 ∧ n % 8 < 8 ∧ n ≤ 32 ∧ n / 8 < 4 :=
    (by decide : ∀ n ∈ distances, 0 < n % 8 ∧ n % 8 < 8 ∧ n ≤ 32 ∧ n / 8 < 4) n hn
  simp only [Tabled, rotateSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, hk] at h
  simp only [rotateEqs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at e
  subst hB
  obtain ⟨h3, h2, h1, h0⟩ := h
  obtain ⟨e2, e1, e0, e3⟩ := e
  have h0 := byte_shift small.2.1 h0; have h1 := byte_shift small.2.1 h1
  have h2 := byte_shift small.2.1 h2; have h3 := byte_shift small.2.1 h3
  have e0 := limb_eq ⟨small.1, small.2.1⟩ hr h0.1 h0.2.1 h1.2.2 e0
  have e1 := limb_eq ⟨small.1, small.2.1⟩ hr h1.1 h1.2.1 h2.2.2 e1
  have e2 := limb_eq ⟨small.1, small.2.1⟩ hr h2.1 h2.2.1 h3.2.2 e2
  have e3 := limb_eq ⟨small.1, small.2.1⟩ hr h3.1 h3.2.1 h0.2.2 e3
  have b : Bytes m a := by
    have hB := small.2.2.2
    generalize n / 8 = B at *
    interval_cases B
    · exact ⟨h0.1, h1.1, h2.1, h3.1⟩
    · exact ⟨h3.1, h0.1, h1.1, h2.1⟩
    · exact ⟨h2.1, h3.1, h0.1, h1.1⟩
    · exact ⟨h1.1, h2.1, h3.1, h0.1⟩
  refine ⟨b, ⟨e0.2, e1.2, e2.2, e3.2⟩, ?_⟩
  rw [rotr_eq _ _ (word_lt b) small.2.2.1, word, e0.1, e1.1, e2.1, e3.1, word,
    ← Nat.zero_add (n / 8)]
  have := rotate_nat hn (fun i => (m (a + i)).val) b.b0 b.b1 b.b2
  simpa using this

/-- The shift distances of SHA-256. -/
theorem shift_nat {n : Nat} (hn : n = 3 ∨ n = 10) (x : Nat → Nat) (h0 : x 0 < 256) :
    let y := fun i => if i + n / 8 < 4 then x (i + n / 8) else 0
    (y 0 / 2 ^ (n % 8) + y 1 % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) +
      (y 1 / 2 ^ (n % 8) + y 2 % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) * 256 +
      (y 2 / 2 ^ (n % 8) + y 3 % 2 ^ (n % 8) * 2 ^ (8 - n % 8)) * 65536 +
      y 3 / 2 ^ (n % 8) * 16777216 =
    (x 0 + x 1 * 256 + x 2 * 65536 + x 3 * 16777216) / 2 ^ n := by
  rcases hn with rfl | rfl <;>
    simp <;> omega

theorem shift_word {sel k r : Base} {a v B n : Nat} (hn : n = 3 ∨ n = 10) (hB : B = n / 8)
    (hk : k = ((n % 8 : Nat) : Base)) (hr : r = ((2 ^ (8 - n % 8) : Nat) : Base))
    (whole : Bytes m a)
    (h : Tabled (shiftSends m sel a v B k)) (e : ∀ x ∈ shiftEqs m v r, x = 0) :
    Bytes m v ∧ word m v = word m a >>> n := by
  have small : 0 < n % 8 ∧ n % 8 < 8 := by rcases hn with rfl | rfl <;> decide
  simp only [Tabled, shiftSends, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, hk] at h
  simp only [shiftEqs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at e
  subst hB
  obtain ⟨h3, h2, h1, h0⟩ := h
  obtain ⟨e2, e1, e0, e3⟩ := e
  have h0 := byte_shift small.2 h0; have h1 := byte_shift small.2 h1
  have h2 := byte_shift small.2 h2; have h3 := byte_shift small.2 h3
  have e0 := limb_eq small hr h0.1 h0.2.1 h1.2.2 e0
  have e1 := limb_eq small hr h1.1 h1.2.1 h2.2.2 e1
  have e2 := limb_eq small hr h2.1 h2.2.1 h3.2.2 e2
  have e3 : (m (v + 3)).val = _ := (congrArg ZMod.val (sub_eq_zero.mp e3)).trans h3.2.1
  have top : (m (v + 3)).val < 256 := by
    rw [e3]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h3.1
  refine ⟨⟨e0.2, e1.2, e2.2, top⟩, ?_⟩
  rw [Nat.shiftRight_eq_div_pow, word, e0.1, e1.1, e2.1, e3, word]
  have := shift_nat hn (fun i => (m (a + i)).val) whole.b0
  have push (c : Prop) [Decidable c] (x : Base) : (if c then x else 0).val = if c then x.val else 0 := by
    split <;> simp
  simpa [push] using this

theorem not_word {sel : Base} {a v : Nat} (real : sel = 1) (b : Bytes m a)
    (e : ∀ x ∈ notEqs m sel a v, x = 0) : Bytes m v ∧ word m v = 2 ^ 32 - 1 - word m a := by
  simp only [notEqs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, real, one_mul] at e
  have key {x y : Base} (hx : x.val < 256) (h : y + x - 255 = 0) : y.val = 255 - x.val := by
    have : y = ((255 - x.val : Nat) : Base) := by
      rw [Nat.cast_sub (by omega), cast_val]
      linear_combination h
    rw [this, val_cast (by omega)]
  obtain ⟨b0, b1, b2, b3⟩ := b
  have e0 := key b0 e.1; have e1 := key b1 e.2.1
  have e2 := key b2 e.2.2.1; have e3 := key b3 e.2.2.2
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  unfold word
  omega

theorem flag_nat {x : Base} (h : x * (x - 1) = 0) : ∃ n : Nat, n ≤ 1 ∧ x = n := by
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨0, by omega, by simpa using h⟩
  · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h⟩

/-- One limb of a sum with a Boolean carry. -/
theorem carry_step {v c : Base} {s : Nat} (small : s < 65536) (hv : v.val < 256)
    (bool : c * (c - 1) = 0) (h : c = ((s : Base) - v) * 2122383361) :
    ∃ n : Nat, c = n ∧ s = v.val + 256 * n := by
  obtain ⟨n, hn, e⟩ := flag_nat bool
  refine ⟨n, e, cast_eq (by omega) (by omega) ?_⟩
  have inv : (2122383361 : Base) * 256 = 1 := by decide
  rw [Nat.cast_add, Nat.cast_mul, cast_val, ← e, h]
  linear_combination ((v : Base) - (s : Base)) * inv

theorem add_word {sel : Base} {a b v : Nat} (real : sel = 1) (ba : Bytes m a) (bb : Bytes m b)
    (bv : Bytes m v) (e : ∀ x ∈ addEqs m sel a b v, x = 0) :
    word m v = (word m a + word m b) % 2 ^ 32 := by
  simp only [addEqs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true, real, one_mul] at e
  obtain ⟨e0, e1, e2, e3, -⟩ := e
  obtain ⟨a0, a1, a2, a3⟩ := ba
  obtain ⟨b0, b1, b2, b3⟩ := bb
  obtain ⟨v0, v1, v2, v3⟩ := bv
  obtain ⟨c0, k0, s0⟩ := carry_step (s := (m a).val + (m b).val) (by omega) v0 e0
    (by push_cast [cast_val]; ring)
  rw [k0] at e1 e2 e3
  obtain ⟨c1, k1, s1⟩ := carry_step (s := (m (a + 1)).val + (m (b + 1)).val + c0) (by omega) v1 e1
    (by push_cast [cast_val]; ring)
  rw [k1] at e2 e3
  obtain ⟨c2, k2, s2⟩ := carry_step (s := (m (a + 2)).val + (m (b + 2)).val + c1) (by omega) v2 e2
    (by push_cast [cast_val]; ring)
  rw [k2] at e3
  obtain ⟨c3, k3, s3⟩ := carry_step (s := (m (a + 3)).val + (m (b + 3)).val + c2) (by omega) v3 e3
    (by push_cast [cast_val]; ring)
  unfold word
  omega

/-- A carry chosen by exactly one of four flags is at most three. -/
theorem choose4 {f0 f1 f2 f3 c : Base} (e : ∀ x ∈ flagEqs 1 [f0, f1, f2, f3] (f0 + f1 + f2 + f3), x = 0)
    (h : 1 * (c - (f1 + f2 * 2 + f3 * 3)) = 0) : ∃ n : Nat, n ≤ 3 ∧ c = n := by
  simp only [flagEqs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, one_mul,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at e h
  obtain ⟨e0, e1, e2, e3, sum⟩ := e
  obtain ⟨n0, l0, rfl⟩ := flag_nat e0; obtain ⟨n1, l1, rfl⟩ := flag_nat e1
  obtain ⟨n2, l2, rfl⟩ := flag_nat e2; obtain ⟨n3, l3, rfl⟩ := flag_nat e3
  have sum : n0 + n1 + n2 + n3 = 1 := cast_eq (by omega) (by omega)
    (by push_cast; linear_combination sum)
  exact ⟨n1 + n2 * 2 + n3 * 3, by omega, by push_cast; linear_combination h⟩

theorem choose5 {f0 f1 f2 f3 f4 c : Base}
    (e : ∀ x ∈ flagEqs 1 [f0, f1, f2, f3, f4] (f0 + f1 + f2 + f3 + f4), x = 0)
    (h : 1 * (c - (f1 + f2 * 2 + f3 * 3 + f4 * 4)) = 0) : ∃ n : Nat, n ≤ 4 ∧ c = n := by
  simp only [flagEqs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, one_mul,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at e h
  obtain ⟨e0, e1, e2, e3, e4, sum⟩ := e
  obtain ⟨n0, l0, rfl⟩ := flag_nat e0; obtain ⟨n1, l1, rfl⟩ := flag_nat e1
  obtain ⟨n2, l2, rfl⟩ := flag_nat e2; obtain ⟨n3, l3, rfl⟩ := flag_nat e3
  obtain ⟨n4, l4, rfl⟩ := flag_nat e4
  have sum : n0 + n1 + n2 + n3 + n4 = 1 := cast_eq (by omega) (by omega)
    (by push_cast; linear_combination sum)
  exact ⟨n1 + n2 * 2 + n3 * 3 + n4 * 4, by omega, by push_cast; linear_combination h⟩

/-- One limb of a sum with a small carry. -/
theorem wide_step {v c : Base} {s n : Nat} (small : s < 65536) (hv : v.val < 256) (hn : n ≤ 4)
    (hc : c = n) (h : 1 * (c * 256 - ((s : Base) - v)) = 0) : s = v.val + 256 * n := by
  refine cast_eq (by omega) (by omega) ?_
  rw [Nat.cast_add, Nat.cast_mul, cast_val, ← hc]
  push_cast
  linear_combination -h

theorem add4_word {sel : Base} {a b c d v : Nat} (real : sel = 1) (ba : Bytes m a)
    (bb : Bytes m b) (bc : Bytes m c) (bd : Bytes m d) (bv : Bytes m v)
    (e : ∀ x ∈ add4Eqs m sel a b c d v, x = 0) :
    word m v = (word m a + word m b + word m c + word m d) % 2 ^ 32 := by
  subst real
  rw [add4Eqs, List.forall_mem_append, List.forall_mem_append] at e
  obtain ⟨⟨flags, carries⟩, sums⟩ := e
  simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range] at flags carries
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at sums
  obtain ⟨a0, a1, a2, a3⟩ := ba; obtain ⟨b0, b1, b2, b3⟩ := bb
  obtain ⟨c0, c1, c2, c3⟩ := bc; obtain ⟨d0, d1, d2, d3⟩ := bd
  obtain ⟨v0, v1, v2, v3⟩ := bv
  obtain ⟨n0, l0, k0⟩ := choose4 (flags 0 (by omega)) (carries 0 (by omega))
  obtain ⟨n1, l1, k1⟩ := choose4 (flags 1 (by omega)) (carries 1 (by omega))
  obtain ⟨n2, l2, k2⟩ := choose4 (flags 2 (by omega)) (carries 2 (by omega))
  obtain ⟨n3, l3, k3⟩ := choose4 (flags 3 (by omega)) (carries 3 (by omega))
  obtain ⟨s0, s1, s2, s3⟩ := sums
  have s0 := wide_step (s := (m a).val + (m b).val + (m c).val + (m d).val) (by omega) v0
    (by omega) k0 (by push_cast [cast_val]; linear_combination s0)
  have s1 := wide_step (s := (m (a + 1)).val + (m (b + 1)).val + (m (c + 1)).val + (m (d + 1)).val + n0)
    (by omega) v1 (by omega) k1
    (by rw [Nat.add_zero] at k0; push_cast [cast_val]; rw [← k0]; linear_combination s1)
  have s2 := wide_step (s := (m (a + 2)).val + (m (b + 2)).val + (m (c + 2)).val + (m (d + 2)).val + n1)
    (by omega) v2 (by omega) k2 (by push_cast [cast_val]; rw [← k1]; linear_combination s2)
  have s3 := wide_step (s := (m (a + 3)).val + (m (b + 3)).val + (m (c + 3)).val + (m (d + 3)).val + n2)
    (by omega) v3 (by omega) k3 (by push_cast [cast_val]; rw [← k2]; linear_combination s3)
  unfold word
  omega

theorem add5_word {sel : Base} {a b c d f v : Nat} (real : sel = 1) (ba : Bytes m a)
    (bb : Bytes m b) (bc : Bytes m c) (bd : Bytes m d) (bf : Bytes m f) (bv : Bytes m v)
    (e : ∀ x ∈ add5Eqs m sel a b c d f v, x = 0) :
    word m v = (word m a + word m b + word m c + word m d + word m f) % 2 ^ 32 := by
  subst real
  rw [add5Eqs, List.forall_mem_append, List.forall_mem_append] at e
  obtain ⟨⟨flags, carries⟩, sums⟩ := e
  simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range] at flags carries
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at sums
  obtain ⟨a0, a1, a2, a3⟩ := ba; obtain ⟨b0, b1, b2, b3⟩ := bb
  obtain ⟨c0, c1, c2, c3⟩ := bc; obtain ⟨d0, d1, d2, d3⟩ := bd
  obtain ⟨f0, f1, f2, f3⟩ := bf; obtain ⟨v0, v1, v2, v3⟩ := bv
  obtain ⟨n0, l0, k0⟩ := choose5 (flags 0 (by omega)) (carries 0 (by omega))
  obtain ⟨n1, l1, k1⟩ := choose5 (flags 1 (by omega)) (carries 1 (by omega))
  obtain ⟨n2, l2, k2⟩ := choose5 (flags 2 (by omega)) (carries 2 (by omega))
  obtain ⟨n3, l3, k3⟩ := choose5 (flags 3 (by omega)) (carries 3 (by omega))
  obtain ⟨s0, s1, s2, s3⟩ := sums
  have s0 := wide_step (s := (m a).val + (m b).val + (m c).val + (m d).val + (m f).val) (by omega) v0
    (by omega) k0 (by push_cast [cast_val]; linear_combination s0)
  have s1 := wide_step (s := (m (a + 1)).val + (m (b + 1)).val + (m (c + 1)).val +
      (m (d + 1)).val + (m (f + 1)).val + n0) (by omega) v1 (by omega) k1
    (by rw [Nat.add_zero] at k0; push_cast [cast_val]; rw [← k0]; linear_combination s1)
  have s2 := wide_step (s := (m (a + 2)).val + (m (b + 2)).val + (m (c + 2)).val +
      (m (d + 2)).val + (m (f + 2)).val + n1) (by omega) v2 (by omega) k2
    (by push_cast [cast_val]; rw [← k1]; linear_combination s2)
  have s3 := wide_step (s := (m (a + 3)).val + (m (b + 3)).val + (m (c + 3)).val +
      (m (d + 3)).val + (m (f + 3)).val + n2) (by omega) v3 (by omega) k3
    (by push_cast [cast_val]; rw [← k2]; linear_combination s3)
  unfold word
  omega

end Ziren.Hash
