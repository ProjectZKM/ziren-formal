import Projects.BitcoinStarkVerifier.WhirGc.Generated.Tower
import Projects.BitcoinStarkVerifier.WhirGc.Model.Tower
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Gates

/-! The recorded tower gadgets multiply and square in GF(2^128). The readers
follow the recursion of tower.rs and hold at every level of the tower. -/
open BitcoinTape BitcoinTape.Tower
open Proofs.BitcoinStarkVerifier.WhirGc.Gates (Reader Spec emit fail spec_pure spec_bind spec_mono
  spec_fail spec_emit Matches apply_match)

namespace Proofs.BitcoinStarkVerifier.WhirGc.Tower

/-! ### Readers -/

def add : List Nat → List Nat → Reader (List Nat)
  | [], [] => pure []
  | x :: xs, y :: ys => do
    let w ← emit .xor x y
    let ws ← add xs ys
    pure (w :: ws)
  | _, _ => fail

def alpha : Nat → List Nat → Reader (List Nat)
  | 0, x => pure x
  | k+1, x => do
    let high ← alpha k (x.drop (2^k))
    let sum ← add (x.take (2^k)) high
    pure (x.drop (2^k) ++ sum)

def mul : Nat → List Nat → List Nat → Reader (List Nat)
  | 0, x, y => do
    let w ← emit .and (x.headD 0) (y.headD 0)
    pure [w]
  | k+1, x, y => do
    let low ← mul k (x.take (2^k)) (y.take (2^k))
    let high ← mul k (x.drop (2^k)) (y.drop (2^k))
    let s ← add (x.take (2^k)) (x.drop (2^k))
    let t ← add (y.take (2^k)) (y.drop (2^k))
    let both ← mul k s t
    let part ← add both low
    let cross ← add part high
    let first ← add low high
    let turned ← alpha k high
    let second ← add cross turned
    pure (first ++ second)

def square : Nat → List Nat → Reader (List Nat)
  | 0, x => pure x
  | k+1, x => do
    let low ← square k (x.take (2^k))
    let high ← square k (x.drop (2^k))
    let first ← add low high
    let second ← alpha k high
    pure (first ++ second)

/-! ### Elements on wires -/

/-- The element on `2^k` wires. -/
def held (v : Nat → Bool) (k : Nat) (x : List Nat) : (level k).K := element k (x.map v)

section
variable {v : Nat → Bool}

private theorem held_split (k : Nat) (x : List Nat) :
    held v (k+1) x = (⟨held v k (x.take (2^k)), held v k (x.drop (2^k))⟩ : (level k).Next) := by
  unfold held
  rw [List.map_take, List.map_drop]
  rfl

private theorem held_append (k : Nat) {x y : List Nat} (h : x.length = 2^k) :
    held v (k+1) (x ++ y) = (⟨held v k x, held v k y⟩ : (level k).Next) := by
  rw [held_split, ← h, List.take_left, List.drop_left]

private theorem take_length {k : Nat} {x : List Nat} (h : x.length = 2^(k+1)) :
    (x.take (2^k)).length = 2^k := by
  rw [List.length_take, h, pow_succ]; omega

private theorem drop_length {k : Nat} {x : List Nat} (h : x.length = 2^(k+1)) :
    (x.drop (2^k)).length = 2^k := by
  rw [List.length_drop, h, pow_succ]; omega

private abbrev one (b : Bool) : ZMod 2 := if b then 1 else 0

/-- XOR adds the elements of any level. -/
theorem element_xor (k : Nat) {a b : List Bool} (h : a.length = 2^k) (h' : b.length = 2^k) :
    element k (List.zipWith Bool.xor a b) = element k a + element k b := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h'
    have h : ∀ x y, one (x ^^ y) = one x + one y := by decide
    exact h x y
  | succ k ih =>
    simp only [element, List.take_zipWith, List.drop_zipWith]
    rw [ih, ih]
    · rfl
    all_goals simp only [List.length_take, List.length_drop, h, h', pow_succ]; omega

theorem add_spec (x y : List Nat) : Spec v (add x y) fun out =>
    x.length = y.length ∧ out.length = x.length ∧
      out.map v = List.zipWith Bool.xor (x.map v) (y.map v) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact spec_pure (by simp)
    | cons => exact spec_fail
  | cons p ps ih =>
    cases y with
    | nil => exact spec_fail
    | cons q qs =>
      refine spec_bind spec_emit fun w hw => spec_bind (ih _) fun ws ⟨h, l, e⟩ => spec_pure ?_
      exact ⟨by simp [h], by simp [l], by simp [hw, e, Op.eval]⟩

theorem add_held (k : Nat) {x y : List Nat} (hx : x.length = 2^k) : Spec v (add x y) fun out =>
    out.length = 2^k ∧ held v k out = held v k x + held v k y := by
  refine spec_mono (add_spec x y) fun out ⟨h, l, e⟩ => ⟨by omega, ?_⟩
  rw [held, e]
  exact element_xor k (by simp [hx]) (by simp; omega)

theorem alpha_spec (k : Nat) {x : List Nat} (hx : x.length = 2^k) : Spec v (alpha k x) fun out =>
    out.length = 2^k ∧ held v k out = (level k).α * held v k x := by
  induction k generalizing x with
  | zero => exact spec_pure ⟨hx, (one_mul (M := ZMod 2) _).symm⟩
  | succ k ih =>
    refine spec_bind (ih (drop_length hx)) fun high ⟨_, hh⟩ =>
      spec_bind (add_held k (take_length hx)) fun sum ⟨hl, hs⟩ => spec_pure ⟨?_, ?_⟩
    · rw [List.length_append, hl, drop_length hx, pow_succ]; omega
    · rw [held_append k (drop_length hx), hs, hh, held_split]
      change _ = (QuadraticAlgebra.omega : (level k).Next) * _
      ext <;> simp

private theorem char_two (k : Nat) (x : (level k).K) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem mul_spec (k : Nat) {x y : List Nat} (hx : x.length = 2^k) (hy : y.length = 2^k) :
    Spec v (mul k x y) fun out => out.length = 2^k ∧ held v k out = held v k x * held v k y := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hx
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hy
    refine spec_bind spec_emit fun w hw => spec_pure ⟨rfl, ?_⟩
    have h : ∀ x y, one (x && y) = one x * one y := by decide
    change one (v w) = one (v p) * one (v q)
    rw [hw]
    exact h _ _
  | succ k ih =>
    refine spec_bind (ih (take_length hx) (take_length hy)) fun low ⟨ll, hlow⟩ =>
      spec_bind (ih (drop_length hx) (drop_length hy)) fun high ⟨lh, hhigh⟩ =>
      spec_bind (add_held k (take_length hx)) fun s ⟨ls, hs⟩ =>
      spec_bind (add_held k (take_length hy)) fun t ⟨lt, ht⟩ =>
      spec_bind (ih ls lt) fun both ⟨lb, hboth⟩ =>
      spec_bind (add_held k lb) fun part ⟨lp, hpart⟩ =>
      spec_bind (add_held k lp) fun cross ⟨lc, hcross⟩ =>
      spec_bind (add_held k ll) fun first ⟨lf, hfirst⟩ =>
      spec_bind (alpha_spec k lh) fun turned ⟨_, hturned⟩ =>
      spec_bind (add_held k lc) fun second ⟨l2, hsecond⟩ => spec_pure ⟨?_, ?_⟩
    · rw [List.length_append, lf, l2, pow_succ]; omega
    · rw [held_append k lf, held_split k x, held_split k y, hsecond, hturned, hcross, hpart, hfirst,
        hboth, hs, ht, hlow, hhigh]
      generalize held v k (x.take (2^k)) = a
      generalize held v k (x.drop (2^k)) = b
      generalize held v k (y.take (2^k)) = c
      generalize held v k (y.drop (2^k)) = d
      have h1 := char_two k (a * c)
      have h2 := char_two k (b * d)
      change _ = (⟨a, b⟩ : (level k).Next) * ⟨c, d⟩
      ext
      · simp only [QuadraticAlgebra.re_mul, one_mul]
      · simp only [QuadraticAlgebra.im_mul]
        linear_combination h1 + h2

private theorem next_sq (L : Level) (a b : L.K) :
    (⟨a^2 + b^2, L.α * b^2⟩ : L.Next) = (⟨a, b⟩ : L.Next)^2 := by
  have h : a * b + a * b = 0 := CharTwo.add_self_eq_zero _
  rw [pow_two (⟨a, b⟩ : L.Next)]
  ext
  · simp only [QuadraticAlgebra.re_mul, one_mul, pow_two]
  · simp only [QuadraticAlgebra.im_mul]
    linear_combination -h

theorem square_spec (k : Nat) {x : List Nat} (hx : x.length = 2^k) :
    Spec v (square k x) fun out => out.length = 2^k ∧ held v k out = held v k x ^ 2 := by
  induction k generalizing x with
  | zero =>
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hx
    refine spec_pure ⟨rfl, ?_⟩
    have h : ∀ x, one x = one x ^ 2 := by decide
    exact h _
  | succ k ih =>
    refine spec_bind (ih (take_length hx)) fun low ⟨ll, hlow⟩ =>
      spec_bind (ih (drop_length hx)) fun high ⟨lh, hhigh⟩ =>
      spec_bind (add_held k ll) fun first ⟨lf, hfirst⟩ =>
      spec_bind (alpha_spec k lh) fun second ⟨l2, hsecond⟩ => spec_pure ⟨?_, ?_⟩
    · rw [List.length_append, lf, l2, pow_succ]; omega
    · rw [held_append k lf, held_split k x, hsecond, hfirst, hlow, hhigh]
      generalize held v k (x.take (2^k)) = a
      generalize held v k (x.drop (2^k)) = b
      exact next_sq (level k) a b

end

/-! ### The recorded lists -/

theorem product_match :
    Matches (mul 7 (List.range' 2 128) (List.range' 130 128)) towerProduct = true := by
  decide +kernel

theorem square_match : Matches (square 7 (List.range' 2 128)) towerSquare = true := by
  decide +kernel

/-- Every assignment that satisfies the recorded multiplier carries the product. -/
theorem product_gates {v : Nat → Bool} (h : towerProduct.Holds v) :
    held v 7 towerProduct.out = held v 7 (List.range' 2 128) * held v 7 (List.range' 130 128) :=
  (apply_match product_match h (mul_spec 7 (by simp) (by simp))).2

theorem square_gates {v : Nat → Bool} (h : towerSquare.Holds v) :
    held v 7 towerSquare.out = held v 7 (List.range' 2 128) ^ 2 :=
  (apply_match square_match h (square_spec 7 (by simp))).2

end Proofs.BitcoinStarkVerifier.WhirGc.Tower
