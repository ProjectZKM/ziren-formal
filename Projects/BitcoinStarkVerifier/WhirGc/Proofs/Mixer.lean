import Projects.BitcoinStarkVerifier.WhirGc.Generated.Mixer
import Projects.BitcoinStarkVerifier.WhirGc.Model.Blake3
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Tower
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Gadgets

/-! The recorded Blake3 mixing gadget computes the quarter-round, and the
recorded schedule is the one of the specification. -/
open BitcoinTape BitcoinTape.Blake3
open Proofs.BitcoinStarkVerifier.WhirGc.Gates (Reader Spec emit fail spec_pure spec_bind spec_mono
  spec_fail spec_emit Matches apply_match bit bit_lt word_lt)
open Proofs.BitcoinStarkVerifier.WhirGc.Tower (add add_spec)

namespace Proofs.BitcoinStarkVerifier.WhirGc.Mixer

/-! ### Readers -/

/-- `wrapping_add_u32` computes no carry out of the last bit. -/
def sum : List Nat → List Nat → Nat → Reader (List Nat)
  | [x], [y], c => do
    let p ← emit .xor x y
    let r ← emit .xor p c
    pure [r]
  | x :: xs, y :: ys, c => do
    let p ← emit .xor x y
    let r ← emit .xor p c
    let xc ← emit .xor x c
    let yc ← emit .xor y c
    let t ← emit .and xc yc
    let next ← emit .xor c t
    let rest ← sum xs ys next
    pure (r :: rest)
  | _, _, _ => fail

def rotate (n : Nat) (x : List Nat) : List Nat := x.drop n ++ x.take n

def mix (a b c d x y : List Nat) : Reader (List Nat) := do
  let t ← sum a b 0
  let a ← sum t x 0
  let d ← add d a
  let c ← sum c (rotate 16 d) 0
  let b ← add b c
  let t ← sum a (rotate 12 b) 0
  let a ← sum t y 0
  let d ← add (rotate 16 d) a
  let c ← sum c (rotate 8 d) 0
  let b ← add (rotate 12 b) c
  pure (a ++ rotate 7 b ++ c ++ rotate 8 d)

/-! ### Words on wires -/

/-- The 32-bit word on a list of wires. -/
def held (v : Nat → Bool) (x : List Nat) : Word := ofBits 32 (x.map v)

section
variable {v : Nat → Bool}

theorem sum_spec (x y : List Nat) (c : Nat) : Spec v (sum x y c) fun out =>
    out.length = x.length ∧ x.length = y.length ∧
      word v out = (word v x + word v y + bit v c) % 2^x.length := by
  induction x generalizing y c with
  | nil => cases y <;> exact spec_fail
  | cons p ps ih =>
    cases y with
    | nil => cases ps <;> exact spec_fail
    | cons q qs =>
      by_cases one : ps = [] ∧ qs = []
      · obtain ⟨rfl, rfl⟩ := one
        refine spec_bind spec_emit fun t ht => spec_bind spec_emit fun r hr => spec_pure ⟨rfl, rfl, ?_⟩
        simp only [word, bit, hr, ht, Op.eval, List.length_singleton]
        cases v p <;> cases v q <;> cases v c <;> rfl
      · have step : sum (p :: ps) (q :: qs) c = (do
            let t ← emit .xor p q
            let r ← emit .xor t c
            let xc ← emit .xor p c
            let yc ← emit .xor q c
            let t ← emit .and xc yc
            let next ← emit .xor c t
            let rest ← sum ps qs next
            pure (r :: rest)) := by
          cases ps <;> cases qs <;> first | rfl | exact absurd ⟨rfl, rfl⟩ one
        rw [step]
        refine spec_bind spec_emit fun t h1 => spec_bind spec_emit fun r h2 =>
          spec_bind spec_emit fun xc h3 => spec_bind spec_emit fun yc h4 =>
          spec_bind spec_emit fun u h5 => spec_bind spec_emit fun next h6 =>
          spec_bind (ih _ _) fun rest ⟨hl, he, hw⟩ => spec_pure ⟨by simp [hl], by simp [he], ?_⟩
        have full : bit v r + 2 * bit v next = bit v p + bit v q + bit v c := by
          simp only [bit, h6, h5, h4, h3, h2, h1, Op.eval]
          cases v p <;> cases v q <;> cases v c <;> rfl
        have low := bit_lt v r
        change bit v r + 2 * word v rest = (bit v p + 2 * word v ps + (bit v q + 2 * word v qs) + _) % _
        rw [hw, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul]
        have e : bit v p + 2 * word v ps + (bit v q + 2 * word v qs) + bit v c =
            bit v r + 2 * (word v ps + word v qs + bit v next) := by omega
        rw [e]
        congr 1
        · omega
        · congr 2; omega

theorem word_eq (v : Nat → Bool) (x : List Nat) : word v x = digits (x.map v) := by
  induction x with
  | nil => rfl
  | cons w x ih => rw [word, ih, List.map_cons, digits]

theorem held_nat {x : List Nat} (h : x.length = 32) : (held v x).toNat = word v x := by
  have lt := word_lt v x
  rw [h] at lt
  rw [held, ofBits, BitVec.toNat_ofNat, ← word_eq, Nat.mod_eq_of_lt lt]

theorem sum_held (h0 : v 0 = false) {x y : List Nat} (hx : x.length = 32) :
    Spec v (sum x y 0) fun out => out.length = 32 ∧ held v out = held v x + held v y := by
  refine spec_mono (sum_spec x y 0) fun out ⟨l, e, h⟩ => ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [held_nat (by omega), h, BitVec.toNat_add, held_nat hx, held_nat (by omega), hx]
  simp [bit, h0]

theorem add_held {x y : List Nat} (hx : x.length = 32) :
    Spec v (add x y) fun out => out.length = 32 ∧ held v out = held v x ^^^ held v y := by
  refine spec_mono (add_spec x y) fun out ⟨h, l, e⟩ => ⟨by omega, bits_inj ?_⟩
  rw [bits_xor]
  simp only [held]
  rw [bits_ofBits (by simp; omega), bits_ofBits (by simp [hx]), bits_ofBits (by simp; omega), e]

theorem rotate_length (n : Nat) (x : List Nat) (h : x.length = 32) (hn : n < 32) :
    (rotate n x).length = 32 := by
  simp only [rotate, List.length_append, List.length_drop, List.length_take]; omega

theorem rotate_held {n : Nat} {x : List Nat} (h : x.length = 32) (hn : n < 32) :
    held v (rotate n x) = (held v x).rotateRight n := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [held, getLsbD_ofBits _ _ hi, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hn]
  simp only [rotate, List.map_append, List.map_drop, List.map_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  simp only [List.length_drop, List.length_map, h, List.getElem?_drop, List.getElem?_take]
  split
  · rw [held, getLsbD_ofBits _ _ (by omega), List.getD_eq_getElem?_getD]
  · rw [held, decide_eq_true hi, Bool.true_and, getLsbD_ofBits _ _ (by omega),
      ite_eq_left (by omega), List.getD_eq_getElem?_getD]

theorem mix_spec (h0 : v 0 = false) {a b c d x y : List Nat} (ha : a.length = 32)
    (hb : b.length = 32) (hc : c.length = 32) (hd : d.length = 32) :
    Spec v (mix a b c d x y) fun out => ∃ p q r s, out = p ++ q ++ r ++ s ∧
      p.length = 32 ∧ q.length = 32 ∧ r.length = 32 ∧ s.length = 32 ∧
      (held v p, held v q, held v r, held v s) =
        quarter (held v a) (held v b) (held v c) (held v d) (held v x) (held v y) := by
  refine spec_bind (sum_held h0 ha) fun t ⟨lt, ht⟩ => spec_bind (sum_held h0 lt) fun a1 ⟨la, ha1⟩ =>
    spec_bind (add_held hd) fun d1 ⟨ld, hd1⟩ => spec_bind (sum_held h0 hc) fun c1 ⟨lc, hc1⟩ =>
    spec_bind (add_held hb) fun b1 ⟨lb, hb1⟩ => spec_bind (sum_held h0 la) fun t2 ⟨lt2, ht2⟩ =>
    spec_bind (sum_held h0 lt2) fun a2 ⟨la2, ha2⟩ =>
    spec_bind (add_held (rotate_length 16 d1 ld (by decide))) fun d2 ⟨ld2, hd2⟩ =>
    spec_bind (sum_held h0 lc) fun c2 ⟨lc2, hc2⟩ =>
    spec_bind (add_held (rotate_length 12 b1 lb (by decide))) fun b2 ⟨lb2, hb2⟩ => spec_pure ?_
  refine ⟨a2, rotate 7 b2, c2, rotate 8 d2, rfl, la2, rotate_length _ _ lb2 (by decide), lc2,
    rotate_length _ _ ld2 (by decide), ?_⟩
  simp only [quarter, rotate_held lb2 (show 7 < 32 by decide), rotate_held ld2 (show 8 < 32 by decide),
    rotate_held lb (show 12 < 32 by decide), rotate_held ld (show 16 < 32 by decide), ha2, hb2, hc2, hd2,
    ht2, hb1, hc1, hd1, ha1, ht]

end

/-! ### The recorded data -/

theorem mixer_match :
    Matches (mix (List.range' 2 32) (List.range' 34 32) (List.range' 66 32) (List.range' 98 32)
      (List.range' 130 32) (List.range' 162 32)) mixer = true := by decide +kernel

theorem schedule_match : mixes = schedule := by decide +kernel

end Proofs.BitcoinStarkVerifier.WhirGc.Mixer
