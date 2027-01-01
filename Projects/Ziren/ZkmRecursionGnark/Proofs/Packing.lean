module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-! The two packings that turn public values of the wrap proof into scalars of
BN254: hand models of `koalabears_to_bn254` and `koalabear_bytes_to_bn254` in
`crates/prover/src/utils.rs` (lines 144 to 167), which
`felts_to_bn254_var` and `felt_bytes_to_bn254_var` in
`crates/recursion/circuit/src/utils.rs` compute inside the circuit. -/
namespace zkm_recursion_gnark.packing

/-- The order of the scalar field of BN254, the native field of the outer circuit. -/
def scalar : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- Horner evaluation with the first digit most significant. -/
def horner (base : Nat) (init : Nat) (l : List Nat) : Nat :=
  l.foldl (fun acc x => acc * base + x) init

/-- `koalabears_to_bn254`: the words in base `2 ^ 31`, the first most significant. -/
def packWords (w : List Nat) : Nat := horner (2 ^ 31) 0 w

/-- `koalabear_bytes_to_bn254`: the bytes in base 256 after the three high bits
of the first byte are dropped. -/
def packBytes : List Nat → Nat
  | [] => 0
  | b :: bs => horner 256 (b % 32) bs

/-- The integer of a byte string, big-endian: a SHA-256 digest as `uint256`. -/
def bigEndian (bs : List Nat) : Nat := horner 256 0 bs

theorem horner_init (base init : Nat) (l : List Nat) :
    horner base init l = init * base ^ l.length + horner base 0 l := by
  induction l generalizing init with
  | nil => simp [horner]
  | cons x xs ih =>
    have e1 : horner base init (x :: xs) = horner base (init * base + x) xs := rfl
    have e2 : horner base 0 (x :: xs) = horner base (0 * base + x) xs := rfl
    rw [e1, e2, ih (init * base + x), ih (0 * base + x), List.length_cons, pow_succ]
    ring

theorem horner_lt (base : Nat) (l : List Nat) (h : ∀ x ∈ l, x < base) :
    horner base 0 l < base ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [horner]
  | append_singleton xs x ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    have e : horner base 0 (xs ++ [x]) = horner base 0 xs * base + x := by
      simp [horner, List.foldl_append]
    have h3 : (horner base 0 xs + 1) * base ≤ base ^ xs.length * base := Nat.mul_le_mul_right _ h2
    have h4 : (horner base 0 xs + 1) * base = horner base 0 xs * base + base := by ring
    rw [e, List.length_append, List.length_singleton, pow_succ]
    omega

/-- Lists of digits of one length with the same value are equal. -/
theorem horner_injective (base : Nat) (l l' : List Nat) (len : l.length = l'.length)
    (h : ∀ x ∈ l, x < base) (h' : ∀ x ∈ l', x < base) (eq : horner base 0 l = horner base 0 l') :
    l = l' := by
  induction l using List.reverseRecOn generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | append_singleton xs x ih =>
    rcases List.eq_nil_or_concat l' with rfl | ⟨ys, y, rfl⟩
    · simp at len
    · rw [List.concat_eq_append] at len h' eq ⊢
      have e1 : horner base 0 (xs ++ [x]) = horner base 0 xs * base + x := by
        simp [horner, List.foldl_append]
      have e2 : horner base 0 (ys ++ [y]) = horner base 0 ys * base + y := by
        simp [horner, List.foldl_append]
      have hx := h x (by simp)
      have hy := h' y (by simp)
      rw [e1, e2] at eq
      have pos : 0 < base := by omega
      have q : horner base 0 xs = horner base 0 ys := by
        have a : (horner base 0 xs * base + x) / base = horner base 0 xs := by
          rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hx, add_zero]
        have b : (horner base 0 ys * base + y) / base = horner base 0 ys := by
          rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hy, add_zero]
        rw [← a, ← b, eq]
      have r : x = y := by rw [q] at eq; omega
      rw [ih ys (by simpa using len) (fun z hz => h z (by simp [hz]))
        (fun z hz => h' z (by simp [hz])) q, r]

theorem cast_inj {a b : Nat} (ha : a < scalar) (hb : b < scalar) :
    ((a : ZMod scalar) = (b : ZMod scalar)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Eight canonical base field values pack to an integer below `2 ^ 248`. -/
theorem packWords_lt (w : List Nat) (len : w.length = 8) (h : ∀ x ∈ w, x < 2 ^ 31) :
    packWords w < 2 ^ 248 := by
  have := horner_lt (2 ^ 31) w h
  rw [len, ← pow_mul] at this
  exact this

/-- The verifying-key digest and the root of the allow-list reach the circuit's
public inputs without loss: distinct digests of eight base field values are
distinct scalars. -/
theorem packWords_injective (w w' : List Nat) (len : w.length = 8) (len' : w'.length = 8)
    (h : ∀ x ∈ w, x < 2 ^ 31) (h' : ∀ x ∈ w', x < 2 ^ 31)
    (eq : (packWords w : ZMod scalar) = (packWords w' : ZMod scalar)) : w = w' := by
  have b : (2 : Nat) ^ 248 < scalar := by norm_num [scalar]
  have := (cast_inj (lt_trans (packWords_lt w len h) b)
    (lt_trans (packWords_lt w' len' h') b)).mp eq
  exact horner_injective _ w w' (len.trans len'.symm) h h' this

/-- The packed digest of 32 bytes is the digest modulo `2 ^ 253`. -/
theorem packBytes_eq (bs : List Nat) (len : bs.length = 32) (h : ∀ x ∈ bs, x < 256) :
    packBytes bs = bigEndian bs % 2 ^ 253 := by
  match bs, len with
  | b :: t, len =>
    have tl : t.length = 31 := by simpa using len
    have lt := horner_lt 256 t fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [tl] at lt
    have e1 : packBytes (b :: t) = b % 32 * 256 ^ 31 + horner 256 0 t := by
      show horner 256 (b % 32) t = _
      rw [horner_init, tl]
    have e2 : bigEndian (b :: t) = b * 256 ^ 31 + horner 256 0 t := by
      show horner 256 (0 * 256 + b) t = _
      rw [horner_init, tl]; ring
    rw [e1, e2]
    have p : (256 : Nat) ^ 31 = 2 ^ 248 := by norm_num
    have q : (2 : Nat) ^ 253 = 32 * 2 ^ 248 := by norm_num
    rw [p] at lt ⊢
    rw [q]
    have d := Nat.div_add_mod b 32
    have m := Nat.mod_lt b (show 0 < 32 by norm_num)
    have e3 : b * 2 ^ 248 + horner 256 0 t =
        (b % 32 * 2 ^ 248 + horner 256 0 t) + 32 * 2 ^ 248 * (b / 32) := by
      have : b * 2 ^ 248 = (32 * (b / 32) + b % 32) * 2 ^ 248 := by rw [d]
      rw [this]; ring
    rw [e3, Nat.add_mul_mod_self_left]
    symm
    apply Nat.mod_eq_of_lt
    have : (b % 32 + 1) * 2 ^ 248 ≤ 32 * 2 ^ 248 := Nat.mul_le_mul_right _ m
    have : (b % 32 + 1) * 2 ^ 248 = b % 32 * 2 ^ 248 + 2 ^ 248 := by ring
    omega

/-- The public input for the committed values is the digest with its three
high bits dropped, as a scalar: two digests of 32 bytes give the same public
input exactly if they agree modulo `2 ^ 253`. -/
theorem packBytes_collision (bs bs' : List Nat) (len : bs.length = 32) (len' : bs'.length = 32)
    (h : ∀ x ∈ bs, x < 256) (h' : ∀ x ∈ bs', x < 256) :
    (packBytes bs : ZMod scalar) = (packBytes bs' : ZMod scalar) ↔
      bigEndian bs % 2 ^ 253 = bigEndian bs' % 2 ^ 253 := by
  have b : (2 : Nat) ^ 253 < scalar := by norm_num [scalar]
  rw [packBytes_eq bs len h, packBytes_eq bs' len' h']
  exact cast_inj (lt_trans (Nat.mod_lt _ (by norm_num)) b) (lt_trans (Nat.mod_lt _ (by norm_num)) b)

/-- `hashPublicValues` of the Solidity verifier and `hash_public_inputs` of the
Rust verifier mask the digest with `2 ^ 253 - 1`, which is the same reduction. -/
theorem mask_eq (n : Nat) : n &&& (2 ^ 253 - 1) = n % 2 ^ 253 := Nat.and_two_pow_sub_one_eq_mod n 253

/-- A digest below `2 ^ 256` has eight preimages of the reduction, itself included. -/
theorem mask_fibre (n : Nat) (h : n < 2 ^ 256) : n / 2 ^ 253 < 8 := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  norm_num at h ⊢
  omega

end zkm_recursion_gnark.packing
