import ZirenDet.Tactic.Replay
import ZirenDet.Proof.OneHot

/-! Uniqueness of the columns behind one 256-bit shift.

A row splits each byte `x k` at the bit amount and moves the parts by a one-hot
byte amount. The operand bytes determine both amounts and every split unless the
amount exceeds 255. In that case the byte selector is zero. -/

namespace ZirenDet.ShiftRow
open OneHot

/-- Assemble a statement about all 32 bytes from the generated conjuncts. -/
theorem forall32 {p : Fin 32 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4)
    (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11)
    (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) (h16 : p 16) (h17 : p 17) (h18 : p 18)
    (h19 : p 19) (h20 : p 20) (h21 : p 21) (h22 : p 22) (h23 : p 23) (h24 : p 24) (h25 : p 25)
    (h26 : p 26) (h27 : p 27) (h28 : p 28) (h29 : p 29) (h30 : p 30) (h31 : p 31) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

theorem forall8 {p : Fin 8 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4)
    (h5 : p 5) (h6 : p 6) (h7 : p 7) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

/-- The generated constraints on the amount and on the split bytes. The operand
enters through its lowest byte `y0` and the sum `high` of the other 31 bytes. -/
structure Row (scale : (Fin 8 → F) → F) (x lo hi e : Fin 32 → F) (f : Fin 8 → F)
    (y0 high small inv : F) : Prop where
  small_bit : small * (small - 1) = 0
  small_inv : small - (1 - high * inv) = 0
  small_high : high * small = 0
  byte_bit : ∀ i, e i * (e i - 1) = 0
  byte_sum : (e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 +
    e 13 + e 14 + e 15 + e 16 + e 17 + e 18 + e 19 + e 20 + e 21 + e 22 + e 23 + e 24 + e 25 +
    e 26 + e 27 + e 28 + e 29 + e 30 + e 31) - small = 0
  bit_bit : ∀ i, f i * (f i - 1) = 0
  bit_sum : (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) - 1 = 0
  amount : ∃ m, y0 * small - m = 0 ∧
    m - ((e 1 * 8 + e 2 * 16 + e 3 * 24 + e 4 * 32 + e 5 * 40 + e 6 * 48 + e 7 * 56 + e 8 * 64 +
      e 9 * 72 + e 10 * 80 + e 11 * 88 + e 12 * 96 + e 13 * 104 + e 14 * 112 + e 15 * 120 +
      e 16 * 128 + e 17 * 136 + e 18 * 144 + e 19 * 152 + e 20 * 160 + e 21 * 168 + e 22 * 176 +
      e 23 * 184 + e 24 * 192 + e 25 * 200 + e 26 * 208 + e 27 * 216 + e 28 * 224 + e 29 * 232 +
      e 30 * 240 + e 31 * 248) +
      (f 1 + f 2 * 2 + f 3 * 3 + f 4 * 4 + f 5 * 5 + f 6 * 6 + f 7 * 7) * small) = 0
  split : ∀ k, x k * scale f - (lo k + hi k * 256) = 0
  hi_range : ∀ k r, (hi k * f r).val ≤ 255
  lo_range : ∀ k, (lo k).val ≤ 255

private theorem sum32 (e : Fin 32 → F) : ∑ i, e i =
    e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 +
    e 13 + e 14 + e 15 + e 16 + e 17 + e 18 + e 19 + e 20 + e 21 + e 22 + e 23 + e 24 + e 25 +
    e 26 + e 27 + e 28 + e 29 + e 30 + e 31 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

private theorem sum8 (f : Fin 8 → F) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rfl

private theorem bytes_and_bits (i : Fin 32) (j : Fin 8) (i' : Fin 32) (j' : Fin 8)
    (h : ((8 * i.val : ℕ) : F) + ((j.val : ℕ) : F) = ((8 * i'.val : ℕ) : F) + ((j'.val : ℕ) : F)) :
    i = i' ∧ j = j' := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt,
    Nat.mod_eq_of_lt] at h <;> [skip; (unfold KB; omega); (unfold KB; omega)]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- The amount determines both one-hot selectors. -/
private theorem amounts (e e' : Fin 32 → F) (f f' : Fin 8 → F)
    (he : ∀ i, e i * (e i - 1) = 0) (hs : ∑ i, e i = 1)
    (hf : ∀ i, f i * (f i - 1) = 0) (ht : ∑ i, f i = 1)
    (he' : ∀ i, e' i * (e' i - 1) = 0) (hs' : ∑ i, e' i = 1)
    (hf' : ∀ i, f' i * (f' i - 1) = 0) (ht' : ∑ i, f' i = 1)
    (h : ∑ i : Fin 32, ((8 * i.val : ℕ) : F) * e i + ∑ j : Fin 8, ((j.val : ℕ) : F) * f j =
      ∑ i : Fin 32, ((8 * i.val : ℕ) : F) * e' i + ∑ j : Fin 8, ((j.val : ℕ) : F) * f' j) :
    e = e' ∧ f = f' :=
  onehot2_lin_det (by unfold KB; omega) (by unfold KB; omega) _ _
    bytes_and_bits e e' f f' he hs hf ht he' hs' hf' ht' h

/-- A byte and a high part below 256 are the only split of their sum. -/
private theorem split_unique {lo hi lo' hi' : F} (hl : lo.val ≤ 255) (hh : hi.val ≤ 255)
    (hl' : lo'.val ≤ 255) (hh' : hi'.val ≤ 255) (h : lo + hi * 256 = lo' + hi' * 256) :
    lo = lo' ∧ hi = hi' := by
  have cast (a b : F) : a + b * 256 = ((a.val + b.val * 256 : ℕ) : F) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [cast, cast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at h <;>
    [skip; (unfold KB; omega); (unfold KB; omega)]
  exact ⟨ZMod.val_injective KB (by omega), ZMod.val_injective KB (by omega)⟩

private theorem bits_zero (e : Fin 32 → F) (he : ∀ i, e i * (e i - 1) = 0) (hs : ∑ i, e i = 0) :
    e = 0 := by
  -- With an added one the vector has a single one. It is the added entry.
  obtain ⟨k, hk⟩ := onehot_single (n := 33) (by unfold KB; omega) (Fin.cons 1 e)
    (fun i => by cases i using Fin.cases with | zero => simp | succ i => simpa using he i)
    (by rw [Fin.sum_univ_succ]; simp [hs])
  have k0 : k = 0 := by
    by_contra ne
    have := hk 0
    rw [ite_eq_right (Ne.symm ne)] at this
    exact one_ne_zero this
  funext i
  have := hk i.succ
  rw [k0, ite_eq_right (Fin.succ_ne_zero i)] at this
  simpa using this

variable {scale : (Fin 8 → F) → F} {x lo hi e x' lo' hi' e' : Fin 32 → F} {f f' : Fin 8 → F}
  {y0 high small inv y0' high' small' inv' : F}

private theorem Row.hi_byte (R : Row scale x lo hi e f y0 high small inv) (k : Fin 32) :
    (hi k).val ≤ 255 := by
  obtain ⟨r, hr⟩ := onehot_single (n := 8) (by unfold KB; omega) f R.bit_bit
    (by rw [sum8]; exact sub_eq_zero.mp R.bit_sum)
  have := R.hi_range k r
  rwa [hr r, ite_eq_left rfl, mul_one] at this

private theorem Row.value (R : Row scale x lo hi e f y0 high 1 inv) :
    ∑ i : Fin 32, ((8 * i.val : ℕ) : F) * e i + ∑ j : Fin 8, ((j.val : ℕ) : F) * f j = y0 := by
  obtain ⟨m, hm, h⟩ := R.amount
  rw [sum32, sum8]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.val_ofNat] at *
  linear_combination -h - hm

/-- Equal operands leave one choice of `small`, and one choice of every selector and
split when it is one. -/
theorem Row.unique (R : Row scale x lo hi e f y0 high small inv)
    (R' : Row scale x' lo' hi' e' f' y0' high' small' inv')
    (hx : ∀ k, x k = x' k) (hy : y0 = y0') (hh : high = high') :
    small = small' ∧ ((e = 0 ∧ e' = 0) ∨ (e = e' ∧ f = f' ∧ lo = lo' ∧ hi = hi')) := by
  subst hy hh
  have hs : small = small' := by
    have a := R.small_inv
    have a' := R'.small_inv
    have b := R.small_high
    have b' := R'.small_high
    -- Multiply each inverse equation by the other flag.
    linear_combination small' * a - inv * b' - small * a' + inv' * b
  refine ⟨hs, ?_⟩
  subst hs
  rcases bit_cases R.small_bit with h | h
  · subst h
    exact Or.inl ⟨bits_zero e R.byte_bit (by rw [sum32]; simpa using R.byte_sum),
      bits_zero e' R'.byte_bit (by rw [sum32]; simpa using R'.byte_sum)⟩
  · subst h
    obtain ⟨he, hf⟩ := amounts e e' f f'
      R.byte_bit (by rw [sum32]; exact sub_eq_zero.mp R.byte_sum)
      R.bit_bit (by rw [sum8]; exact sub_eq_zero.mp R.bit_sum)
      R'.byte_bit (by rw [sum32]; exact sub_eq_zero.mp R'.byte_sum)
      R'.bit_bit (by rw [sum8]; exact sub_eq_zero.mp R'.bit_sum)
      (R.value.trans R'.value.symm)
    subst he hf
    have parts (k : Fin 32) := split_unique (R.lo_range k) (R.hi_byte k) (R'.lo_range k)
      (R'.hi_byte k) (by linear_combination R'.split k - R.split k + scale f * hx k)
    exact Or.inr ⟨rfl, rfl, funext fun k => (parts k).1, funext fun k => (parts k).2⟩

/-- The sign bit of a byte. -/
theorem sign_unique {b s l b' s' l' : F} (hs : s * (s - 1) = 0) (hl : l.val ≤ 127)
    (h : b - (s * 128 + l) = 0) (hs' : s' * (s' - 1) = 0) (hl' : l'.val ≤ 127)
    (h' : b' - (s' * 128 + l') = 0) (hb : b = b') : s = s' := by
  have e : s * 128 + l = s' * 128 + l' := by linear_combination hb - h + h'
  have cast (a : ℕ) (c : F) : ((a : ℕ) : F) + c = ((a + c.val : ℕ) : F) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rcases bit_cases hs with rfl | rfl <;> rcases bit_cases hs' with rfl | rfl <;> try rfl
  all_goals
    exfalso
    simp only [zero_mul, one_mul, zero_add] at e
    have v := congrArg ZMod.val e
    rw [show (128 : F) = ((128 : ℕ) : F) from rfl, cast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by unfold KB; omega)] at v
    omega

end ZirenDet.ShiftRow
