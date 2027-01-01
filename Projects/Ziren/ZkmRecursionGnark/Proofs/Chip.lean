module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Chip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-! The gadgets of the emulated base field compute in the base field, and the
integers they form stay below the native modulus. -/
namespace zkm_recursion_gnark.chip

variable {r : Nat} [NeZero r]

set_option linter.unusedSectionVars false

theorem val_cast {n : Nat} (h : n < r) : ((n : ZMod r)).val = n := ZMod.val_natCast_of_lt h

theorem cast_val (x : ZMod r) : ((x.val : Nat) : ZMod r) = x := ZMod.natCast_zmod_val x

/-- A value that passes `assertLessThanModulus` is a canonical base field value. -/
theorem lt_modulus (hr : 2 ^ 31 ≤ r) {rem : ZMod r} (h : LtModulus rem) : rem.val < modulus := by
  obtain ⟨hi, lo, rfl, hhi, hlo, hz⟩ := h
  have e : hi * 2 ^ 24 + lo = ((hi.val * 2 ^ 24 + lo.val : Nat) : ZMod r) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_val]
  have small : hi.val * 2 ^ 24 + lo.val < r := by omega
  rw [e, val_cast small]
  by_cases top : hi.val = 127
  · have : hi = 127 := by rw [← cast_val hi, top]; norm_num
    rw [this] at hz
    have : lo = 0 := by simpa using hz
    rw [top, this, ZMod.val_zero]
    norm_num [modulus]
  · have : hi.val ≤ 126 := by omega
    simp only [modulus]
    omega

/-- The remainder that `reduceWithMaxBits` constrains is the canonical residue. -/
theorem reduceBits_sound (hr : 2 ^ 253 ≤ r) {x rem : ZMod r} {n : Nat} (hn : n ≤ 252)
    (hx : x.val < 2 ^ n) (h : ReduceBits x n rem) :
    rem.val < modulus ∧ rem.val = x.val % modulus := by
  unfold ReduceBits at h
  split at h
  · rw [h]
    have : x.val < 2 ^ 30 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have lt : x.val < modulus := by simp only [modulus]; omega
    exact ⟨lt, (Nat.mod_eq_of_lt lt).symm⟩
  · obtain ⟨q, hq, hrem, rfl⟩ := h
    have lt := lt_modulus (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hr) hrem
    have e : q * (modulus : ZMod r) + rem = ((q.val * modulus + rem.val : Nat) : ZMod r) := by
      simp only [Nat.cast_add, Nat.cast_mul, cast_val]
    have small : q.val * modulus + rem.val < r := by
      have h1 : (q.val + 1) * modulus ≤ 2 ^ (n - 30) * modulus := Nat.mul_le_mul_right _ hq
      have h2 : 2 ^ (n - 30) * modulus ≤ 2 ^ (n - 30) * 2 ^ 31 :=
        Nat.mul_le_mul_left _ (by norm_num [modulus])
      have h3 : 2 ^ (n - 30) * 2 ^ 31 ≤ 2 ^ 253 := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : (q.val + 1) * modulus = q.val * modulus + modulus := by ring
      omega
    rw [e, val_cast small]
    refine ⟨lt, ?_⟩
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lt]

theorem bounded_lt {x : Variable r} (h : x.Bounded) : x.value.val < 2 ^ Nat.size x.ub :=
  lt_of_le_of_lt h (Nat.lt_size_self _)

theorem felt_eq_of_mod {x y : Variable r} (h : y.value.val = x.value.val % modulus) :
    y.felt = x.felt := by
  unfold Variable.felt
  rw [h, ZMod.natCast_mod]

/-- A reduction keeps the field element and returns its canonical representative. -/
theorem reduced_sound (hr : 2 ^ 253 ≤ r) {x y : Variable r} (hb : x.Bounded)
    (hs : Nat.size x.ub ≤ 252) (h : Reduced x y) :
    y.Bounded ∧ y.felt = x.felt ∧ y.value.val < modulus ∧ y.ub = modulus - 1 := by
  obtain ⟨h, hub⟩ := h
  obtain ⟨lt, eq⟩ := reduceBits_sound hr hs (bounded_lt hb) h
  refine ⟨?_, felt_eq_of_mod eq, lt, hub⟩
  unfold Variable.Bounded
  omega

theorem size_modulus_pred : Nat.size (modulus - 1) = 31 := by
  apply le_antisymm
  · rw [Nat.size_le]; norm_num [modulus]
  · rw [← Nat.lt_iff_add_one_le, Nat.lt_size]; norm_num [modulus]

/-- `ReduceSlow` keeps the field element and returns a canonical value. -/
theorem reduceSlow_sound (hr : 2 ^ 253 ≤ r) {x y : Variable r} (hb : x.Bounded)
    (hs : Nat.size x.ub ≤ 252) (h : ReduceSlow x y) :
    y.Bounded ∧ y.felt = x.felt ∧ y.value.val < modulus ∧ y.ub < modulus ∧
      Nat.size y.ub ≤ 252 := by
  unfold ReduceSlow at h
  split at h
  · subst h
    exact ⟨hb, rfl, lt_of_le_of_lt hb ‹_›, ‹_›, hs⟩
  · obtain ⟨b, f, lt, ub⟩ := reduced_sound hr hb hs h
    refine ⟨b, f, lt, by rw [ub]; norm_num [modulus], ?_⟩
    rw [ub, size_modulus_pred]; norm_num

/-- The value after `ReduceSlow` is the canonical representative of the field
element, as `CircuitFelt2Var` and `Num2BitsF` read it. -/
theorem reduceSlow_value (hr : 2 ^ 253 ≤ r) {x y : Variable r} (hb : x.Bounded)
    (hs : Nat.size x.ub ≤ 252) (h : ReduceSlow x y) : y.value = ((x.felt.val : Nat) : ZMod r) := by
  obtain ⟨-, f, lt, -, -⟩ := reduceSlow_sound hr hb hs h
  rw [← f]
  unfold Variable.felt
  rw [ZMod.val_natCast_of_lt lt, cast_val]

/-- `reduceFast` keeps the field element and restores the stored bound. -/
theorem reduceFast_sound (hr : 2 ^ 253 ≤ r) {x y : Variable r} (hb : x.Bounded)
    (hs : Nat.size x.ub ≤ 252) (h : ReduceFast x y) : y.Stored ∧ y.felt = x.felt := by
  unfold ReduceFast at h
  split at h
  · obtain ⟨b, f, -, ub⟩ := reduced_sound hr hb hs h
    exact ⟨⟨b, by rw [ub]; norm_num [modulus]⟩, f⟩
  · subst h
    exact ⟨⟨hb, by rw [← Nat.size_le]; omega⟩, rfl⟩

theorem stored_size {x : Variable r} (h : x.Stored) : Nat.size x.ub ≤ 243 := Nat.size_le.mpr h.2

/-- The raw sum is the sum of the integers when the bounds do not reach the native modulus. -/
theorem addRaw_sound {a b : Variable r} (ha : a.Bounded) (hb : b.Bounded) (h : a.ub + b.ub < r) :
    (addRaw a b).Bounded ∧ (addRaw a b).felt = a.felt + b.felt := by
  unfold Variable.Bounded at ha hb
  have e : (a.value + b.value).val = a.value.val + b.value.val := ZMod.val_add_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · show (a.value + b.value).val ≤ a.ub + b.ub
    omega
  · show (((a.value + b.value).val : Nat) : ZMod modulus) = _
    rw [e, Nat.cast_add]; rfl

theorem lifted_bounds (ub : Nat) : ub < lifted ub ∧ lifted ub ≤ ub + modulus := by
  simp only [lifted, modulus]
  omega

theorem lifted_cast (ub : Nat) : ((lifted ub : Nat) : ZMod modulus) = 0 := by
  simp [lifted]

/-- The raw negation is the lifted modulus minus the integer. -/
theorem negRaw_sound {a : Variable r} (ha : a.Bounded) (h : lifted a.ub < r) :
    (negRaw a).Bounded ∧ (negRaw a).felt = -a.felt := by
  unfold Variable.Bounded at ha
  have le : a.value.val ≤ lifted a.ub := le_trans ha (lifted_bounds a.ub).1.le
  have e : (lifted a.ub : ZMod r) - a.value = ((lifted a.ub - a.value.val : Nat) : ZMod r) := by
    rw [Nat.cast_sub le, cast_val]
  have v : ((lifted a.ub : ZMod r) - a.value).val = lifted a.ub - a.value.val := by
    rw [e, val_cast (by omega)]
  refine ⟨?_, ?_⟩
  · show ((lifted a.ub : ZMod r) - a.value).val ≤ lifted a.ub
    omega
  · show ((((lifted a.ub : ZMod r) - a.value).val : Nat) : ZMod modulus) = _
    rw [v, Nat.cast_sub le, lifted_cast, zero_sub]; rfl

/-- The raw product is the product of the integers when the bounds allow it. -/
theorem mulRaw_sound {a b : Variable r} (ha : a.Bounded) (hb : b.Bounded) (h : a.ub * b.ub < r) :
    (mulRaw a b).Bounded ∧ (mulRaw a b).felt = a.felt * b.felt := by
  unfold Variable.Bounded at ha hb
  have le : a.value.val * b.value.val ≤ a.ub * b.ub := Nat.mul_le_mul ha hb
  have e : (a.value * b.value).val = a.value.val * b.value.val :=
    ZMod.val_mul_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · show (a.value * b.value).val ≤ a.ub * b.ub
    omega
  · show (((a.value * b.value).val : Nat) : ZMod modulus) = _
    rw [e, Nat.cast_mul]; rfl

theorem one_felt (h1 : 1 < r) : (one : Variable r).Bounded ∧ (one : Variable r).felt = 1 := by
  have : ((1 : ZMod r)).val = 1 := by
    have := val_cast (r := r) h1
    simpa using this
  refine ⟨?_, ?_⟩
  · show ((1 : ZMod r)).val ≤ 1
    omega
  · show ((((1 : ZMod r)).val : Nat) : ZMod modulus) = 1
    rw [this]; norm_num

variable (hr : 2 ^ 253 ≤ r)
include hr

/-- `AddF` adds in the base field and keeps the stored bound. -/
theorem addF_sound {a b out : Variable r} (ha : a.Stored) (hb : b.Stored) (h : AddF a b out) :
    out.Stored ∧ out.felt = a.felt + b.felt := by
  have sum : a.ub + b.ub < 2 ^ 244 := by have := ha.2; have := hb.2; omega
  obtain ⟨bd, f⟩ := addRaw_sound ha.1 hb.1 (by omega)
  obtain ⟨s, g⟩ := reduceFast_sound hr bd
    (le_trans (Nat.size_le.mpr sum) (by norm_num)) h
  exact ⟨s, g.trans f⟩

/-- `negF` negates in the base field and keeps the stored bound. -/
theorem negF_sound {a out : Variable r} (ha : a.Stored) (h : NegF a out) :
    out.Stored ∧ out.felt = -a.felt := by
  have lb := (lifted_bounds a.ub).2
  have small : lifted a.ub < 2 ^ 244 := by
    have := ha.2; simp only [modulus] at lb; omega
  obtain ⟨bd, f⟩ := negRaw_sound ha.1 (by omega)
  obtain ⟨s, g⟩ := reduceFast_sound hr bd
    (le_trans (Nat.size_le.mpr small) (by norm_num)) h
  exact ⟨s, g.trans f⟩

/-- `SubF` subtracts in the base field and keeps the stored bound. -/
theorem subF_sound {a b out : Variable r} (ha : a.Stored) (hb : b.Stored) (h : SubF a b out) :
    out.Stored ∧ out.felt = a.felt - b.felt := by
  obtain ⟨n, hn, hadd⟩ := h
  obtain ⟨sn, fn⟩ := negF_sound hr hb hn
  obtain ⟨s, f⟩ := addF_sound hr ha sn hadd
  exact ⟨s, by rw [f, fn, sub_eq_add_neg]⟩

/-- `FitF` returns operands for the same field elements whose bounds have at
most 250 bits together. -/
theorem fit_sound {a b a' b' : Variable r} (h : Fit a b a' b') (ha : a.Bounded) (hb : b.Bounded)
    (sa : Nat.size a.ub ≤ 252) (sb : Nat.size b.ub ≤ 252) :
    a'.Bounded ∧ b'.Bounded ∧ a'.felt = a.felt ∧ b'.felt = b.felt ∧
      Nat.size a'.ub + Nat.size b'.ub ≤ 250 := by
  induction h with
  | done h => exact ⟨ha, hb, rfl, rfl, h⟩
  | left _ _ red _ ih =>
    obtain ⟨b1, f1, -, -, s1⟩ := reduceSlow_sound hr ha sa red
    obtain ⟨x, y, fa, fb, s⟩ := ih b1 hb s1 sb
    exact ⟨x, y, fa.trans f1, fb, s⟩
  | right _ _ red _ ih =>
    obtain ⟨b1, f1, -, -, s1⟩ := reduceSlow_sound hr hb sb red
    obtain ⟨x, y, fa, fb, s⟩ := ih ha b1 sa s1
    exact ⟨x, y, fa, fb.trans f1, s⟩

/-- `MulF` multiplies in the base field and keeps the stored bound, for
operands whose bounds have at most 252 bits each. -/
theorem mulF_sound {a b out : Variable r} (ha : a.Bounded) (hb : b.Bounded)
    (sa : Nat.size a.ub ≤ 252) (sb : Nat.size b.ub ≤ 252) (h : MulF a b out) :
    out.Stored ∧ out.felt = a.felt * b.felt := by
  obtain ⟨a', b', fit, red⟩ := h
  obtain ⟨ba, bb, fa, fb, s⟩ := fit_sound hr fit ha hb sa sb
  have prod : a'.ub * b'.ub < 2 ^ 250 := by
    have h1 := Nat.lt_size_self a'.ub
    have h2 := Nat.lt_size_self b'.ub
    calc a'.ub * b'.ub < 2 ^ Nat.size a'.ub * 2 ^ Nat.size b'.ub := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (Nat.size a'.ub + Nat.size b'.ub) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) s
  obtain ⟨bd, f⟩ := mulRaw_sound ba bb (by omega)
  obtain ⟨st, g⟩ := reduceFast_sound hr bd
    (le_trans (Nat.size_le.mpr prod) (by norm_num)) red
  exact ⟨st, by rw [g, f, fa, fb]⟩

/-- `AssertIsEqualF` holds only for equal field elements. -/
theorem assertEqF_sound {a b : Variable r} (ha : a.Bounded) (hb : b.Bounded)
    (sa : Nat.size a.ub ≤ 252) (sb : Nat.size b.ub ≤ 252) (h : AssertEqF a b) :
    a.felt = b.felt := by
  obtain ⟨a₂, b₂, ra, rb, eq⟩ := h
  obtain ⟨-, fa, -, -, -⟩ := reduceSlow_sound hr ha sa ra
  obtain ⟨-, fb, -, -, -⟩ := reduceSlow_sound hr hb sb rb
  rw [← fa, ← fb]
  unfold Variable.felt
  rw [eq]

/-- `AssertNotEqualF` holds only for distinct field elements. -/
theorem assertNeF_sound {a b : Variable r} (ha : a.Bounded) (hb : b.Bounded)
    (sa : Nat.size a.ub ≤ 252) (sb : Nat.size b.ub ≤ 252) (h : AssertNeF a b) :
    a.felt ≠ b.felt := by
  obtain ⟨a₂, b₂, ra, rb, ne⟩ := h
  intro eq
  apply ne
  rw [reduceSlow_value hr ha sa ra, reduceSlow_value hr hb sb rb, eq]

/-- `invF` returns a stored variable for an inverse of the field element. -/
theorem invF_sound {a inv : Variable r} (ha : a.Stored) (h : InvF a inv) :
    inv.Stored ∧ a.felt * inv.felt = 1 := by
  obtain ⟨lt, ub, prod, mul, eq⟩ := h
  have bi : inv.Bounded := by unfold Variable.Bounded; omega
  have si : inv.Stored := ⟨bi, by rw [ub]; norm_num⟩
  obtain ⟨sp, fp⟩ := mulF_sound hr ha.1 bi (le_trans (stored_size ha) (by norm_num))
    (le_trans (stored_size si) (by norm_num)) mul
  have r1 : 1 < r := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨b1, f1⟩ := one_felt r1
  have := assertEqF_sound hr sp.1 b1 (le_trans (stored_size sp) (by norm_num))
    (by show Nat.size 1 ≤ 252; rw [Nat.size_le]; norm_num) eq
  exact ⟨si, by rw [← fp, this, f1]⟩

/-- `DivF` multiplies by an inverse of the divisor, which therefore is not zero. -/
theorem divF_sound {a b out : Variable r} (ha : a.Stored) (hb : b.Stored) (h : DivF a b out) :
    out.Stored ∧ ∃ i, b.felt * i = 1 ∧ out.felt = a.felt * i := by
  obtain ⟨inv, hinv, mul⟩ := h
  obtain ⟨si, fi⟩ := invF_sound hr hb hinv
  obtain ⟨so, fo⟩ := mulF_sound hr ha.1 si.1 (le_trans (stored_size ha) (by norm_num))
    (le_trans (stored_size si) (by norm_num)) mul
  exact ⟨so, inv.felt, fi, fo⟩

omit hr

/-- A constant or a witness: a value of at most 32 bits under the bound `2 ^ 32` of `NewF`. -/
theorem newF_stored {x : Variable r} (hv : x.value.val ≤ 2 ^ 32) (hub : x.ub = 2 ^ 32) :
    x.Stored := ⟨by unfold Variable.Bounded; omega, by rw [hub]; norm_num⟩

/-- `SelectF` on a Boolean condition keeps the stored bound. -/
theorem selectF_stored {a b : Variable r} (ha : a.Stored) (hb : b.Stored) (c : Bool) :
    (⟨if c then a.value else b.value, max a.ub b.ub⟩ : Variable r).Stored ∧
      (⟨if c then a.value else b.value, max a.ub b.ub⟩ : Variable r).felt =
        if c then a.felt else b.felt := by
  cases c
  · exact ⟨⟨le_trans hb.1 (le_max_right _ _), max_lt ha.2 hb.2⟩, rfl⟩
  · exact ⟨⟨le_trans ha.1 (le_max_left _ _), max_lt ha.2 hb.2⟩, rfl⟩

end zkm_recursion_gnark.chip
