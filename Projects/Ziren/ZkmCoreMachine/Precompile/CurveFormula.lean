import Projects.Ziren.ZkmCoreMachine.Precompile.FieldLimbs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

set_option autoImplicit false

/-! The formulas that the field operations of a curve row compute.

The Weierstrass rows satisfy the affine addition formulas of Mathlib and the Edwards row the
affine addition law of a twisted Edwards curve. A decompression row writes a root of the curve
equation that a sign selects. The hypotheses are the operations in the order of `eval`. -/

namespace ZirenDet.Bridge.Precompile

/-! ### Affine Weierstrass formulas -/

section
variable {p : ℕ} [Fact p.Prime]

/-- The curve `y² = x³ + a x + b` over the prime field. -/
def curve (p a b : ℕ) : WeierstrassCurve.Affine (ZMod p) := ⟨0, 0, 0, (a : ZMod p), (b : ZMod p)⟩

/-- A curve whose discriminant, computed from the natural coefficients, is not a multiple of
`p`. -/
theorem curve_discriminant {a b : ℕ} (h2 : 2 < p) (h : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0) :
    (curve p a b).Δ ≠ 0 := by
  have key : (curve p a b).Δ = -(2 * 2 * 2 * 2 * ((4 * a ^ 3 + 27 * b ^ 2 : ℕ) : ZMod p)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, curve]
    push_cast
    ring
  have two : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd (by decide) hd) (by omega)
    simpa using this
  rw [key]
  refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two two) two) two) ?_)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => h (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_mod_iff dvd_rfl).mpr hd)
    (Nat.mod_lt _ (by omega)))

/-- The row writes the point that the affine addition formulas of Mathlib give for the two
points, with both coordinates in canonical form. The inputs are read modulo `p`. They need not
be reduced and need not lie on the curve. The first conjunct excludes the inputs without an
affine sum: equal points with a zero denominator and points with equal `x` and different
`y`. -/
def AddsPoints (W : WeierstrassCurve.Affine (ZMod p)) (x₁ y₁ x₂ y₂ x₃ y₃ : ℤ) : Prop :=
  ¬((x₁ : ZMod p) = x₂ ∧ (y₁ : ZMod p) = W.negY x₂ y₂) ∧
    x₃ = ((W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)).val : ℤ) ∧
    y₃ = ((W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)).val : ℤ)

/-- On nonsingular points of the curve the written point is the sum in the group of the
curve. -/
theorem AddsPoints.point {W : WeierstrassCurve.Affine (ZMod p)} {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (h : AddsPoints W x₁ y₁ x₂ y₂ x₃ y₃) (h₁ : W.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : W.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p)) :
    ∃ h₃ : W.Nonsingular (x₃ : ZMod p) (y₃ : ZMod p),
      (WeierstrassCurve.Affine.Point.some _ _ h₃ : W.Point) =
        .some _ _ h₁ + .some _ _ h₂ := by
  obtain ⟨hne, hx, hy⟩ := h
  have ex : (x₃ : ZMod p) = W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) := by
    rw [hx, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ey : (y₃ : ZMod p) = W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) := by
    rw [hy, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [WeierstrassCurve.Affine.Point.add_some hne]
  have h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hne
  rw [← ex, ← ey] at h₃
  exact ⟨h₃, by simp only [ex, ey]⟩

/-- An integer in the canonical range is the representative of its residue. -/
theorem canonical {z : ℤ} {r : ZMod p} (h0 : 0 ≤ z) (h1 : z < (p : ℤ)) (h : (z : ZMod p) = r) :
    z = (r.val : ℤ) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  subst h
  have hn : n < p := by exact_mod_cast h1
  simp only [Int.cast_natCast, ZMod.val_natCast_of_lt hn]

/-- The twelve operations of `WeierstrassDoubleAssignChip::eval`. -/
theorem double_formula {a b : ℕ} {x y x₃ y₃ : ℤ} {sq tq nu de iv sl ss xx dx st : ZMod p}
    (h1 : (x : ZMod p) * x = sq) (h2 : sq * ((3 : ℕ) : ZMod p) = tq) (h3 : (a : ZMod p) + tq = nu)
    (h4 : ((2 : ℕ) : ZMod p) * (y : ZMod p) = de) (h5 : iv * de = ((1 : ℕ) : ZMod p))
    (h6 : sl * de = nu) (h7 : sl * sl = ss)
    (h8 : (x : ZMod p) + x = xx) (h9 : (x₃ : ZMod p) + xx = ss) (h10 : dx + x₃ = x)
    (h11 : sl * dx = st) (h12 : (y₃ : ZMod p) + y = st) (x0 : 0 ≤ x₃) (x1 : x₃ < (p : ℤ))
    (y0 : 0 ≤ y₃) (y1 : y₃ < (p : ℤ)) : AddsPoints (curve p a b) x y x y x₃ y₃ := by
  push_cast at h2 h4 h5
  have hd : 2 * (y : ZMod p) ≠ 0 := by
    intro h
    rw [← h4, h, mul_zero] at h5
    exact zero_ne_one h5
  have hne : (y : ZMod p) ≠ (curve p a b).negY x y := by
    intro h
    simp only [WeierstrassCurve.Affine.negY, curve] at h
    exact hd (by linear_combination h)
  have slope : (curve p a b).slope x x y y = sl := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    have e : (y : ZMod p) - (curve p a b).negY x y = 2 * y := by
      simp only [WeierstrassCurve.Affine.negY, curve]
      ring
    rw [e, div_eq_iff hd]
    simp only [curve]
    linear_combination 3 * h1 + h2 + h3 - h6 - sl * h4
  refine ⟨fun h => hne h.2, canonical x0 x1 ?_, canonical y0 y1 ?_⟩
  · rw [slope]
    simp only [WeierstrassCurve.Affine.addX, curve]
    linear_combination h9 - h7 + h8
  · rw [slope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, curve]
    linear_combination h12 - h11 + sl * h10 - sl * (h9 - h7 + h8)

/-- The twelve operations of `WeierstrassAddAssignChip::eval`. -/
theorem add_formula {a b : ℕ} {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ} {nu de iv sl ss xx dx st : ZMod p}
    (h1 : nu + (y₁ : ZMod p) = y₂) (h2 : de + (x₁ : ZMod p) = x₂)
    (h3 : iv * de = ((1 : ℕ) : ZMod p))
    (h4 : sl * de = nu) (h5 : sl * sl = ss) (h6 : (x₁ : ZMod p) + x₂ = xx)
    (h7 : (x₃ : ZMod p) + xx = ss) (h8 : dx + x₃ = x₁) (h9 : sl * dx = st)
    (h10 : (y₃ : ZMod p) + y₁ = st) (x0 : 0 ≤ x₃) (x1 : x₃ < (p : ℤ)) (y0 : 0 ≤ y₃)
    (y1 : y₃ < (p : ℤ)) :
    (x₁ : ZMod p) ≠ x₂ ∧ AddsPoints (curve p a b) x₁ y₁ x₂ y₂ x₃ y₃ := by
  push_cast at h3
  have hne : (x₁ : ZMod p) ≠ x₂ := by
    intro h
    have : de = 0 := by linear_combination h2 - h
    rw [this, mul_zero] at h3
    exact zero_ne_one h3
  have slope : (curve p a b).slope x₁ x₂ y₁ y₂ = sl := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne, div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination h1 + h4 - sl * h2
  refine ⟨hne, fun h => hne h.1, canonical x0 x1 ?_, canonical y0 y1 ?_⟩
  · rw [slope]
    simp only [WeierstrassCurve.Affine.addX, curve]
    linear_combination h7 - h5 + h6
  · rw [slope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, curve]
    linear_combination h10 - h9 + sl * h8 - sl * (h7 - h5 + h6)

/-! ### The affine law of a twisted Edwards curve -/

/-- The sum of two points of `-x² + y² = 1 + d x² y²` in affine form, with both coordinates in
canonical form. The first conjunct states that the two denominators are not zero. -/
def AddsEdwards (p d : ℕ) [Fact p.Prime] (x₁ y₁ x₂ y₂ x₃ y₃ : ℤ) : Prop :=
  let t : ZMod p := d * (x₁ * x₂ * y₁ * y₂)
  (1 + t ≠ 0 ∧ 1 - t ≠ 0) ∧
    x₃ = ((((x₁ : ZMod p) * y₂ + x₂ * y₁) / (1 + t)).val : ℤ) ∧
    y₃ = ((((y₁ : ZMod p) * y₂ + x₁ * x₂) / (1 - t)).val : ℤ)

/-- A quotient of squares is a square. -/
theorem square_of_mul {d u c : ZMod p} (hu : u ≠ 0) (h : d * (u * u) = c * c) : IsSquare d := by
  have hw := mul_inv_cancel₀ hu
  exact ⟨c * u⁻¹, by linear_combination u⁻¹ * u⁻¹ * h - d * (u * u⁻¹ + 1) * hw⟩

/-- The eight operations of `EdAddAssignChip::eval`. A zero denominator forces a zero numerator.
This makes `d` a square, so a row has nonzero denominators also for points off the curve. -/
theorem edwards_formula {d : ℕ} (hd : ¬IsSquare (d : ZMod p)) {i : ZMod p} (hi : i * i = -1)
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ} {xn yn a b f e : ZMod p}
    (h1 : (x₁ : ZMod p) * y₂ + x₂ * y₁ = xn) (h2 : (y₁ : ZMod p) * y₂ + x₁ * x₂ = yn)
    (h3 : (x₁ : ZMod p) * y₁ = a) (h4 : (x₂ : ZMod p) * y₂ = b) (h5 : a * b = f)
    (h6 : f * (d : ZMod p) = e) (h7 : e * x₃ + x₃ = xn) (h8 : e * y₃ + yn = y₃)
    (x0 : 0 ≤ x₃) (x1 : x₃ < (p : ℤ)) (y0 : 0 ≤ y₃) (y1 : y₃ < (p : ℤ)) :
    AddsEdwards p d x₁ y₁ x₂ y₂ x₃ y₃ := by
  have ht : (d : ZMod p) * (x₁ * x₂ * y₁ * y₂) = e := by
    rw [← h6, ← h5, ← h3, ← h4]
    ring
  have hx : 1 + e ≠ 0 := by
    intro h
    have zero : xn = 0 := by linear_combination (x₃ : ZMod p) * h - h7
    have hu : (d : ZMod p) * ((x₁ * y₂) * (x₁ * y₂)) = 1 * 1 := by
      linear_combination (-1 : ZMod p) * ht - h + (d : ZMod p) * (x₁ * y₂) * (h1 + zero)
    have hu0 : (x₁ : ZMod p) * y₂ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, mul_zero, mul_one] at hu
      exact zero_ne_one hu
    exact hd (square_of_mul hu0 hu)
  have hy : 1 - e ≠ 0 := by
    intro h
    have zero : yn = 0 := by linear_combination h8 + (y₃ : ZMod p) * h
    have hu : (d : ZMod p) * ((x₁ * x₂) * (x₁ * x₂)) = i * i := by
      linear_combination (-1 : ZMod p) * ht + h + (d : ZMod p) * (x₁ * x₂) * (h2 + zero) - hi
    have hu0 : (x₁ : ZMod p) * x₂ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, mul_zero, hi] at hu
      exact one_ne_zero (neg_eq_zero.mp hu.symm)
    exact hd (square_of_mul hu0 hu)
  refine ⟨by rw [ht]; exact ⟨hx, hy⟩, canonical x0 x1 ?_, canonical y0 y1 ?_⟩
  · rw [ht, eq_div_iff hx]
    linear_combination h7 - h1
  · rw [ht, eq_div_iff hy]
    linear_combination (-1 : ZMod p) * h8 - h2

/-! ### Decompression -/

/-- A canonical coordinate with the given parity. Zero is its own negative and is the root for
both signs. -/
def EvenOdd (p sign : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z < (p : ℤ) ∧ (z % 2 = (sign : ℤ) ∨ z = 0)

/-- A canonical coordinate in the lower or the upper half of the field. -/
def LowHigh (p sign : ℕ) (z : ℤ) : Prop :=
  0 ≤ z ∧ z < (p : ℤ) ∧ (if sign = 0 then 2 * z < (p : ℤ) else (p : ℤ) < 2 * z)

/-- Two canonical integers with the sum zero modulo `p`. -/
theorem negated {y n : ℤ} (y0 : 0 ≤ y) (y1 : y < (p : ℤ)) (n0 : 0 ≤ n) (n1 : n < (p : ℤ))
    (h : (n : ZMod p) + y = 0) : y = 0 ∧ n = 0 ∨ n + y = (p : ℤ) := by
  have : ((n + y : ℤ) : ZMod p) = 0 := by rw [Int.cast_add, h]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  obtain ⟨k, hk⟩ := this
  have hp : (0 : ℤ) < p := by omega
  have k0 : 0 ≤ k := by
    by_contra hk0
    have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp.le
    omega
  have k1 : k ≤ 1 := by
    by_contra hk1
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hp.le
    omega
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega

/-- The root that the parity selects. -/
theorem even_odd {y n out : ℤ} {l s : ℕ} (odd : p % 2 = 1) (y0 : 0 ≤ y) (y1 : y < (p : ℤ))
    (n0 : 0 ≤ n) (n1 : n < (p : ℤ)) (neg : (n : ZMod p) + y = 0) (par : y % 2 = (l : ℤ))
    (hs : s ≤ 1) (hout : out = if l = s then y else n) :
    EvenOdd p s out ∧ (out : ZMod p) * out = y * y := by
  have sq : (n : ZMod p) * n = y * y := by linear_combination ((n : ZMod p) - y) * neg
  have cases := negated y0 y1 n0 n1 neg
  split at hout
  · rename_i h
    subst h hout
    exact ⟨⟨y0, y1, Or.inl par⟩, rfl⟩
  · subst hout
    exact ⟨⟨n0, n1, by omega⟩, sq⟩

/-- The root that the comparison with its negative selects. -/
theorem low_high {y n out : ℤ} {s : ℕ} (y0 : 0 ≤ y) (y1 : y < (p : ℤ)) (n0 : 0 ≤ n)
    (n1 : n < (p : ℤ)) (neg : (n : ZMod p) + y = 0)
    (hout : out = y ∧ (if s = 0 then y < n else n < y) ∨
      out = n ∧ (if s = 0 then n < y else y < n)) :
    LowHigh p s out ∧ (out : ZMod p) * out = y * y := by
  have sq : (n : ZMod p) * n = y * y := by linear_combination ((n : ZMod p) - y) * neg
  have cases := negated y0 y1 n0 n1 neg
  unfold LowHigh
  rcases hout with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨⟨y0, y1, ?_⟩, rfl⟩
    split at h <;> rename_i hs <;> simp only [hs, ite_true, ite_false] <;> omega
  · refine ⟨⟨n0, n1, ?_⟩, sq⟩
    split at h <;> rename_i hs <;> simp only [hs, ite_true, ite_false] <;> omega

/-- A parity selects at most one of the two square roots. -/
theorem EvenOdd.unique {s : ℕ} {y z : ℤ} (odd : p % 2 = 1) (hy : EvenOdd p s y)
    (hz : EvenOdd p s z) (h : (y : ZMod p) * y = z * z) : y = z := by
  obtain ⟨y0, y1, hy⟩ := hy
  obtain ⟨z0, z1, hz⟩ := hz
  rcases mul_self_eq_mul_self_iff.mp h with e | e
  · have := canonical y0 y1 e
    rw [this, ← canonical z0 z1 rfl]
  · have := negated z0 z1 y0 y1 (by rw [e]; ring)
    omega

/-- A half of the field contains at most one of the two square roots. -/
theorem LowHigh.unique {s : ℕ} {y z : ℤ} (hy : LowHigh p s y) (hz : LowHigh p s z)
    (h : (y : ZMod p) * y = z * z) : y = z := by
  obtain ⟨y0, y1, hy⟩ := hy
  obtain ⟨z0, z1, hz⟩ := hz
  rcases mul_self_eq_mul_self_iff.mp h with e | e
  · have := canonical y0 y1 e
    rw [this, ← canonical z0 z1 rfl]
  · have := negated z0 z1 y0 y1 (by rw [e]; ring)
    split at hy <;> rename_i hs <;> simp only [hs, ite_true, ite_false] at hz <;> omega

/-- The operations of `WeierstrassDecompressChip::eval` up to the square root. -/
theorem decompress_formula {a b : ℕ} {x y : ℤ} {x2 x3 l r : ZMod p} (h1 : (x : ZMod p) * x = x2)
    (h2 : x2 * x = x3) (h3 : (a : ZMod p) * x + (b : ZMod p) * ((1 : ℕ) : ZMod p) = l)
    (h4 : x3 + l = r) (h5 : (y : ZMod p) * y = r) :
    (curve p a b).Equation (x : ZMod p) (y : ZMod p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  push_cast at h3
  simp only [curve]
  linear_combination h5 - h4 - h3 - h2 - (x : ZMod p) * h1

/-- The operations of `EdDecompressCols::eval` up to the square root. -/
theorem ed_decompress_formula {d : ℕ} {x y : ℤ} {yy u dyy v r : ZMod p}
    (h1 : (y : ZMod p) * y = yy) (h2 : u + ((1 : ℕ) : ZMod p) = yy) (h3 : (d : ZMod p) * yy = dyy)
    (h4 : ((1 : ℕ) : ZMod p) + dyy = v) (h5 : r * v = u) (h6 : (x : ZMod p) * x = r) :
    -(x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 1 + (d : ZMod p) * (x : ZMod p) ^ 2 * y ^ 2 := by
  push_cast at h2 h4
  subst h1 h3 h4 h6
  linear_combination (-1 : ZMod p) * h5 - h2

end

end ZirenDet.Bridge.Precompile
