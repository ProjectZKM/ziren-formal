import Projects.Ziren.ZkmCoreMachine.Precompile.FieldLimbs
import Projects.Ziren.ZkmCoreMachine.Precompile.Word256

set_option autoImplicit false

/-! The range check of a field element: a result whose limbs pass the comparison of
`FieldLtCols` is below the modulus.

The row marks one limb with a flag. Every more significant limb equals the limb of the modulus,
and the marked limb is smaller. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- The value of limbs listed from the most significant one. -/
def hiF : List F → ℕ
  | [] => 0
  | x :: xs => x.val * 256 ^ xs.length + hiF xs

/-- The value of natural limbs listed from the most significant one. -/
def hiN : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * 256 ^ xs.length + hiN xs

/-- The constraints of the comparison on `(flag, limb, modulus limb)` from the most significant
limb: flags are bits, limbs are bytes, and a limb equals the modulus limb until the flags seen
so far sum to one. `acc` is the sum of the flags of the more significant limbs. -/
def Below (acc : F) : List (F × F × ℕ) → Prop
  | [] => True
  | (f, r, p) :: t =>
    f * (f - 1) = 0 ∧ r.val ≤ 255 ∧ p ≤ 255 ∧ ((acc + f) - 1) * (r - (p : F)) = 0 ∧
      Below (acc + f) t

theorem below_bits : ∀ (l : List (F × F × ℕ)) (acc : F), Below acc l →
    ∀ u ∈ l, u.1 = 0 ∨ u.1 = 1
  | [], _, _, u, hu => by simp at hu
  | (f, r, p) :: t, acc, h, u, hu => by
    obtain ⟨hbit, -, -, -, hrest⟩ := h
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases mul_eq_zero.mp hbit with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact below_bits t _ hrest u hu

theorem below_bytes : ∀ (l : List (F × F × ℕ)) (acc : F), Below acc l →
    ∀ u ∈ l, u.2.1.val ≤ 255
  | [], _, _, u, hu => by simp at hu
  | (f, r, p) :: t, acc, h, u, hu => by
    obtain ⟨-, hr, -, -, hrest⟩ := h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hr
    · exact below_bytes t _ hrest u hu

theorem hiF_lt : ∀ (l : List F), (∀ x ∈ l, x.val ≤ 255) → hiF l < 256 ^ l.length
  | [], _ => by simp [hiF]
  | x :: xs, h => by
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ih := hiF_lt xs fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    have := Nat.mul_le_mul_right (256 ^ xs.length) hx
    simp only [hiF, List.length_cons, pow_succ]
    omega

theorem sum_val : ∀ (l : List F), (((l.map ZMod.val).sum : ℕ) : F) = l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ZMod.natCast_zmod_val, sum_val xs]

theorem vals_zero : ∀ (m : List F), (m.map ZMod.val).sum = 0 → ∀ f ∈ m, f = 0
  | [], _, f, hf => by simp at hf
  | x :: xs, h, f, hf => by
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (ZMod.val_eq_zero _).mp (by omega)
    · exact vals_zero xs (by omega) f hf

theorem bits_le : ∀ (m : List F), (∀ f ∈ m, f = 0 ∨ f = 1) → (m.map ZMod.val).sum ≤ m.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x.val ≤ 1 := by
      rcases h x (List.mem_cons.mpr (Or.inl rfl)) with rfl | rfl <;> decide
    have := bits_le xs fun f hf => h f (List.mem_cons.mpr (Or.inr hf))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Bits that sum to zero in the field are zero. -/
theorem flags_zero (l : List F) (hb : ∀ f ∈ l, f = 0 ∨ f = 1) (hl : l.length < KB)
    (hs : l.sum = 0) : ∀ f ∈ l, f = 0 := by
  have bound := bits_le l hb
  have cast := sum_val l
  rw [hs] at cast
  have zero : (l.map ZMod.val).sum = 0 :=
    nat_of_field (by omega) (by unfold KB; omega) (by rw [cast, Nat.cast_zero])
  exact vals_zero l zero

theorem sum_zero (t : List (F × F × ℕ)) (g : F × F × ℕ → F) (h : ∀ u ∈ t, g u = 0) :
    (t.map g).sum = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih fun u hu => h u (List.mem_cons.mpr (Or.inr hu)), add_zero]

/-- The comparison implies that the limbs are below the modulus limbs as integers. -/
theorem below_lt : ∀ (l : List (F × F × ℕ)) (acc : F), acc = 0 → Below acc l → l.length < KB →
    (l.map fun t : F × F × ℕ => t.1).sum = 1 →
    ((l.map fun t : F × F × ℕ => t.2.1 * t.1).sum).val <
      ((l.map fun t : F × F × ℕ => t.1 * (t.2.2 : F)).sum).val →
    hiF (l.map fun t : F × F × ℕ => t.2.1) < hiN (l.map fun t : F × F × ℕ => t.2.2)
  | [], _, _, _, _, hs, _ => by
    simp only [List.map_nil, List.sum_nil] at hs
    have := congrArg ZMod.val hs
    revert this
    decide
  | (f, r, p) :: t, acc, hacc, hb, hlen, hs, hlt => by
    subst hacc
    obtain ⟨hbit, hr, hp, hch, hrest⟩ := hb
    simp only [List.length_cons] at hlen
    simp only [List.map_cons, List.sum_cons, hiF, hiN, List.length_map] at hs hlt ⊢
    rcases mul_eq_zero.mp hbit with rfl | h1
    · have hrp : r = (p : F) := by linear_combination (-1 : F) * hch
      have hv : r.val = p := by rw [hrp, ZMod.val_natCast_of_lt (by unfold KB; omega)]
      have ih := below_lt t (0 + 0) (by ring) hrest (by omega)
        (by rw [zero_add] at hs; exact hs)
        (by simpa only [mul_zero, zero_mul, zero_add] using hlt)
      rw [hv]
      omega
    · have hf : f = 1 := sub_eq_zero.mp h1
      subst hf
      have hz := flags_zero (t.map fun u => u.1)
        (by
          intro f hf
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
          exact below_bits t _ hrest u hu)
        (by rw [List.length_map]; omega) (by linear_combination hs)
      have zs : ∀ u ∈ t, u.1 = 0 := fun u hu => hz _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have s1 : (t.map fun u => u.2.1 * u.1).sum = 0 :=
        sum_zero t _ fun u hu => by simp only [zs u hu, mul_zero]
      have s2 : (t.map fun u => u.1 * (u.2.2 : F)).sum = 0 :=
        sum_zero t _ fun u hu => by simp only [zs u hu, zero_mul]
      rw [s1, s2, mul_one, one_mul, add_zero, add_zero,
        ZMod.val_natCast_of_lt (by unfold KB; omega)] at hlt
      have bytes := hiF_lt (t.map fun u => u.2.1) (by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact below_bytes t _ hrest u hu)
      rw [List.length_map] at bytes
      have step := Nat.mul_le_mul_right (256 ^ t.length) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at step
      omega

/-- Limbs are a nonnegative integer. -/
theorem limbs_nonneg : ∀ (l : List F), 0 ≤ limbs l
  | [] => le_refl _
  | x :: xs => by
    have := limbs_nonneg xs
    simp only [limbs, List.foldr_cons] at this ⊢
    omega

/-- A result below the modulus that satisfies the operation identity is the reduced result. -/
theorem reduced {a r c p : ℤ} (h : a = r + c * p) (h0 : 0 ≤ r) (h1 : r < p) : r = a % p := by
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

/-- The same for a subtraction, which the row states as `r + b = a + c p`. -/
theorem reduced_sub {a b r c p : ℤ} (h : r + b = a + c * p) (h0 : 0 ≤ r) (h1 : r < p) :
    r = (a - b) % p :=
  reduced (c := -c) (by linear_combination (-1 : ℤ) * h) h0 h1

/-- The difference of two products whose reduced values the row subtracts. -/
theorem reduced_diff {a0 b0 a1 b1 t0 t1 r c0 c1 c2 p : ℤ} (h0 : a0 * b0 = t0 + c0 * p)
    (h1 : a1 * b1 = t1 + c1 * p) (h2 : r + t1 = t0 + c2 * p) (hr0 : 0 ≤ r) (hr1 : r < p) :
    r = (a0 * b0 - a1 * b1) % p :=
  reduced (c := c0 - c1 - c2) (by linear_combination h0 - h1 - h2) hr0 hr1

/-- The sum of two products whose reduced values the row adds. -/
theorem reduced_cross {a0 b1 a1 b0 t0 t1 r c0 c1 c2 p : ℤ} (h0 : a0 * b1 = t0 + c0 * p)
    (h1 : a1 * b0 = t1 + c1 * p) (h2 : t0 + t1 = r + c2 * p) (hr0 : 0 ≤ r) (hr1 : r < p) :
    r = (a0 * b1 + a1 * b0) % p :=
  reduced (c := c0 + c1 + c2) (by linear_combination h0 + h1 + h2) hr0 hr1

end ZirenDet.Bridge.Precompile
