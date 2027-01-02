module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Extension
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Chip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The gadgets of the emulated extension field compute on coefficient vectors modulo
`X ^ 5 + X ^ 2 - 1`, and the integers they form stay below the native modulus. -/
namespace zkm_recursion_gnark.chip

variable {r : Nat} [NeZero r]

set_option linter.unusedSectionVars false

theorem size_le_bitsE (x : Quintic r) (i : Fin 5) : Nat.size (x i).ub ≤ bitsE x :=
  Finset.le_sup (f := fun i => Nat.size (x i).ub) (Finset.mem_univ i)

theorem bitsE_le {x : Quintic r} {n : Nat} (h : ∀ i, Nat.size (x i).ub ≤ n) : bitsE x ≤ n :=
  Finset.sup_le fun i _ => h i

/-- A value whose bound is below `m`. -/
def Variable.Within (x : Variable r) (m : Nat) (f : ZMod modulus) : Prop :=
  x.Bounded ∧ x.ub ≤ m ∧ x.felt = f

theorem within_add {a b : Variable r} {m n : Nat} {f g : ZMod modulus} (ha : a.Within m f)
    (hb : b.Within n g) (h : m + n < r) : (addRaw a b).Within (m + n) (f + g) := by
  obtain ⟨ba, ua, fa⟩ := ha
  obtain ⟨bb, ub, fb⟩ := hb
  obtain ⟨b, e⟩ := addRaw_sound ba bb (by omega)
  exact ⟨b, Nat.add_le_add ua ub, by rw [e, fa, fb]⟩

theorem within_sub {a b : Variable r} {m n : Nat} {f g : ZMod modulus} (ha : a.Within m f)
    (hb : b.Within n g) (h : m + n + modulus < r) :
    (subLazy a b).Within (m + n + modulus) (f - g) := by
  obtain ⟨ba, ua, fa⟩ := ha
  obtain ⟨bb, ub, fb⟩ := hb
  have l := (lifted_bounds b.ub).2
  obtain ⟨bn, en⟩ := negRaw_sound bb (by omega)
  have : (negRaw b).ub = lifted b.ub := rfl
  obtain ⟨b', e⟩ := addRaw_sound ba bn (by omega)
  refine ⟨b', ?_, by rw [subLazy, e, en, fa, fb, sub_eq_add_neg]⟩
  show a.ub + lifted b.ub ≤ _
  omega

theorem within_zero : (zero : Variable r).Within 0 0 := by
  refine ⟨?_, le_refl _, ?_⟩
  · show (0 : ZMod r).val ≤ 0
    rw [ZMod.val_zero]
  · show (((0 : ZMod r).val : Nat) : ZMod modulus) = 0
    rw [ZMod.val_zero, Nat.cast_zero]

variable (hr : 2 ^ 253 ≤ r)
include hr

theorem reduceE_sound {x y : Quintic r} (hb : ∀ i, (x i).Bounded) (hs : bitsE x ≤ 252)
    (h : ReduceE x y) : (∀ i, (y i).Bounded) ∧ y.felts = x.felts ∧ bitsE y ≤ 252 ∧
      ∀ i, (y i).value.val < modulus ∧ (y i).ub < modulus := by
  have s := fun i => reduceSlow_sound hr (hb i) (le_trans (size_le_bitsE x i) hs) (h i)
  exact ⟨fun i => (s i).1, funext fun i => (s i).2.1, bitsE_le fun i => (s i).2.2.2.2,
    fun i => ⟨(s i).2.2.1, (s i).2.2.2.1⟩⟩

theorem fitE_sound {a b a' b' : Quintic r} (h : FitE a b a' b') (ha : ∀ i, (a i).Bounded)
    (hb : ∀ i, (b i).Bounded) (sa : bitsE a ≤ 252) (sb : bitsE b ≤ 252) :
    (∀ i, (a' i).Bounded) ∧ (∀ i, (b' i).Bounded) ∧ a'.felts = a.felts ∧ b'.felts = b.felts ∧
      bitsE a' + bitsE b' + 6 ≤ 250 := by
  induction h with
  | done h => exact ⟨ha, hb, rfl, rfl, h⟩
  | left _ _ red _ ih =>
    obtain ⟨b1, f1, s1, -⟩ := reduceE_sound hr ha sa red
    obtain ⟨x, y, fa, fb, s⟩ := ih b1 hb s1 sb
    exact ⟨x, y, fa.trans f1, fb, s⟩
  | right _ _ red _ ih =>
    obtain ⟨b1, f1, s1, -⟩ := reduceE_sound hr hb sb red
    obtain ⟨x, y, fa, fb, s⟩ := ih ha b1 sa s1
    exact ⟨x, y, fa, fb.trans f1, s⟩

theorem fitEF_sound {a a' : Quintic r} {b b' : Variable r} (h : FitEF a b a' b')
    (ha : ∀ i, (a i).Bounded) (hb : b.Bounded) (sa : bitsE a ≤ 252) (sb : Nat.size b.ub ≤ 252) :
    (∀ i, (a' i).Bounded) ∧ b'.Bounded ∧ a'.felts = a.felts ∧ b'.felt = b.felt ∧
      bitsE a' + Nat.size b'.ub ≤ 250 := by
  induction h with
  | done h => exact ⟨ha, hb, rfl, rfl, h⟩
  | left _ _ red _ ih =>
    obtain ⟨b1, f1, s1, -⟩ := reduceE_sound hr ha sa red
    obtain ⟨x, y, fa, fb, s⟩ := ih b1 hb s1 sb
    exact ⟨x, y, fa.trans f1, fb, s⟩
  | right _ _ red _ ih =>
    obtain ⟨b1, f1, -, -, s1⟩ := reduceSlow_sound hr hb sb red
    obtain ⟨x, y, fa, fb, s⟩ := ih ha b1 sa s1
    exact ⟨x, y, fa, fb.trans f1, s⟩

theorem mulLazy_within {a b out : Variable r} {m : Nat} (ha : a.Bounded) (hb : b.Bounded)
    (s : Nat.size a.ub + Nat.size b.ub ≤ m) (hm : m ≤ 250) (h : MulLazy a b out) :
    out.Within (2 ^ m) (a.felt * b.felt) := by
  obtain ⟨a', b', fit, rfl⟩ := h
  cases fit with
  | left h => omega
  | right h => omega
  | done _ =>
    have h1 := Nat.lt_size_self a.ub
    have h2 := Nat.lt_size_self b.ub
    have prod : a.ub * b.ub < 2 ^ m := by
      calc a.ub * b.ub < 2 ^ Nat.size a.ub * 2 ^ Nat.size b.ub := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (Nat.size a.ub + Nat.size b.ub) := (pow_add _ _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) s
    have : 2 ^ m ≤ 2 ^ 250 := Nat.pow_le_pow_right (by norm_num) hm
    obtain ⟨b, e⟩ := mulRaw_sound ha hb (by omega)
    exact ⟨b, prod.le, e⟩

/-- Each coefficient of the folded product stays below `2 ^ 249`. -/
theorem folded_within {m : Fin 5 → Fin 5 → Variable r} {a b : Fin 5 → ZMod modulus}
    (h : ∀ i j, (m i j).Within (2 ^ 244) (a i * b j)) (i : Fin 5) :
    (folded m i).Within (2 ^ 249) (quinticMul a b i) := by
  have up {x : Variable r} {n : Nat} {f g : ZMod modulus} (hx : x.Within n f) (le : n ≤ 2 ^ 249)
      (e : f = g) : x.Within (2 ^ 249) g := ⟨hx.1, le_trans hx.2.1 le, hx.2.2.trans e⟩
  have z : (zero : Variable r).Within 0 0 := within_zero
  have p : modulus = 2130706433 := rfl
  have c0 := within_add z (h 0 0) (by omega)
  have c1 := within_add (within_add z (h 0 1) (by omega)) (h 1 0) (by omega)
  have c2 := within_add (within_add (within_add z (h 0 2) (by omega)) (h 1 1) (by omega))
    (h 2 0) (by omega)
  have c3 := within_add (within_add (within_add (within_add z (h 0 3) (by omega)) (h 1 2)
    (by omega)) (h 2 1) (by omega)) (h 3 0) (by omega)
  have c4 := within_add (within_add (within_add (within_add (within_add z (h 0 4) (by omega))
    (h 1 3) (by omega)) (h 2 2) (by omega)) (h 3 1) (by omega)) (h 4 0) (by omega)
  have c5 := within_add (within_add (within_add (within_add z (h 1 4) (by omega)) (h 2 3)
    (by omega)) (h 3 2) (by omega)) (h 4 1) (by omega)
  have c6 := within_add (within_add (within_add z (h 2 4) (by omega)) (h 3 3) (by omega))
    (h 4 2) (by omega)
  have c7 := within_add (within_add z (h 3 4) (by omega)) (h 4 3) (by omega)
  have c8 := within_add z (h 4 4) (by omega)
  have r0 := within_sub (within_add c0 c5 (by omega)) c8 (by omega)
  have r1 := within_add c1 c6 (by omega)
  have r2 := within_add (within_add (within_sub c2 c5 (by omega)) c7 (by omega)) c8 (by omega)
  have r3 := within_add (within_sub c3 c6 (by omega)) c8 (by omega)
  have r4 := within_sub c4 c7 (by omega)
  match i with
  | 0 => exact up r0 (by norm_num [p]) (by simp [quinticMul] <;> ring)
  | 1 => exact up r1 (by norm_num [p]) (by simp [quinticMul] <;> ring)
  | 2 => exact up r2 (by norm_num [p]) (by simp [quinticMul] <;> ring)
  | 3 => exact up r3 (by norm_num [p]) (by simp [quinticMul] <;> ring)
  | 4 => exact up r4 (by norm_num [p]) (by simp [quinticMul] <;> ring)

theorem within_reduceFast {x y : Variable r} {f : ZMod modulus} (hx : x.Within (2 ^ 249) f)
    (h : ReduceFast x y) : y.Stored ∧ y.felt = f := by
  obtain ⟨s, e⟩ := reduceFast_sound hr hx.1
    (Nat.size_le.mpr (lt_of_le_of_lt hx.2.1 (by norm_num))) h
  exact ⟨s, e.trans hx.2.2⟩

omit hr in
theorem stored_bits {x : Quintic r} (h : x.Stored) : bitsE x ≤ 252 :=
  bitsE_le fun i => le_trans (stored_size (h i)) (by norm_num)

/-- `MulE` multiplies modulo `X ^ 5 + X ^ 2 - 1` and keeps the stored bounds, for operands whose
bounds have at most 252 bits each. -/
theorem mulE_sound {a b out : Quintic r} (ha : ∀ i, (a i).Bounded) (hb : ∀ i, (b i).Bounded)
    (sa : bitsE a ≤ 252) (sb : bitsE b ≤ 252) (h : MulE a b out) :
    out.Stored ∧ out.felts = quinticMul a.felts b.felts := by
  obtain ⟨a', b', m, fit, mul, red⟩ := h
  obtain ⟨ba, bb, fa, fb, s⟩ := fitE_sound hr fit ha hb sa sb
  have w : ∀ i j, (m i j).Within (2 ^ 244) (a'.felts i * b'.felts j) := fun i j =>
    mulLazy_within hr (ba i) (bb j) (by
      have := size_le_bitsE a' i; have := size_le_bitsE b' j; omega) (by norm_num) (mul i j)
  have f := fun i => within_reduceFast hr (folded_within hr w i) (red i)
  exact ⟨fun i => (f i).1, by rw [← fa, ← fb]; exact funext fun i => (f i).2⟩

theorem addE_sound {a b out : Quintic r} (ha : a.Stored) (hb : b.Stored) (h : AddE a b out) :
    out.Stored ∧ out.felts = a.felts + b.felts :=
  ⟨fun i => (addF_sound hr (ha i) (hb i) (h i)).1,
    funext fun i => (addF_sound hr (ha i) (hb i) (h i)).2⟩

theorem subE_sound {a b out : Quintic r} (ha : a.Stored) (hb : b.Stored) (h : SubE a b out) :
    out.Stored ∧ out.felts = a.felts - b.felts :=
  ⟨fun i => (subF_sound hr (ha i) (hb i) (h i)).1,
    funext fun i => (subF_sound hr (ha i) (hb i) (h i)).2⟩

theorem negE_sound {a out : Quintic r} (ha : a.Stored) (h : NegE a out) :
    out.Stored ∧ out.felts = -a.felts :=
  ⟨fun i => (negF_sound hr (ha i) (h i)).1, funext fun i => (negF_sound hr (ha i) (h i)).2⟩

omit hr in
theorem update_stored {a : Quintic r} {s : Variable r} (ha : a.Stored) (hs : s.Stored) :
    Quintic.Stored (Function.update a 0 s) ∧
      Quintic.felts (Function.update a 0 s) = Function.update a.felts 0 s.felt := by
  refine ⟨fun i => ?_, funext fun i => ?_⟩
  · by_cases h : i = 0
    · subst h; simpa using hs
    · simpa [Function.update_of_ne h] using ha i
  · by_cases h : i = 0
    · subst h; simp [Quintic.felts]
    · simp [Quintic.felts, Function.update_of_ne h]

theorem addEF_sound {a out : Quintic r} {b : Variable r} (ha : a.Stored) (hb : b.Stored)
    (h : AddEF a b out) :
    out.Stored ∧ out.felts = Function.update a.felts 0 (a.felts 0 + b.felt) := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨st, e⟩ := addF_sound hr (ha 0) hb hs
  obtain ⟨u, f⟩ := update_stored ha st
  exact ⟨u, by rw [f, e]; rfl⟩

theorem subEF_sound {a out : Quintic r} {b : Variable r} (ha : a.Stored) (hb : b.Stored)
    (h : SubEF a b out) :
    out.Stored ∧ out.felts = Function.update a.felts 0 (a.felts 0 - b.felt) := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨st, e⟩ := subF_sound hr (ha 0) hb hs
  obtain ⟨u, f⟩ := update_stored ha st
  exact ⟨u, by rw [f, e]; rfl⟩

theorem mulEF_sound {a out : Quintic r} {b : Variable r} (ha : a.Stored) (hb : b.Stored)
    (h : MulEF a b out) : out.Stored ∧ out.felts = fun i => a.felts i * b.felt := by
  obtain ⟨a', b', fit, mul⟩ := h
  obtain ⟨ba, bb, fa, fb, s⟩ := fitEF_sound hr fit (fun i => (ha i).1) hb.1 (stored_bits ha)
    (le_trans (stored_size hb) (by norm_num))
  have f := fun i => mulF_sound hr (ba i) bb (by have := size_le_bitsE a' i; omega) (by omega)
    (mul i)
  refine ⟨fun i => (f i).1, funext fun i => ?_⟩
  show (out i).felt = _
  rw [(f i).2, fb, ← fa]; rfl

theorem assertEqE_sound {a b : Quintic r} (ha : ∀ i, (a i).Bounded) (hb : ∀ i, (b i).Bounded)
    (sa : bitsE a ≤ 252) (sb : bitsE b ≤ 252) (h : AssertEqE a b) : a.felts = b.felts :=
  funext fun i => assertEqF_sound hr (ha i) (hb i) (le_trans (size_le_bitsE a i) sa)
    (le_trans (size_le_bitsE b i) sb) (h i)

/-- The hinted inverse is constrained to be an inverse of the input. -/
theorem invE_sound {a inv : Quintic r} (ha : a.Stored) (h : InvE a inv) :
    inv.Stored ∧ quinticMul a.felts inv.felts = ![1, 0, 0, 0, 0] := by
  obtain ⟨range, prod, mul, eq⟩ := h
  have si : inv.Stored := fun i =>
    ⟨by unfold Variable.Bounded; have := range i; omega, by rw [(range i).2]; norm_num⟩
  obtain ⟨sp, fp⟩ := mulE_sound hr (fun i => (ha i).1) (fun i => (si i).1) (stored_bits ha)
    (stored_bits si) mul
  have r1 : 1 < r := lt_of_lt_of_le (by norm_num) hr
  have z : (zero : Variable r).Bounded ∧ (zero : Variable r).felt = 0 :=
    ⟨within_zero.1, within_zero.2.2⟩
  have o := one_felt (r := r) r1
  have b1 : ∀ i, ((oneE : Quintic r) i).Bounded := by
    intro i; fin_cases i <;> first | exact o.1 | exact z.1
  have s1 : bitsE (oneE : Quintic r) ≤ 252 := by
    refine bitsE_le fun i => Nat.size_le.mpr ?_
    fin_cases i <;> first | exact (by norm_num : (1 : Nat) < 2 ^ 252) | exact (by norm_num : (0 : Nat) < 2 ^ 252)
  have f1 : (oneE : Quintic r).felts = ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> first | exact o.2 | exact z.2
  have := assertEqE_sound hr (fun i => (sp i).1) b1 (stored_bits sp) s1 eq
  exact ⟨si, by rw [← fp, this, f1]⟩

theorem divE_sound {a b out : Quintic r} (ha : a.Stored) (hb : b.Stored) (h : DivE a b out) :
    out.Stored ∧ ∃ i, quinticMul b.felts i = ![1, 0, 0, 0, 0] ∧
      out.felts = quinticMul a.felts i := by
  obtain ⟨inv, hinv, mul⟩ := h
  obtain ⟨si, fi⟩ := invE_sound hr hb hinv
  obtain ⟨so, fo⟩ := mulE_sound hr (fun i => (ha i).1) (fun i => (si i).1) (stored_bits ha)
    (stored_bits si) mul
  exact ⟨so, inv.felts, fi, fo⟩

theorem divEF_sound {a out : Quintic r} {b : Variable r} (ha : a.Stored) (hb : b.Stored)
    (h : DivEF a b out) :
    out.Stored ∧ ∃ i, b.felt * i = 1 ∧ out.felts = fun j => a.felts j * i := by
  obtain ⟨inv, hinv, mul⟩ := h
  obtain ⟨si, fi⟩ := invF_sound hr hb hinv
  obtain ⟨so, fo⟩ := mulEF_sound hr ha si mul
  exact ⟨so, inv.felt, fi, fo⟩

theorem assertNeE_sound {a b : Quintic r} (ha : a.Stored) (hb : b.Stored) (h : AssertNeE a b) :
    ∃ i, quinticMul (a.felts - b.felts) i = ![1, 0, 0, 0, 0] := by
  obtain ⟨d, i, sub, inv⟩ := h
  obtain ⟨sd, fd⟩ := subE_sound hr ha hb sub
  exact ⟨i.felts, by rw [← fd]; exact (invE_sound hr sd inv).2⟩

theorem fitSquare_sound {a a' : Variable r} (ha : a.Stored) (h : FitSquare a a') :
    a'.Stored ∧ a'.felt = a.felt := by
  unfold FitSquare at h
  split at h
  · obtain ⟨b, f, -, u, -⟩ := reduceSlow_sound hr ha.1 (le_trans (stored_size ha) (by norm_num)) h
    exact ⟨⟨b, lt_trans u (by norm_num [modulus])⟩, f⟩
  · subst h; exact ⟨ha, rfl⟩

theorem reduceE_stored {a a' : Quintic r} (ha : a.Stored) (h : ReduceE a a') :
    a'.Stored ∧ a'.felts = a.felts := by
  obtain ⟨b, f, -, u⟩ := reduceE_sound hr (fun i => (ha i).1) (stored_bits ha) h
  exact ⟨fun i => ⟨b i, lt_trans (u i).2 (by norm_num [modulus])⟩, f⟩

theorem fitSquareE_sound {a a' : Quintic r} (ha : a.Stored) (h : FitSquareE a a') :
    a'.Stored ∧ a'.felts = a.felts := by
  unfold FitSquareE at h
  split at h
  · exact reduceE_stored hr ha h
  · subst h; exact ⟨ha, rfl⟩

/-- `FitF`, `FitE` and `FitEF` return stored operands. -/
theorem fit_stored {a b a' b' : Variable r} (h : Fit a b a' b') (ha : a.Stored) (hb : b.Stored) :
    a'.Stored ∧ b'.Stored := by
  induction h with
  | done _ => exact ⟨ha, hb⟩
  | left _ _ red _ ih =>
    obtain ⟨b, -, -, u, -⟩ := reduceSlow_sound hr ha.1 (le_trans (stored_size ha) (by norm_num)) red
    exact ih ⟨b, lt_trans u (by norm_num [modulus])⟩ hb
  | right _ _ red _ ih =>
    obtain ⟨b, -, -, u, -⟩ := reduceSlow_sound hr hb.1 (le_trans (stored_size hb) (by norm_num)) red
    exact ih ha ⟨b, lt_trans u (by norm_num [modulus])⟩

theorem fitE_stored {a b a' b' : Quintic r} (h : FitE a b a' b') (ha : a.Stored) (hb : b.Stored) :
    a'.Stored ∧ b'.Stored := by
  induction h with
  | done _ => exact ⟨ha, hb⟩
  | left _ _ red _ ih => exact ih (reduceE_stored hr ha red).1 hb
  | right _ _ red _ ih => exact ih ha (reduceE_stored hr hb red).1

theorem fitEF_stored {a a' : Quintic r} {b b' : Variable r} (h : FitEF a b a' b') (ha : a.Stored)
    (hb : b.Stored) : a'.Stored ∧ b'.Stored := by
  induction h with
  | done _ => exact ⟨ha, hb⟩
  | left _ _ red _ ih => exact ih (reduceE_stored hr ha red).1 hb
  | right _ _ red _ ih =>
    obtain ⟨b, -, -, u, -⟩ := reduceSlow_sound hr hb.1 (le_trans (stored_size hb) (by norm_num)) red
    exact ih ha ⟨b, lt_trans u (by norm_num [modulus])⟩

/-- `MulFConst` for a constant of at most seven bits. -/
theorem mulFConst_sound {a out : Variable r} {b : Nat} (ha : a.Stored) (hb : b < 2 ^ 7)
    (h : MulFConst a b out) : out.Stored ∧ out.felt = a.felt * (b : ZMod modulus) := by
  have sb : Nat.size b ≤ 7 := Nat.size_le.mpr hb
  have sa := stored_size ha
  obtain ⟨a', fit, red⟩ := h
  rw [if_neg (by omega)] at fit
  subst fit
  have br : b < r := lt_of_lt_of_le hb (le_trans (by norm_num) hr)
  have bb : (⟨(b : ZMod r), b⟩ : Variable r).Bounded := (ZMod.val_natCast_of_lt br).le
  have fb : (⟨(b : ZMod r), b⟩ : Variable r).felt = (b : ZMod modulus) := by
    show (((b : ZMod r).val : Nat) : ZMod modulus) = _
    rw [ZMod.val_natCast_of_lt br]
  have small : a'.ub * b < 2 ^ 250 := by
    have := ha.2
    calc a'.ub * b < 2 ^ 243 * 2 ^ 7 := Nat.mul_lt_mul'' this hb
      _ = 2 ^ 250 := by norm_num
  obtain ⟨bd, f⟩ := mulRaw_sound ha.1 bb (show a'.ub * b < r by omega)
  obtain ⟨s, g⟩ := reduceFast_sound hr bd
    (le_trans (Nat.size_le.mpr small) (by norm_num)) red
  exact ⟨s, by rw [g, f, fb]⟩

end zkm_recursion_gnark.chip
