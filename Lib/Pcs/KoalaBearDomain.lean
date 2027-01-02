module

public import ArkLib.Data.Domain.CosetFftDomain.Defs
public import Plonky3Lean.Proofs.Field.KoalaBear
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.IntegralDomain

/-! # KoalaBear evaluation domains for ArkLib's WHIR

ArkLib states WHIR over a field `F` together with a `SmoothCosetFftDomain n F`. This file
shows that KoalaBear has such a domain for every size up to the two-adicity that the
extracted Plonky3 parameters declare. It is the first statement in this repository that
depends on both Plonky3-lean and ArkLib. -/

namespace Lib.Pcs

open Domain

/-- A finite field whose unit group has order `2 ^ n * m` has a unit of order `2 ^ n`. -/
public theorem exists_unit_order {F : Type} [Field F] [Finite F] {n m : ℕ} (hm : m ≠ 0)
    (h : Nat.card F - 1 = 2 ^ n * m) : ∃ u : Fˣ, orderOf u = 2 ^ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, h] at hg
  refine ⟨g ^ m, ?_⟩
  rw [orderOf_pow_of_dvd hm (hg ▸ Nat.dvd_mul_left _ _), hg,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)]

/-- The powers of a unit of order `2 ^ n`, as an ArkLib domain with trivial coset shift. -/
@[expose] public noncomputable def powerDomain {F : Type} [Field F] (u : Fˣ) (n : ℕ)
    (h : orderOf u = 2 ^ n) : SmoothCosetFftDomain n F where
  subgroupDomain :=
    { toFun := fun i => u ^ (Multiplicative.toAdd i).val
      map_one' := by simp
      map_mul' := fun i j => by
        rw [← pow_add, ← pow_mod_orderOf (n := _ + _), h]
        simp [Fin.val_add] }
  subgroupDomain_inj := fun i j hij => by
    have hi : (Multiplicative.toAdd i).val < orderOf u := by
      rw [h]; exact (Multiplicative.toAdd i).isLt
    have hj : (Multiplicative.toAdd j).val < orderOf u := by
      rw [h]; exact (Multiplicative.toAdd j).isLt
    exact Multiplicative.toAdd.injective (Fin.ext (pow_injOn_Iio_orderOf hi hj hij))
  cosetGenerator := 1

/-- KoalaBear has a unit of every order `2 ^ n` with `n ≤ 24`. -/
public theorem koalaBear_unit_order {n : ℕ} (hn : n ≤ 24) :
    ∃ u : KoalaBear.Fieldˣ, orderOf u = 2 ^ n := by
  have hpow : 2 ^ n * (2 ^ (24 - n) * 127) = 2 ^ 24 * 127 := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]
  have hsize : KoalaBear.fieldSize - 1 = 2 ^ 24 * 127 := by norm_num [KoalaBear.fieldSize]
  exact exists_unit_order (m := 2 ^ (24 - n) * 127) (by positivity)
    ((congrArg (· - 1) (Nat.card_zmod KoalaBear.fieldSize)).trans (hsize.trans hpow.symm))

/-- ArkLib's WHIR domain requirement holds for KoalaBear at every size up to `2 ^ 24`. -/
public theorem koalaBear_smooth_domain {n : ℕ} (hn : n ≤ 24) :
    Nonempty (SmoothCosetFftDomain n KoalaBear.Field) := by
  obtain ⟨u, hu⟩ := koalaBear_unit_order hn
  exact ⟨powerDomain u n hu⟩

/-- The same requirement, bounded by Plonky3's extracted `KoalaBearParameters::TWO_ADICITY`. -/
public theorem plonky3_smooth_domain {n : ℕ}
    (hn : n ≤ Plonky3Lean.Spec.KoalaBear.TWO_ADICITY.val) :
    Nonempty (SmoothCosetFftDomain n KoalaBear.Field) :=
  koalaBear_smooth_domain
    (hn.trans_eq Plonky3Lean.Proofs.P3KoalaBear.koala_bear.KoalaBearParameters.TWO_ADICITY.eq_twoAdicity)

end Lib.Pcs
