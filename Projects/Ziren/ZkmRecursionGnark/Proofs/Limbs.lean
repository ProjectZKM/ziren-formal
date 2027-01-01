module

public import Projects.Ziren.ZkmRecursionGnark.Proofs.Chip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-! `Var2FieldOrderLimbs` constrains its limbs to be the low digits of the
native value in the base of the field order. -/
namespace zkm_recursion_gnark.chip

variable {r : Nat} [NeZero r]

/-- The integer of a list of limbs, least significant first. -/
def natLow : List (ZMod r) → Nat
  | [] => 0
  | l :: ls => l.val + modulus * natLow ls

theorem weighted_eq (ls : List (ZMod r)) (w : ZMod r) :
    weighted ls w = w * (natLow ls : ZMod r) := by
  induction ls generalizing w with
  | nil => simp [weighted, natLow]
  | cons l ls ih =>
    simp only [weighted, natLow, ih, Nat.cast_add, Nat.cast_mul, cast_val]
    ring

theorem natLow_lt (ls : List (ZMod r)) (h : ∀ l ∈ ls, l.val < modulus) :
    natLow ls < modulus ^ ls.length := by
  induction ls with
  | nil => simp [natLow]
  | cons l ls ih =>
    have h1 := h l List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 : modulus * (natLow ls + 1) ≤ modulus * modulus ^ ls.length :=
      Nat.mul_le_mul_left _ h2
    have h4 : modulus * (natLow ls + 1) = modulus * natLow ls + modulus := by ring
    simp only [natLow, List.length_cons, pow_succ']
    omega

theorem natLow_digit (ls : List (ZMod r)) (h : ∀ l ∈ ls, l.val < modulus) (hi i : Nat)
    (lt : i < ls.length) :
    (natLow ls + hi * modulus ^ ls.length) / modulus ^ i % modulus = ls[i].val := by
  induction ls generalizing i hi with
  | nil => simp at lt
  | cons l ls ih =>
    have h1 := h l List.mem_cons_self
    have e : natLow (l :: ls) + hi * modulus ^ (l :: ls).length =
        l.val + modulus * (natLow ls + hi * modulus ^ ls.length) := by
      simp only [natLow, List.length_cons, pow_succ']
      ring
    rw [e]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    | succ j =>
      have pos : 0 < modulus := by norm_num [modulus]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt h1, zero_add]
      simpa using ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hi j (by simpa using lt)

theorem val_sub_add {a b : ZMod r} {n m : Nat} (ha : a = (n : ZMod r)) (hb : b = (m : ZMod r))
    (small : (a - b).val + m < r) (hn : n < r) : (a - b).val + m = n := by
  have : (((a - b).val + m : Nat) : ZMod r) = (n : ZMod r) := by
    rw [Nat.cast_add, cast_val, ha, hb]; ring
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  rwa [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt hn] at this

/-- The limbs that `Var2FieldOrderLimbs` returns are the low digits of the
native value in base `modulus`, for a number of limbs whose order is below a
third of the native modulus. -/
theorem fieldOrderLimbs_sound {x : ZMod r} {limbs : List (ZMod r)} (h31 : 2 ^ 31 ≤ r)
    (hO : 3 * modulus ^ limbs.length < r)
    (hs : 2 ^ (Nat.size ((r - 1) / modulus ^ limbs.length) + 1) ≤ r)
    (h : FieldOrderLimbs x limbs) (i : Nat) (lt : i < limbs.length) :
    limbs[i].val = x.val / modulus ^ i % modulus ∧ limbs[i].val < modulus := by
  obtain ⟨canon, high, hhigh, hdiff, hlow, hx⟩ := h
  have canon' : ∀ l ∈ limbs, l.val < modulus := fun l hl => lt_modulus h31 (canon l hl)
  set O := modulus ^ limbs.length with hOdef
  set HM := (r - 1) / O with hHM
  set LM := (r - 1) % O with hLM
  have Opos : 0 < O := Nat.pow_pos (by norm_num [modulus])
  have rpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have split : O * HM + LM = r - 1 := Nat.div_add_mod (r - 1) O
  have LMlt : LM < O := Nat.mod_lt _ Opos
  have Llt : natLow limbs < O := natLow_lt limbs canon'
  have low : weighted limbs 1 = (natLow limbs : ZMod r) := by rw [weighted_eq, one_mul]
  have HMr : HM < r := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have pow2 : 2 ^ (Nat.size HM + 1) = 2 * 2 ^ Nat.size HM := by ring
  -- The high part is at most `highMax`.
  have sum1 := val_sub_add (a := (HM : ZMod r)) (b := high) (n := HM) (m := high.val) rfl
    (cast_val high).symm (by omega) HMr
  have hle : high.val ≤ HM := by omega
  have key : natLow limbs + high.val * O < r := by
    by_cases top : high.val = HM
    · have z : (HM : ZMod r) - high = 0 := by rw [← cast_val high, top, sub_self]
      simp only [z, ↓reduceIte] at hlow
      rw [low] at hlow
      have size : 2 ^ Nat.size O ≤ 2 * O := by
        have : Nat.size O - 1 < Nat.size O := by
          have : 0 < Nat.size O := Nat.size_pos.mpr Opos
          omega
        have := Nat.lt_size.mp this
        have e : 2 ^ Nat.size O = 2 * 2 ^ (Nat.size O - 1) := by
          rw [← pow_succ']; congr 1; have : 0 < Nat.size O := Nat.size_pos.mpr Opos; omega
        omega
      have sum2 := val_sub_add (a := (LM : ZMod r)) (b := (natLow limbs : ZMod r)) (n := LM)
        (m := natLow limbs) rfl rfl (by omega) (by omega)
      rw [top, Nat.mul_comm]
      omega
    · have h1 : (high.val + 1) * O ≤ HM * O := Nat.mul_le_mul_right _ (by omega)
      have h2 : (high.val + 1) * O = high.val * O + O := by ring
      have h3 : HM * O = O * HM := Nat.mul_comm _ _
      omega
  have xval : x.val = natLow limbs + high.val * O := by
    have : x = ((natLow limbs + high.val * O : Nat) : ZMod r) := by
      rw [hx, low, Nat.cast_add, Nat.cast_mul, cast_val]
    rw [this, val_cast key]
  rw [xval]
  exact ⟨(natLow_digit limbs canon' high.val i lt).symm, canon' _ (List.getElem_mem lt)⟩

end zkm_recursion_gnark.chip
