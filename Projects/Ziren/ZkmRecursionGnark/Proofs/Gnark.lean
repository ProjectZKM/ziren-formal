module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Gnark
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! What the constraints of the gnark gadgets say. The native field has prime order. -/
namespace zkm_recursion_gnark.gnark

variable {r : Nat} [Fact r.Prime]

theorem boolean_iff {v : ZMod r} : Boolean v ↔ v = 0 ∨ v = 1 := by
  unfold Boolean
  rw [mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

theorem recompose_eq (b : Nat) (ds : List (ZMod r)) :
    recompose b ds = (digits b ds : ZMod r) := by
  induction ds with
  | nil => simp [recompose, digits]
  | cons d ds ih => simp [recompose, digits, ih, ZMod.natCast_zmod_val]

omit [Fact r.Prime] in
theorem digits_lt (b : Nat) (ds : List (ZMod r)) (h : ∀ d ∈ ds, d.val < b) :
    digits b ds < b ^ ds.length := by
  induction ds with
  | nil => simp [digits]
  | cons d ds ih =>
    have h1 := h d List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 : b * (digits b ds + 1) ≤ b * b ^ ds.length := Nat.mul_le_mul_left _ h2
    have h4 : b * (digits b ds + 1) = b * digits b ds + b := by ring
    simp only [digits, List.length_cons, pow_succ']
    omega

omit [Fact r.Prime] in
theorem digits_append (b : Nat) (ds es : List (ZMod r)) :
    digits b (ds ++ es) = digits b ds + b ^ ds.length * digits b es := by
  induction ds with
  | nil => simp [digits]
  | cons d ds ih => simp only [List.cons_append, digits, ih, List.length_cons, pow_succ']; ring

theorem val_boolean {v : ZMod r} (h : v = 0 ∨ v = 1) : v.val < 2 := by
  have := (Fact.out : r.Prime).one_lt
  rcases h with rfl | rfl
  · simp
  · rw [ZMod.val_one]; norm_num

/-- The comparison says that the bits, read as an integer, are at most the low part of the constant
if the earlier bits agree with it. -/
theorem lessOrEqual_sound (c : Nat) (p : ZMod r) (as : List (ZMod r)) (hp : p = 0 ∨ p = 1)
    (hb : ∀ a ∈ as, a = 0 ∨ a = 1) (h : LessOrEqual c p as) (one : p = 1) :
    digits 2 as.reverse ≤ c % 2 ^ as.length := by
  have r1 := (Fact.out : r.Prime).one_lt
  have v1 : (1 : ZMod r).val = 1 := by haveI : Fact (1 < r) := ⟨r1⟩; exact ZMod.val_one r
  induction as generalizing p with
  | nil => simp [digits]
  | cons a rest ih =>
    have hr := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have lt : digits 2 rest.reverse < 2 ^ rest.length := by
      have := digits_lt 2 rest.reverse fun d hd => val_boolean (hr d (by simpa using hd))
      simpa using this
    have split : digits 2 (a :: rest).reverse =
        digits 2 rest.reverse + 2 ^ rest.length * a.val := by
      rw [List.reverse_cons, digits_append]; simp [digits]
    have low : c % 2 ^ (a :: rest).length =
        c % 2 ^ rest.length + 2 ^ rest.length * (c.testBit rest.length).toNat := by
      rw [List.length_cons, pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (c / 2 ^ rest.length) (show 0 < 2 by norm_num)
      interval_cases c / 2 ^ rest.length % 2 <;> simp
    rw [split, low]
    subst one
    unfold LessOrEqual at h
    split at h
    next bit =>
      rw [bit]
      rcases hb a List.mem_cons_self with rfl | rfl
      · simp only [ZMod.val_zero, Bool.toNat_true]; omega
      · have := ih 1 (Or.inr rfl) hr (by simpa using h) rfl
        rw [v1]; simp only [Bool.toNat_true]; omega
    next bit =>
      obtain ⟨z, h⟩ := h
      have a0 : a = 0 := by
        rcases hb a List.mem_cons_self with e | e
        · exact e
        · subst e; simp at z
      subst a0
      have := ih 1 (Or.inr rfl) hr h rfl
      simp only [Bool.not_eq_true] at bit
      rw [bit, ZMod.val_zero]; simpa using this

theorem digit_eq (ds : List (ZMod r)) (h : ∀ d ∈ ds, d = 0 ∨ d = 1) (i : Nat) (lt : i < ds.length) :
    ds[i] = ((digits 2 ds / 2 ^ i % 2 : Nat) : ZMod r) := by
  induction ds generalizing i with
  | nil => simp at lt
  | cons d ds ih =>
    have hd := val_boolean (h d List.mem_cons_self)
    cases i with
    | zero =>
      simp only [digits, List.getElem_cons_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, ZMod.natCast_zmod_val]
    | succ j =>
      simp only [digits, List.getElem_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt hd, zero_add]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) j (by simpa using lt)

/-- The digits that `ToBinary` constrains are the binary digits of the canonical value, which is
below `2 ^ n`, for every number of digits. -/
theorem toBinary_sound {x : ZMod r} {n : Nat} {ds : List (ZMod r)} (h : ToBinary x n ds) :
    ds.length = n ∧ x.val < 2 ^ n ∧
      ∀ (i : Nat) (lt : i < ds.length), ds[i] = ((x.val / 2 ^ i % 2 : Nat) : ZMod r) := by
  have rpos : 0 < r := (Fact.out : r.Prime).pos
  obtain ⟨low, rfl, len, hb, sum, cmp⟩ := h
  have hb' : ∀ d ∈ low, d = 0 ∨ d = 1 := fun d hd => boolean_iff.mp (hb d hd)
  have lt2 : digits 2 low < 2 ^ low.length := digits_lt 2 low fun d hd => val_boolean (hb' d hd)
  have small : digits 2 low < r := by
    by_cases c : Nat.size r ≤ n
    · have := lessOrEqual_sound (r - 1) 1 low.reverse (Or.inr rfl)
        (fun a ha => hb' a (by simpa using ha)) (cmp c) rfl
      rw [List.reverse_reverse] at this
      have := Nat.mod_le (r - 1) (2 ^ low.reverse.length)
      omega
    · have : low.length = n := by omega
      rw [this] at lt2
      have : 2 ^ n ≤ r := Nat.lt_size.mp (by omega)
      omega
  have val : x.val = digits 2 low := by
    rw [← sum, recompose_eq, ZMod.val_natCast_of_lt small]
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [val]
    exact lt_of_lt_of_le lt2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i lt
    by_cases c : i < low.length
    · rw [List.getElem_append_left c, val]
      exact digit_eq low hb' i c
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, val,
        Nat.div_eq_of_lt (lt_of_lt_of_le lt2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp

/-- A value that passes the lookup range check for `n` bits is below `2 ^ n`, if the limbs have
fewer bits together than the native field. -/
theorem lookup_sound {x : ZMod r} {n w : Nat} (hn : 0 < n) (hw : 0 < w)
    (size : 2 ^ (n + 2 * w) ≤ r) (h : Lookup x n w) : x.val < 2 ^ n := by
  obtain ⟨ls, len, hl, sum, top⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, k = limbCount n w := ⟨_, rfl⟩
  rw [← hk] at len top
  have kw : n ≤ k * w ∧ k * w < n + w := by
    have d := Nat.div_add_mod (n + w - 1) w
    have m := Nat.mod_lt (n + w - 1) hw
    have : k * w = w * ((n + w - 1) / w) := by rw [hk, limbCount, Nat.mul_comm]
    omega
  have lt : digits (2 ^ w) ls < 2 ^ (k * w) := by
    have := digits_lt (2 ^ w) ls hl
    rwa [len, ← pow_mul, Nat.mul_comm w k] at this
  have pr : 2 ^ (k * w) ≤ r := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) size
  have val : x.val = digits (2 ^ w) ls := by
    rw [← sum, recompose_eq, ZMod.val_natCast_of_lt (by omega)]
  rw [val]
  by_cases s : 0 < k * w - n
  · obtain ⟨e, he⟩ : ∃ e, e = k * w - n := ⟨_, rfl⟩
    rw [← he] at top s
    obtain ⟨t, ht, hs⟩ := top s
    obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp ht
    have tl : t.val < 2 ^ w := hl t (by simp)
    have small : t.val * 2 ^ e < r := by
      have h1 : t.val * 2 ^ e < 2 ^ w * 2 ^ e := Nat.mul_lt_mul_of_pos_right tl (by positivity)
      have h2 : 2 ^ w * 2 ^ e ≤ 2 ^ (n + 2 * w) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have tv : (t * ((2 ^ e : Nat) : ZMod r)).val = t.val * 2 ^ e := by
      have : t * ((2 ^ e : Nat) : ZMod r) = ((t.val * 2 ^ e : Nat) : ZMod r) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt small]
    rw [tv] at hs
    have ew : e < w := by omega
    have tb : t.val < 2 ^ (w - e) := by
      have : 2 ^ w = 2 ^ (w - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
      rw [this] at hs
      exact Nat.lt_of_mul_lt_mul_right hs
    clear hs tv top
    have il : digits (2 ^ w) init < 2 ^ (w * init.length) := by
      have := digits_lt (2 ^ w) init fun d hd => hl d (by simp [hd])
      rwa [← pow_mul] at this
    have kl : k = init.length + 1 := by rw [← len]; simp
    have : digits (2 ^ w) (init ++ [t]) = digits (2 ^ w) init + 2 ^ (w * init.length) * t.val := by
      rw [digits_append, ← pow_mul]; simp [digits]
    rw [this]
    have h3 : 2 ^ (w * init.length) * (t.val + 1) ≤ 2 ^ (w * init.length) * 2 ^ (w - e) :=
      Nat.mul_le_mul_left _ tb
    have h4 : 2 ^ (w * init.length) * 2 ^ (w - e) = 2 ^ n := by
      rw [← pow_add]; congr 1
      have : k * w = w * init.length + w := by rw [kl]; ring
      omega
    have h5 : 2 ^ (w * init.length) * (t.val + 1) =
      2 ^ (w * init.length) * t.val + 2 ^ (w * init.length) := by ring
    omega
  · have : k * w = n := by omega
    rwa [this] at lt

theorem isZero_sound {a m : ZMod r} (h : IsZero a m) : m = if a = 0 then 1 else 0 := by
  obtain ⟨x, h1, h2⟩ := h
  split
  next z => subst z; linear_combination -h1
  next nz => exact (mul_eq_zero.mp h2).resolve_left nz

theorem select_sound {b x y z : ZMod r} (h : Select b x y z) :
    (b = 0 ∨ b = 1) ∧ z = if b = 1 then x else y := by
  obtain ⟨hb, rfl⟩ := h
  refine ⟨boolean_iff.mp hb, ?_⟩
  rcases boolean_iff.mp hb with rfl | rfl
  · simp
  · simp

theorem different_sound {a b : ZMod r} (h : Different a b) : a ≠ b := by
  rintro rfl
  obtain ⟨i, h⟩ := h
  simp at h

end zkm_recursion_gnark.gnark
