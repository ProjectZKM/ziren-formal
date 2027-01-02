import Projects.Ziren.ZkmCoreMachine.Precompile.ShiftDigits
import Projects.Ziren.ZkmCoreMachine.Precompile.CurveRow

set_option autoImplicit false

/-! A checker for the rows of the two 256-bit shift chips, and its soundness.

Both chips have the columns of `U256ShiftCols`. The checker derives the equations of the Rust
`eval` on these columns from the extracted ones, with the certificates of
[RowCheck](RowCheck.lean). `shl_sound` and `shr_sound` state what an accepted check proves: the
written word is the shifted word, also for an amount of 256 or more. -/

namespace ZirenDet.Bridge.Precompile.Rows
open ZirenDet Finset Shift

noncomputable section

/-! ### Columns and equations -/

/-- The column of byte `k` of eight words that begin at column `b` and are `s` columns apart. -/
def byteCol (b s k : ℕ) : ℕ := b + s * (k / 4) + k % 4

/-- The words of a slot in these columns. -/
def slotOf (ρ : ℕ → F) (b s : ℕ) : List (List F) :=
  words fun i j => ρ (b + s * i.val + j.val)

abbrev xCol (k : ℕ) : ℕ := byteCol 10 9 k
abbrev yCol (k : ℕ) : ℕ := byteCol 82 9 k
abbrev zCol (k : ℕ) : ℕ := byteCol 260 4 k

/-- The sum of `n` expressions. -/
def sumN (g : ℕ → E) : ℕ → E
  | 0 => .zero
  | n + 1 => .add (sumN g n) (g n)

theorem sumN_ev (ρ : ℕ → F) (g : ℕ → E) : ∀ n, (sumN g n).ev ρ = ∑ k ∈ range n, (g k).ev ρ
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, ← sumN_ev ρ g n]; rfl

/-- The sum of the bytes 1 to 31 of the amount. -/
def highSum : E := sumN (fun k => .v (yCol (k + 1))) 31

/-- The flag of a small amount is one minus the sum times its inverse. -/
def smallE : E := .sub (.v 154) (.sub .one (.mul highSum (.v 155)))

def highE : E := .mul highSum (.v 154)

def byteSumE : E := .sub (sumN (fun j => .v (156 + j)) 32) (.v 154)

def bitSumE : E := .sub (sumN (fun r => .v (188 + r)) 8) .one

def amountE : E := .sub (.mul (.v (yCol 0)) (.v 154))
  (.add (sumN (fun j => .mul (.v (156 + j)) (.c (8 * j))) 32)
    (.mul (sumN (fun r => .mul (.v (188 + r)) (.c r)) 8) (.v 154)))

/-- Byte `k` of `x` times `2^(t r)` has the low part `196 + k` and the high part `228 + k`. -/
def splitE (t : ℕ → ℕ) (k : ℕ) : E :=
  .sub (.mul (.v (xCol k)) (sumN (fun r => .mul (.v (188 + r)) (.c (2 ^ t r))) 8))
    (.add (.v (196 + k)) (.mul (.v (228 + k)) (.c 256)))

/-- A byte of `x` shifted left by less than eight bits. -/
def leftByte : ℕ → E
  | 0 => .v 196
  | m + 1 => .add (.v (196 + (m + 1))) (.v (228 + m))

/-- One term of a byte of the result of a left shift. -/
def leftTerm (k j : ℕ) : E :=
  bif Nat.ble j k then .mul (.v (156 + j)) (leftByte (k - j)) else .zero

def leftE (k : ℕ) : E := .sub (.v (zCol k)) (sumN (leftTerm k) 32)

/-- A byte of `x` shifted right by less than eight bits. The bytes from 32 on are the fill. -/
def rightByte (m : ℕ) : E :=
  bif Nat.blt m 31 then .add (.v (228 + m)) (.v (196 + (m + 1)))
  else bif Nat.beq m 31 then .add (.v 259) (.v 294)
  else .mul (.v 293) (.c 255)

def rightE (k : ℕ) : E := .sub (.v (zCol k))
  (.add (sumN (fun j => .mul (.v (156 + j)) (rightByte (j + k))) 32)
    (.mul (.sub .one (.v 154)) (.mul (.v 293) (.c 255))))

/-- The low part of the fill byte. -/
def fillE : E := .sub (.v 294)
  (.mul (sumN (fun r => .mul (.v (188 + r)) (.c (256 - 2 ^ (8 - r)))) 8) (.v 293))

/-- The equations that add up to each equation above, and the places of the range checks. -/
structure ShiftCert where
  small : Cert
  high : Cert
  byteSum : Cert
  bitSum : Cert
  amount : Cert
  byteBits : List Cert
  bitBits : List Cert
  splits : List Cert
  results : List Cert
  ranges : List (ℕ × ℕ)

def bitE (n : ℕ) : E := .mul (.v n) (.sub (.v n) .one)

/-- The place bounds the product of two columns. -/
def rangeOk (cs : List (List C)) (place : ℕ × ℕ) (a b n : ℕ) : Bool :=
  match at' cs place.1 place.2 with
  | .le (.mul (.v a') (.v b')) n' => Nat.beq a a' && (Nat.beq b b' && Nat.blt n' n)
  | _ => false

/-- The checks that both directions share. -/
def shiftOk (cs : List (List C)) (m8 : ℕ) (t : ℕ → ℕ) (c : ShiftCert) : Bool :=
  derive cs smallE c.small && (derive cs highE c.high && (derive cs byteSumE c.byteSum &&
  (derive cs bitSumE c.bitSum && (derive cs amountE c.amount &&
  (((List.range 32).all fun j => derive cs (bitE (156 + j)) (c.byteBits.getD j [])) &&
  (((List.range 8).all fun r => derive cs (bitE (188 + r)) (c.bitBits.getD r [])) &&
  (((List.range 32).all fun k => derive cs (splitE t k) (c.splits.getD k [])) &&
  (((List.range 32).all fun k => (List.range 8).all fun r =>
    rangeOk cs (c.ranges.getD (8 * k + r) (0, 0)) (228 + k) (188 + r) (2 ^ t r)) &&
  ((List.range 32).all fun k => m8.testBit (xCol k) && (m8.testBit (yCol k) &&
    m8.testBit (196 + k)))))))))))

/-! ### One-hot flags -/

private theorem bit_of {ρ : ℕ → F} {n : ℕ} (h : (bitE n).ev ρ = 0) : ρ n = 0 ∨ ρ n = 1 := by
  rcases mul_eq_zero.mp (show ρ n * (ρ n - 1) = 0 from h) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

private theorem sum_vals {g : ℕ → F} {n : ℕ} (hn : n < KB) (hb : ∀ i < n, g i = 0 ∨ g i = 1)
    {s : ℕ} (hs : s < KB) (h : ∑ i ∈ range n, g i = ((s : ℕ) : F)) :
    ∑ i ∈ range n, (g i).val = s := by
  have small : ∀ i ∈ range n, (g i).val ≤ 1 := fun i hi => by
    rcases hb i (mem_range.mp hi) with h | h <;> rw [h] <;> decide
  have bound := sum_le_sum small
  rw [sum_const, card_range, smul_eq_mul, mul_one] at bound
  refine nat_of_field (by omega) hs ?_
  rw [Nat.cast_sum, ← h]
  exact sum_congr rfl fun i _ => ZMod.natCast_zmod_val _

/-- Bits that sum to one have a single one. -/
private theorem onehot {g : ℕ → F} {n : ℕ} (hn : n < KB) (hb : ∀ i < n, g i = 0 ∨ g i = 1)
    (h : ∑ i ∈ range n, g i = 1) : ∃ q < n, ∀ i < n, g i = if i = q then 1 else 0 := by
  have total := sum_vals (s := 1) hn hb (by decide) (by rw [h, Nat.cast_one])
  obtain ⟨q, hq, one⟩ : ∃ q ∈ range n, (g q).val ≠ 0 := by
    by_contra none
    push Not at none
    rw [sum_eq_zero none] at total
    omega
  refine ⟨q, mem_range.mp hq, fun i hi => ?_⟩
  split_ifs with e
  · subst e
    rcases hb i hi with h | h
    · rw [h, ZMod.val_zero] at one
      exact absurd rfl one
    · exact h
  · have rest := add_sum_erase (range n) (fun i => (g i).val) hq
    have part := single_le_sum (f := fun i => (g i).val) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨e, mem_range.mpr hi⟩)
    exact (ZMod.val_eq_zero _).mp (by omega)

private theorem nohot {g : ℕ → F} {n : ℕ} (hn : n < KB) (hb : ∀ i < n, g i = 0 ∨ g i = 1)
    (h : ∑ i ∈ range n, g i = 0) : ∀ i < n, g i = 0 := by
  have total := sum_vals (s := 0) hn hb (by decide) (by rw [h, Nat.cast_zero])
  intro i hi
  exact (ZMod.val_eq_zero _).mp (sum_eq_zero_iff.mp total i (mem_range.mpr hi))

private theorem pick {g c : ℕ → F} {n q : ℕ} (hq : q < n)
    (h : ∀ i < n, g i = if i = q then 1 else 0) : ∑ i ∈ range n, g i * c i = c q := by
  rw [sum_eq_single_of_mem q (mem_range.mpr hq), h q hq, ite_eq_left rfl, one_mul]
  intro i hi ne
  rw [h i (mem_range.mp hi), ite_eq_right ne, zero_mul]

private theorem none {g c : ℕ → F} {n : ℕ} (h : ∀ i < n, g i = 0) :
    ∑ i ∈ range n, g i * c i = 0 :=
  sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), zero_mul]

/-! ### The facts of a row -/

/-- The value of a column. -/
abbrev at8 (ρ : ℕ → F) (n : ℕ) : ℕ := (ρ n).val

/-- What both directions use: one bit amount `r` with the split of every byte, and one byte
amount `q` unless the amount is 256 or more. -/
structure ShiftFacts (ρ : ℕ → F) (t : ℕ → ℕ) (r : ℕ) : Prop where
  bit : r < 8
  flag : ∀ i < 8, ρ (188 + i) = if i = r then 1 else 0
  xByte : ∀ k < 32, at8 ρ (xCol k) ≤ 255
  yByte : ∀ k < 32, at8 ρ (yCol k) ≤ 255
  low : ∀ k < 32, at8 ρ (196 + k) ≤ 255
  high : ∀ k < 32, at8 ρ (228 + k) < 2 ^ t r
  split : ∀ k < 32, at8 ρ (xCol k) * 2 ^ t r = at8 ρ (196 + k) + 256 * at8 ρ (228 + k)
  amount : (ρ 154 = 1 ∧ (∃ q < 32, (∀ j < 32, ρ (156 + j) = if j = q then 1 else 0) ∧
      at8 ρ (yCol 0) = 8 * q + r) ∧ ∀ k < 31, at8 ρ (yCol (k + 1)) = 0) ∨
    (ρ 154 = 0 ∧ (∀ j < 32, ρ (156 + j) = 0) ∧ ∃ k < 31, at8 ρ (yCol (k + 1)) ≠ 0)

theorem shift_facts {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} {t : ℕ → ℕ} {c : ShiftCert}
    (h : Sat ρ cs) (h8 : Marked ρ m8 255) (ht : ∀ r < 8, t r ≤ 8)
    (ok : shiftOk cs m8 t c = true) : ∃ r, ShiftFacts ρ t r := by
  simp only [shiftOk, Bool.and_eq_true_iff, List.all_eq_true, List.mem_range] at ok
  obtain ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10⟩ := ok
  have byteBits : ∀ j < 32, ρ (156 + j) = 0 ∨ ρ (156 + j) = 1 := fun j hj =>
    bit_of (derive_sound h (ok6 j hj))
  have bitBits : ∀ r < 8, ρ (188 + r) = 0 ∨ ρ (188 + r) = 1 := fun r hr =>
    bit_of (derive_sound h (ok7 r hr))
  have e3 := derive_sound h ok3
  have e4 := derive_sound h ok4
  simp only [byteSumE, bitSumE, E.ev, sumN_ev, sub_eq_zero] at e3 e4
  obtain ⟨r, hr, flag⟩ := onehot (g := fun r => ρ (188 + r)) (by decide) bitBits e4
  have high : ∀ k < 32, at8 ρ (228 + k) < 2 ^ t r := by
    intro k hk
    have hp := h (c.ranges.getD (8 * k + r) (0, 0)).1 (c.ranges.getD (8 * k + r) (0, 0)).2
    have hc := ok9 k hk r hr
    unfold rangeOk at hc
    split at hc
    · rename_i a b n eq
      simp only [Bool.and_eq_true_iff] at hc
      have ha := Nat.eq_of_beq_eq_true hc.1
      have hb := Nat.eq_of_beq_eq_true hc.2.1
      have hn : n < 2 ^ t r := by simpa using hc.2.2
      subst ha hb
      rw [eq] at hp
      have hp : (ρ (228 + k) * ρ (188 + r)).val ≤ n := hp
      have one := flag r hr
      simp only [ite_true] at one
      rw [one, mul_one] at hp
      exact lt_of_le_of_lt hp hn
    · cases hc
  have small2 : 2 ^ t r ≤ 256 := (Nat.pow_le_pow_right (by decide) (ht r hr)).trans (by decide)
  have xByte : ∀ k < 32, at8 ρ (xCol k) ≤ 255 := fun k hk => h8 _ (ok10 k hk).1
  have yByte : ∀ k < 32, at8 ρ (yCol k) ≤ 255 := fun k hk => h8 _ (ok10 k hk).2.1
  have low : ∀ k < 32, at8 ρ (196 + k) ≤ 255 := fun k hk => h8 _ (ok10 k hk).2.2
  refine ⟨r, hr, flag, xByte, yByte, low, high, ?_, ?_⟩
  · intro k hk
    have e := derive_sound h (ok8 k hk)
    simp only [splitE, E.ev, sumN_ev] at e
    rw [pick (c := fun r => (((2 ^ t r : ℕ)) : F)) hr flag] at e
    have b1 := xByte k hk
    have b2 := low k hk
    have b3 := high k hk
    have b4 := Nat.mul_le_mul b1 small2
    refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    push_cast at e
    linear_combination e
  · have e1 := derive_sound h ok1
    have e2 := derive_sound h ok2
    have e5 := derive_sound h ok5
    simp only [smallE, highE, amountE, highSum, E.ev, sumN_ev] at e1 e2 e5
    have cast : ((∑ k ∈ range 31, at8 ρ (yCol (k + 1)) : ℕ) : F) =
        ∑ k ∈ range 31, ρ (yCol (k + 1)) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun k _ => ZMod.natCast_zmod_val _
    have bound : ∑ k ∈ range 31, at8 ρ (yCol (k + 1)) ≤ 31 * 255 := by
      have := sum_le_sum (s := range 31) (g := fun _ => 255) fun k hk =>
        yByte (k + 1) (by have := mem_range.mp hk; omega)
      simpa using this
    rcases mul_eq_zero.mp e2 with zero | zero
    · rw [zero, zero_mul, sub_zero] at e1
      have one := sub_eq_zero.mp e1
      left
      refine ⟨one, ?_, ?_⟩
      · rw [one] at e3 e5
        obtain ⟨q, hq, hot⟩ := onehot (g := fun j => ρ (156 + j)) (by decide) byteBits e3
        refine ⟨q, hq, hot, ?_⟩
        rw [pick (c := fun j => (((8 * j : ℕ)) : F)) hq hot,
          pick (c := fun r => ((r : ℕ) : F)) hr flag] at e5
        have b := yByte 0 (by omega)
        refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
        rw [ZMod.natCast_zmod_val]
        push_cast at e5 ⊢
        linear_combination e5
      · rw [zero] at cast
        have total := nat_of_field (a := ∑ k ∈ range 31, at8 ρ (yCol (k + 1))) (b := 0)
          (by unfold KB; omega) (by decide)
          (by rw [cast, Nat.cast_zero])
        exact fun k hk => sum_eq_zero_iff.mp total k (mem_range.mpr hk)
    · right
      rw [zero] at e1 e3
      refine ⟨zero, nohot (g := fun j => ρ (156 + j)) (by decide) byteBits e3, ?_⟩
      by_contra all
      push Not at all
      have : ∑ k ∈ range 31, ρ (yCol (k + 1)) = 0 := by
        rw [← cast, sum_eq_zero fun k hk => all k (mem_range.mp hk), Nat.cast_zero]
      rw [this] at e1
      simp at e1

/-! ### Values of slots -/

theorem slotOf_bytes {ρ : ℕ → F} {b s : ℕ} (h : ∀ k < 32, at8 ρ (byteCol b s k) ≤ 255) :
    Bytes fun i j => ρ (b + s * i.val + j.val) := by
  intro i j
  have := h (4 * i.val + j.val) (by omega)
  unfold byteCol at this
  rwa [show (4 * i.val + j.val) / 4 = i.val by omega,
    show (4 * i.val + j.val) % 4 = j.val by omega] at this

theorem slotOf_toNat {ρ : ℕ → F} {b s : ℕ} (h : ∀ k < 32, at8 ρ (byteCol b s k) ≤ 255) :
    (slot (slotOf ρ b s)).toNat = digits (fun k => at8 ρ (byteCol b s k)) 32 := by
  unfold slotOf
  rw [slot_toNat (slotOf_bytes h)]
  simp only [value, wordVal, digits, sum_range_succ, sum_range_zero, byteCol, at8]
  norm_num
  ring

/-- The amount as a number. -/
theorem ShiftFacts.count {ρ : ℕ → F} {t : ℕ → ℕ} {r : ℕ} (f : ShiftFacts ρ t r) :
    (∃ q < 32, (∀ j < 32, ρ (156 + j) = if j = q then 1 else 0) ∧ ρ 154 = 1 ∧
      (slot (slotOf ρ 82 9)).toNat = 8 * q + r) ∨
    ((∀ j < 32, ρ (156 + j) = 0) ∧ ρ 154 = 0 ∧ 256 ≤ (slot (slotOf ρ 82 9)).toNat) := by
  rw [slotOf_toNat f.yByte]
  rcases f.amount with ⟨one, ⟨q, hq, hot, e⟩, rest⟩ | ⟨zero, hot, k, hk, ne⟩
  · refine Or.inl ⟨q, hq, hot, one, ?_⟩
    rw [digits_head (n := 31) rest]
    exact e
  · refine Or.inr ⟨hot, zero, ?_⟩
    have part := digits_ge (b := fun k => at8 ρ (yCol k)) (show k + 1 < 32 by omega)
    have pos := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr ne)
      (Nat.pow_le_pow_right (show 0 < 256 by decide) (show 1 ≤ k + 1 by omega))
    simp only [one_mul, pow_one] at pos
    exact pos.trans part

private theorem val_sum {a b : F} (h : a.val + b.val ≤ 255) : (a + b).val = a.val + b.val :=
  ZMod.val_add_of_lt (by unfold KB; omega)

/-! ### Left -/

def leftOk (cs : List (List C)) (m8 : ℕ) (c : ShiftCert) : Bool :=
  shiftOk cs m8 id c && (List.range 32).all fun k => derive cs (leftE k) (c.results.getD k [])

/-- An accepted left shift writes `x` times two to the amount, modulo `2^256`. -/
theorem shl_sound {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} {c : ShiftCert} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) (ok : leftOk cs m8 c = true) :
    Encodes256 (slotOf ρ 260 4)
      (slot (slotOf ρ 10 9) <<< (slot (slotOf ρ 82 9)).toNat) := by
  simp only [leftOk, Bool.and_eq_true_iff, List.all_eq_true, List.mem_range] at ok
  obtain ⟨r, f⟩ := shift_facts h h8 (fun r hr => by simp only [id]; omega) ok.1
  have split := f.split
  have high := f.high
  simp only [id] at split high
  let lo := fun k => at8 ρ (196 + k)
  let hi := fun k => at8 ρ (228 + k)
  have room : ∀ m < 32, lo m + carry hi m ≤ 255 := by
    intro m hm
    refine byte_room (r := r) (by have := f.bit; omega) (split m hm) (f.low m hm) ?_
    cases m with
    | zero => exact Nat.two_pow_pos r
    | succ m => exact high m (by omega)
  have byte : ∀ m < 32, ((leftByte m).ev ρ).val = lo m + carry hi m := by
    intro m hm
    have := room m hm
    cases m with
    | zero => rfl
    | succ m => exact val_sum this
  have result : ∀ k < 32, ρ (zCol k) =
      ∑ j ∈ range 32, ρ (156 + j) * (if j ≤ k then (leftByte (k - j)).ev ρ else 0) := by
    intro k hk
    have e := derive_sound h (ok.2 k hk)
    simp only [leftE, E.ev, sumN_ev, sub_eq_zero] at e
    rw [e]
    refine sum_congr rfl fun j _ => ?_
    unfold leftTerm
    by_cases hj : j ≤ k
    · rw [Nat.ble_eq_true_of_le hj, ite_eq_left hj]
      rfl
    · rw [ite_eq_right hj, mul_zero, show Nat.ble j k = false from
        Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.ble_eq]; exact hj)]
      rfl
  rcases f.count with ⟨q, hq, hot, -, count⟩ | ⟨hot, -, count⟩
  · have moved : ∀ k < 32, at8 ρ (zCol k) =
        if q ≤ k then lo (k - q) + carry hi (k - q) else 0 := by
      intro k hk
      simp only [at8]
      rw [result k hk, pick hq hot]
      split_ifs
      · exact byte (k - q) (by omega)
      · exact ZMod.val_zero
    have bytes : ∀ k < 32, at8 ρ (zCol k) ≤ 255 := by
      intro k hk
      rw [moved k hk]
      split_ifs
      · exact room (k - q) (by omega)
      · omega
    refine ⟨byteWords (slotOf_bytes bytes), BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_shiftLeft, slotOf_toNat bytes, slotOf_toNat f.xByte, count, Nat.shiftLeft_eq]
    obtain ⟨m, hm⟩ : ∃ m, 32 = q + m := ⟨32 - q, by omega⟩
    have bound := digits_lt bytes
    obtain ⟨c, e⟩ := left_digits (x := fun k => at8 ρ (xCol k)) (lo := lo) (hi := hi)
      (z := fun k => at8 ρ (zCol k)) (t := 2 ^ r) (q := q) (m := m)
      (fun k hk => split k (by omega)) (fun k hk => moved k (by omega))
    rw [← hm] at e
    rw [show 2 ^ (8 * q + r) = 2 ^ r * 256 ^ q by rw [pow_add, pow_mul]; norm_num [mul_comm], ← e,
      show (2 : ℕ) ^ 256 = 256 ^ 32 by norm_num, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt bound]
  · have zero : ∀ k < 32, at8 ρ (zCol k) = 0 := by
      intro k hk
      simp only [at8]
      rw [result k hk, none hot, ZMod.val_zero]
    have bytes : ∀ k < 32, at8 ρ (zCol k) ≤ 255 := fun k hk => by rw [zero k hk]; omega
    refine ⟨byteWords (slotOf_bytes bytes), BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_shiftLeft, slotOf_toNat bytes, digits_zero zero, Nat.shiftLeft_eq]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le count
    rw [hn, pow_add, ← mul_assoc, mul_right_comm, Nat.mul_mod_left]

/-! ### Right -/

def rightOk (cs : List (List C)) (m8 : ℕ) (c : ShiftCert) (fill : Cert) : Bool :=
  shiftOk cs m8 (fun r => 8 - r) c && (derive cs fillE fill &&
    (List.range 32).all fun k => derive cs (rightE k) (c.results.getD k []))

/-- An accepted right shift writes the quotient of `x - 2^256 f` by two to the amount, modulo
`2^256`, where `f` is the bit of the fill column. -/
theorem shr_value {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} {c : ShiftCert} {d : Cert}
    (h : Sat ρ cs) (h8 : Marked ρ m8 255) (ok : rightOk cs m8 c d = true)
    (hf : ρ 293 = 0 ∨ ρ 293 = 1) :
    ByteWords (slotOf ρ 260 4) ∧ ((slot (slotOf ρ 260 4)).toNat : ℤ) =
      (((slot (slotOf ρ 10 9)).toNat : ℤ) - at8 ρ 293 * 2 ^ 256) /
        2 ^ (slot (slotOf ρ 82 9)).toNat + at8 ρ 293 * 2 ^ 256 := by
  simp only [rightOk, Bool.and_eq_true_iff, List.all_eq_true, List.mem_range] at ok
  obtain ⟨r, g⟩ := shift_facts h h8 (fun r _ => Nat.sub_le 8 r) ok.1
  obtain ⟨f, hf1, hfv⟩ : ∃ f ≤ 1, ρ 293 = ((f : ℕ) : F) := by
    rcases hf with h | h
    · exact ⟨0, by omega, by rw [h, Nat.cast_zero]⟩
    · exact ⟨1, le_rfl, by rw [h, Nat.cast_one]⟩
  have fv : at8 ρ 293 = f := by
    simp only [at8]
    rw [hfv, ZMod.val_natCast_of_lt (by unfold KB; omega)]
  have fillSmall : 255 * f < KB := by unfold KB; omega
  have hr := g.bit
  have unit : 2 ^ r * 2 ^ (8 - r) = 256 := by
    rw [← pow_add, show r + (8 - r) = 8 by omega]
    norm_num
  have tpos : 0 < 2 ^ (8 - r) := Nat.two_pow_pos _
  have tle : 2 ^ (8 - r) ≤ 256 := (Nat.pow_le_pow_right (by decide) (Nat.sub_le 8 r)).trans
    (by decide)
  have fillLow : at8 ρ 294 = f * (256 - 2 ^ (8 - r)) := by
    have e := derive_sound h ok.2.1
    simp only [fillE, E.ev, sumN_ev, sub_eq_zero] at e
    rw [pick (c := fun r => (((256 - 2 ^ (8 - r) : ℕ)) : F)) hr g.flag, hfv, ← Nat.cast_mul] at e
    have := Nat.mul_le_mul_left (256 - 2 ^ (8 - r)) hf1
    simp only [at8]
    rw [e, ZMod.val_natCast_of_lt (by unfold KB; omega), mul_comm]
  -- The digits of `x` with the fill bytes above them.
  let x := fun k => if k < 32 then at8 ρ (xCol k) else 255 * f
  let lo := fun k => if k < 32 then at8 ρ (196 + k) else f * (256 - 2 ^ (8 - r))
  let hi := fun k => if k < 32 then at8 ρ (228 + k) else f * (2 ^ (8 - r) - 1)
  have fillSplit : 255 * f * 2 ^ (8 - r) =
      f * (256 - 2 ^ (8 - r)) + 256 * (f * (2 ^ (8 - r) - 1)) := by
    generalize 2 ^ (8 - r) = t at tpos tle
    interval_cases f <;> omega
  have split : ∀ k, x k * 2 ^ (8 - r) = lo k + 256 * hi k := by
    intro k
    simp only [x, lo, hi]
    split_ifs with hk
    · exact g.split k hk
    · exact fillSplit
  have low : ∀ k, lo k ≤ 255 := by
    intro k
    simp only [lo]
    split_ifs with hk
    · exact g.low k hk
    · generalize 2 ^ (8 - r) = t at tpos
      interval_cases f <;> omega
  have high : ∀ k, hi k < 2 ^ (8 - r) := by
    intro k
    simp only [hi]
    split_ifs with hk
    · exact g.high k hk
    · generalize 2 ^ (8 - r) = t at tpos
      interval_cases f <;> omega
  have room : ∀ k, hi k + lo (k + 1) ≤ 255 := by
    intro k
    rw [Nat.add_comm]
    exact byte_room (Nat.sub_le 8 r) (split (k + 1)) (low (k + 1)) (high k)
  have byte : ∀ m, ((rightByte m).ev ρ).val = hi m + lo (m + 1) := by
    intro m
    have bound := room m
    unfold rightByte
    by_cases h1 : m < 31
    · have a : hi m = at8 ρ (228 + m) := ite_eq_left (by omega)
      have b : lo (m + 1) = at8 ρ (196 + (m + 1)) := ite_eq_left (by omega)
      rw [a, b] at bound ⊢
      rw [show Nat.blt m 31 = true by simpa using h1]
      exact val_sum bound
    · rw [show Nat.blt m 31 = false from
        Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.blt_eq]; exact h1)]
      have b : lo (m + 1) = at8 ρ 294 := by
        rw [fillLow]
        exact ite_eq_right (by omega)
      by_cases h2 : m = 31
      · subst h2
        have a : hi 31 = at8 ρ 259 := ite_eq_left (by omega)
        rw [a, b] at bound ⊢
        exact val_sum bound
      · rw [show Nat.beq m 31 = false from
          Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.beq_eq]; exact h2)]
        have a : hi m = f * (2 ^ (8 - r) - 1) := ite_eq_right (by omega)
        rw [a, b, fillLow]
        change (ρ 293 * ((255 : ℕ) : F)).val = _
        rw [hfv, ← Nat.cast_mul, Nat.mul_comm, ZMod.val_natCast_of_lt fillSmall]
        generalize 2 ^ (8 - r) = t at tpos tle
        interval_cases f <;> omega
  have result : ∀ k < 32, ρ (zCol k) =
      ∑ j ∈ range 32, ρ (156 + j) * (rightByte (j + k)).ev ρ +
        (1 - ρ 154) * (ρ 293 * ((255 : ℕ) : F)) := by
    intro k hk
    have e := derive_sound h (ok.2.2 k hk)
    simpa only [rightE, E.ev, sumN_ev, sub_eq_zero] using e
  have xval : digits x 32 = digits (fun k => at8 ρ (xCol k)) 32 :=
    digits_congr fun k hk => ite_eq_left hk
  rw [fv, slotOf_toNat g.xByte, ← xval]
  rcases g.count with ⟨q, hq, hot, one, count⟩ | ⟨hot, zero, count⟩
  · have moved : ∀ k < 32, at8 ρ (zCol k) = hi (q + k) + lo (q + k + 1) := by
      intro k hk
      simp only [at8]
      rw [result k hk, pick (c := fun j => (rightByte (j + k)).ev ρ) hq hot, one, sub_self,
        zero_mul, add_zero]
      exact byte (q + k)
    have bytes : ∀ k < 32, at8 ρ (zCol k) ≤ 255 := fun k hk => by
      rw [moved k hk]
      exact room (q + k)
    refine ⟨byteWords (slotOf_bytes bytes), ?_⟩
    have key := right_digits (x := x) (lo := lo) (hi := hi) (z := fun k => at8 ρ (zCol k))
      (q := q) (f := f) unit (fun k _ => split k) (fun k => ite_eq_right (by omega))
      (by
        have e : lo (q + 32) = f * (256 - 2 ^ (8 - r)) := ite_eq_right (by omega)
        rw [e, ← mul_add, Nat.sub_add_cancel tle])
      moved (fun k _ => room k) (low 0)
    rw [slotOf_toNat bytes, key, count, show 2 ^ r * 256 ^ q = 2 ^ (8 * q + r) by
      rw [pow_add, pow_mul]; norm_num [mul_comm]]
    push_cast
    rfl
  · have fills : ∀ k < 32, at8 ρ (zCol k) = 255 * f := by
      intro k hk
      simp only [at8]
      rw [result k hk, none hot, zero, zero_add, sub_zero, one_mul, hfv, ← Nat.cast_mul,
        ZMod.val_natCast_of_lt (by unfold KB; omega), mul_comm]
    have bytes : ∀ k < 32, at8 ρ (zCol k) ≤ 255 := fun k hk => by rw [fills k hk]; omega
    refine ⟨byteWords (slotOf_bytes bytes), ?_⟩
    have small : digits x 32 < 2 ^ 256 := by
      rw [xval]
      exact (digits_lt g.xByte).trans_eq (by norm_num)
    rw [right_all small hf1 count, slotOf_toNat bytes, digits_congr fills]
    have ones : ((digits (fun _ => 255 * f) 32 : ℕ) : ℤ) + f = f * 256 ^ 32 := by
      exact_mod_cast digits_fill f 32
    rw [show (2 : ℤ) ^ 256 = 256 ^ 32 by norm_num]
    linear_combination ones

/-- A right shift with the fill zero writes the quotient of `x` by two to the amount. -/
theorem shr_sound {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} {c : ShiftCert} {d : Cert}
    (h : Sat ρ cs) (h8 : Marked ρ m8 255) (ok : rightOk cs m8 c d = true) (hf : ρ 293 = 0) :
    Encodes256 (slotOf ρ 260 4)
      (slot (slotOf ρ 10 9) >>> (slot (slotOf ρ 82 9)).toNat) := by
  obtain ⟨bytes, e⟩ := shr_value h h8 ok (Or.inl hf)
  refine ⟨bytes, BitVec.eq_of_toNat_eq ?_⟩
  simp only [at8, hf, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero] at e
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact_mod_cast e

/-- The sign bit of `x` is column 292: byte 31 is `128 s + l` with `l` below 128. -/
def signOk (cs : List (List C)) (l : ℕ) (place : ℕ × ℕ) (bit split copy : Cert) : Bool :=
  derive cs (bitE 292) bit && (derive cs (.sub (.v (xCol 31))
    (.add (.mul (.v 292) (.c 128)) (.v l))) split && (derive cs (.sub (.v 293) (.v 292)) copy &&
    (match at' cs place.1 place.2 with
      | .le (.v n) k => Nat.beq n l && Nat.ble k 127
      | _ => false)))

/-- A right shift whose fill is the sign bit of `x` writes the arithmetic shift. -/
theorem sar_sound {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} {c : ShiftCert} {d : Cert}
    (h : Sat ρ cs) (h8 : Marked ρ m8 255) (ok : rightOk cs m8 c d = true) {l : ℕ}
    {place : ℕ × ℕ} {c1 c2 c3 : Cert} (sign : signOk cs l place c1 c2 c3 = true) :
    Encodes256 (slotOf ρ 260 4)
      ((slot (slotOf ρ 10 9)).sshiftRight (slot (slotOf ρ 82 9)).toNat) := by
  simp only [signOk, Bool.and_eq_true_iff] at sign
  obtain ⟨s1, s2, s3, s4⟩ := sign
  have same : ρ 293 = ρ 292 := sub_eq_zero.mp (derive_sound h s3)
  have bit := bit_of (derive_sound h s1)
  have low : (ρ l).val ≤ 127 := by
    have hp := h place.1 place.2
    split at s4
    · rename_i n k eq
      rw [Bool.and_eq_true_iff] at s4
      have hn := Nat.eq_of_beq_eq_true s4.1
      subst hn
      rw [eq] at hp
      exact le_trans hp (Nat.le_of_ble_eq_true s4.2)
    · cases s4
  have top := derive_sound h s2
  simp only [E.ev, sub_eq_zero] at top
  obtain ⟨bytes, e⟩ := shr_value h h8 ok (by rw [same]; exact bit)
  refine ⟨bytes, BitVec.eq_of_toInt_eq ?_⟩
  have msb : (slot (slotOf ρ 10 9)).toInt =
      ((slot (slotOf ρ 10 9)).toNat : ℤ) - at8 ρ 293 * 2 ^ 256 := by
    have all : digits (fun k => at8 ρ (xCol k)) 32 =
        digits (fun k => at8 ρ (xCol k)) 31 + at8 ρ (xCol 31) * 256 ^ 31 := digits_succ _ _
    obtain ⟨r, g⟩ := shift_facts h h8 (fun r _ => Nat.sub_le 8 r)
      (by simp only [rightOk, Bool.and_eq_true_iff] at ok; exact ok.1)
    have below := digits_lt (n := 31) fun k hk => g.xByte k (by omega)
    rw [BitVec.toInt_eq_toNat_cond, slotOf_toNat g.xByte, all]
    generalize digits (fun k => at8 ρ (xCol k)) 31 = y at below ⊢
    have value : at8 ρ (xCol 31) = at8 ρ 292 * 128 + at8 ρ l := by
      have hb : at8 ρ 292 ≤ 1 := by
        simp only [at8]
        rcases bit with h | h <;> rw [h] <;> decide
      have hl : at8 ρ l ≤ 127 := low
      refine nat_of_field (ZMod.val_lt _) (by unfold KB; omega) ?_
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simpa using top
    have hl : at8 ρ l ≤ 127 := low
    have unit : (256 : ℕ) ^ 31 * 256 = 2 ^ 256 := by norm_num
    have same' : at8 ρ 293 = at8 ρ 292 := by simp only [at8, same]
    rw [value, same']
    rcases bit with h | h
    · have zero : at8 ρ 292 = 0 := by simp only [at8]; rw [h, ZMod.val_zero]
      rw [zero]
      have := Nat.mul_le_mul_right (256 ^ 31) hl
      rw [ite_eq_left (by omega)]
      push_cast
      ring
    · have one : at8 ρ 292 = 1 := by simp only [at8]; rw [h]; decide
      rw [one]
      have := Nat.mul_le_mul_right (256 ^ 31) (show 128 ≤ 1 * 128 + at8 ρ l by omega)
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  rw [BitVec.toInt_sshiftRight, msb, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_bmod, e]
  have small := (slot (slotOf ρ 10 9)).toInt_lt
  have large := (slot (slotOf ρ 10 9)).le_toInt
  rw [msb] at small large
  generalize ((slot (slotOf ρ 10 9)).toNat : ℤ) - at8 ρ 293 * 2 ^ 256 = v at small large ⊢
  rw [Nat.cast_pow, Nat.cast_ofNat, show (at8 ρ 293 : ℤ) * 2 ^ 256 =
    ((2 ^ 256 : ℕ) : ℤ) * at8 ρ 293 by rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm],
    Int.add_mul_bmod_self_left]
  have pos : (0 : ℤ) < 2 ^ (slot (slotOf ρ 82 9)).toNat := by positivity
  have one : (1 : ℤ) ≤ 2 ^ (slot (slotOf ρ 82 9)).toNat := by exact_mod_cast Nat.one_le_two_pow
  have half : ((2 ^ 256 : ℕ) : ℤ) / 2 = 2 ^ (256 - 1) := by norm_num
  have half' : (((2 ^ 256 : ℕ) : ℤ) + 1) / 2 = 2 ^ (256 - 1) := by norm_num
  have big : (0 : ℤ) ≤ 2 ^ (256 - 1) := by positivity
  refine Int.bmod_eq_of_le ?_ ?_
  · rw [half]
    generalize (2 : ℤ) ^ (256 - 1) = b at small large big
    have := mul_le_mul_of_nonneg_left one big
    exact (Int.le_ediv_iff_mul_le pos).mpr (by linarith)
  · rw [half']
    generalize (2 : ℤ) ^ (256 - 1) = b at small large big
    have := mul_le_mul_of_nonneg_left one big
    exact Int.ediv_lt_of_lt_mul pos (by linarith)

end

end ZirenDet.Bridge.Precompile.Rows
