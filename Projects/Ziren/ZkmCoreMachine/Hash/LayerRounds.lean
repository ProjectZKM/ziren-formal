import Projects.Ziren.ZkmCoreMachine.Hash.Layers
import Projects.Ziren.ZkmCoreMachine.Hash.Sponge

/-! # The layer maps compute the rounds of Keccak-f

On tables of zeros and ones, with the flags one-hot at `i`, the three layers of round `t`
compute round `4 i + t` of `Keccak.round` in `Keccak.lean`, and the twelve layers compute
rounds `4 i` to `4 i + 3` (`above_rounds`). Bit `z` of lane `j` is at `64 j + z`, as in the
chip. `stateLimb_bits` and `limbState_bits` translate to the 16-bit limbs of `Layered`. -/
namespace Ziren.Hash.Layers
open Keccak (lanes lane)

/-! ## States of bits -/

/-- The number with bits `b 0` to `b (n - 1)`. -/
def bitsNat (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.bit (b 0) (bitsNat (fun i => b (i + 1)) n)

theorem testBit_bitsNat : ∀ (n : Nat) (b : Nat → Bool) (z : Nat),
    (bitsNat b n).testBit z = (decide (z < n) && b z)
  | 0, b, z => by simp [bitsNat]
  | n + 1, b, 0 => by simp [bitsNat]
  | n + 1, b, z + 1 => by
    simp only [bitsNat, Nat.testBit_bit_succ, testBit_bitsNat n]
    simp

theorem bitsNat_lt (n : Nat) (b : Nat → Bool) : bitsNat b n < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_bitsNat]; simp; omega

theorem bitsNat_sum : ∀ (n : Nat) (b : Nat → Bool),
    bitsNat b n = ∑ k ∈ Finset.range n, 2 ^ k * (b k).toNat
  | 0, b => by simp [bitsNat]
  | n + 1, b => by
    rw [bitsNat, Nat.bit_val, bitsNat_sum n, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem bitsNat_congr {b b' : Nat → Bool} {n : Nat} (h : ∀ i < n, b i = b' i) :
    bitsNat b n = bitsNat b' n :=
  Nat.eq_of_testBit_eq fun z => by
    rw [testBit_bitsNat, testBit_bitsNat]
    by_cases hz : z < n
    · simp [hz, h z hz]
    · simp [hz]

theorem bitsNat_add (m n : Nat) (b : Nat → Bool) :
    bitsNat b (m + n) = bitsNat b m + 2 ^ m * bitsNat (fun i => b (m + i)) n := by
  rw [bitsNat_sum, bitsNat_sum, bitsNat_sum, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The state whose bit `z` of lane `j` is `b (64 j + z)`. -/
def bitsState (b : Nat → Bool) : List Nat := lanes fun j => bitsNat (fun z => b (64 * j + z)) 64

theorem lane_bitsState (b : Nat → Bool) {j : Nat} (hj : j < 25) :
    lane (bitsState b) j = bitsNat (fun z => b (64 * j + z)) 64 := by
  rw [bitsState, lane_lanes _ _ hj, Nat.mod_eq_of_lt (bitsNat_lt _ _)]

theorem testBit_lane {b : Nat → Bool} {j z : Nat} (hj : j < 25) :
    (lane (bitsState b) j).testBit z = (decide (z < 64) && b (64 * j + z)) := by
  rw [lane_bitsState b hj, testBit_bitsNat]

theorem lane_bitsState_lt (b : Nat → Bool) (j : Nat) : lane (bitsState b) j < 2 ^ 64 := by
  by_cases hj : j < 25
  · rw [lane_bitsState b hj]; exact bitsNat_lt _ _
  · simp [lane, bitsState, lanes, List.getD, hj]

/-- A state given lane by lane through its bits. -/
theorem lanes_bits (f : Nat → Nat) (b : Nat → Bool)
    (h : ∀ j < 25, ∀ z < 64, (f j).testBit z = b (64 * j + z)) : lanes f = bitsState b := by
  refine lanes_congr fun j hj => ?_
  rw [Nat.mod_eq_of_lt (bitsNat_lt _ _)]
  refine Nat.eq_of_testBit_eq fun z => ?_
  rw [Nat.testBit_mod_two_pow, testBit_bitsNat]
  by_cases hz : z < 64
  · simp [hz, h j hj z hz]
  · simp [hz]

theorem bitsState_congr {b b' : Nat → Bool} (h : ∀ o < 1600, b o = b' o) :
    bitsState b = bitsState b' :=
  lanes_congr fun j hj => by
    rw [bitsNat_congr (b' := fun z => b' (64 * j + z)) fun z hz => h _ (by omega)]

theorem lane_map_range {f : Nat → Nat} {n x : Nat} (hx : x < n) :
    lane ((List.range n).map f) x = f x := by
  simp [lane, List.getD, hx]

/-! ## Bit operations on lanes -/

theorem testBit_rotl {x n z : Nat} (hx : x < 2 ^ 64) (hn : n < 64) (hz : z < 64) :
    (Keccak.rotl x n).testBit z = x.testBit ((z + 64 - n) % 64) := by
  have big : ∀ i, 64 ≤ i → x.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))
  simp only [Keccak.rotl, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : n ≤ z
  · rw [big (64 - n + z) (by omega), show (z + 64 - n) % 64 = z - n by omega]
    simp [hz, h]
  · rw [show (z + 64 - n) % 64 = 64 - n + z by omega]
    simp [hz, show ¬ n ≤ z by omega]

theorem testBit_not {a z : Nat} (ha : a < 2 ^ 64) (hz : z < 64) :
    (2 ^ 64 - 1 - a).testBit z = !a.testBit z := by
  rw [show 2 ^ 64 - 1 - a = 2 ^ 64 - (a + 1) by omega, Nat.testBit_two_pow_sub_succ ha]
  simp [hz]

/-! ## The round on bits -/

/-- Column parity `x`, bit `z`. -/
def parB (b : Nat → Bool) (x z : Nat) : Bool :=
  b (bit x 0 z) ^^ b (bit x 1 z) ^^ b (bit x 2 z) ^^ b (bit x 3 z) ^^ b (bit x 4 z)

/-- Theta. -/
def thetaB (b : Nat → Bool) (o : Nat) : Bool :=
  b o ^^ (parB b ((o / 64 % 5 + 4) % 5) (o % 64) ^^
    parB b ((o / 64 % 5 + 1) % 5) ((o % 64 + 63) % 64))

/-- Rho and pi. -/
def rhoPiB (b : Nat → Bool) (o : Nat) : Bool := b (piRhoSource o)

/-- The bit `d` lanes further in the row of lanes of bit `o`. -/
def idx (o d : Nat) : Nat := bit ((o / 64 % 5 + d) % 5) (o / 320) (o % 64)

/-- Chi. -/
def chiB (b : Nat → Bool) (o : Nat) : Bool := b o ^^ (!b (idx o 1) && b (idx o 2))

/-- Iota with the constant of round `r`. -/
def iotaB (r : Nat) (b : Nat → Bool) (o : Nat) : Bool :=
  b o ^^ (decide (o < 64) && (Keccak.RC.getD r 0).testBit o)

def roundB (r : Nat) (b : Nat → Bool) : Nat → Bool := iotaB r (chiB (rhoPiB (thetaB b)))

/-- Rounds `r` to `r + n - 1`. -/
def roundsB (r n : Nat) (b : Nat → Bool) : Nat → Bool :=
  (List.range' r n).foldl (fun c k => roundB k c) b

theorem bit_split {o : Nat} (ho : o < 1600) : bit (o / 64 % 5) (o / 320) (o % 64) = o := by
  simp only [bit]; omega

theorem offsets_rot : ∀ x < 5, ∀ y < 5, Keccak.offsets.getD (x + 5 * y) 0 = rot x y := by decide

theorem offsets_lt : ∀ j < 25, Keccak.offsets.getD j 0 < 64 := by decide

theorem theta_bits (b : Nat → Bool) : Keccak.theta (bitsState b) = bitsState (thetaB b) := by
  have par : ∀ x < 5, ∀ z < 64, (lane (bitsState b) x ^^^ lane (bitsState b) (x + 5) ^^^
      lane (bitsState b) (x + 10) ^^^ lane (bitsState b) (x + 15) ^^^
      lane (bitsState b) (x + 20)).testBit z = parB b x z := by
    intro x hx z hz
    simp only [Nat.testBit_xor, testBit_lane (show x < 25 by omega),
      testBit_lane (show x + 5 < 25 by omega), testBit_lane (show x + 10 < 25 by omega),
      testBit_lane (show x + 15 < 25 by omega), testBit_lane (show x + 20 < 25 by omega), parB,
      hz, decide_true, Bool.true_and]
    rw [show 64 * x + z = bit x 0 z by simp only [bit]; omega,
      show 64 * (x + 5) + z = bit x 1 z by simp only [bit]; omega,
      show 64 * (x + 10) + z = bit x 2 z by simp only [bit]; omega,
      show 64 * (x + 15) + z = bit x 3 z by simp only [bit]; omega,
      show 64 * (x + 20) + z = bit x 4 z by simp only [bit]; omega]
  have lt : ∀ x, lane (bitsState b) x ^^^ lane (bitsState b) (x + 5) ^^^
      lane (bitsState b) (x + 10) ^^^ lane (bitsState b) (x + 15) ^^^
      lane (bitsState b) (x + 20) < 2 ^ 64 := fun x =>
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
      (lane_bitsState_lt _ _) (lane_bitsState_lt _ _)) (lane_bitsState_lt _ _))
      (lane_bitsState_lt _ _)) (lane_bitsState_lt _ _)
  refine lanes_bits _ _ fun j hj z hz => ?_
  simp only [lane_map_range (show (j + 4) % 5 < 5 by omega),
    lane_map_range (show (j + 1) % 5 < 5 by omega)]
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_rotl (lt _) (by norm_num) hz, testBit_lane hj,
    par _ (by omega) _ hz, par _ (by omega) _ (by omega), thetaB,
    show (64 * j + z) / 64 = j by omega, show (64 * j + z) % 64 = z by omega,
    show (z + 64 - 1) % 64 = (z + 63) % 64 by omega, show (j + 4) % 5 = (j % 5 + 4) % 5 by omega,
    show (j + 1) % 5 = (j % 5 + 1) % 5 by omega]
  simp [hz, Bool.xor_assoc]

theorem rhoPi_bits (b : Nat → Bool) : Keccak.rhoPi (bitsState b) = bitsState (rhoPiB b) := by
  refine lanes_bits _ _ fun i hi z hz => ?_
  have hj : (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5) < 25 := by omega
  simp only
  rw [testBit_rotl (lane_bitsState_lt _ _) (offsets_lt _ hj) hz, testBit_lane hj,
    offsets_rot _ (by omega) _ (by omega)]
  simp only [rhoPiB, piRhoSource, show (64 * i + z) / 64 = i by omega,
    show (64 * i + z) % 64 = z by omega, show (64 * i + z) / 320 = i / 5 by omega,
    Nat.mod_lt _ (show 64 > 0 by norm_num), decide_true, Bool.true_and, bit]
  congr 1
  omega

theorem chi_bits (b : Nat → Bool) : Keccak.chi (bitsState b) = bitsState (chiB b) := by
  refine lanes_bits _ _ fun i hi z hz => ?_
  simp only
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_not (lane_bitsState_lt _ _) hz,
    testBit_lane hi, testBit_lane (show 5 * (i / 5) + (i + 1) % 5 < 25 by omega),
    testBit_lane (show 5 * (i / 5) + (i + 2) % 5 < 25 by omega)]
  simp only [chiB, idx, hz, decide_true, Bool.true_and, bit]
  rw [show 64 * (5 * ((64 * i + z) / 320) + ((64 * i + z) / 64 % 5 + 1) % 5) + (64 * i + z) % 64 =
      64 * (5 * (i / 5) + (i + 1) % 5) + z by omega,
    show 64 * (5 * ((64 * i + z) / 320) + ((64 * i + z) / 64 % 5 + 2) % 5) + (64 * i + z) % 64 =
      64 * (5 * (i / 5) + (i + 2) % 5) + z by omega]

theorem iota_bits (r : Nat) (b : Nat → Bool) :
    Keccak.iota r (bitsState b) = bitsState (iotaB r b) := by
  refine lanes_bits _ _ fun i hi z hz => ?_
  simp only [iotaB]
  split_ifs with h
  · subst h
    rw [Nat.testBit_xor, testBit_lane (by norm_num)]
    simp [hz]
  · rw [testBit_lane hi]
    simp [hz, show ¬ 64 * i + z < 64 by omega]

theorem round_bits (r : Nat) (b : Nat → Bool) :
    Keccak.round (bitsState b) r = bitsState (roundB r b) := by
  rw [Keccak.round, theta_bits, rhoPi_bits, chi_bits, iota_bits]; rfl

theorem rounds_bits (r n : Nat) (b : Nat → Bool) :
    Keccak.rounds r n (bitsState b) = bitsState (roundsB r n b) := by
  rw [Keccak.rounds, roundsB]
  induction List.range' r n generalizing b with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons]; rw [round_bits, ih]

theorem roundsB_succ (r n : Nat) (b : Nat → Bool) :
    roundsB r (n + 1) b = roundB (r + n) (roundsB r n b) := by
  simp [roundsB, List.range'_concat, List.foldl_append]

/-! ## Zeros and ones -/

section Field
variable {K : Type} [Field K]

def toF (b : Bool) : K := if b then 1 else 0

theorem xor_toF (a b : Bool) : xor (toF a : K) (toF b) = toF (a ^^ b) := by
  cases a <;> cases b <;> simp [xor, toF] <;> norm_num

theorem andNot_toF (a b : Bool) : (1 - (toF a : K)) * toF b = toF (!a && b) := by
  cases a <;> cases b <;> simp [toF]

theorem cast_toNat (b : Bool) : ((b.toNat : Nat) : K) = toF b := by cases b <;> simp [toF]

/-- The inputs of a chi or parity layer: the state bits `c` and the flags one-hot at `i`. -/
def enc1 (c : Nat → Bool) (i : Nat) : Nat → K :=
  fun o => if o < 1600 then toF (c o) else toF (decide (o - 1600 = i))

/-- The inputs of a theta layer: the state bits, the column parities `p` and the flags. -/
def enc2 (c p : Nat → Bool) (i : Nat) : Nat → K :=
  fun o => if o < 1600 then toF (c o) else if o < 1920 then toF (p (o - 1600))
    else toF (decide (o - 1920 = i))

/-- The column parities, parity `x` bit `z` at `64 x + z`. -/
def parV (c : Nat → Bool) (j : Nat) : Bool := parB c (j / 64) (j % 64)

theorem fold_filter (l : List Nat) (P : Nat → Bool) (f : Nat → K) (a : K) :
    (l.filter P).foldl (fun acc i => acc + f i) a = a + (l.map fun i => if P i then f i else 0).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    by_cases h : P j
    · simp [List.filter_cons, h, ih]; ring
    · simp [List.filter_cons, h, ih]

theorem rcBit_eq (t i z : Nat) : rcBit t i z = (Keccak.RC.getD (4 * i + t) 0).testBit z := by
  rw [rcBit, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have : RC = Keccak.RC := rfl
  rw [this]
  cases h : (Keccak.RC.getD (4 * i + t) 0 / 2 ^ z % 2 == 1) <;> simp_all

theorem iotaSum_enc1 (t z : Nat) (c : Nat → Bool) {i : Nat} (hi : i < 6) :
    iotaSum t z (enc1 c i : Nat → K) = toF (rcBit t i z) := by
  rw [iotaSum, fold_filter]
  simp only [enc1, show ∀ k, ¬ 1600 + k < 1600 from fun k => by omega, if_false,
    Nat.add_sub_cancel_left, zero_add]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  interval_cases i <;> cases rcBit t 0 z <;> cases rcBit t 1 z <;> cases rcBit t 2 z <;>
    cases rcBit t 3 z <;> cases rcBit t 4 z <;> cases rcBit t 5 z <;> simp [toF]

theorem parity_layer (t : Nat) (c : Nat → Bool) (i : Nat) {o : Nat} (ho : o < 1926) :
    layerOut (.parity t) (enc1 c i : Nat → K) o = enc2 c (parV c) i o := by
  simp only [layerOut, enc2]
  split_ifs with h1 h2
  · simp [enc1, h1]
  · have hx : (o - 1600) / 64 < 5 := by omega
    have e : ∀ y < 5, (enc1 c i : Nat → K) (bit ((o - 1600) / 64) y ((o - 1600) % 64)) =
        toF (c (bit ((o - 1600) / 64) y ((o - 1600) % 64))) := fun y hy => by
      simp [enc1, bit_lt hx hy (Nat.mod_lt _ (by norm_num))]
    simp only [List.range', List.foldl, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
      e 3 (by norm_num), e 4 (by norm_num), xor_toF, parV, parB]
  · simp [enc1, show ¬ o - 320 < 1600 by omega, show o - 320 - 1600 = o - 1920 by omega]

theorem theta_layer (t : Nat) (c : Nat → Bool) (i : Nat) {o : Nat} (ho : o < 1606) :
    layerOut (.theta t) (enc2 c (parV c) i : Nat → K) o = enc1 (thetaB c) i o := by
  simp only [layerOut, enc1]
  split_ifs with h1
  · have p : ∀ x < 5, ∀ z < 64, (enc2 c (parV c) i : Nat → K) (1600 + parity x z) =
        toF (parB c x z) := fun x hx z hz => by
      simp only [enc2, parity, show ¬ 1600 + (64 * x + z) < 1600 by omega,
        show 1600 + (64 * x + z) < 1920 by omega, if_false, if_true, parV]
      rw [show 1600 + (64 * x + z) - 1600 = 64 * x + z by omega,
        show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]
    rw [p _ (by omega) _ (Nat.mod_lt _ (by norm_num)), p _ (by omega) _ (by omega)]
    simp only [enc2, bit_split h1, h1, if_true, xor_toF, thetaB]
  · simp [enc2, show ¬ o + 320 < 1600 by omega, show ¬ o + 320 < 1920 by omega,
      show o + 320 - 1920 = o - 1600 by omega]

theorem chi_layer (t : Nat) (c : Nat → Bool) {i : Nat} (hi : i < 6) {o : Nat} (ho : o < 1606) :
    layerOut (.chi t) (enc1 c i : Nat → K) o =
      enc1 (iotaB (4 * i + t) (chiB (rhoPiB c))) i o := by
  simp only [layerOut]
  by_cases h1 : o < 1600
  · have e : ∀ k, (enc1 c i : Nat → K) (piRhoSource (bit (k % 5) (o / 320) (o % 64))) =
        toF (c (piRhoSource (bit (k % 5) (o / 320) (o % 64)))) := fun k => by
      have hp := piRhoSource_lt _ (bit_lt (Nat.mod_lt k (show 5 > 0 by norm_num))
        (show o / 320 < 5 by omega) (Nat.mod_lt o (show 64 > 0 by norm_num)))
      simp only [enc1]
      rw [if_pos hp]
    simp only [h1, ite_true, e, andNot_toF, xor_toF, iotaSum_enc1 _ _ _ hi]
    simp only [Nat.mod_mod, bit_split h1]
    simp only [enc1, h1, ite_true]
    split_ifs with h2
    · have h3 : o % 64 = o := by omega
      rw [rcBit_eq]
      simp [iotaB, chiB, rhoPiB, idx, show o < 64 by omega, h3]
    · simp [iotaB, chiB, rhoPiB, idx, show ¬ o < 64 by omega]
  · simp [h1, enc1]

/-- The three layers of round `t` compute round `4 i + t`. -/
theorem round_layers (t : Nat) (c : Nat → Bool) {i : Nat} (hi : i < 6) (u : Nat → K)
    (hu : ∀ o < 1606, u o = enc1 c i o) {o : Nat} (ho : o < 1606) :
    layerOut (.chi t) (layerOut (.theta t) (layerOut (.parity t) u)) o =
      enc1 (roundB (4 * i + t) c) i o := by
  have h1 : ∀ o < 1926, layerOut (.parity t) u o = enc2 c (parV c) i o := fun o ho => by
    rw [layerOut_congr (.parity t) (u' := enc1 c i) hu o ho, parity_layer t c i ho]
  have h2 : ∀ o < 1606, layerOut (.theta t) (layerOut (.parity t) u) o = enc1 (thetaB c) i o :=
    fun o ho => by rw [layerOut_congr (.theta t) h1 o ho, theta_layer t c i ho]
  rw [layerOut_congr (.chi t) h2 o ho, chi_layer t _ hi ho]
  rfl

/-- **The twelve layers compute four rounds.** From the state bits `c` and the flags one-hot
at `i`, the outputs of the layers of rounds `0` to `n - 1` of a row are the state after
rounds `4 i` to `4 i + n - 1`. -/
theorem above_rounds (c : Nat → Bool) {i : Nat} (hi : i < 6) (u : Nat → K)
    (hu : ∀ o < 1606, u o = enc1 c i o) :
    ∀ n ≤ 4, ∀ o < 1606, above (3 * n) u o = enc1 (roundsB (4 * i) n c) i o
  | 0, _, o, ho => by simpa [above, roundsB] using hu o ho
  | n + 1, hn, o, ho => by
    obtain ⟨hp, ht, hc⟩ := layers_round n (by omega)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, above, above, above, hp, ht, hc,
      round_layers n _ hi _ (above_rounds c hi u hu n (by omega)) ho, roundsB_succ]

end Field

/-! ## Limbs -/

theorem bitLimb_bits {K : Type} [Field K] (c : Nat → Bool) (a : Nat) :
    bitLimb (fun o => (toF (c o) : K)) a = ((bitsNat (fun z => c (a + z)) 16 : Nat) : K) := by
  rw [bitsNat_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, cast_toNat, bitLimb, Nat.add_zero]
  push_cast
  ring

/-- The limbs of a state of bits. -/
theorem stateLimb_bits (c : Nat → Bool) {j : Nat} (hj : j < 100) :
    stateLimb (bitsState c) j = bitLimb (fun o => (toF (c o) : Base)) (16 * j) := by
  rw [bitLimb_bits, stateLimb, lane_bitsState c (by omega)]
  congr 1
  refine Nat.eq_of_testBit_eq fun z => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_bitsNat, testBit_bitsNat]
  by_cases hz : z < 16
  · simp only [hz, decide_true, Bool.true_and, show z + 16 * (j % 4) < 64 by omega]
    congr 1
    omega
  · simp [hz]

/-- The state of the limbs of a row of bits. -/
theorem limbState_bits (m : Nat → Base) (c : Nat → Bool) (h : ∀ o < 1600, m o = toF (c o)) :
    limbState (fun k => bitLimb m (16 * k)) = bitsState c := by
  have limb : ∀ k < 100, (bitLimb m (16 * k)).val = bitsNat (fun z => c (16 * k + z)) 16 := by
    intro k hk
    have : bitLimb m (16 * k) = bitLimb (fun o => (toF (c o) : Base)) (16 * k) := by
      simp only [bitLimb]
      rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
        h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
        h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
        h _ (by omega)]
    rw [this, bitLimb_bits, val_cast ((bitsNat_lt _ _).trans (by norm_num))]
  have key : ∀ f : Nat → Bool, bitsNat f (16 + (16 + (16 + 16))) = bitsNat f 16 + 2 ^ 16 *
      (bitsNat (fun i => f (16 + i)) 16 + 2 ^ 16 * (bitsNat (fun i => f (16 + (16 + i))) 16 +
        2 ^ 16 * bitsNat (fun i => f (16 + (16 + (16 + i)))) 16)) := by
    intro f; rw [bitsNat_add, bitsNat_add, bitsNat_add]
  refine lanes_congr fun j hj => ?_
  rw [limb _ (by omega), limb _ (by omega), limb _ (by omega), limb _ (by omega),
    Nat.mod_eq_of_lt (bitsNat_lt _ _), (key _ : bitsNat (fun z => c (64 * j + z)) 64 = _)]
  have a0 : bitsNat (fun z => c (16 * (4 * j) + z)) 16 = bitsNat (fun z => c (64 * j + z)) 16 :=
    bitsNat_congr fun i _ => by congr 1; omega
  have a1 : bitsNat (fun z => c (16 * (4 * j + 1) + z)) 16 =
      bitsNat (fun i => c (64 * j + (16 + i))) 16 := bitsNat_congr fun i _ => by congr 1; omega
  have a2 : bitsNat (fun z => c (16 * (4 * j + 2) + z)) 16 =
      bitsNat (fun i => c (64 * j + (16 + (16 + i)))) 16 := bitsNat_congr fun i _ => by congr 1; omega
  have a3 : bitsNat (fun z => c (16 * (4 * j + 3) + z)) 16 =
      bitsNat (fun i => c (64 * j + (16 + (16 + (16 + i))))) 16 :=
    bitsNat_congr fun i _ => by congr 1; omega
  rw [a0, a1, a2, a3]
  have b0 := bitsNat_lt 16 (fun z => c (64 * j + z))
  have b1 := bitsNat_lt 16 (fun i => c (64 * j + (16 + i)))
  have b2 := bitsNat_lt 16 (fun i => c (64 * j + (16 + (16 + i))))
  have b3 := bitsNat_lt 16 (fun i => c (64 * j + (16 + (16 + (16 + i)))))
  generalize bitsNat (fun z => c (64 * j + z)) 16 = x0 at *
  generalize bitsNat (fun i => c (64 * j + (16 + i))) 16 = x1 at *
  generalize bitsNat (fun i => c (64 * j + (16 + (16 + i)))) 16 = x2 at *
  generalize bitsNat (fun i => c (64 * j + (16 + (16 + (16 + i))))) 16 = x3 at *
  norm_num at *
  rw [Nat.mod_eq_of_lt (by omega)]
  ring

end Ziren.Hash.Layers
