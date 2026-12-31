import Projects.BitVMNode.Circuits.Model
import Mathlib.Data.Nat.Size

/-! The target, proof-of-work, work and retarget functions of `header_chain.rs`
against the Bitcoin Core rules in `Consensus.lean`, with each deviation stated. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Target
open Sha256 Consensus Model

/-! ### Byte strings as integers -/

theorem foldl_be (l : Bytes) (acc : Nat) :
    l.foldl (fun a b => a * 256 + b) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons b r ih =>
    simp only [List.foldl_cons, List.length_cons, beNat]
    rw [ih, ih (0 * 256 + b)]
    ring

theorem beNat_cons (b : Nat) (r : Bytes) : beNat (b :: r) = b * 256 ^ r.length + beNat r := by
  simp only [beNat, List.foldl_cons]
  rw [foldl_be, foldl_be r 0]
  simp [beNat]

theorem beNat_snoc (l : Bytes) (b : Nat) : beNat (l ++ [b]) = beNat l * 256 + b := by
  simp [beNat, List.foldl_append]

theorem beNat_reverse (l : Bytes) : beNat l.reverse = leNat l := by
  induction l with
  | nil => rfl
  | cons b r ih => rw [List.reverse_cons, beNat_snoc, ih, leNat]; ring

theorem beNat_lt (l : Bytes) (h : ∀ b ∈ l, b < 256) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b r ih =>
    rw [beNat_cons, List.length_cons, pow_succ]
    have hb := h b (by simp)
    have hr := ih fun x hx => h x (by simp [hx])
    nlinarith

theorem beBytes_length (n t : Nat) : (beBytes n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

theorem beBytes_lt (n t : Nat) : ∀ b ∈ beBytes n t, b < 256 := by
  induction n generalizing t with
  | zero => simp [beBytes]
  | succ n ih =>
    intro b hb
    simp only [beBytes, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih _ b hb
    · exact Nat.mod_lt _ (by norm_num)

theorem beNat_beBytes (n t : Nat) : beNat (beBytes n t) = t % 256 ^ n := by
  induction n generalizing t with
  | zero => simp [beBytes, beNat, Nat.mod_one]
  | succ n ih =>
    rw [beBytes, beNat_snoc, ih, pow_succ, mul_comm (256 ^ n) 256, Nat.mod_mul]
    ring

/-- The comparison loop decides the order of the big-endian values. -/
theorem lexLe_iff (a b : Bytes) (hl : a.length = b.length) (ha : ∀ x ∈ a, x < 256)
    (hb : ∀ x ∈ b, x < 256) : lexLe a b = true ↔ beNat a ≤ beNat b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [lexLe, beNat]
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using hl
      have hx := beNat_lt xs fun z hz => ha z (by simp [hz])
      have hy := beNat_lt ys fun z hz => hb z (by simp [hz])
      rw [beNat_cons, beNat_cons, lexLe, hlen]
      rw [hlen] at hx
      have hp : 0 < 256 ^ ys.length := by positivity
      split
      · rename_i h
        simp only [true_iff]
        nlinarith [Nat.mul_le_mul_right (256 ^ ys.length) (Nat.succ_le_of_lt h)]
      · split
        · rename_i h
          simp only [Bool.false_eq_true, false_iff, not_le]
          nlinarith [Nat.mul_le_mul_right (256 ^ ys.length) (Nat.succ_le_of_lt h)]
        · have : x = y := by omega
          subst this
          rw [ih ys hlen (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))]
          omega

/-- `check_hash_valid` returns exactly when the hash, read as a little-endian
integer, is at most the target. Equality passes, as in `CheckProofOfWork`. -/
theorem checkHashValid_iff (hash : Bytes) (t : Nat) (hl : hash.length = 32)
    (hb : ∀ x ∈ hash, x < 256) (ht : t < 2 ^ 256) :
    checkHashValid hash (beBytes 32 t) = true ↔ leNat hash ≤ t := by
  unfold checkHashValid
  rw [lexLe_iff _ _ (by simp [hl, beBytes_length]) (by simpa using hb) (beBytes_lt 32 t),
    beNat_reverse, beNat_beBytes, Nat.mod_eq_of_lt (by norm_num; omega)]

/-! ### Targets -/

/-- The compact value without the 256-bit truncation. -/
def untruncated (bits : Nat) : Nat :=
  if size bits ≤ 3 then mantissa bits / 2 ^ (8 * (3 - size bits))
  else mantissa bits * 2 ^ (8 * (size bits - 3))

/-- Compact bits with a clear sign bit whose exact value is at most `bound`. -/
structure Canonical (bound bits : Nat) : Prop where
  sign : bits / 2 ^ 23 % 2 = 0
  le : untruncated bits ≤ bound

theorem target_eq_untruncated {bound bits : Nat} (c : Canonical bound bits)
    (hb : bound < 2 ^ 256) : target bits = untruncated bits := by
  unfold target untruncated
  split
  · rfl
  · rename_i h
    have := c.le
    rw [untruncated, if_neg h] at this
    exact Nat.mod_eq_of_lt (by omega)

/-- `bits_to_target` agrees with `SetCompact` when the sign bit is clear. With the
sign bit set it keeps bit 23 in the mantissa, where Bitcoin Core rejects the
block as negative. -/
theorem bitsToTarget_eq (bits : Nat) (h : bits / 2 ^ 23 % 2 = 0) :
    bitsToTarget bits = target bits := by
  have : bits % 2 ^ 24 = bits % 2 ^ 23 := by omega
  unfold bitsToTarget target size mantissa
  simp only [this]

/-- A sign-bit example: Bitcoin Core rejects these bits, `bits_to_target` gives a value. -/
theorem bitsToTarget_negative : Negative 0x04800001 ∧ bitsToTarget 0x04800001 = 0x80000100 := by
  unfold Negative mantissa; decide

theorem not_negative {bound bits : Nat} (c : Canonical bound bits) : ¬ Negative bits :=
  fun h => by have := c.sign; have := h.2; omega

theorem not_overflow {bound bits : Nat} (c : Canonical bound bits) (hb : bound < 2 ^ 256) :
    ¬ Overflow bits := by
  rintro ⟨hm, h⟩
  have hs : 32 < size bits := by omega
  have hle := c.le
  rw [untruncated, if_neg (by omega)] at hle
  have key : ∀ a b, 2 ^ a ≤ mantissa bits → b ≤ 8 * (size bits - 3) → a + b = 256 → False := by
    intro a b h1 h2 h3
    have : 2 ^ a * 2 ^ b ≤ mantissa bits * 2 ^ (8 * (size bits - 3)) :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
    rw [← pow_add, h3] at this
    omega
  rcases h with h | h | h
  · exact key 0 256 (Nat.pos_of_ne_zero hm) (by omega) rfl
  · exact key 8 248 (by norm_num; omega) (by omega) rfl
  · exact key 16 240 (by norm_num; omega) (by omega) rfl

/-- For canonical bits `CheckProofOfWork` is the comparison, except that it also
rejects a zero target. -/
theorem checkProofOfWork_iff {p : Params} {bound bits : Nat} (c : Canonical bound bits)
    (hb : bound ≤ p.powLimit) (hp : p.powLimit < 2 ^ 256) (hash : Nat) :
    CheckProofOfWork p hash bits ↔ target bits ≠ 0 ∧ hash ≤ target bits := by
  have h1 := not_negative c
  have h2 := not_overflow c (by omega)
  have h3 : target bits ≤ p.powLimit := by
    rw [target_eq_untruncated c (by omega)]; exact le_trans c.le hb
  unfold CheckProofOfWork
  tauto

/-! ### Work -/

theorem blockProof_eq (t : Nat) (h : t < 2 ^ 256) : blockProof t = 2 ^ 256 / (t + 1) := by
  unfold blockProof
  rw [← Nat.add_div_right _ (Nat.succ_pos t)]
  congr 1
  omega

/-- `calculate_work` is `GetBlockProof` unless `target + 1` divides `2^256`. -/
theorem calculateWork_eq (t : Nat) (h : t + 1 < 2 ^ 256) (hd : ¬ (t + 1) ∣ 2 ^ 256) :
    calculateWork t = blockProof t := by
  rw [blockProof_eq t (by omega), calculateWork, min_eq_left (by omega)]
  have := @Nat.succ_div (2 ^ 256 - 1) (t + 1)
  have e : 2 ^ 256 - 1 + 1 = 2 ^ 256 := by norm_num
  rw [e, if_neg hd] at this
  omega

/-- Even positive targets, which include every compact target of size above
three with a non-zero mantissa, get the Bitcoin Core work. -/
theorem calculateWork_even (t : Nat) (h : t + 1 < 2 ^ 256) (h0 : 0 < t) (he : t % 2 = 0) :
    calculateWork t = blockProof t := by
  refine calculateWork_eq t h fun hd => ?_
  have hc : Nat.Coprime (t + 1) (2 ^ 256) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega)))
  have := Nat.Coprime.eq_one_of_dvd hc hd
  omega

/-- The exception is real: for target `0x7f` the code counts one unit less. -/
theorem calculateWork_deviation :
    target 0x0300007f = 0x7f ∧ calculateWork 0x7f + 1 = blockProof 0x7f := by decide +kernel

/-- `MINIMUM_WORK_TESTNET` is the work of the maximum testnet target. -/
theorem minimumWorkTestnet_eq : minimumWorkTestnet = calculateWork (maxTarget .testnet4) := by
  decide +kernel

/-! ### `GetCompact` -/

theorem compact_cases (x : Nat) :
    let n := (Nat.size x + 7) / 8
    let c := if n ≤ 3 then x * 2 ^ (8 * (3 - n)) else x / 2 ^ (8 * (n - 3))
    c < 2 ^ 24 := by
  intro n c
  have hx : x < 2 ^ (8 * n) :=
    lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  show (if n ≤ 3 then x * 2 ^ (8 * (3 - n)) else x / 2 ^ (8 * (n - 3))) < 2 ^ 24
  split
  · rename_i h
    calc x * 2 ^ (8 * (3 - n)) < 2 ^ (8 * n) * 2 ^ (8 * (3 - n)) :=
          Nat.mul_lt_mul_of_pos_right hx (by positivity)
      _ = 2 ^ 24 := by rw [← pow_add]; congr 1; omega
  · rename_i h
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show 24 + 8 * (n - 3) = 8 * n from by omega]

/-- `GetCompact` never sets the sign bit and never rounds up. -/
theorem compact_canonical (x : Nat) : Canonical x (compact x) := by
  have hc := compact_cases x
  simp only at hc
  unfold compact
  simp only
  generalize hn : (Nat.size x + 7) / 8 = n at hc ⊢
  generalize hcd : (if n ≤ 3 then x * 2 ^ (8 * (3 - n)) else x / 2 ^ (8 * (n - 3))) = c at hc ⊢
  split
  · rename_i hbump
    have hs : size (c / 256 + (n + 1) * 2 ^ 24) = n + 1 := by unfold size; omega
    have hm : mantissa (c / 256 + (n + 1) * 2 ^ 24) = c / 256 := by unfold mantissa; omega
    refine ⟨by omega, ?_⟩
    rw [untruncated, hs, hm]
    by_cases h3 : n ≤ 3
    · rw [if_pos h3] at hcd
      subst hcd
      by_cases h2 : n ≤ 2
      · rw [if_pos (by omega)]
        have : x * 2 ^ (8 * (3 - n)) = x * 2 ^ (8 * (3 - (n + 1))) * 256 := by
          rw [show 8 * (3 - n) = 8 * (3 - (n + 1)) + 8 from by omega, pow_add]; ring
        rw [this, Nat.mul_div_cancel _ (by norm_num), Nat.mul_div_cancel _ (by positivity)]
      · have : n = 3 := by omega
        subst this
        rw [if_neg (by omega)]
        simpa using Nat.div_mul_le_self x 256
    · rw [if_neg h3] at hcd
      subst hcd
      rw [if_neg (by omega), Nat.div_div_eq_div_mul,
        show 8 * (n + 1 - 3) = 8 * (n - 3) + 8 from by omega, pow_add]
      exact Nat.div_mul_le_self x _
  · rename_i hbump
    have hlt : c < 2 ^ 23 := by omega
    have hs : size (c + n * 2 ^ 24) = n := by unfold size; omega
    have hm : mantissa (c + n * 2 ^ 24) = c := by unfold mantissa; omega
    refine ⟨by omega, ?_⟩
    rw [untruncated, hs, hm]
    by_cases h3 : n ≤ 3
    · rw [if_pos h3] at hcd
      subst hcd
      rw [if_pos h3, Nat.mul_div_cancel _ (by positivity)]
    · rw [if_neg h3] at hcd
      subst hcd
      rw [if_neg h3]
      exact Nat.div_mul_le_self x _

theorem Canonical.mono {a b bits : Nat} (c : Canonical a bits) (h : a ≤ b) : Canonical b bits :=
  ⟨c.sign, le_trans c.le h⟩

/-! ### Retarget -/

/-- rust-bitcoin's decoding agrees with `SetCompact` on canonical bits. -/
theorem fromCompact_eq {bound bits : Nat} (c : Canonical bound bits) (hb : bound < 2 ^ 256) :
    fromCompact bits = target bits := by
  have hs := c.sign
  have hm : bits % 2 ^ 24 = mantissa bits := by unfold mantissa; omega
  have hlt : mantissa bits < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  unfold fromCompact target
  simp only [hm]
  change (if 0x7FFFFF < (if size bits ≤ 3 then mantissa bits / 2 ^ (8 * (3 - size bits))
      else mantissa bits) then 0
    else (if size bits ≤ 3 then mantissa bits / 2 ^ (8 * (3 - size bits)) else mantissa bits) *
      2 ^ ((if size bits ≤ 3 then 0 else 8 * (size bits - 3)) % 256) % 2 ^ 256) = _
  by_cases h3 : size bits ≤ 3
  · simp only [if_pos h3]
    have : mantissa bits / 2 ^ (8 * (3 - size bits)) ≤ mantissa bits := Nat.div_le_self _ _
    rw [if_neg (by omega)]
    simp only [Nat.zero_mod, pow_zero, mul_one]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [if_neg h3]
    rw [if_neg (by omega)]
    by_cases h0 : mantissa bits = 0
    · simp [h0]
    · have hle := c.le
      rw [untruncated, if_neg h3] at hle
      have : 8 * (size bits - 3) < 256 := by
        by_contra hge
        have : 2 ^ 256 ≤ 2 ^ (8 * (size bits - 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 256 ≤ mantissa bits * 2 ^ (8 * (size bits - 3)) :=
          le_trans this (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0))
        omega
      rw [Nat.mod_eq_of_lt this]

/-- The retarget of `calculate_new_difficulty` equals `CalculateNextWorkRequired`
for canonical bits below the proof-of-work limit. This covers the clamp to a
quarter and to four times the period, a last timestamp before the first one,
and the cap at the limit. rust-bitcoin caps at `max_attainable`, which may be
below Bitcoin Core's limit. `flat` says the two caps have the same compact form. -/
theorem calculateNewDifficulty_eq (n : Network) (p : Params) (first last bits : Nat)
    (ht : p.timespan = timespan) (hp : p.powLimit * (timespan * 4) < 2 ^ 256)
    (ha : maxAttainable n ≤ p.powLimit)
    (flat : ∀ x, maxAttainable n ≤ x → x ≤ p.powLimit → compact x = compact (maxAttainable n))
    (c : Canonical p.powLimit bits) :
    calculateNewDifficulty n first last bits = nextWork p bits first last := by
  have hts : timespan = 1209600 := rfl
  have hp' : p.powLimit < 2 ^ 256 := by rw [hts] at hp; omega
  have hfrom := fromCompact_eq c (by omega)
  have hT : target bits ≤ p.powLimit := by
    rw [target_eq_untruncated c (by omega)]; exact c.le
  unfold calculateNewDifficulty nextWork
  simp only [hfrom, ht]
  have hact : (max ((timespan / 4 : Nat) : Int)
      (min ((timespan * 4 : Nat) : Int) ((last : Int) - first))).toNat =
      max (timespan / 4) (min (timespan * 4) (last - first)) := by
    unfold timespan; omega
  rw [hact]
  generalize hA : max (timespan / 4) (min (timespan * 4) (last - first)) = a
  have ha1 : a ≤ timespan * 4 := by rw [← hA]; unfold timespan; omega
  have hmul : target bits * a < 2 ^ 256 :=
    lt_of_le_of_lt (Nat.mul_le_mul hT ha1) hp
  have h4 : target bits * 4 < 2 ^ 256 := by
    have : target bits * 4 ≤ p.powLimit * (timespan * 4) := by rw [hts]; omega
    omega
  rw [Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt h4]
  have hr : target bits * a / timespan ≤ target bits * 4 := by
    rw [hts]
    apply Nat.div_le_of_le_mul
    calc target bits * a ≤ target bits * (timespan * 4) := Nat.mul_le_mul_left _ ha1
      _ = 1209600 * (target bits * 4) := by rw [hts]; ring
  generalize target bits * a / timespan = r at hr ⊢
  by_cases hcase : target bits * 4 ≤ maxAttainable n
  · rw [min_eq_left hcase]
    split
    · rename_i h
      have : r = target bits * 4 := by omega
      rw [if_neg (by omega), this]
    · rw [if_neg (by omega)]
  · rw [min_eq_right (by omega)]
    split
    · rename_i h
      split
      · exact (flat _ ha le_rfl).symm
      · exact (flat r h (by omega)).symm
    · rw [if_neg (by omega)]

/-- Mainnet: every value between rust-bitcoin's cap and Bitcoin Core's limit
has the compact form `0x1d00ffff`. -/
theorem flat_mainnet (x : Nat) (h1 : maxAttainable .mainnet ≤ x) (h2 : x ≤ mainnet.powLimit) :
    compact x = compact (maxAttainable .mainnet) := by
  have key : ∀ y, 0xffff * 2 ^ 208 ≤ y → y < 2 ^ 224 → compact y = 0x1d00ffff := by
    intro y hy1 hy2
    have hs : Nat.size y = 224 := by
      apply le_antisymm
      · exact Nat.size_le.2 hy2
      · exact Nat.lt_size.2 (by omega)
    unfold compact
    simp only [hs]
    have hlo : 0xffff00 ≤ y / 2 ^ 200 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have hhi : y / 2 ^ 200 < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    norm_num
    norm_num at hlo hhi
    split <;> omega
  have hx : x < 2 ^ 224 := by unfold mainnet at h2; simp only at h2; omega
  rw [key x h1 hx]
  exact (key (maxAttainable .mainnet) le_rfl (by unfold maxAttainable; norm_num)).symm

theorem flat_signet (x : Nat) (h1 : maxAttainable .signet ≤ x) (h2 : x ≤ signet.powLimit) :
    compact x = compact (maxAttainable .signet) := by
  have : maxAttainable .signet = signet.powLimit := by decide
  rw [show x = maxAttainable .signet from by omega]

end BitVM.Circuits.Target
