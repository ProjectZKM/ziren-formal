import Projects.Ziren.ZkmCoreMachine.Precompile.RowCheck

set_option autoImplicit false

/-! Statements about rows of field operations on their messages.

This file names values, addresses and timestamps in message lists, checks pointers and sign
bits, and states a field operation modulo its modulus. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet

/-- The integer value of `n` consecutive words of Memory messages from word `i` on. -/
def num (n i : ℕ) (ms : List (F × List F)) : ℤ := limbs (((wordsOf ms).drop i).take n).flatten

/-- Multiplicity, shard, clock and address of Memory messages. -/
def stamps (ms : List (F × List F)) : List (F × List F) := ms.map fun m => (m.1, m.2.take 3)

/-- The stamps of `n` consecutive words from address `a` on, each with multiplicity one. -/
def slots (shard clk a : F) (n : ℕ) : List (F × List F) :=
  (List.range n).map fun i => (1, [shard, clk, a + ((4 * i : ℕ) : F)])

/-- The messages of a row that accesses the given slots in order, each a pointer, a clock and a
number of words. Every multiplicity is one. The new states carry the shard and the clock, and
each previous state has the address of its new state. -/
def Accesses (shard : F) (reads writes : List (F × List F)) (parts : List (F × F × ℕ)) : Prop :=
  stamps writes = parts.flatMap (fun t => slots shard t.2.1 t.1 t.2.2) ∧
    (reads.map fun m => (m.1, m.2.getD 2 0)) = writes.map fun m => (m.1, m.2.getD 2 0)

/-- The `n` words from position `i` on are written back unchanged. -/
def Kept (n i : ℕ) (reads writes : List (F × List F)) : Prop :=
  ((wordsOf writes).drop i).take n = ((wordsOf reads).drop i).take n

/-- Compare message lists with slots. -/
macro "row_slots" : tactic => `(tactic|
  (constructor
   · simp only [stamps, slots, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.range, List.range.loop, List.take, List.append_nil, List.cons_append, List.nil_append,
      Nat.mul_zero, Nat.cast_zero, add_zero, Nat.cast_ofNat, Nat.reduceMul, List.cons.injEq,
      Prod.mk.injEq, and_true, true_and]
     first
       | rfl
       | (simp only [add_assoc]
          norm_num only
          rfl)
   · rfl))

/-- A pointer to `span` bytes: word-aligned, at least `0x10000`, and its last byte is below
`0x7F000000`. The word addresses are then the integers `a + 4 i` and do not wrap. -/
def PtrTo (span : ℕ) (a : F) : Prop :=
  a.val % 4 = 0 ∧ 0x10000 ≤ a.val ∧ a.val + span ≤ 0x7F000000

/-- The columns of a pointer `4 word + 2^16 hi` with the four range checks of
`PtrRangeOperation`. -/
theorem ptr_range {span : ℕ} {a word hi carry : F} (hs : 4 ≤ span ∧ span < 65536)
    (h4 : span % 4 = 0) (bit : carry * (carry - 1) = 0) (ptr : a = word * 4 + hi * 65536)
    (r1 : word.val ≤ 65535)
    (r2 : (word * 4 + ((span - 4 : ℕ) : F) - carry * 65536).val ≤ 65535)
    (r3 : (32511 - hi - carry).val ≤ 65535) (r4 : (hi - 1).val ≤ 65535) : PtrTo span a := by
  have cast : ∀ x : F, ((x.val : ℕ) : F) = x := ZMod.natCast_zmod_val
  have hc := bit_val_le (show Bit carry from bit)
  have hi_eq : hi.val = (hi - 1).val + 1 := by
    refine nat_of_field (ZMod.val_lt _) (by unfold KB; omega) ?_
    push_cast
    rw [cast, cast]
    ring
  have top : hi.val + carry.val + (32511 - hi - carry).val = 32511 := by
    refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
    push_cast
    rw [cast, cast, cast]
    ring
  have low : 4 * word.val + (span - 4) =
      (word * 4 + ((span - 4 : ℕ) : F) - carry * 65536).val + 65536 * carry.val := by
    refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
    push_cast
    rw [cast, cast, cast]
    ring
  have val : a.val = 4 * word.val + 65536 * hi.val := by
    refine nat_of_field (ZMod.val_lt _) (by unfold KB; omega) ?_
    push_cast
    rw [cast, cast, cast, ptr]
    ring
  unfold PtrTo
  omega

namespace Rows

noncomputable section

/-- The places of the constraints of a pointer: four range checks, the carry bit and the
pointer equation. -/
structure PtrCert where
  word : ℕ × ℕ
  last : ℕ × ℕ
  high : ℕ × ℕ
  low : ℕ × ℕ
  bit : Cert
  ptr : Cert

/-- Constraint `place` bounds the given expression by 65535. -/
def half (cs : List (List C)) (place : ℕ × ℕ) (e : E) : Bool :=
  match at' cs place.1 place.2 with
  | .le a b => derive cs (.sub a e) [] && Nat.ble b 65535
  | _ => false

def ptrOk (cs : List (List C)) (span a word hi carry : ℕ) (c : PtrCert) : Bool :=
  half cs c.word (.v word) &&
  (half cs c.last (.sub (.add (.mul (.v word) (.c 4)) (.c (span - 4)))
    (.mul (.v carry) (.c 65536))) &&
  (half cs c.high (.sub (.sub (.c 32511) (.v hi)) (.v carry)) &&
  (half cs c.low (.sub (.v hi) .one) &&
  (derive cs (.mul (.v carry) (.sub (.v carry) .one)) c.bit &&
  (derive cs (.sub (.v a) (.add (.mul (.v word) (.c 4)) (.mul (.v hi) (.c 65536)))) c.ptr &&
  (Nat.ble 4 span && (Nat.blt span 65536 && Nat.beq (span % 4) 0)))))))

theorem half_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {place : ℕ × ℕ} {e : E}
    (hc : half cs place e = true) : (e.ev ρ).val ≤ 65535 := by
  unfold half at hc
  have hp := h place.1 place.2
  cases ha : at' cs place.1 place.2 with
  | le a b =>
    rw [ha] at hc hp
    simp only [Bool.and_eq_true_iff] at hc
    have same : a.ev ρ - e.ev ρ = 0 := derive_sound h hc.1
    rw [← sub_eq_zero.mp same]
    exact le_trans hp (Nat.le_of_ble_eq_true hc.2)
  | eq => rw [ha] at hc; cases hc
  | bound => rw [ha] at hc; cases hc
  | lt => rw [ha] at hc; cases hc

/-- An accepted certificate proves that a pointer column is in range. -/
theorem ptr_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {span a word hi carry : ℕ}
    {c : PtrCert} (hc : ptrOk cs span a word hi carry c = true) : PtrTo span (ρ a) := by
  simp only [ptrOk, Bool.and_eq_true_iff] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  refine ptr_range (word := ρ word) (hi := ρ hi) (carry := ρ carry)
    ⟨Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8⟩ (Nat.eq_of_beq_eq_true h9) ?_ ?_
    (half_sound h h1) ?_ ?_ (half_sound h h4)
  · simpa only [E.ev] using derive_sound h h5
  · simpa only [E.ev, Nat.cast_ofNat, sub_eq_zero] using derive_sound h h6
  · simpa only [E.ev, Nat.cast_ofNat] using half_sound h h2
  · simpa only [E.ev, Nat.cast_ofNat] using half_sound h h3

/-! ### Bits, parities and pointers read from registers -/

/-- A column that the relation constrains to be a bit. -/
theorem bit_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {n : ℕ} {c : Cert}
    (hc : derive cs (.mul (.v n) (.sub (.v n) .one)) c = true) :
    ρ n = ((0 : ℕ) : F) ∨ ρ n = ((1 : ℕ) : F) := by
  have := derive_sound h hc
  simp only [E.ev] at this
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl (by rw [h0, Nat.cast_zero])
  · exact Or.inr (by rw [sub_eq_zero.mp h1, Nat.cast_one])

/-- A column that the relation fixes to a constant. -/
theorem value_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {n k : ℕ} {c : Cert}
    (hc : derive cs (.sub (.v n) (.c k)) c = true) : ρ n = ((k : ℕ) : F) :=
  sub_eq_zero.mp (derive_sound h hc)

/-- Column `bit` is the parity of byte column `n`, whose half is column `q`. -/
def parityOk (cs : List (List C)) (n q bit : ℕ) (place : ℕ × ℕ) (c b : Cert) : Bool :=
  derive cs (.sub (.v n) (.add (.mul (.v q) (.c 2)) (.v bit))) c &&
    (derive cs (.mul (.v bit) (.sub (.v bit) .one)) b &&
      (match at' cs place.1 place.2 with
        | .le e k => derive cs (.sub e (.v q)) [] && Nat.ble k 127
        | _ => false))

theorem parity_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {n q bit : ℕ}
    {place : ℕ × ℕ} {c b : Cert} (hc : parityOk cs n q bit place c b = true) (ns : List ℕ) :
    (Opd.cols (n :: ns)).val ρ % 2 = (((ρ bit).val : ℕ) : ℤ) := by
  simp only [parityOk, Bool.and_eq_true_iff] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hb : (ρ bit).val ≤ 1 := bit_val_le (derive_sound h h2)
  have hq : (ρ q).val ≤ 127 := by
    have hp := h place.1 place.2
    cases ha : at' cs place.1 place.2 with
    | le e k =>
      rw [ha] at h3 hp
      simp only [Bool.and_eq_true_iff] at h3
      have same : e.ev ρ - ρ q = 0 := derive_sound h h3.1
      rw [← sub_eq_zero.mp same]
      exact le_trans hp (Nat.le_of_ble_eq_true h3.2)
    | eq => rw [ha] at h3; cases h3
    | bound => rw [ha] at h3; cases h3
    | lt => rw [ha] at h3; cases h3
  have hn : (ρ n).val = 2 * (ρ q).val + (ρ bit).val := by
    refine nat_of_field (ZMod.val_lt _) (by unfold KB; omega) ?_
    have := derive_sound h h1
    simp only [E.ev, Nat.cast_ofNat] at this
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination this
  simp only [Opd.val, limbs, List.map_cons, List.foldr_cons]
  omega

/-- The checks of `KoalaBearWordRangeChecker` on the four byte columns of a register and the
equation of the pointer column: the register value is at most `127 * 2^24`. -/
def registerOk (cs : List (List C)) (m8 ptr a b c d flag : ℕ) (place : ℕ × ℕ)
    (bit top low sum : Cert) : Bool :=
  derive cs (.mul (.v flag) (.sub (.v flag) .one)) bit &&
  (derive cs (.mul (.v flag) (.sub (.v d) (.c 127))) top &&
  (derive cs (.mul (.v flag) (.add (.add (.v a) (.v b)) (.v c))) low &&
  (derive cs (.sub (.v ptr) (.add (.add (.add (.v a) (.mul (.v b) (.c 256)))
    (.mul (.v c) (.c 65536))) (.mul (.v d) (.c 16777216)))) sum &&
  ((match at' cs place.1 place.2 with
    | .bound e k => derive cs (.sub e (.mul (.v d) (.sub .one (.v flag)))) [] && Nat.ble k 127
    | _ => false) &&
  (m8.testBit a && (m8.testBit b && (m8.testBit c && m8.testBit d)))))))

/-- The pointer column is the value of the register. -/
theorem register_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {m8 : ℕ}
    (h8 : Marked ρ m8 255) {ptr a b c d flag : ℕ} {place : ℕ × ℕ} {bit top low sum : Cert}
    (hc : registerOk cs m8 ptr a b c d flag place bit top low sum = true) :
    limbs [ρ a, ρ b, ρ c, ρ d] = (((ρ ptr).val : ℕ) : ℤ) := by
  simp only [registerOk, Bool.and_eq_true_iff] at hc
  obtain ⟨h1, h2, h3, h4, h5, ha, hb, hc, hd⟩ := hc
  have ha := h8 a ha
  have hb := h8 b hb
  have hc := h8 c hc
  have hd := h8 d hd
  have cast : ∀ x : F, ((x.val : ℕ) : F) = x := ZMod.natCast_zmod_val
  have bound : (ρ a).val + 256 * (ρ b).val + 65536 * (ρ c).val + 16777216 * (ρ d).val < KB := by
    have top := derive_sound h h2
    have low := derive_sound h h3
    simp only [E.ev, Nat.cast_ofNat] at top low
    rcases bit_sound h h1 with hf | hf
    · have hp := h place.1 place.2
      cases hk : at' cs place.1 place.2 with
      | bound e k =>
        rw [hk] at h5 hp
        simp only [Bool.and_eq_true_iff] at h5
        have same := derive_sound h h5.1
        simp only [E.ev, hf, Nat.cast_zero, sub_zero, mul_one] at same
        have small : (ρ d).val < 127 := by
          rw [← sub_eq_zero.mp same]
          exact lt_of_lt_of_le hp (Nat.le_of_ble_eq_true h5.2)
        unfold KB
        omega
      | eq => rw [hk] at h5; cases h5
      | le => rw [hk] at h5; cases h5
      | lt => rw [hk] at h5; cases h5
    · rw [hf, Nat.cast_one, one_mul] at top low
      have zero : (ρ a).val + (ρ b).val + (ρ c).val = 0 := by
        refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
        push_cast
        rw [cast, cast, cast, low]
      have high : (ρ d).val = 127 := by
        refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
        rw [cast, sub_eq_zero.mp top, Nat.cast_ofNat]
      unfold KB
      omega
  have key : (ρ ptr).val =
      (ρ a).val + 256 * (ρ b).val + 65536 * (ρ c).val + 16777216 * (ρ d).val := by
    refine nat_of_field (ZMod.val_lt _) bound ?_
    have := derive_sound h h4
    simp only [E.ev, Nat.cast_ofNat] at this
    push_cast
    rw [cast, cast, cast, cast, cast]
    linear_combination this
  rw [key]
  simp only [limbs, List.foldr_cons, List.foldr_nil]
  push_cast
  ring

/-- The value of two lists of limbs in a row. -/
theorem limbs_append (a b : List F) : limbs (a ++ b) = limbs a + 256 ^ a.length * limbs b := by
  induction a with
  | nil => simp [limbs]
  | cons x a ih =>
    have step : ∀ (x : F) (l : List F), limbs (x :: l) = ((x.val : ℕ) : ℤ) + 256 * limbs l :=
      fun _ _ => rfl
    rw [List.cons_append, step, step, ih, List.length_cons, pow_succ]
    ring

/-- The value of eight lists of 32 limbs in a row. -/
theorem wide_val (a b c d e f g h : List F) (ha : a.length = 32) (hb : b.length = 32)
    (hc : c.length = 32) (hd : d.length = 32) (he : e.length = 32) (hf : f.length = 32)
    (hg : g.length = 32) :
    limbs (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h))))))) =
      limbs a + 2 ^ 256 * (limbs b + 2 ^ 256 * (limbs c + 2 ^ 256 * (limbs d + 2 ^ 256 *
        (limbs e + 2 ^ 256 * (limbs f + 2 ^ 256 * (limbs g + 2 ^ 256 * limbs h)))))) := by
  have unit : (256 : ℤ) ^ 32 = 2 ^ 256 := by norm_num
  simp only [limbs_append, ha, hb, hc, hd, he, hf, hg, unit]

/-- The identity of a product, over the integers. -/
theorem product_row {ρ : ℕ → F} {a b r m : Opd} {c : List ℕ}
    (h : (Op.mk [(a, b)] [] r c m).claim ρ) :
    a.val ρ * b.val ρ = r.val ρ + limbs (c.map ρ) * m.val ρ := by
  simpa [Op.claim] using h

/-- The identity of a product with a carry, over the integers. -/
theorem carry_row {ρ : ℕ → F} {a b r m : Opd} {s : List Opd} {c : List ℕ}
    (h : (Op.mk [(a, b)] s r c m).claim ρ) :
    a.val ρ * b.val ρ + (s.map (Opd.val ρ)).sum = r.val ρ + limbs (c.map ρ) * m.val ρ := by
  simpa [Op.claim] using h

/-- Words of marked columns are bytes. -/
theorem words_bytes {ρ : ℕ → F} {m8 : ℕ} (h8 : Marked ρ m8 255) (cols : List (List ℕ))
    (h : (cols.all fun l => l.all fun n => m8.testBit n) = true) :
    ByteWords (cols.map (List.map ρ)) := by
  intro l hl x hx
  obtain ⟨ns, hn, rfl⟩ := List.mem_map.mp hl
  obtain ⟨n, hm, rfl⟩ := List.mem_map.mp hx
  exact h8 n (List.all_eq_true.mp (List.all_eq_true.mp h ns hn) n hm)

/-! ### Field operations modulo their modulus -/

/-- The residue of an operand. -/
def residue (p : ℕ) (ρ : ℕ → F) (a : Opd) : ZMod p := ((a.val ρ : ℤ) : ZMod p)

/-- The identity of an operation modulo `p`. -/
theorem Op.claim.mod {ρ : ℕ → F} {o : Op} (h : o.claim ρ) {p : ℕ}
    (hp : o.modulus.val ρ = (p : ℤ)) :
    (o.prods.map fun t => residue p ρ t.1 * residue p ρ t.2).sum + (o.sums.map (residue p ρ)).sum =
      residue p ρ o.res := by
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) h
  simp only [hp, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero] at cast
  rw [show residue p ρ o.res = ((o.res.val ρ : ℤ) : ZMod p) from rfl, ← cast]
  congr 1
  · induction o.prods with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
        ih]
      rfl
  · induction o.sums with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, ih]
      rfl

/-- A product row: `a b = r`. -/
theorem mul_row {ρ : ℕ → F} {a b r m : Opd} {c : List ℕ} {p : ℕ}
    (h : (Op.mk [(a, b)] [] r c m).claim ρ) (hp : m.val ρ = (p : ℤ)) :
    residue p ρ a * residue p ρ b = residue p ρ r := by
  simpa using h.mod hp

/-- A sum row: `a + b = r`. A subtraction `r = a - b` is the sum row `r + b = a`. -/
theorem add_row {ρ : ℕ → F} {a b r m : Opd} {c : List ℕ} {p : ℕ}
    (h : (Op.mk [] [a, b] r c m).claim ρ) (hp : m.val ρ = (p : ℤ)) :
    residue p ρ a + residue p ρ b = residue p ρ r := by
  simpa using h.mod hp

/-- A product and a summand: `a b + s = r`. -/
theorem mul_add_row {ρ : ℕ → F} {a b s r m : Opd} {c : List ℕ} {p : ℕ}
    (h : (Op.mk [(a, b)] [s] r c m).claim ρ) (hp : m.val ρ = (p : ℤ)) :
    residue p ρ a * residue p ρ b + residue p ρ s = residue p ρ r := by
  simpa using h.mod hp

/-- An inner product of length two: `a b + a' b' = r`. -/
theorem inner_row {ρ : ℕ → F} {a b a' b' r m : Opd} {c : List ℕ} {p : ℕ}
    (h : (Op.mk [(a, b), (a', b')] [] r c m).claim ρ) (hp : m.val ρ = (p : ℤ)) :
    residue p ρ a * residue p ρ b + residue p ρ a' * residue p ρ b' = residue p ρ r := by
  simpa using h.mod hp

/-- The residue of constant limbs. -/
theorem residue_num {ρ : ℕ → F} {p k : ℕ} {ks : List ℕ}
    (h : ks.foldr (fun a t => a + 256 * t) 0 = k) : residue p ρ (.num ks) = ((k : ℕ) : ZMod p) := by
  subst h
  simp only [residue, Opd.val, Int.cast_natCast]

/-- The value of constant limbs. -/
theorem val_num {ρ : ℕ → F} {k : ℕ} {ks : List ℕ}
    (h : ks.foldr (fun a t => a + 256 * t) 0 = k) : (Opd.num ks).val ρ = (k : ℤ) := by
  subst h
  rfl

/-- The value of columns is not negative. -/
theorem val_nonneg (ρ : ℕ → F) (ns : List ℕ) : 0 ≤ (Opd.cols ns).val ρ := limbs_nonneg _

end

end Rows

end ZirenDet.Bridge.Precompile
