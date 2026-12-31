import Projects.BitcoinStarkVerifier.WhirGc.Model.Translate
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Library

/-! The gates of every operation compute its meaning. The checks hold exactly
when the operation succeeds. -/
open BitcoinTape
open whir_gc.binary_tape
open Plonky3Lean.Spec.KoalaBear

namespace BitcoinTape

/-! ### Bits of words -/

section
variable {n : Nat}

theorem getD_slice (x : BitVec n) (a b j : Nat) :
    (((bitsOf x).drop a).take b).getD j false = (decide (j < b) && x.getLsbD (a + j)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take]
  split
  · rename_i h
    rw [List.getElem?_drop, ← List.getD_eq_getElem?_getD, getD_bits, decide_eq_true h, Bool.true_and]
  · rename_i h
    rw [decide_eq_false h]; rfl

theorem take_bits (x : BitVec n) {m : Nat} (h : m ≤ n) : (bitsOf x).take m = bitsOf (x.setWidth m) := by
  refine List.ext_getElem (by simp [h]) fun i hi hi' => ?_
  rw [length_bits] at hi'
  rw [List.getElem_take, getElem_bits, getElem_bits, BitVec.getLsbD_setWidth, decide_eq_true hi',
    Bool.true_and]

/-- The high bits are zero exactly for small values. -/
theorem any_drop (x : BitVec n) (m : Nat) : (!((bitsOf x).drop m).any id) = decide (x.toNat < 2^m) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    by_cases lt : i < n
    · have := h ((bitsOf x)[i]'(by simpa using lt)) (by
        rw [List.mem_iff_getElem]
        exact ⟨i - m, by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩)
      rw [getElem_bits] at this
      simpa [BitVec.getLsbD] using this
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.getElem_drop, getElem_bits, BitVec.getLsbD, Nat.testBit_lt_two_pow]
    · simp
    · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

theorem getLsbD_part (x : Elt) (a b j : Nat) (hj : j < 128) :
    (ofBits 128 (((bitsOf x).drop a).take b)).getLsbD j = (decide (j < b) && x.getLsbD (a + j)) := by
  rw [getLsbD_ofBits _ _ hj, getD_slice]

theorem byte_part (x : Elt) (i : Nat) :
    ofBits 128 (((bitsOf x).drop (8*i)).take 8) = ((x >>> (8*i)).setWidth 8).setWidth 128 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [getLsbD_part _ _ _ _ hj]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and]

theorem bit_part (x : Elt) (i : Nat) :
    ofBits 128 (((bitsOf x).drop i).take 1) = (x >>> i) &&& 1 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [getLsbD_part _ _ _ _ hj, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    show (1 : Elt) = 1#128 from rfl, BitVec.getLsbD_one,
    Bool.and_comm]
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rfl
  · rw [decide_eq_false (show ¬ j < 1 by omega)]
    simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- The bytes of a value in order are its bits. -/
theorem bytes_bits (x : Elt) : x.bytes.flatMap bitsOf = bitsOf x := by
  have step (k : Nat) : ((List.range k).map fun i => (x >>> (8*i)).setWidth 8).flatMap bitsOf =
      (bitsOf x).take (8*k) ∨ 16 < k := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      by_cases h : 16 < k + 1
      · exact .inr h
      · left
        rw [List.range_succ, List.map_append, List.flatMap_append, ih.resolve_right (by omega),
          Nat.mul_succ, List.take_add]
        congr 1
        simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.ext_getElem (by simp; omega) fun j hj hj' => ?_
        rw [length_bits] at hj
        rw [getElem_bits, List.getElem_take, List.getElem_drop, getElem_bits, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and]
  exact ((step 16).resolve_right (by omega)).trans (List.take_of_length_le (by simp))

theorem length_bytes (x : Elt) : x.bytes.length = 16 := by simp [Elt.bytes]

end

/-! ### Checks and padding -/

section
variable {s : Build}

/-- Checks whose conjunction is `b`. -/
def Checks (s : Build) (cs : List Nat) (b : Bool) : Prop := ∃ bs, Rds s cs bs ∧ bs.all id = b

theorem Checks.mono {t : Build} {cs : List Nat} {b : Bool} (h : Checks s cs b) (le : s ≤ t) :
    Checks t cs b := have ⟨bs, r, e⟩ := h; ⟨bs, Rds.mono r le, e⟩

theorem Checks.append {cs ds : List Nat} {b d : Bool} (h : Checks s cs b) (h' : Checks s ds d) :
    Checks s (cs ++ ds) (b && d) := by
  obtain ⟨bs, r, rfl⟩ := h
  obtain ⟨ds, r', rfl⟩ := h'
  exact ⟨bs ++ ds, List.rel_append r r', List.all_append⟩

theorem Checks.one {c : Nat} {b : Bool} (h : Rd s c b) : Checks s [c] b :=
  ⟨[b], .cons h .nil, by simp⟩

theorem Checks.none : Checks s [] true := ⟨[], .nil, rfl⟩

theorem zero_check_does {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    Does (zeroCheck ws) s fun t cs => Checks t cs (!bs.any id) := by
  unfold zeroCheck
  split
  · exact .bind (zero_does h) fun _ _ _ hc => .pure (.one hc)
  · rename_i hn
    refine .wf fun wf => .pure ?_
    have : bs.any id = false := by
      have zero : ∀ w ∈ ws, w = 0 := by simpa using hn
      clear hn
      induction h with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨e, rest⟩ := List.forall_mem_cons.mp zero
        subst e
        have hb := h.2.symm.trans wf.holds.1
        rw [List.any_cons, ih rest, hb]
        rfl
    rw [this]
    exact .none

/-- A check that a value stays below a power of two. -/
theorem range_does {ws : List Nat} {x : Elt} (h : Holds s ws x) (m : Nat) :
    Does (zeroCheck (ws.drop m)) s fun t cs => Checks t cs (decide (x.toNat < 2^m)) := by
  rw [← any_drop]
  exact zero_check_does (List.forall₂_drop m h)

theorem ranges_does {ws : List (List Nat)} {xs : List Elt} (h : List.Forall₂ (Holds s) ws xs) (m : Nat) :
    Does (zeroChecks m ws) s fun t cs => Checks t cs (decide (∀ x ∈ xs, x.toNat < 2^m)) := by
  induction ws generalizing s xs with
  | nil => cases h; exact .pure (by simpa using Checks.none)
  | cons w ws ih =>
    obtain _ | ⟨h, hs⟩ := h
    refine .bind (range_does h m) fun c t le hc =>
      .bind (ih (hs.imp fun _ _ h => Holds.mono h le)) fun cs u le' hcs => .pure ?_
    have := (hc.mono le').append hcs
    rw [← Bool.decide_and] at this
    convert this using 2
    exact List.forall_mem_cons

/-- Dropping zero wires from a check keeps its value. -/
theorem filter_rds (wf : s.WF) {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    ∃ cs, Rds s (ws.filter (· != 0)) cs ∧ cs.any id = bs.any id := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | @cons w b ws bs h _ ih =>
    obtain ⟨cs, r, e⟩ := ih
    by_cases hw : w = 0
    · subst hw
      have hb : b = false := h.2.symm.trans wf.holds.1
      exact ⟨cs, by simpa using r, by simp [hb, e]⟩
    · refine ⟨b :: cs, ?_, by simp [e]⟩
      rw [List.filter_cons_of_pos (by simpa using hw)]
      exact .cons h r

theorem low_rd {w : List Nat} {x : Elt} (h : Holds s w x) : Rd s (w.headD 0) (x.getLsbD 0) := by
  have e : bitsOf x = x.getLsbD 0 :: (bitsOf x).tail := by
    have l : 0 < (bitsOf x).length := by simp
    rw [← getElem_bits x 0 l, ← List.drop_one]
    exact List.drop_eq_getElem_cons l
  change Rds _ _ _ at h
  rw [e] at h
  obtain ⟨u, _, hu, _, rfl⟩ := List.forall₂_cons_right_iff.mp h
  exact hu

theorem pad_holds (wf : s.WF) {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) (len : bs.length ≤ 128) :
    Holds s (pad ws) (ofBits 128 bs) := by
  change Rds _ _ _
  rw [bits_pad len, ← h.length_eq]
  refine List.rel_append h ?_
  generalize 128 - _ = k
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons (zero_rd wf) ih

theorem pad_nil (wf : s.WF) : Holds s (pad []) (0 : Elt) := by
  have := pad_holds wf (ws := []) (bs := []) .nil (by simp)
  rwa [show ofBits 128 [] = 0 by decide] at this

theorem parts_hold (wf : s.WF) {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) (k a b : Nat)
    (hb : b ≤ 128) : List.Forall₂ (Holds s)
      ((List.range k).map fun i => pad ((ws.drop (a*i)).take b))
      ((List.range k).map fun i => ofBits 128 ((bs.drop (a*i)).take b)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i _ => pad_holds wf (List.forall₂_take _ (List.forall₂_drop _ h)) (by simp; omega)

theorem flatten_rds {ws : List (List Nat)} {xs : List Elt} (h : List.Forall₂ (Holds s) ws xs) :
    Rds s ws.flatten (xs.flatMap bitsOf) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.rel_append h ih

theorem flatten_words {ws : List (List Nat)} {xs : List Blake3.Word} (h : HoldAll s ws xs) :
    Rds s ws.flatten (xs.flatMap bitsOf) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.rel_append h ih

/-- The low wires of byte operands form a message. -/
theorem low_bytes {ws : List (List Nat)} {xs : List Elt} (h : List.Forall₂ (Holds s) ws xs) :
    Bytes s (ws.flatMap (·.take 8)) (xs.map (·.setWidth 8)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    have := List.forall₂_take 8 h
    rw [take_bits _ (by decide)] at this
    exact List.rel_append this ih

theorem slots_bytes {ws : List (List Nat)} {xs : List Elt} (h : List.Forall₂ (Holds s) ws xs) :
    Bytes s ws.flatten (xs.flatMap Elt.bytes) := by
  have := flatten_rds h
  rwa [show xs.flatMap bitsOf = (xs.flatMap Elt.bytes).flatMap bitsOf by
    rw [List.flatMap_assoc]; exact congrArg (List.flatMap · xs) (funext fun x => (bytes_bits x).symm)] at this

theorem words_length {ws : List Blake3.Word} (h : ws.length = 8) : (ws.flatMap bitsOf).length = 256 := by
  match ws, h with
  | [_, _, _, _, _, _, _, _], _ => simp

theorem halves_does {L : Library} (hL : L.Good) {ws : List Nat} {msg : List Blake3.Byte}
    (h : Bytes s ws msg) : Does (halves L ws) s fun t out => List.Forall₂ (Holds t) out (digestHalves msg) := by
  refine .bind (hash_does hL.compress h) fun out t _ ⟨r, l⟩ => .pure ?_
  have r := flatten_words r
  have l := words_length l
  refine .cons ?_ (.cons ?_ .nil)
  · change Rds _ _ _
    rw [bits_ofBits (by simp [l])]
    exact List.forall₂_take _ r
  · change Rds _ _ _
    rw [bits_ofBits (by simp [l])]
    exact List.forall₂_drop _ r

theorem xor_three_does {xs ys zs : List Nat} {ps qs rs : List Bool} (hx : Rds s xs ps) (hy : Rds s ys qs)
    (hz : Rds s zs rs) : Does (xorThree xs ys zs) s fun t out =>
      Rds t out (List.zipWith Bool.xor (List.zipWith Bool.xor ps qs) rs) := by
  induction xs generalizing s ys zs ps qs rs with
  | nil => cases hx; exact .pure (by simp)
  | cons x xs ih =>
    obtain _ | ⟨h1, hx⟩ := hx
    cases hy with
    | nil => exact .pure (by simp)
    | cons h2 hy =>
      cases hz with
      | nil => exact .pure (by simp)
      | cons h3 hz =>
        refine .bind (request_does .xor h1 h2) fun a t le ha =>
          .bind (request_does .xor ha (h3.mono le)) fun b u le1 hb => ?_
        have le := Build.le_trans le le1
        refine .bind (ih (Rds.mono hx le) (Rds.mono hy le) (Rds.mono hz le)) fun out p le2 r => .pure ?_
        exact .cons (hb.mono le2) r

end

/-! ### Operations -/

/-- Operands marked canonical are below the prime. -/
abbrev Flags (ks : List Bool) (xs : List Elt) : Prop :=
  List.Forall₂ (fun k x => k = true → BitVec.toNat x < KoalaBear.fieldSize) ks xs

/-- With correct flags the checks decide whether the operation succeeds, and
then the wires carry the defined values. The wires carry some values in any
case, because the circuit continues after a failed check. -/
def Emits (inputs : Nat → Elt) (op : TOp) (xs : List Elt) (ks : List Bool) (t : Build)
    (r : List Nat × List (List Nat)) : Prop :=
  ∃ b ys, Checks t r.1 b ∧ List.Forall₂ (Holds t) r.2 ys ∧ ys.length = op.defines ∧
    (Flags ks xs → op.meaning inputs xs = if b then some ys else none)

private theorem decided {α : Type} (p : Prop) [Decidable p] (a : α) :
    (if p then some a else none) = if decide p = true then some a else none := by
  by_cases h : p <;> simp [h]

private theorem decided_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a : α) :
    (if p then some a else none) = if decide q = true then some a else none := by
  by_cases hq : q <;> simp [h, hq]

theorem kb_operand_does {L : Library} (hL : L.Good) {s : Build} {w : List Nat} {x : Elt} (k : Bool)
    (h : Holds s w x) : Does (kbOperand L k w) s fun t cs => ∃ c, Checks t cs c ∧
      ((k = true → x.toNat < KoalaBear.fieldSize) → c = decide (x.toNat < KoalaBear.fieldSize)) := by
  have p : KoalaBear.fieldSize < 2^31 := by decide
  refine .bind (range_does h 31) fun high t le hc => ?_
  cases k with
  | true =>
    refine .pure ⟨_, hc, fun hk => ?_⟩
    have lt := hk rfl
    rw [decide_eq_true (show x.toNat < 2^31 by omega), decide_eq_true lt]
  | false =>
    have low : Holds t (w.take 31) (x.setWidth 31) := by
      have := List.forall₂_take 31 (Holds.mono h le)
      rwa [take_bits _ (by decide)] at this
    refine .bind (hL.canonical low) fun c u le' hl => .pure ⟨_, (hc.mono le').append (.one hl), fun _ => ?_⟩
    rw [← Bool.decide_and, decide_eq_decide, BitVec.toNat_setWidth]
    constructor
    · rintro ⟨lt, lt'⟩
      rwa [Nat.mod_eq_of_lt lt] at lt'
    · intro lt
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, lt⟩

theorem emit_does {L : Library} (hL : L.Good) (inputs : Nat → Elt) (op : TOp) (fits : op.fits = true)
    (gate : ∀ n, op ≠ .input n) {s : Build} {ws : List (List Nat)} {xs : List Elt} {ks : List Bool}
    (h : List.Forall₂ (Holds s) ws xs) (arity : op.operands.length = xs.length)
    (len : ks.length = xs.length) : Does (op.emit L ws ks) s (Emits inputs op xs ks) := by
  refine .wf fun wf => ?_
  cases op with
  | input n => exact absurd rfl (gate n)
  | add a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp arity.symm
    obtain _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ := h
    refine .bind (xor_does hx hy) fun w t _ hw => .pure ⟨true, [x ^^^ y], .none, .cons ?_ .nil, rfl, fun _ => rfl⟩
    change Rds _ _ _
    rwa [bits_xor]
  | mul a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp arity.symm
    obtain _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ := h
    exact .bind (hL.product hx hy) fun w t _ hw => .pure ⟨true, [x.mul y], .none, .cons hw .nil, rfl, fun _ => rfl⟩
  | square a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp arity.symm
    obtain _ | ⟨hx, _ | _⟩ := h
    exact .bind (hL.square hx) fun w t _ hw => .pure ⟨true, [x.mul x], .none, .cons hw .nil, rfl, fun _ => rfl⟩
  | inv a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp arity.symm
    obtain _ | ⟨hx, _ | _⟩ := h
    refine .bind (zero_does hx) fun z t le hz => .bind (not_does hz) fun c u le1 hc =>
      .bind (inverse_does hL (Holds.mono (Holds.mono hx le) le1)) fun w p le2 hw => .pure ?_
    refine ⟨_, [x.inv], .one (hc.mono le2), .cons hw .nil, rfl, fun _ => ?_⟩
    rw [any_bits, Bool.not_not]
    change (if x = 0 then none else some [x.inv]) = _
    by_cases e : x = 0
    · rw [ite_eq_left e, decide_eq_false (not_not.mpr e)]; rfl
    · rw [ite_eq_right e, decide_eq_true e]; rfl
  | assertEq a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp arity.symm
    obtain _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ := h
    refine .bind (xor_does hx hy) fun d t le hd => .bind (zero_does hd) fun c u _ hc => .pure ?_
    refine ⟨_, [], .one hc, .nil, rfl, fun _ => ?_⟩
    rw [← bits_xor, any_bits]
    change (if x = y then some [] else none) = _
    have same : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
    by_cases e : x = y
    · rw [ite_eq_left e, decide_eq_false (not_not.mpr (same.mpr e))]; rfl
    · rw [ite_eq_right e, decide_eq_true (show x ^^^ y ≠ 0 from fun h => e (same.mp h))]; rfl
  | assertNonZero a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp arity.symm
    obtain _ | ⟨hx, _ | _⟩ := h
    refine .bind (zero_does hx) fun z t le hz => .bind (not_does hz) fun c u _ hc => .pure ?_
    refine ⟨_, [], .one hc, .nil, rfl, fun _ => ?_⟩
    rw [any_bits, Bool.not_not]
    change (if x = 0 then none else some []) = _
    by_cases e : x = 0
    · rw [ite_eq_left e, decide_eq_false (not_not.mpr e)]; rfl
    · rw [ite_eq_right e, decide_eq_true e]; rfl
  | toBytes a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp arity.symm
    obtain _ | ⟨hx, _ | _⟩ := h
    refine .pure ⟨true, _, .none, parts_hold wf hx 16 8 8 (by decide), by simp [TOp.defines], fun _ => ?_⟩
    refine congrArg some ?_
    rw [Elt.bytes, List.map_map]
    exact List.map_congr_left fun i _ => (byte_part x i).symm
  | fromBytes rs =>
    have len : xs.length ≤ 16 := by
      simp only [TOp.fits, decide_eq_true_eq] at fits
      exact arity ▸ fits
    refine .bind (ranges_does h 8) fun cs t le hc => .wf fun wf => .pure ?_
    refine ⟨_, [packBytes (xs.map (·.setWidth 8))], hc, .cons ?_ .nil, rfl, fun _ => ?_⟩
    · refine pad_holds wf (Rds.mono (low_bytes h) le) ?_
      rw [bytes_length, List.length_map]; omega
    · change (if AllBytes xs then some [packBytes (xs.map (·.setWidth 8))] else none) = _
      rw [show 2^8 = 256 from rfl]
      exact decided_iff (p := AllBytes xs) (q := ∀ x ∈ xs, x.toNat < 256) Iff.rfl _
  | byteBits a =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp arity.symm
    obtain _ | ⟨hx, _ | _⟩ := h
    refine .bind (range_does hx 8) fun cs t le hc => .wf fun wf => .pure ?_
    refine ⟨_, (List.range 8).map fun i => (x >>> i) &&& 1, hc, ?_, by simp [TOp.defines], fun _ => ?_⟩
    · have := parts_hold wf (Holds.mono hx le) 8 1 1 (by decide)
      simp only [Nat.one_mul, bit_part] at this
      exact this
    · change (if x.toNat < 256 then some ((List.range 8).map fun i => (x >>> i) &&& 1) else none) = _
      rw [show 2^8 = 256 from rfl]
      exact decided (x.toNat < 256) _
  | blake3 rs =>
    refine .bind (ranges_does h 8) fun cs t le hc =>
      .bind (hash_does hL.compress (Rds.mono (low_bytes h) le)) fun out u le' ⟨r, l⟩ =>
      .wf fun wf => .pure ?_
    refine ⟨_, digestBytes (xs.map (·.setWidth 8)), hc.mono le', ?_, by simp [digestBytes, TOp.defines], fun _ => ?_⟩
    · exact parts_hold wf (flatten_words r) 32 8 8 (by decide)
    · change (if AllBytes xs then some (digestBytes (xs.map (·.setWidth 8))) else none) = _
      rw [show 2^8 = 256 from rfl]
      exact decided_iff (p := AllBytes xs) (q := ∀ x ∈ xs, x.toNat < 256) Iff.rfl _
  | transpose rs =>
    have len : xs.length ≤ 128 := by
      simp only [TOp.fits, decide_eq_true_eq] at fits
      exact arity ▸ fits
    refine .pure ⟨true, columns xs, .none, ?_, by simp [columns, TOp.defines], fun _ => rfl⟩
    unfold columns
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro v hv
    have hv := List.mem_range.mp hv
    refine pad_holds wf ?_ (by simpa using len)
    rw [Rds, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine h.imp fun w x hw => ?_
    have l := hw.length_eq
    rw [length_bits] at l
    rw [List.getD_eq_getElem _ _ (by omega), ← getElem_bits x v (by simpa using hv)]
    exact hw.get (by omega) (by simpa using hv)
  | select a b c =>
    obtain ⟨p, x, y, rfl⟩ := List.length_eq_three.mp arity.symm
    obtain _ | ⟨hs, _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩⟩ := h
    have low := low_rd hs
    refine .bind (range_does hs 1) fun cs t le hc =>
      .bind (mux_does (low.mono le) (Holds.mono hx le) (Holds.mono hy le) (by simp)) fun w u le' hw => .pure ?_
    refine ⟨_, [if p.getLsbD 0 then y else x], hc.mono le', .cons ?_ .nil, by simp [TOp.defines], fun _ => ?_⟩
    · change Rds _ _ _
      rwa [apply_ite bitsOf]
    · change (if p.toNat < 2 then some [if p = 1 then y else x] else none) = _
      rw [Nat.pow_one, ← decided]
      split
      · rename_i lt
        have : p.getLsbD 0 = true ↔ p = 1 := by
          rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq, ← BitVec.toNat_inj]
          change _ ↔ p.toNat = 1
          omega
        simp only [this]
      · rfl
  | blake3Slots rs len =>
    have total : (xs.flatMap Elt.bytes).length = 16 * xs.length := by
      rw [List.length_flatMap]
      simp [length_bytes, Nat.mul_comm]
    have enough : len ≤ (xs.flatMap Elt.bytes).length := by
      simp only [TOp.fits, decide_eq_true_eq] at fits
      rw [total, ← arity]; exact fits
    have all := slots_bytes h
    have past := List.forall₂_drop (8*len) all
    have msg := List.forall₂_take (8*len) all
    rw [bytes_drop] at past
    rw [bytes_take] at msg
    obtain ⟨cs, r, e⟩ := filter_rds wf past
    refine .bind (zero_check_does r) fun ck t le hc =>
      .bind (halves_does hL (Rds.mono msg le)) fun out u le' ho => .pure ?_
    refine ⟨_, _, hc.mono le', ho, rfl, fun _ => ?_⟩
    have zero : cs.any id = false ↔ AllZero ((xs.flatMap Elt.bytes).drop len) := by
      rw [e, AllZero]
      generalize (xs.flatMap Elt.bytes).drop len = l
      induction l with
      | nil => simp
      | cons b l ih =>
        rw [List.flatMap_cons, List.any_append, Bool.or_eq_false_iff, ih, List.forall_mem_cons, any_bits]
        simp
    change (if len ≤ (xs.flatMap Elt.bytes).length ∧ AllZero ((xs.flatMap Elt.bytes).drop len) then
      some (digestHalves ((xs.flatMap Elt.bytes).take len)) else none) = _
    simp only [enough, true_and, Bool.not_eq_true', zero]
  | merkleNode q a b c d =>
    obtain ⟨p, xs, rfl⟩ := List.exists_cons_of_length_eq_add_one arity.symm
    simp only [List.length_cons, TOp.operands, Nat.add_right_cancel_iff] at arity
    obtain ⟨a', xs, rfl⟩ := List.exists_cons_of_length_eq_add_one arity.symm
    simp only [List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at arity
    obtain ⟨b', c', d', rfl⟩ := List.length_eq_three.mp arity.symm
    obtain _ | ⟨hs, _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩⟩ := h
    have low := low_rd hs
    have cur := List.rel_append (R := Rd s) ha hb
    have sib := List.rel_append (R := Rd s) hc hd
    refine .bind (range_does hs 1) fun cs t le hck =>
      .bind (mux_does (low.mono le) (Rds.mono cur le) (Rds.mono sib le) (by simp)) fun left u le1 hl => ?_
    have le2 := Build.le_trans le le1
    refine .bind (xor_three_does (Rds.mono cur le2) (Rds.mono sib le2) hl) fun right v le3 hr => ?_
    -- XOR with the left word of the pair leaves the other one.
    have swap (e : Bool) (f g : List Bool) (hfg : f.length = g.length) :
        List.zipWith Bool.xor (List.zipWith Bool.xor f g) (if e then g else f) = if e then f else g := by
      induction f generalizing g with
      | nil => cases g <;> cases e <;> simp at hfg ⊢
      | cons x f ih =>
        cases g with
        | nil => simp at hfg
        | cons y g =>
          have := ih g (by simpa using hfg)
          cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.zipWith_cons_cons] at this ⊢ <;>
            rw [this] <;> cases x <;> cases y <;> rfl
    rw [swap _ _ _ (by simp)] at hr
    let pair := if p.getLsbD 0 then [c', d', a', b'] else [a', b', c', d']
    have msg : Bytes v (left ++ right) (pair.flatMap Elt.bytes) := by
      have := List.rel_append (Rds.mono hl le3) hr
      have e : (pair.flatMap Elt.bytes).flatMap bitsOf = pair.flatMap bitsOf := by
        rw [List.flatMap_assoc]; exact congrArg (List.flatMap · pair) (funext bytes_bits)
      change Rds _ _ _
      rw [e]
      cases hb : p.getLsbD 0 <;> rw [hb] at this <;> simp only [pair, hb] <;> simpa using this
    refine .bind (halves_does hL msg) fun out w le4 ho => .pure ?_
    refine ⟨_, digestHalves (pair.flatMap Elt.bytes),
      hck.mono (Build.le_trans (Build.le_trans le1 le3) le4), ho, rfl, fun _ => ?_⟩
    change (if p.toNat < 2 then some (digestHalves ((if p = 1 then [c', d', a', b'] else
      [a', b', c', d']).flatMap Elt.bytes)) else none) = _
    rw [Nat.pow_one, ← decided]
    split
    · rename_i lt
      have : p.getLsbD 0 = true ↔ p = 1 := by
        rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq, ← BitVec.toNat_inj]
        change _ ↔ p.toNat = 1
        omega
      simp only [pair, this]
    · rfl
  | kb k a b =>
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp arity.symm
    obtain _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ := h
    obtain ⟨kx, ky, rfl⟩ := List.length_eq_two.mp len
    have narrow {t : Build} {w : List Nat} {z : Elt} (h : Holds t w z) :
        Holds t (w.take 31) (z.setWidth 31) := by
      have := List.forall₂_take 31 h
      rwa [take_bits _ (by decide)] at this
    refine .bind (kb_operand_does hL kx hx) fun cx t le ⟨c1, hcx, e1⟩ =>
      .bind (kb_operand_does hL ky (Holds.mono hy le)) fun cy u le1 ⟨c2, hcy, e2⟩ => ?_
    have le2 := Build.le_trans le le1
    refine .bind (hL.arith k (narrow (Holds.mono hx le2)) (narrow (Holds.mono hy le2)))
      fun w v le3 ⟨z, hz, value⟩ => .wf fun wf => .pure ?_
    refine ⟨_, [z.setWidth 128], ((hcx.mono le1).append hcy).mono le3, .cons ?_ .nil, rfl, fun known => ?_⟩
    · have := pad_holds wf hz (by simp)
      convert this using 1
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      rw [getLsbD_ofBits _ _ hi, getD_bits, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    · obtain _ | ⟨fx, _ | ⟨fy, _⟩⟩ := known
      rw [e1 fx, e2 fy, ← Bool.decide_and]
      change (if x.toNat < KoalaBear.fieldSize ∧ y.toNat < KoalaBear.fieldSize then
        some [BitVec.ofNat 128 (kbValue k x.toNat y.toNat)] else none) = _
      rw [← decided]
      split
      · rename_i lt
        have p : KoalaBear.fieldSize < 2^31 := by decide
        have mod {u : Elt} (h : u.toNat < KoalaBear.fieldSize) : (u.setWidth 31).toNat = u.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        rw [mod lt.1, mod lt.2] at value
        congr 2
        refine BitVec.eq_of_toNat_eq ?_
        rw [← value lt.1 lt.2, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      · rfl

end BitcoinTape
