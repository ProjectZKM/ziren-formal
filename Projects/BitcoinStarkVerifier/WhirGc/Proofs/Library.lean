import Projects.BitcoinStarkVerifier.WhirGc.Model.Program
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Hash

/-! The recorded library implements field arithmetic, KoalaBear arithmetic and
the Blake3 compression function on arbitrary host wires. -/
open BitcoinTape BitcoinTape.Tower
open whir_gc.binary_tape
open Plonky3Lean.Spec.KoalaBear
open Proofs.BitcoinStarkVerifier.WhirGc

namespace BitcoinTape

/-! ### Field elements as bits -/

theorem Tower.length_code (k : Nat) (x : (level k).K) : (Tower.bits k x).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Tower.bits, List.length_append, ih, ih, pow_succ]; omega

theorem Tower.element_code (k : Nat) (x : (level k).K) : element k (Tower.bits k x) = x := by
  induction k with
  | zero =>
    have h : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by decide
    refine Eq.trans ?_ (h x)
    simp only [element, Tower.bits, List.headD_cons]
    congr
  | succ k ih =>
    rw [Tower.bits, element, ← length_code k (show (level k).Next from x).re, List.take_left,
      List.drop_left, ih, ih]
    rfl

theorem Tower.code_element (k : Nat) {bs : List Bool} (h : bs.length = 2^k) :
    Tower.bits k (element k bs) = bs := by
  induction k generalizing bs with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
    have : ∀ b : Bool, decide ((if b then (1 : ZMod 2) else 0) = 1) = b := by decide
    refine congrArg (fun b => [b]) (Eq.trans ?_ (this b))
    congr
  | succ k ih =>
    rw [pow_succ] at h
    change Tower.bits k (element k (bs.take (2^k))) ++ Tower.bits k (element k (bs.drop (2^k))) = bs
    rw [ih (by rw [List.length_take]; omega), ih (by rw [List.length_drop]; omega), List.take_append_drop]

private theorem card : Nat.card GF128 = 2^128 - 2 + 2 := (level 7).card.trans (by rfl)

-- Later proofs use only the field structure of the top level.
attribute [local irreducible] Tower.level

theorem Elt.bits_ofField (x : GF128) : bitsOf (Elt.ofField x) = Tower.bits 7 x :=
  bits_ofBits (Tower.length_code 7 x)

@[simp] theorem Elt.field_ofField (x : GF128) : (Elt.ofField x).field = x := by
  rw [Elt.field, Elt.bits_ofField, Tower.element_code]

@[simp] theorem Elt.ofField_field (x : Elt) : Elt.ofField x.field = x := by
  refine bits_inj ?_
  rw [Elt.bits_ofField, Elt.field, Tower.code_element 7 (length_bits x)]

theorem Elt.field_inj {x y : Elt} (h : x.field = y.field) : x = y := by
  rw [← x.ofField_field, h, y.ofField_field]

theorem Elt.field_mul (x y : Elt) : (x.mul y).field = x.field * y.field := Elt.field_ofField _

theorem Elt.field_inv (x : Elt) : (x.inv).field = x.field⁻¹ := Elt.field_ofField _

theorem Elt.field_xor (x y : Elt) : Elt.field (x ^^^ y) = x.field + y.field := by
  rw [Elt.field, bits_xor]
  exact Tower.element_xor 7 (length_bits x) (length_bits y)

theorem Elt.field_zero : Elt.field 0 = 0 := by
  have := Elt.field_xor 0 0
  rw [BitVec.xor_self] at this
  exact (add_eq_left.mp this.symm)

theorem Elt.mul_inv {x : Elt} (h : x ≠ 0) : (x.mul x.inv).field = 1 := by
  rw [Elt.field_mul, Elt.field_inv]
  have hf : x.field ≠ 0 := by
    intro e
    refine h (Elt.field_inj ?_)
    rw [e, Elt.field_zero]
  exact mul_inv_cancel₀ hf

private theorem pow_inv {K : Type} [Field K] [Finite K] (q : Nat) (hq : Nat.card K = q + 2) (h0 : q ≠ 0)
    (x : K) : x^q = x⁻¹ := by
  by_cases h : x = 0
  · rw [h, inv_zero, zero_pow h0]
  · refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h ?_)
    let := Fintype.ofFinite K
    have := FiniteField.pow_card x
    rw [← Nat.card_eq_fintype_card, hq] at this
    rw [← pow_succ, ← pow_succ, one_mul]
    exact this

theorem Elt.inv_pow (x : GF128) : x^(2^128 - 2) = x⁻¹ :=
  pow_inv (2^128 - 2) card (by decide) x

/-! ### Requirements on the library -/

/-- What the translator needs from its gadgets. The operands are any host
wires with the stated values. -/
structure Library.Good (L : Library) : Prop where
  product {s : Build} {wx wy : List Nat} {x y : Elt} : Holds s wx x → Holds s wy y →
    Does (L.product wx wy) s fun t out => Holds t out (x.mul y)
  square {s : Build} {wx : List Nat} {x : Elt} : Holds s wx x →
    Does (L.square wx) s fun t out => Holds t out (x.mul x)
  arith (op : KbOp) {s : Build} {wx wy : List Nat} {x y : BitVec 31} : Holds s wx x → Holds s wy y →
    Does (L.arith op wx wy) s fun t out => ∃ z : BitVec 31, Holds t out z ∧
      (x.toNat < KoalaBear.fieldSize → y.toNat < KoalaBear.fieldSize →
        z.toNat = kbValue op x.toNat y.toNat)
  canonical {s : Build} {wx : List Nat} {x : BitVec 31} : Holds s wx x →
    Does (L.canonical wx) s fun t w => Rd t w (decide (x.toNat < KoalaBear.fieldSize))
  compress : Compresses L.compress

/-! ### Recorded gadgets -/

private theorem split_map (v : Nat → Bool) {a m n : Nat} {xs ys : List Bool} (hx : xs.length = m)
    (h : (List.range' a (m + n)).map v = xs ++ ys) :
    (List.range' a m).map v = xs ∧ (List.range' (a + m) n).map v = ys := by
  rw [← List.range'_append_1, List.map_append] at h
  exact List.append_inj h (by simp [hx])

private theorem code_of {bs : List Bool} {f : GF128} (l : bs.length = 128) (h : element 7 bs = f) :
    bs = bitsOf (Elt.ofField f) := by
  rw [Elt.bits_ofField, ← h, Tower.code_element 7 l]

private theorem product_ordered : Ordered towerProduct := ordered_of (by decide +kernel)
private theorem square_ordered : Ordered towerSquare := ordered_of (by decide +kernel)

private theorem binary_does {c : Circuit} (hc : Ordered c) (len : c.inputs = 128 + 128)
    (out : c.out.length = 128) {f : GF128 → GF128 → GF128}
    (gates : ∀ v, c.Holds v → Tower.held v 7 c.out =
      f (Tower.held v 7 (List.range' 2 128)) (Tower.held v 7 (List.range' (2 + 128) 128)))
    {s : Build} {wx wy : List Nat} {x y : Elt} (hx : Holds s wx x) (hy : Holds s wy y) :
    Does (place c (wx ++ wy)) s fun t w => Holds t w (Elt.ofField (f x.field y.field)) := by
  refine (place_does c hc (List.rel_append hx hy) (by simp [len])).mono fun w t _ ⟨v, hv, input, r⟩ => ?_
  rw [len] at input
  obtain ⟨ix, iy⟩ := split_map v (by simp) input
  have e := gates v hv
  unfold Tower.held at e
  rw [ix, iy] at e
  rw [code_of (by rw [List.length_map]; exact out) e] at r
  exact r

theorem product_does {s : Build} {wx wy : List Nat} {x y : Elt} (hx : Holds s wx x)
    (hy : Holds s wy y) :
    Does (place towerProduct (wx ++ wy)) s fun t out => Holds t out (x.mul y) :=
  binary_does (f := (· * ·)) product_ordered rfl rfl (fun _ hv => Tower.product_gates hv) hx hy

private theorem unary_does {c : Circuit} (hc : Ordered c) (len : c.inputs = 128)
    (out : c.out.length = 128) {f : GF128 → GF128}
    (gates : ∀ v, c.Holds v → Tower.held v 7 c.out = f (Tower.held v 7 (List.range' 2 128)))
    {s : Build} {wx : List Nat} {x : Elt} (hx : Holds s wx x) :
    Does (place c wx) s fun t w => Holds t w (Elt.ofField (f x.field)) := by
  refine (place_does c hc hx (by simp [len])).mono fun w t _ ⟨v, hv, input, r⟩ => ?_
  rw [len] at input
  have e := gates v hv
  unfold Tower.held at e
  rw [input] at e
  rw [code_of (by rw [List.length_map]; exact out) e] at r
  exact r

theorem square_does {s : Build} {wx : List Nat} {x : Elt} (hx : Holds s wx x) :
    Does (place towerSquare wx) s fun t out => Holds t out (x.mul x) :=
  unary_does (f := fun a => a * a) square_ordered rfl rfl
    (fun _ hv => (Tower.square_gates hv).trans (pow_two _)) hx

theorem word_bits {n : Nat} (v : Nat → Bool) {ws : List Nat} {x : BitVec n}
    (h : ws.map v = bitsOf x) : word v ws = x.toNat := by
  have e : ofBits n (ws.map v) = x := by rw [h, ofBits_bits]
  have l : ws.length = n := by simpa using congrArg List.length h
  have lt := Gates.word_lt v ws
  rw [l] at lt
  rw [← e, ofBits, BitVec.toNat_ofNat, ← Mixer.word_eq, Nat.mod_eq_of_lt lt]

private theorem circuit_ordered (op : KbOp) : Ordered (circuit op) :=
  ordered_of (by cases op <;> decide +kernel)

private theorem out_length (op : KbOp) : (circuit op).out.length = 31 := by cases op <;> rfl

theorem arith_does (op : KbOp) {s : Build} {wx wy : List Nat} {x y : BitVec 31} (hx : Holds s wx x)
    (hy : Holds s wy y) :
    Does (place (circuit op) (wx ++ wy)) s fun t out => ∃ z : BitVec 31, Holds t out z ∧
      (x.toNat < KoalaBear.fieldSize → y.toNat < KoalaBear.fieldSize →
        z.toNat = kbValue op x.toNat y.toNat) := by
  have len : (circuit op).inputs = 31 + 31 := by cases op <;> rfl
  refine (place_does _ (circuit_ordered op) (List.rel_append hx hy) (by simp [len])).mono
    fun out t _ ⟨v, hv, input, r⟩ => ?_
  rw [len] at input
  obtain ⟨ix, iy⟩ := split_map v (by simp) input
  have l : ((circuit op).out.map v).length = 31 := by rw [List.length_map, out_length]
  have e := (bits_ofBits l).symm
  refine ⟨ofBits 31 ((circuit op).out.map v), by change Rds _ _ _; rw [← e]; exact r, fun bx bound => ?_⟩
  have ex : word v lhs = x.toNat := word_bits v ix
  have ey : word v rhs = y.toNat := word_bits v iy
  rw [← word_bits v e, ← ex, ← ey]
  rw [← ex] at bx
  rw [← ey] at bound
  cases op
  · exact Netlist.adder_correct hv bx bound
  · exact Netlist.subtractor_correct hv bx bound
  · exact Netlist.multiplier_correct hv

theorem canonical_does {s : Build} {wx : List Nat} {x : BitVec 31} (hx : Holds s wx x) :
    Does (recorded.canonical wx) s fun t w => Rd t w (decide (x.toNat < KoalaBear.fieldSize)) := by
  refine .bind (place_does canonicalTest (ordered_of (by decide +kernel)) hx (by simp; rfl))
    fun out t _ ⟨v, hv, input, r⟩ => .pure ?_
  have e := Netlist.canonical_test hv
  rw [show word v lhs = x.toNat from word_bits v input] at e
  obtain ⟨w, hw⟩ : ∃ w, canonicalTest.out = [w] := ⟨_, rfl⟩
  rw [hw] at e r
  obtain _ | ⟨h, r⟩ := r
  cases r
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← e]
  cases hb : v w <;> simp [word, hb]

theorem recorded_good : recorded.Good where
  product := product_does
  square := square_does
  arith := arith_does
  canonical := canonical_does
  compress hc hb lc lb counter len flags := compress_does hc hb lc lb counter len flags

/-! ### Inversion -/

/-- The exponents of the argument on the words computed so far. -/
private def exponent (es : List Nat) : Link → List Nat
  | .square x => es ++ [2 * es.getD x 0]
  | .product x y => es ++ [es.getD x 0 + es.getD y 0]

private def reads (n : Nat) : List Link → Bool
  | [] => true
  | .square x :: ls => decide (x < n) && reads (n+1) ls
  | .product x y :: ls => decide (x < n) && decide (y < n) && reads (n+1) ls

private theorem links_does {L : Library} (hL : L.Good) (x : Elt) (ls : List Link) {s : Build}
    {env : List (List Nat)} {es : List Nat}
    (h : List.Forall₂ (fun w e => Holds s w (Elt.ofField (x.field^e))) env es)
    (hr : reads es.length ls = true) :
    Does (foldWires L.link env ls) s fun t env =>
      List.Forall₂ (fun w e => Holds t w (Elt.ofField (x.field^e))) env (ls.foldl exponent es) := by
  induction ls generalizing s env es with
  | nil => exact .pure h
  | cons l ls ih =>
    have get {i : Nat} (hi : i < es.length) :
        Holds s (env.getD i []) (Elt.ofField (x.field^(es.getD i 0))) := by
      have hw : i < env.length := by rw [h.length_eq]; exact hi
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hw]
      exact h.get hw hi
    have keep {t : Build} (le : s ≤ t) {w : List Nat} {e : Nat}
        (hw : Holds t w (Elt.ofField (x.field^e))) :
        List.Forall₂ (fun w e => Holds t w (Elt.ofField (x.field^e))) (env ++ [w]) (es ++ [e]) :=
      List.rel_append (h.imp fun _ _ h => Holds.mono h le) (.cons hw .nil)
    cases l with
    | square i =>
      simp only [reads, Bool.and_eq_true, decide_eq_true_eq] at hr
      refine .bind (.bind (hL.square (get hr.1)) fun w t le hw => .pure (keep le ?_)) fun env t _ h =>
        ih h (by simpa [exponent] using hr.2)
      rwa [Elt.mul, Elt.field_ofField, ← pow_add, ← two_mul] at hw
    | product i j =>
      simp only [reads, Bool.and_eq_true, decide_eq_true_eq] at hr
      refine .bind (.bind (hL.product (get hr.1.1) (get hr.1.2)) fun w t le hw => .pure (keep le ?_))
        fun env t _ h => ih h (by simpa [exponent] using hr.2)
      rwa [Elt.mul, Elt.field_ofField, Elt.field_ofField, ← pow_add] at hw

/-- The recorded chain raises to the power 2^128 - 2, so it inverts. It maps
zero to zero. -/
theorem inverse_does {L : Library} (hL : L.Good) {s : Build} {wx : List Nat} {x : Elt}
    (hx : Holds s wx x) : Does (L.inverse wx) s fun t out => Holds t out x.inv := by
  refine .bind (links_does hL x inversion (es := [1]) (.cons ?_ .nil) (by decide +kernel))
    fun env t _ h => .pure ?_
  · rwa [pow_one, Elt.ofField_field]
  · obtain ⟨es, e⟩ : ∃ es, inversion.foldl exponent [1] = es ++ [2^128 - 2] :=
      ⟨(inversion.foldl exponent [1]).dropLast, by decide +kernel⟩
    rw [e] at h
    have last := List.forall₂_reverse_iff.mpr h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at last
    obtain ⟨w, ws, hb, _, top⟩ := List.forall₂_cons_right_iff.mp last
    have : env.getLastD [] = w := by
      rw [← List.reverse_reverse env, top]
      simp [List.getLastD_eq_getLast?]
    rw [Elt.inv_pow] at hb
    rw [this]
    exact hb

end BitcoinTape
