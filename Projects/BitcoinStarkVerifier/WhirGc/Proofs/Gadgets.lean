import Projects.BitcoinStarkVerifier.WhirGc.Model.Gadgets
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Run
import Mathlib.Data.List.GetD
import Mathlib.Order.Basic

/-! The small gadgets compute their Boolean functions on any operand wires. -/
namespace BitcoinTape

section
variable {s : Build}

theorem not_does {x : Nat} {a : Bool} (hx : Rd s x a) :
    Does (notWire x) s fun t w => Rd t w (!a) :=
  .wf fun wf => (request_does .xor hx (one_rd wf)).mono fun w t _ h => by
    simpa [Op.eval] using h

private theorem or_round {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    Does (orRound ws) s fun t out => ∃ cs, Rds t out cs ∧ cs.any id = bs.any id ∧
      out.length = (ws.length + 1) / 2 := by
  induction ws using orRound.induct generalizing s bs with
  | case1 x y rest ih =>
    obtain _ | ⟨hx, _ | ⟨hy, h⟩⟩ := h
    refine .bind (request_does .or hx hy) fun w t le hw => .bind (ih (Rds.mono h le)) fun out u le' r => .pure ?_
    obtain ⟨cs, r, any, len⟩ := r
    refine ⟨_ :: cs, .cons (hw.mono le') r, ?_, by simp only [List.length_cons, len]; omega⟩
    simp [Op.eval, any, Bool.or_assoc]
  | case2 ws hws =>
    have : orRound ws = pure ws := by
      match ws with
      | [] | [_] => rfl
      | x :: y :: rest => exact absurd rfl (hws x y rest)
    rw [this]
    refine .pure ⟨bs, h, rfl, ?_⟩
    match ws with
    | [] | [_] => simp
    | x :: y :: rest => exact absurd rfl (hws x y rest)

private theorem or_loop (n : Nat) {ws : List Nat} {bs : List Bool} (h : Rds s ws bs)
    (len : ws.length ≤ n) : Does (orLoop n ws) s fun t w => Rd t w (bs.any id) := by
  induction n generalizing s ws bs with
  | zero =>
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases h
    exact .wf fun wf => .pure (zero_rd wf)
  | succ n ih =>
    match ws, h with
    | [], .nil => exact .wf fun wf => .pure (zero_rd wf)
    | [w], .cons h .nil => exact .pure (by simpa using h)
    | x :: y :: rest, h =>
      refine .bind (or_round h) fun out t _ ⟨cs, r, any, l⟩ => ?_
      rw [← any]
      refine ih r ?_
      simp only [List.length_cons] at l len
      omega

theorem or_does {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    Does (orAll ws) s fun t w => Rd t w (bs.any id) := or_loop _ h (Nat.le_refl _)

theorem zero_does {ws : List Nat} {bs : List Bool} (h : Rds s ws bs) :
    Does (isZero ws) s fun t w => Rd t w (!bs.any id) :=
  .bind (or_does h) fun _ _ _ hw => not_does hw

theorem xor_does {xs ys : List Nat} {es bs : List Bool} (hx : Rds s xs es) (hy : Rds s ys bs) :
    Does (xorWords xs ys) s fun t out => Rds t out (List.zipWith Bool.xor es bs) := by
  induction xs generalizing s ys es bs with
  | nil => cases hx; exact .pure (by simp)
  | cons x xs ih =>
    obtain _ | ⟨h, hx⟩ := hx
    cases hy with
    | nil => exact .pure (by simp)
    | cons h' hy =>
      refine .bind (request_does .xor h h') fun w t le hw =>
        .bind (ih (Rds.mono hx le) (Rds.mono hy le)) fun out u le' r => .pure ?_
      exact .cons (hw.mono le') r

theorem mux_does {sel : Nat} {c : Bool} {xs ys : List Nat} {es bs : List Bool} (hs : Rd s sel c)
    (hx : Rds s xs es) (hy : Rds s ys bs) (len : es.length = bs.length) :
    Does (muxWords sel xs ys) s fun t out => Rds t out (if c then bs else es) := by
  induction xs generalizing s ys es bs with
  | nil =>
    cases hx
    cases hy with
    | nil => exact .pure (by simp)
    | cons => simp at len
  | cons x xs ih =>
    obtain _ | @⟨_, a, _, es, h, hx⟩ := hx
    cases hy with
    | nil => simp at len
    | @cons y b ys bs h' hy =>
      refine .bind (request_does .xor h h') fun d t le hd =>
        .bind (request_does .and (hs.mono le) hd) fun e u le1 he =>
        .bind (request_does .xor ((h.mono le).mono le1) he) fun w p le2 hw => ?_
      have le := Build.le_trans (Build.le_trans le le1) le2
      refine .bind (ih (hs.mono le) (Rds.mono hx le) (Rds.mono hy le) (by simpa using len))
        fun out q le3 r => .pure ?_
      have hw := hw.mono le3
      cases c
      · exact .cons (by simpa [Op.eval] using hw) r
      · refine .cons ?_ r
        have : Op.eval .xor a (Op.eval .and true (Op.eval .xor a b)) = b := by
          cases a <;> cases b <;> rfl
        rwa [this] at hw

/-- The output wire is the conjunction of its old value and all new checks. -/
theorem conjoin_does {ok : Nat} {a : Bool} {ws : List Nat} {bs : List Bool} (hok : Rd s ok a)
    (h : Rds s ws bs) : Does (conjoin ok ws) s fun t w => Rd t w (a && bs.all id) := by
  induction ws generalizing s ok a bs with
  | nil => cases h; exact .pure (by simpa using hok)
  | cons c cs ih =>
    obtain _ | ⟨h, hs⟩ := h
    refine .bind (request_does .and hok h) fun w t le hw => ?_
    refine (ih hw ?_).mono fun w u _ r => by simpa [Op.eval, Bool.and_assoc] using r
    exact Rds.mono hs le

end

/-- For every satisfying assignment the output wire is one exactly when it
was one before and every check wire is one. -/
theorem conjoin_sound {ok : Nat} {ws : List Nat} {s : Build} {v : Nat → Bool}
    (h : (conjoin ok ws s).2.Holds v) :
    s.Holds v ∧ (v (conjoin ok ws s).1 = true ↔ v ok = true ∧ ∀ w ∈ ws, v w = true) := by
  induction ws generalizing s ok with
  | nil => exact ⟨h, by simp [conjoin, pure]⟩
  | cons c cs ih =>
    obtain ⟨hs, r⟩ := ih (s := (request .and ok c s).2) (ok := (request .and ok c s).1) h
    obtain ⟨hs, e⟩ := request_sound _ _ _ _ hs
    refine ⟨hs, r.trans ?_⟩
    rw [e]
    simp [Op.eval, and_assoc]

/-! ### Words -/

section
variable {n : Nat}

@[simp] theorem length_bits (x : BitVec n) : (bitsOf x).length = n := by simp [bitsOf]

@[simp] theorem getElem_bits (x : BitVec n) (i : Nat) (h : i < (bitsOf x).length) :
    (bitsOf x)[i] = x.getLsbD i := by
  simp only [bitsOf, List.getElem_ofFn]

theorem getD_bits (x : BitVec n) (i : Nat) : (bitsOf x).getD i false = x.getLsbD i := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), getElem_bits]
  · rw [List.getD_eq_default _ _ (by simpa using h), BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem testBit_digits (bs : List Bool) (i : Nat) :
    (digits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [digits]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [digits, Nat.testBit_zero, Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, digits, show (b.toNat + 2 * digits bs) / 2 = digits bs by
        have := Bool.toNat_lt b; omega, ih]
      rfl

theorem getLsbD_ofBits (bs : List Bool) (i : Nat) (h : i < n) :
    (ofBits n bs).getLsbD i = bs.getD i false := by
  rw [ofBits, BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and, testBit_digits]

@[simp] theorem ofBits_bits (x : BitVec n) : ofBits n (bitsOf x) = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_ofBits _ _ hi, getD_bits]

theorem bits_ofBits {bs : List Bool} (h : bs.length = n) : bitsOf (ofBits n bs) = bs := by
  refine List.ext_getElem (by simp [h]) fun i hi hi' => ?_
  rw [getElem_bits, getLsbD_ofBits _ _ (by omega), List.getD_eq_getElem _ _ hi']

theorem bits_inj {x y : BitVec n} (h : bitsOf x = bitsOf y) : x = y := by
  rw [← ofBits_bits x, h, ofBits_bits]

theorem bits_xor (x y : BitVec n) : bitsOf (x ^^^ y) = List.zipWith Bool.xor (bitsOf x) (bitsOf y) := by
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp

theorem any_bits (x : BitVec n) : (bitsOf x).any id = decide (x ≠ 0) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hb, h⟩ rfl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp at h
  · intro h
    by_contra hn
    refine h (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    by_contra hb
    refine hn ⟨x.getLsbD i, List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩, by simpa using hb⟩

theorem constant_rds (x : BitVec n) {s : Build} (wf : s.WF) : Rds s (constant x) (bitsOf x) := by
  unfold constant
  generalize bitsOf x = bs
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    refine .cons ?_ ih
    cases b
    · exact zero_rd wf
    · exact one_rd wf

end

end BitcoinTape
