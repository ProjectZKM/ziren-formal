import Projects.BitVMNode.Assert.Model
import Projects.BitVMNode.Circuits.Operator

/-! What the scripts decide, stated on the values they read. -/

set_option linter.deprecated false

namespace BitVM.Assert
open BitVM.Circuits.Sha256 (Bytes)
open BitVM.Circuits.LightModel (OperatorOutput)

variable {K S : Type}

/-! ### The pubin-disprove leaf -/

/-- Connector D cannot be spent through the pubin-disprove leaf with the given
public input, assertion and preimages exactly when the constant is the one of
the script, `x_d` is the commitment to the public input, and the bitmap has
the bit of every hashlock that its preimage slot opens. -/
theorem disputable_false (P : Prims K S) (constant : Bytes) (hashlocks : List Bytes)
    (pubin assertion : Bytes) (pre : List Bytes) :
    disputable P constant hashlocks pubin assertion pre = false ↔
      segment 1 pubin = constant ∧ segment 2 assertion = P.commit pubin ∧
      ∀ i < hashlocks.length, P.hash160 (pre.getD i []) = hashlocks.getD i [] →
        mapBit (segment 2 pubin) i = true := by
  simp only [disputable, bitmapOk, constantOk, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨hb, hc⟩, hx⟩
    refine ⟨hc, hx, fun i hi ho => ?_⟩
    rcases hb i hi with h | h
    · exact h
    · exact absurd ho h
  · rintro ⟨hc, hx, hb⟩
    refine ⟨⟨fun i hi => ?_, hc⟩, hx⟩
    by_cases ho : P.hash160 (pre.getD i []) = hashlocks.getD i []
    · exact .inl (hb i hi ho)
    · exact .inr ho

/-- The leaf accepts exactly a signed public input and a signed assertion that
disagree in one of the three ways, with one preimage slot per hashlock. -/
theorem pubinLeaf_iff (P : Prims K S) (pubinKey assertKey : K) (constant : Bytes)
    (hashlocks : List Bytes) (pubin : Bytes) (pubinSig : S) (assertion : Bytes) (assertSig : S)
    (pre : List Bytes) :
    pubinLeaf P pubinKey assertKey constant hashlocks pubin pubinSig assertion assertSig pre = true ↔
      P.wots pubinKey pubin pubinSig = true ∧ P.wots assertKey assertion assertSig = true ∧
      pre.length = hashlocks.length ∧
      (segment 1 pubin ≠ constant ∨ segment 2 assertion ≠ P.commit pubin ∨
        ∃ i < hashlocks.length, P.hash160 (pre.getD i []) = hashlocks.getD i [] ∧
          mapBit (segment 2 pubin) i = false) := by
  have key : disputable P constant hashlocks pubin assertion pre = true ↔
      (segment 1 pubin ≠ constant ∨ segment 2 assertion ≠ P.commit pubin ∨
        ∃ i < hashlocks.length, P.hash160 (pre.getD i []) = hashlocks.getD i [] ∧
          mapBit (segment 2 pubin) i = false) := by
    rw [← Bool.not_eq_false, disputable_false]
    constructor
    · intro h
      by_contra hn
      simp only [not_or, not_not, not_exists, not_and, Bool.not_eq_false] at hn
      exact h ⟨hn.1, hn.2.1, fun i hi ho => hn.2.2 i hi ho⟩
    · rintro (h | h | ⟨i, hi, ho, hb⟩) ⟨h1, h2, h3⟩
      · exact h h1
      · exact h h2
      · rw [h3 i hi ho] at hb; exact absurd hb (by simp)
  simp only [pubinLeaf, Bool.and_eq_true, decide_eq_true_eq, key, and_assoc]

/-! ### The labels of a verifier -/

/-- Accepted labels are the labels of the asserted bits: on every wire the
label opens the true hash when the bit of the assertion is one and the false
hash when it is zero. -/
theorem labels_sound (P : Prims K S) (wires : List (Bytes × Bytes)) (labels : List Bytes)
    (assertion : Bytes) (h : labelsOk P wires labels assertion = true) :
    labels.length = wires.length ∧ ∀ k < wires.length,
      P.hash160 (labels.getD k []) =
        if wireBit assertion k = true then (wires.getD k ([], [])).1
        else (wires.getD k ([], [])).2 := by
  simp only [labelsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have := h.2 k hk
  split at this
  · rename_i ht
    rw [if_pos this, ht]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [if_neg (by rw [this.2]; simp), this.1]

/-! ### The committed bytes -/

theorem leBytes_length : ∀ k n, (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [leBytes, leBytes_length k]

/-- Bit `r` of byte `j` of the encoding is bit `8 * j + r` of the number. -/
theorem leBytes_bit : ∀ (k n j r : Nat), ((leBytes k n).getD j 0).testBit r =
    (decide (j < k ∧ r < 8) && n.testBit (8 * j + r))
  | 0, n, j, r => by simp [leBytes]
  | k + 1, n, 0, r => by
    have : n % 256 = n % 2 ^ 8 := rfl
    simp [leBytes, this, Nat.testBit_mod_two_pow]
  | k + 1, n, j + 1, r => by
    have t : (n / 256).testBit (8 * j + r) = n.testBit (8 * (j + 1) + r) := by
      rw [show n / 256 = n / 2 ^ 8 from rfl, Nat.testBit_div_two_pow]
      congr 1
      omega
    rw [show leBytes (k + 1) n = n % 256 :: leBytes k (n / 256) from rfl, List.getD_cons_succ,
      leBytes_bit k (n / 256) j r, t]
    simp only [Nat.add_lt_add_iff_right]

/-- The bitmap of the committed bytes is the bitmap of the run, on the 256
positions it has. -/
theorem mapBit_leBytes (n i : Nat) (hi : i < 256) : mapBit (leBytes 32 n) i = n.testBit i := by
  have h8 : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  have hlt : i / 8 < 32 ∧ i % 8 < 8 := ⟨by omega, Nat.mod_lt _ (by omega)⟩
  rw [mapBit, leBytes_bit, h8]
  simp [hlt]

theorem segment_zero (a b : Bytes) (ha : a.length = 32) : segment 0 (a ++ b) = a := by
  simp [segment, List.take_left' ha]

theorem segment_self (a : Bytes) (ha : a.length = 32) : segment 0 a = a := by
  simp [segment, List.take_of_length_le (le_of_eq ha)]

theorem segment_succ (i : Nat) (a b : Bytes) (ha : a.length = 32) :
    segment (i + 1) (a ++ b) = segment i b := by
  have : 32 * (i + 1) = a.length + 32 * i := by rw [ha]; ring
  simp only [segment, this, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
    List.nil_append, Nat.add_sub_cancel_left]

/-- The three parts of the committed bytes. -/
theorem publicValues_parts (out : OperatorOutput) (hb : out.best.length = 32)
    (hc : out.constant.length = 32) :
    segment 0 (publicValues out) = out.best ∧ segment 1 (publicValues out) = out.constant ∧
      segment 2 (publicValues out) = leBytes 32 out.included := by
  refine ⟨?_, ?_, ?_⟩
  · rw [publicValues, List.append_assoc, segment_zero _ _ hb]
  · rw [publicValues, List.append_assoc, segment_succ 0 _ _ hb, segment_zero _ _ hc]
  · rw [publicValues, List.append_assoc, segment_succ 1 _ _ hb, segment_succ 0 _ _ hc,
      segment_self _ (leBytes_length 32 _)]

/-! ### Accepted and rejected witnesses -/

/-- Stand-in functions. The hashlock of a value is the value, the commitment
is the first 32 bytes, and every signature passes. -/
def toy : Prims Unit Unit := ⟨fun x => x, fun x => x.take 32, fun _ _ _ => true⟩

/-- A guest public input with block hash `1 ... 1`, constant `2 ... 2` and the
given first bitmap byte. -/
def toyPubin (bitmap : Nat) : Bytes :=
  List.replicate 32 1 ++ List.replicate 32 2 ++ [bitmap] ++ List.replicate 31 0

/-- An assertion whose `x_d` is the commitment to a public input that starts
with the given byte. -/
def toyAssertion (first : Nat) : Bytes := List.replicate 64 0 ++ [first] ++ List.replicate 31 1

/-- Not contestable: the constant and the commitment agree and the bitmap has
the bit of the one opened hashlock. A clear bit is fine when the slot does
not open the hashlock. -/
theorem example_clean :
    disputable toy (List.replicate 32 2) [[5], [6]] (toyPubin 1) (toyAssertion 1) [[5], []] =
      false ∧
    disputable toy (List.replicate 32 2) [[5], [6]] (toyPubin 3) (toyAssertion 1) [[5], [6]] =
      false := by
  decide +kernel

/-- Contestable: another constant, another commitment, and an opened
hashlock whose bit is clear. Without the preimage slots the leaf fails. -/
theorem example_disputed :
    disputable toy (List.replicate 32 3) [[5], [6]] (toyPubin 1) (toyAssertion 1) [[5], []] =
      true ∧
    disputable toy (List.replicate 32 2) [[5], [6]] (toyPubin 1) (toyAssertion 9) [[5], []] =
      true ∧
    disputable toy (List.replicate 32 2) [[5], [6]] (toyPubin 1) (toyAssertion 1) [[5], [6]] =
      true ∧
    pubinLeaf toy () () (List.replicate 32 2) [[5], [6]] (toyPubin 1) () (toyAssertion 1) ()
      [[5], [6]] = true ∧
    pubinLeaf toy () () (List.replicate 32 2) [[5], [6]] (toyPubin 1) () (toyAssertion 1) ()
      [[5]] = false := by
  decide +kernel

/-- Labels: two wires of an assertion whose first byte is 1. The true label
of wire 0 and the false label of wire 1 pass. The false label of wire 0
fails, and so does a label that opens neither hash. -/
theorem example_labels :
    labelsOk toy [([10], [11]), ([12], [13])] [[10], [13]] [1] = true ∧
    labelsOk toy [([10], [11]), ([12], [13])] [[11], [13]] [1] = false ∧
    labelsOk toy [([10], [11]), ([12], [13])] [[10], [14]] [1] = false ∧
    labelsOk toy [([10], [11]), ([12], [13])] [[10]] [1] = false := by
  decide +kernel

end BitVM.Assert
