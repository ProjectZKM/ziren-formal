module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Lean.Elab.Tactic.Basic

/-!
# Straight-line programs in packed tables

A table holds one operation in each word. The value of an entry is its operation applied to
the values of earlier entries. `agree` compares two tables entry by entry, up to the order of
the operands of a sum or product, operations on constants, and sums and products with zero
and one. It is a Boolean function that the kernel evaluates with a few word accesses for each
entry. `agree_sound` states that compared entries have the same value over every field in
which the modulus of the constants is zero.
-/

@[expose] public noncomputable section
namespace Lib.StraightLine

/-- Evaluate a number before it is used. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- Words of a fixed width, 256 to a leaf. -/
inductive Tree where
  | leaf (x : Nat)
  | node (l r : Tree)

/-- Word `i` of a tree of depth `k`, for words of `w` bits. The functions of `Nat` are
called by name here and below, which spares the kernel their instances. -/
def Tree.get (w i : Nat) (t : Tree) : Nat → Nat :=
  Tree.rec
    (fun x _ => Nat.mod (Nat.shiftRight x (Nat.mul w (Nat.mod i 256))) (Nat.pow 2 w))
    (fun _ _ l r k => force (Nat.pred k) fun k =>
      match Nat.beq (Nat.mod (Nat.shiftRight i (Nat.add k 8)) 2) 0 with
      | true => l k
      | false => r k) t

/-- A word has a code of four bits, a rule of four bits and then fields of `bits` bits. -/
structure Table where
  bits : Nat
  fields : Nat
  depth : Nat
  tree : Tree

def Table.word (t : Table) (i : Nat) : Nat :=
  force i fun i => t.tree.get (Nat.add 8 (Nat.mul t.fields t.bits)) i t.depth

/-- Constants, as words of 32 bits. -/
structure Consts where
  depth : Nat
  tree : Tree

def Consts.get (t : Consts) (i : Nat) : Nat := force i fun i => t.tree.get 32 i t.depth

/-- The code of a word. -/
def code (w : Nat) : Nat := Nat.mod w 16

/-- The rule of a word, a hint for the comparison. -/
def choice (w : Nat) : Nat := Nat.mod (Nat.shiftRight w 4) 16

/-- Field `j` of a word. -/
def Table.field (t : Table) (w j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight w (Nat.add 8 (Nat.mul j t.bits))) (Nat.pow 2 t.bits)

variable {K : Type} [Field K]

/-- The value of an entry. Codes: 0 the constant with the index of the first field, 1 the
input with the index and the kind of the two fields, 2 to 5 the sum, difference, product and
negation of entries. An operand that is not an earlier entry counts as zero. -/
def Table.value (t : Table) (consts : Consts) (input : Nat → Nat → K) (i : Nat) : K :=
  let w := t.word i
  let x := t.field w 0
  let y := t.field w 1
  let arg (j : Nat) : K := if _h : j < i then t.value consts input j else 0
  match code w with
  | 0 => (consts.get x : Nat)
  | 1 => input y x
  | 2 => arg x + arg y
  | 3 => arg x - arg y
  | 4 => arg x * arg y
  | 5 => -arg x
  | _ => 0
termination_by i

/-- The constant at an entry, if it is one. -/
def Table.const? (t : Table) (consts : Consts) (i : Nat) : Option Nat :=
  force (t.word i) fun w =>
    match code w with
    | 0 => some (consts.get (t.field w 0))
    | _ => none

def isConst (t : Table) (consts : Consts) (n i : Nat) : Bool :=
  match t.const? consts i with
  | some k => Nat.beq k n
  | none => false

/-- The entry `c` is the input with index `x` and kind `y`. -/
def exactInput (t : Table) (x y c : Nat) : Bool :=
  force (t.word c) fun w =>
    Nat.beq (code w) 1 && Nat.beq (t.field w 0) x && Nat.beq (t.field w 1) y

/-- The entry `c` is the code `o` on the entries `x` and `y`, in this order. -/
def exact (t : Table) (o x y c : Nat) : Bool :=
  force (t.word c) fun w =>
    Nat.beq (code w) o && Nat.beq (t.field w 0) x && Nat.beq (t.field w 1) y &&
      Nat.blt x c && Nat.blt y c

def exactNeg (t : Table) (x c : Nat) : Bool :=
  force (t.word c) fun w =>
    Nat.beq (code w) 5 && Nat.beq (t.field w 0) x && Nat.blt x c

/-- The constant at `c` is the code `o` on the constants at `x` and `y`. -/
def folded (t : Table) (consts : Consts) (p o x y c : Nat) : Bool :=
  match t.const? consts x, t.const? consts y, t.const? consts c with
  | some a, some b, some d =>
    match o with
    | 2 => Nat.beq ((a + b) % p) (d % p)
    | 3 => Nat.beq (a % p) ((d + b) % p)
    | 4 => Nat.beq (a * b % p) (d % p)
    | 5 => Nat.beq ((d + a) % p) 0
    | _ => false
  | _, _, _ => false

/-- The entry `c` is the code `o` on `x` and a constant opposite to the constant at `y`. -/
def shifted (t : Table) (consts : Consts) (p o x y c : Nat) : Bool :=
  force (t.word c) fun w =>
    Nat.beq (code w) o && Nat.beq (t.field w 0) x && Nat.blt x c &&
      Nat.blt (t.field w 1) c &&
      match t.const? consts y, t.const? consts (t.field w 1) with
      | some a, some b => Nat.beq ((a + b) % p) 0
      | _, _ => false

/-- The entry `c` is the difference of `x` and the entry whose negation is at `y`. -/
def minus (t : Table) (x y c : Nat) : Bool :=
  force (t.word y) fun w =>
    Nat.beq (code w) 5 && Nat.blt (t.field w 0) y && exact t 3 x (t.field w 0) c

/-- By the rule `r`, the entry `c` has the value of the code `o` on the entries `x` and `y`. -/
def rule (t : Table) (consts : Consts) (p r o x y c : Nat) : Bool :=
  match o with
  | 2 => match r with
    | 0 => exact t 2 x y c
    | 1 => exact t 2 y x c
    | 2 => isConst t consts 0 y && Nat.beq c x
    | 3 => isConst t consts 0 x && Nat.beq c y
    | 4 => shifted t consts p 3 x y c
    | 5 => shifted t consts p 3 y x c
    | 6 => minus t x y c
    | 7 => minus t y x c
    | _ => folded t consts p 2 x y c
  | 3 => match r with
    | 0 => exact t 3 x y c
    | 2 => isConst t consts 0 y && Nat.beq c x
    | 3 => isConst t consts 0 x && exactNeg t y c
    | 4 => shifted t consts p 2 x y c
    | _ => folded t consts p 3 x y c
  | 4 => match r with
    | 0 => exact t 4 x y c
    | 1 => exact t 4 y x c
    | 2 => isConst t consts 1 y && Nat.beq c x
    | 3 => isConst t consts 1 x && Nat.beq c y
    | 4 => isConst t consts 0 x && isConst t consts 0 c
    | 5 => isConst t consts 0 y && isConst t consts 0 c
    | _ => folded t consts p 4 x y c
  | 5 => match r with
    | 0 => exactNeg t x c
    | _ => folded t consts p 5 x x c
  | _ => false

/-- Value of a code on two values. -/
def apply (o : Nat) (x y : K) : K :=
  match o with
  | 2 => x + y
  | 3 => x - y
  | 4 => x * y
  | 5 => -x
  | _ => 0

theorem const_value {t : Table} {consts : Consts} {i k : Nat} (input : Nat → Nat → K)
    (h : t.const? consts i = some k) : t.value consts input i = (k : K) := by
  rw [Table.value]
  simp only [Table.const?, force_eq] at h
  split at h
  · rename_i e
    simp only [e]
    exact congrArg _ (Option.some.inj h)
  · exact absurd h (by simp)

theorem isConst_value {t : Table} {consts : Consts} {n i : Nat} (input : Nat → Nat → K)
    (h : isConst t consts n i = true) : t.value consts input i = (n : K) := by
  rw [isConst] at h
  split at h
  · rename_i e
    rw [const_value input e, Nat.eq_of_beq_eq_true h]
  · exact absurd h (by simp)

theorem exactInput_value {t : Table} {consts : Consts} {x y c : Nat} (input : Nat → Nat → K)
    (h : exactInput t x y c = true) : t.value consts input c = input y x := by
  simp only [exactInput, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  rw [Table.value]
  simp only [Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]

theorem exact_value {t : Table} {consts : Consts} {o x y c : Nat} (input : Nat → Nat → K)
    (ho : o = 2 ∨ o = 3 ∨ o = 4) (h : exact t o x y c = true) :
    t.value consts input c = apply o (t.value consts input x) (t.value consts input y) := by
  simp only [exact, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e0 := Nat.eq_of_beq_eq_true h0
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have l3 : x < c := by simpa using h3
  have l4 : y < c := by simpa using h4
  rw [Table.value]
  simp only [e0, e1, e2, l3, l4, ↓reduceDIte]
  rcases ho with rfl | rfl | rfl <;> rfl

theorem exactNeg_value {t : Table} {consts : Consts} {x c : Nat} (input : Nat → Nat → K)
    (h : exactNeg t x c = true) : t.value consts input c = -t.value consts input x := by
  simp only [exactNeg, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h3⟩ := h
  have e0 := Nat.eq_of_beq_eq_true h0
  have e1 := Nat.eq_of_beq_eq_true h1
  have l3 : x < c := by simpa using h3
  rw [Table.value]
  simp only [e0, e1, l3, ↓reduceDIte]

theorem cast_mod {p : Nat} (hp : (p : K) = 0) (n : Nat) : ((n % p : Nat) : K) = n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

theorem cast_eq {p : Nat} (hp : (p : K) = 0) {a b : Nat} (h : Nat.beq (a % p) (b % p) = true) :
    (a : K) = b := by
  rw [← cast_mod hp a, Nat.eq_of_beq_eq_true h, cast_mod hp]

theorem folded_value {t : Table} {consts : Consts} {p o x y c : Nat} (hp : (p : K) = 0)
    (input : Nat → Nat → K) (h : folded t consts p o x y c = true) :
    t.value consts input c = apply o (t.value consts input x) (t.value consts input y) := by
  unfold folded at h
  split at h
  · rename_i a b d ha hb hd
    rw [const_value input ha, const_value input hb, const_value input hd]
    split at h
    · have := cast_eq hp h; push_cast at this; simp only [apply]; exact this.symm
    · have := cast_eq hp h; push_cast at this; simp only [apply]; linear_combination -this
    · have := cast_eq hp h; push_cast at this; simp only [apply]; exact this.symm
    · have := cast_mod hp (d + a)
      rw [Nat.eq_of_beq_eq_true h] at this
      push_cast at this; simp only [apply]; linear_combination -this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem shifted_value {t : Table} {consts : Consts} {p o x y c : Nat} (hp : (p : K) = 0)
    (input : Nat → Nat → K) (ho : o = 2 ∨ o = 3) (h : shifted t consts p o x y c = true) :
    t.value consts input c = if o = 2 then t.value consts input x - t.value consts input y
      else t.value consts input x + t.value consts input y := by
  simp only [shifted, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e0 := Nat.eq_of_beq_eq_true h0
  have e1 := Nat.eq_of_beq_eq_true h1
  have l2 : x < c := by simpa using h2
  have l3 : t.field (t.word c) 1 < c := by simpa using h3
  split at h4
  · rename_i a b ha hb
    have z := cast_mod hp (a + b)
    rw [Nat.eq_of_beq_eq_true h4] at z
    push_cast at z
    rw [const_value input ha, Table.value]
    simp only [e0, e1, l2, l3, ↓reduceDIte, const_value input hb]
    rcases ho with rfl | rfl
    · simp only [↓reduceIte]; linear_combination -z
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; linear_combination z
  · exact absurd h4 (by simp)

theorem minus_value {t : Table} {consts : Consts} {x y c : Nat} (input : Nat → Nat → K)
    (h : minus t x y c = true) :
    t.value consts input c = t.value consts input x + t.value consts input y := by
  simp only [minus, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have l : t.field (t.word y) 0 < y := by simpa using h1
  have e : t.value consts input y = -t.value consts input (t.field (t.word y) 0) := by
    rw [Table.value]
    simp only [Nat.eq_of_beq_eq_true h0, l, ↓reduceDIte]
  rw [exact_value input (by simp) h2, e]
  simp only [apply, sub_eq_add_neg]

theorem rule_value {t : Table} {consts : Consts} {p r o x y c : Nat} (hp : (p : K) = 0)
    (input : Nat → Nat → K) (h : rule t consts p r o x y c = true) :
    t.value consts input c = apply o (t.value consts input x) (t.value consts input y) := by
  have unit : ∀ {n a b : Nat}, (isConst t consts n a && Nat.beq c b) = true →
      t.value consts input a = (n : K) ∧ c = b := fun h => by
    rw [Bool.and_eq_true] at h
    exact ⟨isConst_value input h.1, Nat.eq_of_beq_eq_true h.2⟩
  unfold rule at h
  split at h
  · split at h
    · exact exact_value input (by simp) h
    · rw [exact_value input (by simp) h]; exact add_comm _ _
    · obtain ⟨e, rfl⟩ := unit h; simp only [apply, e]; push_cast; ring
    · obtain ⟨e, rfl⟩ := unit h; simp only [apply, e]; push_cast; ring
    · simpa [apply] using shifted_value hp input (by simp) h
    · rw [shifted_value hp input (by simp) h]; simp only [apply, Nat.reduceEqDiff, ↓reduceIte]; ring
    · exact minus_value input h
    · rw [minus_value input h]; exact add_comm _ _
    · exact folded_value hp input h
  · split at h
    · exact exact_value input (by simp) h
    · obtain ⟨e, rfl⟩ := unit h; simp only [apply, e]; push_cast; ring
    · rw [Bool.and_eq_true] at h
      rw [exactNeg_value input h.2]; simp only [apply, isConst_value input h.1]; push_cast; ring
    · simpa [apply] using shifted_value hp input (by simp) h
    · exact folded_value hp input h
  · split at h
    · exact exact_value input (by simp) h
    · rw [exact_value input (by simp) h]; exact mul_comm _ _
    · obtain ⟨e, rfl⟩ := unit h; simp only [apply, e]; push_cast; ring
    · obtain ⟨e, rfl⟩ := unit h; simp only [apply, e]; push_cast; ring
    · rw [Bool.and_eq_true] at h
      simp only [apply, isConst_value input h.1, isConst_value input h.2]; push_cast; ring
    · rw [Bool.and_eq_true] at h
      simp only [apply, isConst_value input h.1, isConst_value input h.2]; push_cast; ring
    · exact folded_value hp input h
  · split at h
    · exact exactNeg_value input h
    · exact (folded_value (y := x) hp input h :)
  · exact absurd h (by simp)

/-- By the rule `r i`, the entry `i` of `s` has the value of the entry `f i` of `t`. Inputs of a kind in `zero`
count as zero in `s`. -/
def agree (s t : Table) (consts : Consts) (p : Nat) (zero : Nat → Bool)
    (f r : Nat → Nat) (i : Nat) : Bool :=
  force (s.word i) fun w =>
    match code w with
    | 0 => match t.const? consts (f i) with
      | some k => Nat.beq k (consts.get (s.field w 0))
      | none => false
    | 1 => match zero (s.field w 1) with
      | true => isConst t consts 0 (f i)
      | false => exactInput t (s.field w 0) (s.field w 1) (f i)
    | 5 => Nat.blt (s.field w 0) i && force (f (s.field w 0)) fun x =>
        rule t consts p (r i) 5 x x (f i)
    | o => Nat.blt (s.field w 0) i && Nat.blt (s.field w 1) i &&
        force (f (s.field w 0)) fun x => force (f (s.field w 1)) fun y =>
          force (f i) fun c => rule t consts p (r i) o x y c

/-- Check the entries below `n`. -/
def below (n : Nat) (c : Nat → Bool) : Bool := Nat.rec true (fun i r => c i && r) n

theorem below_iff {n : Nat} {c : Nat → Bool} (h : below n c = true) : ∀ i < n, c i = true := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have h' : (c n && below n c) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h'.2 i hi
    · exact h'.1

/-- Check `m` entries from `a`. -/
def span (a m : Nat) (c : Nat → Bool) : Bool := Nat.rec true (fun i r => c (Nat.add a i) && r) m

theorem below_add {a m : Nat} {c : Nat → Bool} (h : below a c = true) (h' : span a m c = true) :
    below (a + m) c = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have s : (c (a + m) && span a m c) = true := h'
    rw [Bool.and_eq_true] at s
    change (c (a + m) && below (a + m) c) = true
    rw [s.1, ih s.2, Bool.and_self]

open Lean Meta Elab Tactic in
/-- Prove `below n c = true` for closed `n` and `c` with one lemma for each 4096 entries. The
kernel evaluates each lemma by itself and releases its memory in between. -/
elab "kernel_below" : tactic => liftMetaTactic fun g => do
  let some (_, b, _) := (← g.getType).consumeMData.eq? | throwError "expected an equality"
  let b ← whnfR b
  unless b.isAppOfArity ``below 2 do throwError "expected a check of the entries below a number"
  let #[n, c] := b.getAppArgs | unreachable!
  let some total := (← whnf n).rawNatLit? | throwError "expected a closed number"
  let mut proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let mut a := 0
  while a < total do
    let m := min 4096 (total - a)
    let type ← mkEq (mkApp3 (mkConst ``span) (mkRawNatLit a) (mkRawNatLit m) c) (mkConst ``true)
    let part ← mkAuxLemma [] type
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
    proof := mkApp5 (mkConst ``below_add) (mkRawNatLit a) (mkRawNatLit m) c proof
      (mkConst part)
    a := a + m
  g.assign proof
  return []

/-- Inputs with the kinds in `zero` replaced by zero. -/
def erase (zero : Nat → Bool) (input : Nat → Nat → K) : Nat → Nat → K :=
  fun k i => if zero k then 0 else input k i

theorem agree_sound {s t : Table} {consts : Consts} {p n : Nat} {zero : Nat → Bool}
    {f r : Nat → Nat} (hp : (p : K) = 0) (input : Nat → Nat → K)
    (h : below n (agree s t consts p zero f r) = true) :
    ∀ i < n, s.value consts (erase zero input) i = t.value consts input (f i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hc := below_iff h i hi
    simp only [agree, force_eq] at hc
    rw [Table.value]
    split at hc
    · rename_i e
      simp only [e]
      split at hc
      · rename_i k hk
        rw [const_value input hk, Nat.eq_of_beq_eq_true hc]
      · exact absurd hc (by simp)
    · rename_i e
      simp only [e, erase]
      split at hc
      · rename_i z
        rw [isConst_value input hc, ite_eq_left z, Nat.cast_zero]
      · rename_i z
        rw [ite_eq_right (by simp [z]), exactInput_value input hc]
    · rename_i e
      simp only [Bool.and_eq_true] at hc
      have l0 : s.field (s.word i) 0 < i := by simpa using hc.1
      rw [rule_value hp input hc.2]
      simp only [e, l0, ↓reduceDIte, apply, ih _ l0 (l0.trans hi)]
    · simp only [Bool.and_eq_true] at hc
      have l0 : s.field (s.word i) 0 < i := by simpa using hc.1.1
      have l1 : s.field (s.word i) 1 < i := by simpa using hc.1.2
      have r := hc.2
      rw [rule_value hp input r]
      simp only [l0, l1, ↓reduceDIte, ih _ l0 (l0.trans hi), ih _ l1 (l1.trans hi)]
      generalize code (s.word i) = o at *
      unfold rule at r
      split at r
      · rfl
      · rfl
      · rfl
      · exact absurd rfl (by assumption : ¬5 = 5)
      · exact absurd r (by simp)

/-- The entry `i` is not an input of kind `k`. -/
def avoids (t : Table) (k i : Nat) : Bool :=
  force (t.word i) fun w => !(Nat.beq (code w) 1 && Nat.beq (t.field w 1) k)

/-- Entries below `n` do not depend on the inputs of a kind they avoid. -/
theorem avoids_value {t : Table} {consts : Consts} {n k : Nat} (h : below n (avoids t k) = true)
    {f g : Nat → Nat → K} (same : ∀ j, j ≠ k → f j = g j) :
    ∀ i < n, t.value consts f i = t.value consts g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hc := below_iff h i hi
    simp only [avoids, force_eq] at hc
    have arg : ∀ j, (if _h : j < i then t.value consts f j else 0) =
        if _h : j < i then t.value consts g j else 0 := by
      intro j
      split
      · rename_i l; exact ih j l (l.trans hi)
      · rfl
    rw [Table.value, Table.value]
    simp only [arg]
    split
    · rfl
    · rename_i e
      simp only [e, Nat.beq_refl, Bool.true_and, Bool.not_eq_true'] at hc
      rw [same _ fun eq => by rw [eq, Nat.beq_refl] at hc; exact Bool.noConfusion hc]
    all_goals rfl

end Lib.StraightLine
