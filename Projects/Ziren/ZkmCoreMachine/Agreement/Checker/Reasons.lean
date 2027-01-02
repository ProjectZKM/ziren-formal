module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Sound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Each reason of a checked relation implies its conjunct. -/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

variable {T : Nat → Nat → Nat → Nat → Nat → Prop} {c : Chip} {r : Relation} {p m v s : Nat → F}

private theorem split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

private theorem small {n : Nat} (h : n < modulus) : ((n : Nat) : F).val = n :=
  ZMod.val_natCast_of_lt h

private theorem cast_val (x : F) : ((x.val : Nat) : F) = x := ZMod.natCast_zmod_val x

private theorem literal_value (h : Values c r p m v s) {b : Term}
    (e : (Nat.blt (literal r.known b) 32 && equal r.known b (.num (literal r.known b))) = true) :
    (b.at s).val = literal r.known b := by
  obtain ⟨h1, h2⟩ := split e
  have lt : literal r.known b < 32 := by simpa using h1
  rw [Term.at, equal_value h.polys (fun _ => 0) h2, value_num, small (Nat.lt_trans lt (by decide))]

private theorem num_at (n : Nat) : (Term.num n).at s = (n : F) := value_num _ _ _
private theorem one_at : one.at s = 1 := (num_at 1).trans Nat.cast_one
private theorem inv_at (n : Nat) : (Term.inv n).at s = (n : F)⁻¹ := value_inv _ _ _
private theorem add_at (x y : Term) : (Term.add x y).at s = x.at s + y.at s := rfl
private theorem sub_at (x y : Term) : (Term.sub x y).at s = x.at s - y.at s := rfl
private theorem mul_at (x y : Term) : (Term.mul x y).at s = x.at s * y.at s := rfl

private theorem total_at (l : List Term) : (total l).at s = (l.map fun t => t.at s).sum := by
  induction l with
  | nil => exact (num_at 0).trans Nat.cast_zero
  | cons x l ih => exact congrArg (x.at s + ·) ih

private theorem bits_count {l : List (F × F)} (bits : ∀ x ∈ l, x.1 = 0 ∨ x.1 = 1) :
    (l.map Prod.fst).sum = (((l.map Prod.fst).count 1 : Nat) : F) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih fun y hy => bits y (List.mem_cons_of_mem _ hy)]
    rcases bits x List.mem_cons_self with h | h <;> rw [h]
    · rw [List.count_cons_of_ne (by decide), zero_add]
    · rw [List.count_cons_self]; push_cast; ring

/-- Of bits whose sum is one in the field, one is set, and it selects its width. -/
private theorem one_hot {l : List (F × F)} (bits : ∀ x ∈ l, x.1 = 0 ∨ x.1 = 1)
    (sum : (l.map Prod.fst).sum = 1) (size : l.length < modulus) {i : Nat} {w : F}
    (hi : l[i]? = some (1, w)) : (l.map fun x => x.1 * x.2).sum = w := by
  have count : (l.map Prod.fst).count 1 = 1 := by
    have h := congrArg ZMod.val ((bits_count bits).symm.trans sum)
    have le : (l.map Prod.fst).count 1 ≤ l.length := by
      simpa using List.count_le_length (a := (1 : F)) (l := l.map Prod.fst)
    rwa [small (Nat.lt_of_le_of_lt le size), ← Nat.cast_one, small (by decide)] at h
  have none {l : List (F × F)} (bits : ∀ x ∈ l, x.1 = 0 ∨ x.1 = 1)
      (h : (l.map Prod.fst).count 1 = 0) : (l.map fun x => x.1 * x.2).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rcases bits x hx with z | z
    · rw [z, zero_mul]
    · exact absurd (z ▸ List.mem_map_of_mem hx) (List.count_eq_zero.mp h)
  clear sum size
  induction l generalizing i with
  | nil => exact absurd hi (by simp)
  | cons x l ih =>
    have rest := fun y hy => bits y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.sum_cons]
    rw [List.map_cons] at count
    cases i with
    | zero =>
      have hx : x = (1, w) := by simpa using hi
      subst hx
      rw [List.count_cons_self] at count
      rw [none rest (by omega)]; ring
    | succ i =>
      have hi : l[i]? = some (1, w) := by simpa using hi
      have pos : 0 < (l.map Prod.fst).count 1 :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩)
      rcases bits x List.mem_cons_self with z | z <;> rw [z] at count ⊢
      · rw [List.count_cons_of_ne (by decide)] at count
        rw [ih rest hi count]; ring
      · rw [List.count_cons_self] at count; omega

/-- A conjunct with a checked reason holds on the row. -/
theorem reason_sound (table : ByteTable T) (row : Row T c p m v) (h : Values c r p m v s)
    (bits : ∀ g ∈ r.gates, Bit s g.gate) {f : Conjunct} {w : Reason}
    (hf : reasonCheck c r r.known (named r.defs) f w = true) : f.Holds T s := by
  have eq {x y : Term} (e : equal r.known x y = true) : x.at s = y.at s :=
    equal_value h.polys _ e
  have two (b : Nat) (hb : b = 127 ∨ b = 1) (a : Nat) : a &&& b = a % (b + 1) := by
    rcases hb with rfl | rfl
    · exact Nat.and_two_pow_sub_one_eq_mod a 7
    · exact Nat.and_two_pow_sub_one_eq_mod a 1
  unfold reasonCheck at hf
  split at hf
  -- root
  · split at hf
    · obtain ⟨hk, hs⟩ := split hf
      exact (same_value _ h.known hs).symm.trans (constraint_zero row h hk)
    · exact absurd hf (by simp)
  -- defined
  · split at hf
    · split at hf
      · rename_i i x _ y hy
        obtain ⟨d, hd, rfl, rfl⟩ := definition_mem hy
        change s d.name - x.at s = 0
        rw [alike_value hf, h.defined d hd, sub_self]
      · exact absurd hf (by simp)
    · split at hf
      · rename_i i y hy
        obtain ⟨d, hd, rfl, rfl⟩ := definition_mem hy
        change s d.name = 0
        rw [h.defined d hd, ← alike_value hf, Term.at, value_num, Nat.cast_zero]
      · exact absurd hf (by simp)
    · exact absurd hf (by simp)
  -- identity
  · split at hf
    · exact (eq hf).trans (by rw [Term.at, value_num, Nat.cast_zero])
    · exact absurd hf (by simp)
  -- bound
  · split at hf
    · rename_i l op j _ _ x n g a k b e hb
      have mem := byteTerms_value row h bits hb
      change (x.at s).val ≤ n
      split at hf
      · obtain ⟨hf, width⟩ := split hf
        obtain ⟨h1, h2⟩ := split hf
        rw [eq h1]
        refine gated_le (k := n) ?_ le_rfl
        refine mem.imp_right fun ⟨one, t⟩ => ⟨one, ?_⟩
        have bound := table.first t
        refine Nat.le_trans (Nat.le_trans bound ?_) (Nat.le_of_ble_eq_true h2)
        rcases Bool.or_eq_true_iff.mp width with z | z
        · have ne : Nat.beq op 10 = false := by simpa using z
          unfold limit; rw [ne]
          split <;> first | exact le_rfl | simp_all
        · rw [literal_value h z]
      · obtain ⟨h1, h2⟩ := split hf
        rw [eq h1]
        refine gated_le (k := n) ?_ le_rfl
        refine mem.imp_right fun ⟨one, t⟩ => ⟨one, ?_⟩
        have h2 := Nat.le_of_ble_eq_true h2
        by_cases ten : op = 10
        · subst ten
          exact Nat.le_trans (Nat.le_of_lt (ZMod.val_lt _)) h2
        · exact Nat.le_trans (table.left t ten) h2
      · obtain ⟨h1, h2⟩ := split hf
        rw [eq h1]
        refine gated_le (k := n) ?_ le_rfl
        refine mem.imp_right fun ⟨one, t⟩ => ⟨one, ?_⟩
        have h2 := Nat.le_of_ble_eq_true h2
        by_cases ten : op = 10
        · subst ten
          exact Nat.le_trans (Nat.le_of_lt (ZMod.val_lt _)) h2
        · exact Nat.le_trans (table.right t ten) h2
      · exact absurd hf (by simp)
    · exact absurd hf (by simp)
  -- memory
  · split at hf
    · rename_i x n g a hb
      obtain ⟨h1, h2⟩ := split hf
      change (x.at s).val ≤ n
      rw [eq h1]
      exact gated_le (busTerms_value h bits hb row.memory) (Nat.le_of_ble_eq_true h2)
    · exact absurd hf (by simp)
  -- result
  · split at hf
    · rename_i x n g a hb
      obtain ⟨h1, h2⟩ := split hf
      change (x.at s).val ≤ n
      rw [eq h1]
      exact gated_le (busTerms_value h bits hb fun x hx _ => row.result x hx)
        (Nat.le_of_ble_eq_true h2)
    · exact absurd hf (by simp)
  -- bit
  · split at hf
    · rename_i l op _ _ x g a k b e hb
      obtain ⟨ops, h1⟩ := split hf
      change x.at s = 0
      rw [eq h1]
      change g.at s * (a.at s * (a.at s - (Term.num 1).at s)) = 0
      rw [Term.at, Term.at, Term.at, value_num, Nat.cast_one]
      rcases byteTerms_value row h bits hb with z | ⟨_, t⟩
      · rw [show g.value (fun _ => 0) s = 0 from z, zero_mul]
      · refine mul_eq_zero_of_right _ (square_of_bit ?_)
        have le : (a.at s).val ≤ 1 := by
          have := table.first t
          rcases Bool.or_eq_true_iff.mp ops with z | z <;>
            · rw [Nat.eq_of_beq_eq_true z] at this; exact this
        rw [← show ((a.at s).val : F) = a.value (fun _ => 0) s from cast_val _]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with z | z <;> rw [z] <;> simp
    · exact absurd hf (by simp)
  -- low
  · split at hf
    · rename_i l _ _ x n g a k b e hb
      obtain ⟨h2, h1⟩ := split hf
      change (x.at s).val ≤ n
      rw [eq h1]
      refine gated_le ((byteTerms_value row h bits hb).imp_right fun ⟨one, t⟩ => ⟨one, ?_⟩)
        (Nat.le_of_ble_eq_true h2)
      have ha := table.high t
      change (b.at s - a.at s * (Term.num 128).at s).val ≤ 127
      have e : b.at s - a.at s * (Term.num 128).at s = (((b.at s).val % 128 : Nat) : F) := by
        rw [show (Term.num 128).at s = ((128 : Nat) : F) from value_num _ _ _, sub_eq_iff_eq_add]
        conv_lhs => rw [← cast_val (b.at s), ← Nat.mod_add_div (b.at s).val 128]
        rw [← ha, Nat.cast_add, Nat.cast_mul, cast_val, mul_comm (a.at s)]
      have lt := Nat.mod_lt (b.at s).val (show 128 > 0 by decide)
      rw [e, small (Nat.lt_trans lt (by decide))]
      omega
    · exact absurd hf (by simp)
  -- low7
  · split at hf
    · rename_i l _ _ x n g a k b e hb
      obtain ⟨hf, h1⟩ := split hf
      obtain ⟨h2, h3⟩ := split hf
      change (x.at s).val < n
      have h2 := Nat.le_of_ble_eq_true h2
      refine Nat.lt_of_le_of_lt (m := 127) ?_ (by omega)
      rw [eq h1]
      refine gated_le ((byteTerms_value row h bits hb).imp_right fun ⟨one, t⟩ => ⟨one, ?_⟩) le_rfl
      have ha := table.and t
      rw [eq h3, show (Term.num 127).at s = ((127 : Nat) : F) from value_num _ _ _,
        small (by decide), two 127 (Or.inl rfl)] at ha
      have := Nat.mod_lt (b.at s).val (show 127 + 1 > 0 by decide)
      change (a.at s).val ≤ 127
      omega
    · exact absurd hf (by simp)
  -- high7
  · split at hf
    · rename_i l _ _ x g a k b e hb
      obtain ⟨h3, h1⟩ := split hf
      change x.at s = 0
      rw [eq h1]
      rcases byteTerms_value row h bits hb with z | ⟨_, t⟩
      · change g.at s * _ = 0
        rw [z, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        have ha := table.and t
        rw [eq h3, show (Term.num 127).at s = ((127 : Nat) : F) from value_num _ _ _,
          small (by decide), two 127 (Or.inl rfl)] at ha
        have hb' : (b.at s).val ≤ 255 := table.left t (by decide)
        have e : (Term.mul (.sub b a) (.inv 128)).at s = (((b.at s).val / 128 : Nat) : F) := by
          change (b.at s - a.at s) * (Term.inv 128).at s = _
          rw [show (Term.inv 128).at s = ((128 : Nat) : F)⁻¹ from value_inv _ _ _]
          rw [mul_inv_eq_iff_eq_mul₀ (by decide), sub_eq_iff_eq_add]
          conv_lhs => rw [← cast_val (b.at s), ← Nat.mod_add_div (b.at s).val 128]
          rw [← ha, Nat.cast_add, Nat.cast_mul, cast_val]; ring
        change (Term.mul (.sub b a) (.inv 128)).at s *
          ((Term.mul (.sub b a) (.inv 128)).at s - (Term.num 1).at s) = 0
        rw [e, show (Term.num 1).at s = 1 from (value_num _ _ _).trans Nat.cast_one]
        refine square_of_bit ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          (show (b.at s).val / 128 ≤ 1 by omega) with z | z <;> rw [z] <;> simp
    · exact absurd hf (by simp)
  -- low1
  · split at hf
    · rename_i l _ _ x g a k b e hb
      obtain ⟨h3, h1⟩ := split hf
      change x.at s = 0
      rw [eq h1]
      rcases byteTerms_value row h bits hb with z | ⟨_, t⟩
      · change g.at s * _ = 0
        rw [z, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        have ha := table.and t
        rw [eq h3, show one.at s = ((1 : Nat) : F) from value_num _ _ _,
          small (by decide), two 1 (Or.inr rfl)] at ha
        change a.at s * (a.at s - one.at s) = 0
        rw [show one.at s = 1 from (value_num _ _ _).trans Nat.cast_one]
        refine square_of_bit ?_
        rw [← cast_val (a.at s)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          (show (a.at s).val ≤ 1 by omega) with z | z <;> rw [z] <;> simp
    · exact absurd hf (by simp)
  -- high1
  · split at hf
    · rename_i l _ _ x n g a k b e hb
      obtain ⟨hf, h1⟩ := split hf
      obtain ⟨h2, h3⟩ := split hf
      change (x.at s).val ≤ n
      rw [eq h1]
      refine gated_le ((byteTerms_value row h bits hb).imp_right fun ⟨one', t⟩ => ⟨one', ?_⟩)
        (Nat.le_of_ble_eq_true h2)
      have ha := table.and t
      rw [eq h3, show one.at s = ((1 : Nat) : F) from value_num _ _ _,
        small (by decide), two 1 (Or.inr rfl)] at ha
      have hb' : (b.at s).val ≤ 255 := table.left t (by decide)
      have e : (Term.mul (.sub b a) (.inv 2)).at s = (((b.at s).val / 2 : Nat) : F) := by
        change (b.at s - a.at s) * (Term.inv 2).at s = _
        rw [show (Term.inv 2).at s = ((2 : Nat) : F)⁻¹ from value_inv _ _ _]
        rw [mul_inv_eq_iff_eq_mul₀ (by decide), sub_eq_iff_eq_add]
        conv_lhs => rw [← cast_val (b.at s), ← Nat.mod_add_div (b.at s).val 2]
        rw [← ha, Nat.cast_add, Nat.cast_mul, cast_val]; ring
      change ((Term.mul (.sub b a) (.inv 2)).at s).val ≤ 127
      rw [e, small (Nat.lt_of_le_of_lt (show _ ≤ 127 by omega) (by decide))]
      omega
    · exact absurd hf (by simp)
  -- less
  · split at hf
    · rename_i l _ _ x n g a k b e hb
      obtain ⟨hf, h1⟩ := split hf
      obtain ⟨hf, h3⟩ := split hf
      obtain ⟨hf, h4⟩ := split hf
      obtain ⟨h5, h6⟩ := split hf
      have h5 : 0 < n := by simpa using h5
      have h6 : n < modulus := by simpa using h6
      change (x.at s).val < n
      rw [eq h1]
      change (b.at s * g.at s).val < n
      rcases byteTerms_value row h bits hb with z | ⟨one', t⟩
      · rw [z, mul_zero, ZMod.val_zero]; exact h5
      · have ha := table.less t
        rw [eq h3, show (Term.num n).at s = ((n : Nat) : F) from value_num _ _ _, small h6,
          eq h4, show one.at s = ((1 : Nat) : F) from value_num _ _ _, small (by decide)] at ha
        rw [one', mul_one]
        by_contra hn
        rw [ite_eq_right hn] at ha
        exact absurd ha (by decide)
    · exact absurd hf (by simp)
  -- below
  · split at hf
    · rename_i l _ _ x y g a k b e hb
      obtain ⟨hf, h1⟩ := split hf
      obtain ⟨h3, h2⟩ := split hf
      change (x.at s).val < (y.at s).val
      rw [eq h1, eq h2]
      change (b.at s * g.at s).val < (e.at s * g.at s + (one.at s - g.at s)).val
      rw [show one.at s = 1 from (value_num _ _ _).trans Nat.cast_one]
      rcases byteTerms_value row h bits hb with z | ⟨one', t⟩
      · rw [z, mul_zero, mul_zero, zero_add, sub_zero, ZMod.val_zero]; decide
      · have ha := table.less t
        rw [eq h3, show one.at s = ((1 : Nat) : F) from value_num _ _ _, small (by decide)] at ha
        rw [one', mul_one, mul_one, sub_self, add_zero]
        by_contra hn
        rw [ite_eq_right hn] at ha
        exact absurd ha (by decide)
    · exact absurd hf (by simp)
  -- compare
  · split at hf
    · rename_i l _ _ z' x y g a k b e hb
      obtain ⟨hf, h1⟩ := split hf
      obtain ⟨h3, h2⟩ := split hf
      change z'.at s = 0 ↔ (x.at s).val < (y.at s).val
      rw [eq h1, eq h2, eq h3]
      change a.at s * g.at s - one.at s = 0 ↔ (b.at s * g.at s).val < (e.at s * g.at s).val
      rw [show one.at s = 1 from (value_num _ _ _).trans Nat.cast_one]
      rcases byteTerms_value row h bits hb with z | ⟨one', t⟩
      · rw [z, mul_zero, mul_zero, mul_zero, zero_sub]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (lt_irrefl _)⟩
      · have ha := table.less t
        rw [one', mul_one, mul_one, mul_one, sub_eq_zero, ← cast_val (a.at s), ha]
        by_cases hlt : (b.at s).val < (e.at s).val
        · simp [hlt]
        · simp [hlt]
    · exact absurd hf (by simp)
  -- table
  · obtain ⟨z0, z1, z2, z9, z5⟩ := table.zero
    split at hf
    · rename_i op a' b' e'
      split at hf
      · rename_i g a k b e hb
        obtain ⟨hf, h1⟩ := split hf
        obtain ⟨hf, h2⟩ := split hf
        obtain ⟨hf, h3⟩ := split hf
        obtain ⟨ops, h4⟩ := split hf
        change T op (a'.at s).val 0 (b'.at s).val (e'.at s).val
        rw [eq h1, eq h2, eq h3]
        rw [gated, gated, gated, add_at, mul_at, mul_at, mul_at, mul_at, sub_at, one_at, num_at]
        rcases byteTerms_value row h bits hb with z | ⟨one', t⟩
        · rw [z, mul_zero, mul_zero, mul_zero, zero_add, sub_zero, one_mul, ZMod.val_zero]
          simp only [Bool.or_eq_true] at ops
          rcases ops with ((ops | ops) | ops) | ops <;> rw [Nat.eq_of_beq_eq_true ops]
          · exact z0
          · exact z1
          · exact z2
          · exact z9
        · rw [eq h4, show (Term.num 0).at s = ((0 : Nat) : F) from value_num _ _ _,
            small (by decide)] at t
          rw [one', mul_one, mul_one, mul_one, sub_self, zero_mul, add_zero]
          exact t
      · exact absurd hf (by simp)
    · rename_i a' k' b' e'
      split at hf
      · rename_i g a k b e hb
        obtain ⟨hf, h1⟩ := split hf
        obtain ⟨hf, h2⟩ := split hf
        obtain ⟨h4, h3⟩ := split hf
        change T 5 (a'.at s).val (k'.at s).val (b'.at s).val (e'.at s).val
        rw [eq h1, eq h2, eq h3, eq h4]
        change T 5 (a.at s * g.at s).val (k.at s * g.at s).val (b.at s * g.at s).val
          (e.at s * g.at s).val
        rcases byteTerms_value row h bits hb with z | ⟨one', t⟩
        · rw [z, mul_zero, mul_zero, mul_zero, mul_zero, ZMod.val_zero]
          exact z5
        · rw [one', mul_one, mul_one, mul_one, mul_one]
          exact t
      · exact absurd hf (by simp)
    · exact absurd hf (by simp)
  -- select
  · split at hf
    · rename_i l k flags i _ _ _ x n g a _ b _ u w hb hi
      obtain ⟨hf, hx⟩ := split hf
      obtain ⟨hf, hn⟩ := split hf
      obtain ⟨hf, hw⟩ := split hf
      obtain ⟨hf, hb'⟩ := split hf
      obtain ⟨hf, root⟩ := split hf
      obtain ⟨hf, size⟩ := split hf
      obtain ⟨hf, all⟩ := split hf
      obtain ⟨one', hk⟩ := split hf
      have size : flags.length < modulus := by simpa using size
      have hw : w < 32 := by simpa using hw
      have free (t : Term) : ∀ t', equal r.known t t' = true →
          t.value (entries c.folder.native c.folder.consts p m v) s = t'.at s := fun t' e =>
        (equal_value h.polys _ e).trans (by
          unfold equal at e
          split at e
          · rename_i z
            obtain ⟨_, _, _, hy, _⟩ := both_some
              (z : both (fun a b => sum a (negate b)) (expand r.known t) (expand r.known t') = some [])
            exact (expand_value h.polys _ hy).trans (expand_value h.polys _ hy).symm
          · exact absurd e (by simp))
      have hot : ((flags.map fun d => (s d.1, (d.2 : F))).map Prod.fst).sum = 1 := by
        have z := constraint_zero row h hk
        have e : (total (flags.map fun d => .var d.1)).at s - one.at s = 0 := by
          rcases Bool.or_eq_true_iff.mp root with e | e
          · exact (free _ _ e).symm.trans z
          · refine (free _ _ e).symm.trans ?_
            rw [value_neg, z, neg_zero]
        rw [total_at, one_at] at e
        rw [List.map_map] at e ⊢
        exact sub_eq_zero.mp e
      have width : b.at s = ((flags.map fun d => (s d.1, (d.2 : F))).map fun x => x.1 * x.2).sum := by
        rw [eq hb', total_at, List.map_map, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
        change s d.1 * (Term.num d.2).at s = s d.1 * (d.2 : F)
        rw [num_at]
      have flag : ∀ d ∈ flags, s d.1 = 0 ∨ s d.1 = 1 := fun d hd => by
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp all d hd)
        have e := eq (x := .var d.1) e
        change s d.1 = _ at e
        rw [e]; exact (bits q hq).1
      change (x.at s).val ≤ n
      rw [eq hx]
      change (a.at s * s u).val ≤ n
      refine gated_le (k := 2 ^ w - 1) ?_ (Nat.le_of_ble_eq_true hn)
      rcases flag _ (List.mem_of_getElem? hi) with z | z
      · exact Or.inl z
      · refine Or.inr ⟨z, ?_⟩
        rcases byteTerms_value row h bits hb with t | ⟨_, t⟩
        · rw [eq one', one_at] at t; exact absurd t one_ne_zero
        · have sel : b.at s = (w : F) := by
            rw [width]
            refine one_hot (i := i) ?_ hot (by simpa using size) ?_
            · intro y hy
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
              exact flag d hd
            · rw [List.getElem?_map, hi]
              exact congrArg (fun z => some (z, (w : F))) z
          have := table.first t
          rw [sel, small (Nat.lt_trans hw (by decide))] at this
          exact this
    · exact absurd hf (by simp)

theorem partCheck_sound (table : ByteTable T) (row : Row T c p m v) (h : Values c r p m v s)
    (bits : ∀ g ∈ r.gates, Bit s g.gate) {fs : List Conjunct} {ws : List Reason}
    (hf : partCheck c r r.known (named r.defs) fs ws = true) : ∀ f ∈ fs, f.Holds T s := by
  induction fs generalizing ws with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons f fs ih =>
    cases ws with
    | nil => exact absurd hf (by simp [partCheck])
    | cons w ws =>
      obtain ⟨h1, h2⟩ := split (hf : (reasonCheck c r r.known (named r.defs) f w &&
        partCheck c r r.known (named r.defs) fs ws) = true)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact reason_sound table row h bits h1
      · exact ih h2 x hx

/-- **The extracted relation follows from the exported chip.** Let one row satisfy every
exported constraint of the chip, let its lookups have the facts of `Row`, and let its selector
columns have the values of the module. Then every conjunct of a checked relation holds for the
values that `Relation.values` reads from the row. -/
theorem Relation.sound (table : ByteTable T) (checked : r.Checked c) (row : Row T c p m v)
    (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F)) :
    ∀ fs ∈ r.facts, ∀ f ∈ fs, f.Holds T (r.values p m v) := by
  have h := row_values (c := c) (v := v) (p := p) checked.ordered checked.entries chosen
  have bits := gatesCheck_bits row h (fun _ h => absurd h List.not_mem_nil) checked.gates
  have all : ∀ {fs ws}, List.Forall₂ (fun f w => partCheck c r r.known (named r.defs) f w = true)
      fs ws → ∀ x ∈ fs, ∀ f ∈ x, f.Holds T (r.values p m v) := by
    intro fs ws parts
    induction parts with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons h1 _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact partCheck_sound table row h bits h1
      · exact ih x hx
  exact all checked.parts

end Ziren.Agreement
