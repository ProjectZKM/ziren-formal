module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Heights
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Chain

open Spec.Ziren zkm_recursion_circuit.machine zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F]

public theorem high_bit (bs : List F) (b : F) :
    binary (bs ++ [b]) = binary bs + 2 ^ bs.length * b := by
  induction bs with
  | nil => simp [binary]
  | cons x xs ih =>
    rw [List.cons_append, binary, binary, ih, List.length_cons, pow_succ]
    ring

public theorem cube_iff (n : Nat) (x : F) : cube n x ↔ ∃ v : Nat, v ≤ 2^n ∧ x = v := by
  constructor
  · rintro ⟨xs, ⟨len, bool, total⟩, guard⟩
    obtain ⟨bs, b, rfl⟩ : ∃ bs b, xs = bs ++ [b] := by
      cases xs using List.reverseRecOn with
      | nil => simp at len
      | append_singleton bs b => exact ⟨bs, b, rfl⟩
    simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at len
    have hb := (digit_cases b).mp (bool b (by simp))
    have low := decode bs (fun y h => bool y (by simp [h]))
    simp only [weights, mul_one, zero_add, high_bit, len] at total
    rw [len] at low
    have take : (bs ++ [b]).take n = bs := by rw [← len, List.take_left]
    simp only [take, weights, mul_one, zero_add, mul_eq_zero, sub_eq_zero] at guard
    rcases guard with h | h
    · obtain ⟨v, bound, val⟩ := low
      exact ⟨v, bound.le, h.trans val⟩
    · rcases hb with z | o
      · exact ⟨0, Nat.zero_le _, by simpa [z, h] using total.symm⟩
      · exact ⟨2^n, le_rfl, by simpa [o, h] using total.symm⟩
  · rintro ⟨v, hv, rfl⟩
    let t : F := if v = 2^n then 1 else 0
    let w := if v = 2^n then 0 else v
    have hw : w < 2^n := by unfold w; split <;> first | exact pow_pos (by decide) _ | omega
    obtain ⟨bs, len, bool, low⟩ := encode (F := F) n w hw
    have take : (bs ++ [t]).take n = bs := by rw [← len, List.take_left]
    simp only [weights, mul_one, zero_add] at low
    refine ⟨bs ++ [t], ⟨by simp [len], ?_, ?_⟩, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact bool b h
      · obtain rfl := List.mem_singleton.mp h
        unfold t; split <;> simp
    · rw [weights, high_bit, low, len]
      by_cases h : v = 2^n <;> simp [t, w, h]
    · simp only [take, weights, low]
      by_cases h : v = 2^n <;> simp [w, h]

public abbrev Kb := KoalaBear.Field

public theorem height_iff (n : Nat) (x : Kb) (small : 2^n < KoalaBear.fieldSize) :
    cube n x ↔ x.val ≤ 2^n := by
  rw [cube_iff]
  constructor
  · rintro ⟨v, le, rfl⟩
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt le small)]
    exact le
  · exact fun h => ⟨x.val, h, (ZMod.natCast_zmod_val x).symm⟩

private theorem step_iff (a b : Kb) (small : b.val + 1 < KoalaBear.fieldSize) :
    step a b ↔ b.val ≤ a.val ∧ a.val ≤ b.val + 1 := by
  have one : a - b = 1 ↔ a.val = b.val + 1 := by
    rw [sub_eq_iff_eq_add', ← (ZMod.val_injective KoalaBear.fieldSize).eq_iff]
    have h := ZMod.val_natCast_of_lt small
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h
    rw [h]
  unfold step
  dsimp only
  rw [digit_cases, sub_eq_zero, one, ← (ZMod.val_injective KoalaBear.fieldSize).eq_iff]
  omega

private theorem chain_iff (xs : List Kb)
    (small : ∀ x ∈ xs, x.val + 1 < KoalaBear.fieldSize) :
    adjacent xs ↔ xs.IsChain (fun a b => b.val ≤ a.val ∧ a.val ≤ b.val + 1) := by
  match xs with
  | [] => simp [adjacent]
  | [_] => simp [adjacent]
  | a :: b :: rest =>
    rw [adjacent, List.isChain_cons_cons, step_iff _ _ (small b (by simp)),
      chain_iff (b :: rest) (fun x hx => small x (List.mem_cons_of_mem _ hx))]


private theorem ends (a : Kb) (xs : List Kb)
    (h : (a :: xs).IsChain (fun u v => v.val ≤ u.val ∧ u.val ≤ v.val + 1)) :
    ∀ x ∈ a :: xs, (xs.getLastD a).val ≤ x.val ∧ x.val ≤ a.val := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨ab, tail⟩ := List.isChain_cons_cons.mp h
    rw [List.getLastD_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(ih b tail b (by simp)).1.trans ab.1, le_rfl⟩
    · exact ⟨(ih b tail x hx).1, (ih b tail x hx).2.trans ab.1⟩

private theorem last_in (c : Kb) (xs : List Kb) : xs.getLastD c ∈ c :: xs := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih x)

/-- With the closing edge, every ordered pair is at most one row apart. -/
public theorem padding_iff (xs : List Kb)
    (small : ∀ x ∈ xs, x.val + 1 < KoalaBear.fieldSize) :
    splitPadding xs ↔ xs.Pairwise (fun a b => b.val ≤ a.val ∧ a.val ≤ b.val + 1) := by
  match xs with
  | [] | [_] | [_, _] => rw [splitPadding, chain_iff _ small] <;> simp
  | a :: b :: c :: rest =>
    have last := last_in c rest
    have inTail := List.mem_cons_of_mem b last
    rw [splitPadding, chain_iff _ small, List.getLastD_cons]
    rw [step_iff a _ (small _ (List.mem_cons_of_mem a inTail))]
    constructor
    · rintro ⟨chain, gap⟩
      have edge := ends _ _ chain
      simp only [List.getLastD_cons] at edge
      let r := fun x y : Kb => y.val ≤ x.val
      have : Trans r r r := ⟨fun h1 h2 => Nat.le_trans h2 h1⟩
      have desc := chain.imp (S := r) (fun _ _ h => h.1)
      refine desc.pairwise.imp_of_mem fun {x y} hx hy xy => ⟨xy, ?_⟩
      exact (edge x hx).2.trans (gap.2.trans (Nat.add_le_add_right (edge y hy).1 1))
    · intro pairs
      exact ⟨pairs.isChain, (List.pairwise_cons.mp pairs).1 _ inTail⟩

public theorem padding_cube (n : Nat) (xs : List Kb) (small : 2^n + 1 < KoalaBear.fieldSize) :
    ((∀ x ∈ xs, cube n x) ∧ splitPadding xs) ↔
      (∀ x ∈ xs, x.val ≤ 2^n) ∧ xs.Pairwise (fun a b => b.val ≤ a.val ∧ a.val ≤ b.val + 1) := by
  simp only [height_iff n _ (by omega)]
  exact and_congr_right fun h => padding_iff xs (fun x hx => by have := h x hx; omega)

end Proofs.Ziren.ZkmRecursionCircuit
