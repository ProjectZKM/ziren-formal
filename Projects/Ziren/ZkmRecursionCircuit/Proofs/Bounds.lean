module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Bounds
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Compose
public import CompPoly.Fields.KoalaBear.Basic
import Mathlib.Tactic.Ring

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F]

@[expose] public def binary : List F → F
  | [] => 0
  | b :: bs => b + 2 * binary bs

public theorem weights (a w : F) (bs : List F) :
    accumulate a w bs = a + binary bs * w := by
  induction bs generalizing a w with
  | nil => simp [accumulate, binary]
  | cons b bs ih =>
    rw [accumulate, ih, binary]
    ring

public theorem digit_cases (x : F) : x * (x - 1) = 0 ↔ x = 0 ∨ x = 1 := by
  rw [mul_eq_zero, sub_eq_zero]

public theorem encode (n v : Nat) (h : v < 2^n) : ∃ bs : List F, digits n (v : F) bs := by
  induction n generalizing v with
  | zero =>
    have : v = 0 := by simp at h; omega
    exact ⟨[], by simp [digits, accumulate, this]⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨bs, len, boolean, body⟩ := ih (v/2) (by omega)
    refine ⟨((v%2 : Nat) : F) :: bs, by simp [len], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e | h'
      · rw [e, digit_cases]
        rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with r | r <;> simp [r]
      · exact boolean b h'
    · simp only [weights, mul_one, zero_add] at body ⊢
      rw [binary, body]
      simpa using congrArg (fun w : Nat => (w : F)) (Nat.mod_add_div v 2)

public theorem decode (bs : List F) (boolean : ∀ b ∈ bs, b * (b - 1) = 0) :
    bits bs.length (binary bs) := by
  induction bs with
  | nil => exact ⟨0, by simp, by simp [binary]⟩
  | cons b bs ih =>
    obtain ⟨v, hv, e⟩ := ih (fun x h => boolean x (by simp [h]))
    rw [List.length_cons, binary, e]
    rcases (digit_cases b).mp (boolean b (by simp)) with h | h
    · exact ⟨2*v, by rw [pow_succ]; omega, by simp [h]⟩
    · exact ⟨1+2*v, by rw [pow_succ]; omega, by simp [h]⟩

private theorem digits_iff (n : Nat) (x : F) : (∃ bs, digits n x bs) ↔ bits n x := by
  constructor
  · rintro ⟨bs, rfl, bool, rfl⟩
    simpa [weights] using decode bs bool
  · rintro ⟨v, hv, rfl⟩
    exact encode n v hv

public theorem slack_iff (x : F) : slackChecks x ↔ bits 21 x := digits_iff 21 x

private theorem padded (bs : List F) (n : Nat) :
    binary (bs ++ List.replicate n 0) = binary bs := by
  induction bs with
  | nil =>
    simp only [List.nil_append, binary]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, binary, ih]
  | cons b bs ih => simp [binary, ih]

public theorem shard_iff (x : F) : shardChecks x ↔ bits 16 x := by
  rw [← digits_iff]
  constructor
  · rintro ⟨bs, ⟨len, bool, total⟩, _, high⟩
    have zeros : bs.drop 16 = List.replicate 15 0 := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp [len], high⟩
    have recover := List.take_append_drop 16 bs
    rw [zeros] at recover
    refine ⟨bs.take 16, by simp [len], fun b h => bool b (List.mem_of_mem_take h), ?_⟩
    rw [weights, ← padded _ 15, recover, ← weights, total]
  · rintro ⟨bs, len, bool, total⟩
    have hi : (bs ++ List.replicate 15 0).drop 16 = List.replicate 15 (0 : F) := by
      rw [← len, List.drop_left]
    refine ⟨bs ++ List.replicate 15 0, ⟨by simp [len], ?_, ?_⟩, ?_, ?_⟩
    · intro b h
      rcases List.mem_append.mp h with h | h
      · exact bool b h
      · simp at h
        simp [h]
    · rw [weights, padded, ← weights, total]
    · have eq : (bs ++ List.replicate 15 0).drop 24 = List.replicate 7 (0 : F) := by
        rw [show 24 = 16 + 8 by decide, ← List.drop_drop, hi, List.drop_replicate]
      rw [eq]
      simp
    · rw [hi]
      simp

local notation "K" => KoalaBear.Field

private theorem exact_add (a b : K) (ha : a.val ≤ 2080768) (hb : b.val ≤ 2080768)
    (ok : bits 21 (2080768 - (a + b))) :
    (a + b).val = a.val + b.val ∧ (a + b).val ≤ 2080768 := by
  obtain ⟨v, hv, slack⟩ := ok
  have sum : (a + b).val = a.val + b.val := by
    have h : a.val + b.val < KoalaBear.fieldSize := by change _ < 2130706433; omega
    simpa using (ZMod.val_natCast_of_lt h)
  have eq : (2080768 : K) = (v : K) + (a+b) := sub_eq_iff_eq_add.mp slack
  have under : v + (a + b).val < KoalaBear.fieldSize := by change _ < 2130706433; omega
  have raw := ZMod.val_natCast_of_lt under
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ← eq] at raw
  have h : (2080768 : K).val = 2080768 := by decide
  rw [h] at raw
  exact ⟨sum, by omega⟩

variable (H : HashWords K) (k : Digest K) (flag : K)

private theorem accumulated (out a : Summary K) (xs : List (Row K))
    (prior : a.units.val ≤ 2080768) (bounded : ∀ p ∈ xs, (summary p).units.val ≤ 2080768)
    (ok : foldRest (fun x p => Adjacent k (H (reduceWords p)) (stored p) x (summary p))
      (fun x p => joinSegments k flag x (summary p)) out a xs) :
    out.units.val = a.units.val + (xs.map fun p => (summary p).units.val).sum ∧
    out.units.val ≤ 2080768 := by
  induction xs generalizing a with
  | nil =>
    change a = out at ok
    subst a
    simpa
  | cons p ps ih =>
    obtain ⟨step, rest⟩ := ok
    have slack : bits 21 (2080768 - (a.units + (summary p).units)) := by
      unfold Adjacent at step
      exact step.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨add, next⟩ := exact_add _ _ prior (bounded p (by simp)) slack
    obtain ⟨s, bound⟩ := ih (joinSegments k flag a (summary p)) next
      (fun q h => bounded q (List.mem_cons_of_mem _ h)) rest
    exact ⟨by simpa only [joinSegments, add, List.map_cons, List.sum_cons, Nat.add_assoc] using s,
      bound⟩

public theorem compose_units (out : Summary K) (xs : List (Row K))
    (bounded : ∀ p ∈ xs, (summary p).units.val ≤ 2080768)
    (ok : composeFold H k flag out xs) :
    out.units.val = (xs.map fun p => (summary p).units.val).sum ∧
    out.units.val ≤ 2080768 := by
  have spec := (compose_iff k flag H out xs).mp ok
  cases xs with
  | nil => exact False.elim spec
  | cons p ps =>
    exact accumulated H k flag out (beginSegment k flag (summary p)) ps
      (bounded p (by simp)) (fun q h => bounded q (List.mem_cons_of_mem _ h)) spec.2

end Proofs.Ziren.ZkmRecursionCircuit
