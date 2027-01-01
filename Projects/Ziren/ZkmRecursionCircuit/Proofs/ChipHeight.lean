module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.ChipHeight
import Mathlib.Tactic.Ring

@[expose] public section

/-! The recursive verifier observes the height that the native one accepts. -/
namespace Proofs.Ziren.ZkmRecursionCircuit.ChipHeight
open Spec.Ziren.ChipHeight Spec.Ziren.Jagged Spec.Ziren

/-- The number with the given bits, most significant first. -/
def number (bs : List Bool) : Nat := horner (bs.map fun b => if b then 1 else 0)

section semiring
variable {R : Type} [CommSemiring R]

def digits (R : Type) [CommSemiring R] (bs : List Bool) : List R :=
  bs.map fun b => if b then 1 else 0

theorem horner_snoc (ds : List R) (d : R) : horner (ds ++ [d]) = horner ds * 2 + d := by
  simp only [horner, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem number_snoc (bs : List Bool) (b : Bool) :
    number (bs ++ [b]) = number bs * 2 + if b then 1 else 0 := by
  rw [number, List.map_append, List.map_cons, List.map_nil, horner_snoc]; rfl

theorem number_lt (bs : List Bool) : number bs < 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [number, horner]
  | append_singleton bs b ih =>
    rw [number_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem horner_digits (bs : List Bool) : horner (digits R bs) = (number bs : R) := by
  induction bs using List.reverseRecOn with
  | nil => simp [digits, number, horner]
  | append_singleton bs b ih =>
    rw [digits, List.map_append, List.map_cons, List.map_nil, horner_snoc, number_snoc]
    change horner (digits R bs) * 2 + _ = _
    rw [ih]
    cases b <;> push_cast <;> simp

theorem heightBits_succ (n h : Nat) :
    heightBits R (n + 1) h = heightBits R n (h / 2) ++ [if h % 2 = 1 then 1 else 0] := by
  rw [heightBits, List.range_succ, List.map_append, heightBits]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Nat.pow_succ', Nat.div_div_eq_div_mul]
  · simp

theorem heightBits_number (bs : List Bool) :
    heightBits R bs.length (number bs) = digits R bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, heightBits_succ, number_snoc, digits,
      List.map_append]
    congr 1
    · rw [show (number bs * 2 + if b then 1 else 0) / 2 = number bs by
        cases b <;> simp; omega]
      exact ih
    · cases b <;> simp

theorem number_inj {bs cs : List Bool} (hl : bs.length = cs.length) (h : number bs = number cs) :
    bs = cs := by
  have e : digits Nat bs = digits Nat cs := by
    rw [← heightBits_number, ← heightBits_number, hl, h]
  exact List.map_injective_iff.mpr (by intro a b; cases a <;> cases b <;> simp) e

end semiring

theorem boolean_digits {F : Type} [Field F] {ds : List F} (h : ∀ d ∈ ds, d = 0 ∨ d = 1) :
    ∃ bs, ds = digits F bs := by
  induction ds with
  | nil => exact ⟨[], rfl⟩
  | cons d ds ih =>
    obtain ⟨bs, e⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases h d List.mem_cons_self with rfl | rfl
    · exact ⟨false :: bs, by rw [e]; rfl⟩
    · exact ⟨true :: bs, by rw [e]; rfl⟩

/-- A number below `2 ^ n` is determined by its `n` bits over a field. -/
theorem heightBits_inj {F : Type} [Field F] : ∀ {n h k : Nat}, h < 2 ^ n → k < 2 ^ n →
    heightBits F n h = heightBits F n k → h = k
  | 0, h, k, hh, hk, _ => by simp at hh hk; omega
  | n + 1, h, k, hh, hk, e => by
    rw [heightBits_succ, heightBits_succ] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    rw [Nat.pow_succ] at hh hk
    have half := heightBits_inj (by omega) (by omega) e1
    have last : h % 2 = k % 2 := by
      have e2 := (List.cons.inj e2).1
      rcases Nat.mod_two_eq_zero_or_one h with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one k with b | b <;> simp [a, b] at e2 ⊢
    omega

theorem number_zeros (n : Nat) : number (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', number_snoc, ih]; rfl

theorem number_cons (b : Bool) (bs : List Bool) :
    number (b :: bs) = (if b then 2 ^ bs.length else 0) + number bs := by
  induction bs using List.reverseRecOn with
  | nil => cases b <;> rfl
  | append_singleton bs c ih =>
    rw [← List.cons_append, number_snoc, ih, number_snoc, List.length_append, List.length_singleton,
      Nat.pow_succ]
    cases b <;> simp; ring

variable {E : Type} [Field E]

/-- The recursive verifier requires bits, and a leading one only before zeros. Then exactly
one height is accepted natively for the same openings. Its bits can be rebuilt, any bits that
the recursive verifier rebuilds are its bits, and the observed value is this height. -/
theorem observed_height (cast : Base →+* E) (n : Nat) (small : 2 ^ (n + 1) ≤ 2130706433)
    (degree : List E) (length : degree.length = n + 1) (bits : ∀ d ∈ degree, d = 0 ∨ d = 1)
    (cube : degree.headD 0 = 1 → ∀ d ∈ degree.tail, d = 0) :
    ∃ h, Native n degree h ∧ (∀ h', Native n degree h' → h' = h) ∧
      Rebuilt cast degree (heightBits Base (n + 1) h) ∧ ∀ rebuilt, Rebuilt cast degree rebuilt →
        rebuilt = heightBits Base (n + 1) h ∧ Tape.height rebuilt = (h : Base) := by
  obtain ⟨bs, rfl⟩ := boolean_digits bits
  have hl : bs.length = n + 1 := by simpa [digits] using length
  have native : Native n (digits E bs) (number bs) := by
    refine ⟨?_, by rw [← hl, heightBits_number]⟩
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hl' : bs.length = n := by simpa using hl
      rw [number_cons, hl']
      cases b with
      | false => have := number_lt bs; rw [hl'] at this; simp; omega
      | true =>
        have zeros : bs = List.replicate bs.length false := by
          refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
          have := cube (by simp [digits]) (if b then 1 else 0) (List.mem_map_of_mem hb)
          cases b <;> simp_all
        rw [zeros, number_zeros]; simp
  refine ⟨number bs, native, fun h' hn => ?_, ?_, fun rebuilt hr => ?_⟩
  · have bound : ∀ h, h ≤ 2 ^ n → h < 2 ^ (n + 1) := fun h hh => by
      have : 0 < 2 ^ n := by positivity
      rw [Nat.pow_succ]; omega
    exact heightBits_inj (bound _ hn.1) (bound _ native.1) (hn.2.symm.trans native.2)
  · rw [← hl, heightBits_number]
    refine ⟨(number bs : Nat), by rw [horner_digits, map_natCast], by simp [digits], ?_,
      horner_digits bs⟩
    intro b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    cases c <;> simp
  · obtain ⟨x, hx, len, boolean, value⟩ := hr
    obtain ⟨cs, rfl⟩ := boolean_digits fun b hb => by
      rcases mul_eq_zero.mp (boolean b hb) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have lc : cs.length = bs.length := by simpa [digits] using len
    rw [horner_digits] at hx value
    have eq : ((number cs : Nat) : Base) = (number bs : Nat) :=
      cast.injective (by rw [value, hx, map_natCast])
    have nat : number cs = number bs := by
      have h1 := number_lt cs
      have h2 := number_lt bs
      rw [lc, hl] at h1
      rw [hl] at h2
      have := congrArg ZMod.val eq
      rwa [ZMod.val_cast_of_lt (h1.trans_le small), ZMod.val_cast_of_lt (h2.trans_le small)] at this
    obtain rfl := number_inj lc nat
    refine ⟨by rw [← hl, heightBits_number], ?_⟩
    rw [← horner_digits]
    simp only [Tape.height, horner, add_comm]

end Proofs.Ziren.ZkmRecursionCircuit.ChipHeight
