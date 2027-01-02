module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.ChipHeight
import Mathlib.Tactic.Ring

@[expose] public section

/-! A program in which `heights` finds its steps observes, for each chip, the height whose bits
are the opened degree. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren zkm_recursion_core zkm_recursion_core.equations
open Proofs.Ziren.ZkmRecursionCircuit (ChipHeight.boolean_digits ChipHeight.horner_digits)

variable {E : Type} [Field E] {e : Env} {v : Nat → E} (h : Valued e v)
include h

theorem base2_sound {two : Nat} (h2 : v two = 2) (acc : Nat) (ds : List Nat) :
    Sound (base2 two acc ds : Look e Nat) fun r =>
      v r = (ds.map v).foldl (fun a d => a * 2 + d) (v acc) := by
  induction ds generalizing acc with
  | nil => exact Sound.pure rfl
  | cons d ds ih =>
    refine Sound.bind (sound_mul h _ _) fun t ht => Sound.bind (sound_add h _ _) fun a ha =>
      (ih a).mono fun r hr => ?_
    rw [hr, ha, ht, h2, List.map_cons, List.foldl_cons]

theorem powers2_sound (i acc : Nat) (bs : List Nat) :
    Sound (powers2 i acc bs : Look e Nat) fun r =>
      v r = v acc + 2 ^ i * (bs.map v).reverse.foldl (fun a d => a * 2 + d) 0 := by
  induction bs generalizing i acc with
  | nil => exact Sound.pure (by simp)
  | cons b bs ih =>
    refine Sound.bind (sound_con h _) fun k hk => Sound.bind (sound_mul h _ _) fun t ht =>
      Sound.bind (sound_add h _ _) fun a ha => (ih (i + 1) a).mono fun r hr => ?_
    rw [hr, ha, ht, hk, List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, pow_succ]
    push_cast
    ring

/-- If the recomposed degree is a number, the observed value is that number. -/
theorem height_sound (degree bs : List Nat) (a : Nat) :
    Sound (equations.height degree bs a : Look e Unit) fun _ =>
      ∀ n : Nat, ChipHeight.horner (degree.map v) = (n : E) → v a = (n : E) := by
  refine Sound.bind (sound_zero h) fun nul h0 => Sound.bind (sound_con h 2) fun two h2 => ?_
  have h2 : v two = 2 := by rw [h2]; norm_num
  refine Sound.bind (base2_sound h h2 _ _) fun x hx => Sound.bind (sound_limb h _) fun f hf =>
    Sound.bind (powers2_sound h _ _ _) fun s hs => Sound.bind (sound_eq h _ _) fun _ he =>
    Sound.bind (base2_sound h h2 _ _) fun o ho => (sound_guard _).mono fun _ hg => ?_
  have same : o = a := by simpa using hg
  intro n hn
  have value : v f = (n : E) := hf n (by rw [hx, h0]; exact hn)
  rw [← same, ho, ← value, ← he, hs, h0]
  simp

theorem heights_sound (os : List (Openings Nat)) (bs : List (List Nat)) (hs : List Nat) :
    Sound (equations.heights os bs hs : Look e Unit) fun _ =>
      List.Forall₂ (fun (a : E) (o : Openings E) => ∀ n : Nat, ChipHeight.horner o.degree = (n : E) → a = (n : E))
        (hs.map v) (os.map (Openings.map v)) := by
  induction os generalizing bs hs with
  | nil =>
    cases bs <;> cases hs <;>
      first | exact Sound.pure .nil | exact (sound_guard false).mono fun _ f => absurd f (by simp)
  | cons o os ih =>
    cases bs with
    | nil => exact (sound_guard false).mono fun _ f => absurd f (by simp)
    | cons b bs =>
      cases hs with
      | nil => exact (sound_guard false).mono fun _ f => absurd f (by simp)
      | cons a hs =>
        exact Sound.bind (height_sound h _ _ _) fun _ head => (ih bs hs).mono fun _ tail =>
          .cons head tail

omit h in
/-- Degree bits that pass the checks of the zerocheck are those of one height, and a value that
equals the recomposed degree is this height. -/
theorem native_height {n : Nat} (small : 2 ^ (n + 1) ≤ 2130706433) (cast : Jagged.Base →+* E)
    {degree : List E} (length : degree.length = n + 1) (bits : ∀ d ∈ degree, d = 0 ∨ d = 1)
    (cube : degree.headD 0 = 1 → ∀ d ∈ degree.tail, d = 0) {a : E}
    (ha : ∀ k : Nat, ChipHeight.horner degree = (k : E) → a = (k : E)) :
    ∃ k : Nat, a = (k : E) ∧ ChipHeight.Native n degree k := by
  obtain ⟨k, native, -, ⟨x, hx, -, -, value⟩, all⟩ :=
    Proofs.Ziren.ZkmRecursionCircuit.ChipHeight.observed_height cast n small degree length bits cube
  refine ⟨k, ha k ?_, native⟩
  have observed := (all _ ⟨x, hx, by simp [ChipHeight.heightBits, length], by
    intro b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    split <;> simp, value⟩).2
  have same : Tape.height (ChipHeight.heightBits Jagged.Base (n + 1) k) =
      ChipHeight.horner (ChipHeight.heightBits Jagged.Base (n + 1) k) := by
    simp only [Tape.height, ChipHeight.horner, add_comm]
  rw [← hx, ← value, ← same, observed, map_natCast]

end Proofs.Ziren.ZkmRecursionCore.Equations
