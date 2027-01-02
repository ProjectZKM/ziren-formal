module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Parts
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Recursion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

/-! What the parts of the outer circuit fix, on every run of the builder operations. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren.Machine chip packing Proofs.Ziren.ZkmRecursionCore

variable {w : Assignment scalar} {τ τ' : Values}

/-- A placed part runs between two states, and the names that are kept have their final values after it. -/
theorem placed_run {keep : Names} {prog part : List Ir} (h : Placed keep prog part)
    (run : Ir.Run (hostContext w) τ prog τ') : ∃ ρ σ : Values, Ir.Run (hostContext w) ρ part σ ∧
      (∀ i ∈ keep.felts, τ'.felts i = σ.felts i) ∧ (∀ i ∈ keep.exts, τ'.exts i = σ.exts i) ∧
      ∀ i ∈ keep.vars, τ'.vars i = σ.vars i := by
  obtain ⟨pre, post, rfl, later⟩ := h
  rw [irRun_append] at run
  obtain ⟨σ, h1, h2⟩ := run
  rw [irRun_append] at h1
  obtain ⟨ρ, -, h1⟩ := h1
  exact ⟨ρ, σ, h1, run_frame h2 later⟩

/-! ### The key -/

theorem key_run {e commitment pc c k : Nat} (ne : commitment ≠ e)
    (h : Ir.Run (hostContext w) τ (keyOps e commitment pc c k) τ') :
    τ'.vars commitment = (c : ZMod scalar) ∧ τ'.felts pc = (k : ZMod modulus) := by
  simp only [keyOps, Ir.Run, Ir.step] at h
  obtain ⟨ρ, rfl, σ, ⟨rfl, a⟩, κ, ⟨rfl, b⟩, rfl⟩ := h
  refine ⟨?_, b⟩
  simpa using a.symm

/-! ### The main commitment -/

open Finset in
theorem limb_run {acc bit x : Nat} (n j : Nat)
    (bits : ∀ i < j + n, τ.vars (bit + i) = ((x / 2 ^ i % 2 : Nat) : ZMod scalar))
    (h : Ir.Run (hostContext w) τ (limbOps acc bit j n) τ') :
    τ'.vars = τ.vars ∧ (∀ i < acc, τ'.felts i = τ.felts i) ∧
      τ'.felts acc = τ.felts acc +
        ((∑ i ∈ range n, x / 2 ^ (j + i) % 2 * 2 ^ (j + i) : Nat) : ZMod modulus) := by
  induction n generalizing τ j with
  | zero => cases h; simp
  | succ n ih =>
    rw [limbOps, irRun_append] at h
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨a, s1, b, s2, c, s3, d, s4, e⟩ := h1
    have s1 : a = τ.setF (acc + 1 + 3 * j) (τ.felts acc + ((2 ^ j % modulus : Nat) : ZMod modulus)) := s1
    have s2 : b = a.setF (acc + 2 + 3 * j) (a.felts (acc + 1 + 3 * j) + ((0 : Nat) : ZMod modulus)) := s2
    obtain ⟨y, one, zero, s3⟩ := s3
    have s4 : d = c.setF acc (c.felts (acc + 3 + 3 * j) + ((0 : Nat) : ZMod modulus)) := s4
    have e : ρ = d := e
    have v : ρ.vars = τ.vars := by rw [e, s4, s3, s2, s1]; rfl
    have low : ∀ i < acc, ρ.felts i = τ.felts i := by
      intro i hi
      have a1 : i ≠ acc := by omega
      have a2 : i ≠ acc + 3 + 3 * j := by omega
      have a3 : i ≠ acc + 2 + 3 * j := by omega
      have a4 : i ≠ acc + 1 + 3 * j := by omega
      rw [e, s4, s3, s2, s1]
      simp [a1, a2, a3, a4]
    have bv : b.vars (bit + j) = ((x / 2 ^ j % 2 : Nat) : ZMod scalar) := by
      rw [s2, s1]; exact bits j (by omega)
    have hi1 : b.felts (acc + 2 + 3 * j) = τ.felts acc + ((2 ^ j : Nat) : ZMod modulus) := by
      rw [s2, s1]; simp
    have hi0 : b.felts acc = τ.felts acc := by
      have a3 : acc ≠ acc + 2 + 3 * j := by omega
      have a4 : acc ≠ acc + 1 + 3 * j := by omega
      rw [s2, s1]; simp [a3, a4]
    have top : ρ.felts acc = τ.felts acc + ((x / 2 ^ j % 2 * 2 ^ j : Nat) : ZMod modulus) := by
      have : ρ.felts acc = y := by rw [e, s4, s3]; simp
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with z | z
      · rw [z] at bv ⊢
        rw [zero (by rw [bv]; simp), hi0]; simp
      · rw [z] at bv ⊢
        rw [one (by rw [bv]; simp), hi1]; simp
    obtain ⟨v', low', top'⟩ := ih (j + 1) (fun i hi => by rw [v]; exact bits i (by omega)) h2
    refine ⟨v'.trans v, fun i hi => (low' i hi).trans (low i hi), ?_⟩
    rw [top', top, sum_range_succ', Nat.cast_add, add_assoc, add_comm ((_ : Nat) : ZMod modulus)]
    congr 2
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [show j + 1 + i = j + (i + 1) by omega]

open Finset in
theorem limb_value (x k : Nat) : ∑ i ∈ range 64, x / 2 ^ (64 * k) / 2 ^ i % 2 * 2 ^ i =
    x / 2 ^ (64 * k) % 2 ^ 64 := digits_sum _ 64

/-- After `split_32` the limbs are the four digits of the canonical value in base `2 ^ 64`, as field
elements. No earlier name changes. -/
theorem split_run {root b : Nat} (hb : root < b)
    (h : Ir.Run (hostContext w) τ (splitOps root b) τ') :
    (∀ i < b, τ'.vars i = τ.vars i ∧ τ'.felts i = τ.felts i) ∧
      ∀ k < 4, τ'.felts (limbName b k) =
        (((τ.vars root).val / 2 ^ (64 * k) % 2 ^ 64 : Nat) : ZMod modulus) := by
  obtain ⟨ρ, ⟨m, -, -, mr, mv, s⟩, h⟩ := h
  have mx : m = (τ.vars root).val := by rw [← mv, ZMod.val_natCast_of_lt mr]
  have len : (List.range' b 256).length = 256 := List.length_range'
  obtain ⟨l, hl⟩ : ∃ l, l = List.range' b 256 := ⟨_, rfl⟩
  rw [← hl] at s len
  have bit : ∀ i < 256, ρ.vars (b + i) = ((m / 2 ^ i % 2 : Nat) : ZMod scalar) := by
    intro i hi
    have size : ((zkm_recursion_gnark.bits m l.length).map (Nat.cast : Nat → ZMod scalar)).length = 256 := by
      rw [List.length_map, zkm_recursion_gnark.bits, List.length_map, List.length_range, len]
    have v : ρ.vars (b + i) = assign τ.vars l
      ((zkm_recursion_gnark.bits m l.length).map (Nat.cast : Nat → ZMod scalar)) (b + i) := by rw [s]; rfl
    have g := assign_range τ.vars b 256 _ size i hi
    rw [← hl] at g
    rw [v, g]
    simp only [zkm_recursion_gnark.bits, List.getElem_map, List.getElem_range]
  have low : ∀ i < b, ρ.vars i = τ.vars i ∧ ρ.felts i = τ.felts i := by
    intro i hi
    have v : ρ.vars i = assign τ.vars l
      ((zkm_recursion_gnark.bits m l.length).map (Nat.cast : Nat → ZMod scalar)) i := by rw [s]; rfl
    have f : ρ.felts = τ.felts := by rw [s]; rfl
    refine ⟨v.trans (other _ _ _ fun k => ?_), by rw [f]⟩
    rw [hl] at k
    have := (List.mem_range'_1.mp k).1
    omega
  have chain : ∀ (n k : Nat) (ρ σ : Values), k + n ≤ 4 →
      (∀ i < 256, ρ.vars (b + i) = ((m / 2 ^ i % 2 : Nat) : ZMod scalar)) →
      Ir.Run (hostContext w) ρ ((List.range' k n).flatMap fun i =>
        .ImmF (limbName b i) 0 :: limbOps (limbName b i) (b + 64 * i) 0 64) σ →
      σ.vars = ρ.vars ∧ (∀ i < limbName b k, σ.felts i = ρ.felts i) ∧
        ∀ i, k ≤ i → i < k + n → σ.felts (limbName b i) = ((m / 2 ^ (64 * i) % 2 ^ 64 : Nat) : ZMod modulus) := by
    intro n
    induction n with
    | zero => intro k ρ σ _ _ h; cases h; exact ⟨rfl, fun _ _ => rfl, fun i h1 h2 => by omega⟩
    | succ n ih =>
      intro k ρ σ hk hbit h
      rw [List.range'_succ, List.flatMap_cons, irRun_append] at h
      obtain ⟨κ, ⟨μ, s, h1⟩, h2⟩ := h
      have s : μ = ρ.setF (limbName b k) ((0 : Nat) : ZMod modulus) := s
      obtain ⟨v1, l1, t1⟩ := limb_run (x := m / 2 ^ (64 * k)) 64 0 (fun i hi => by
        rw [s]
        show ρ.vars (b + 64 * k + i) = _
        rw [show b + 64 * k + i = b + (64 * k + i) by omega, hbit _ (by omega), pow_add,
          Nat.div_div_eq_div_mul]) h1
      have vκ : κ.vars = ρ.vars := by rw [v1, s]; rfl
      obtain ⟨v2, l2, t2⟩ := ih (k + 1) κ σ (by omega) (fun i hi => by rw [vκ]; exact hbit i hi) h2
      refine ⟨v2.trans vκ, fun i hi => ?_, fun i h1 h2 => ?_⟩
      · rw [l2 i (by unfold limbName at *; omega), l1 i hi, s, Env.setF_felts, if_neg (by omega)]
      · by_cases c : i = k
        · subst c
          rw [l2 _ (by unfold limbName; omega), t1, s]
          simp only [Env.setF_felts, if_true, Nat.cast_zero, zero_add]
          rw [limb_value]
        · exact t2 i (by omega) (by omega)
  have h : Ir.Run (hostContext w) ρ ((List.range' 0 4).flatMap fun i =>
      .ImmF (limbName b i) 0 :: limbOps (limbName b i) (b + 64 * i) 0 64) τ' := h
  obtain ⟨v, l, t⟩ := chain 4 0 ρ τ' (by omega) bit h
  rw [mx] at t
  exact ⟨fun i hi => ⟨by rw [v]; exact (low i hi).1, (l i (by unfold limbName; omega)).trans (low i hi).2⟩,
    fun k hk => t k (by omega) (by omega)⟩

theorem asserts_run {f g : Nat → Nat} {l : List Nat}
    (h : Ir.Run (hostContext w) τ (l.map fun i => .AssertEqF (f i) (g i)) τ') :
    τ' = τ ∧ ∀ i ∈ l, τ.felts (f i) = τ.felts (g i) := by
  induction l generalizing τ with
  | nil => cases h; simp
  | cons a l ih =>
    obtain ⟨ρ, ⟨rfl, e⟩, h⟩ := h
    obtain ⟨rfl, r⟩ := ih h
    exact ⟨rfl, fun i hi => by rcases List.mem_cons.mp hi with rfl | hi <;> [exact e; exact r i hi]⟩

theorem zeros_run {f : Nat → Nat} {c : Nat} {l : List Nat}
    (h : Ir.Run (hostContext w) τ (l.map fun i => .AssertEqFI (f i) c) τ') :
    τ' = τ ∧ ∀ i ∈ l, τ.felts (f i) = (c : ZMod modulus) := by
  induction l generalizing τ with
  | nil => cases h; simp
  | cons a l ih =>
    obtain ⟨ρ, ⟨rfl, e⟩, h⟩ := h
    obtain ⟨rfl, r⟩ := ih h
    exact ⟨rfl, fun i hi => by rcases List.mem_cons.mp hi with rfl | hi <;> [exact e; exact r i hi]⟩

/-- The eight observed field elements are those of the native `digest_felts` for the root, and the
preprocessed root is the commitment of the key. -/
theorem commitment_run {root b observed preprocessed commitment : Nat} (hr : root < b)
    (ho : observed + 8 ≤ b) (h : Ir.Run (hostContext w) τ
      (commitmentOps root b observed preprocessed commitment) τ') :
    (∀ k < 4, τ'.felts (observed + k) =
      (((τ'.vars root).val / 2 ^ (64 * k) % 2 ^ 64 : Nat) : ZMod modulus)) ∧
    (∀ k < 4, τ'.felts (observed + 4 + k) = 0) ∧ τ'.vars preprocessed = τ'.vars commitment := by
  rw [commitmentOps, irRun_append] at h
  obtain ⟨κ, h, h4⟩ := h
  rw [irRun_append] at h
  obtain ⟨μ, h, h3⟩ := h
  rw [irRun_append] at h
  obtain ⟨ν, h1, h2⟩ := h
  obtain ⟨keep, limb⟩ := split_run hr h1
  obtain ⟨rfl, eq⟩ := asserts_run h2
  obtain ⟨rfl, zero⟩ := zeros_run h3
  obtain ⟨_, ⟨rfl, last⟩, rfl⟩ := h4
  refine ⟨fun k hk => ?_, fun k hk => ?_, last⟩
  · rw [← eq k (List.mem_range.mpr hk), limb k hk, (keep root hr).1]
  · simpa using zero k (List.mem_range.mpr hk)

theorem assign_range' {V : Type} (m : Nat → V) (b n : Nat) (xs : List V) (len : xs.length = n)
    (k : Nat) (h : k < n) : assign m (List.range' b n) xs (b + k) = xs[k] := by
  have := assign_get m (List.range' b n) xs List.nodup_range' (by simp [len]) k (by simpa using h)
  simpa using this

/-! ### The heights -/

section heights
variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {ρ : Nat → Block Base}

local notation "el" => Spec.Ziren.Machine.element

theorem const_small (c : Nat) :
    el (fun i => ((compiler.Imm.e ⟨c, 0, 0, 0, 0⟩).block i : Base)) = ((c : Nat) : KoalaBear.Ext5) := by
  have : (fun i => ((compiler.Imm.e ⟨c, 0, 0, 0, 0⟩).block i : Base)) = single (c : Base) := by
    funext i; fin_cases i <;> simp [compiler.Imm.block, single]
  rw [this, element_single, map_natCast]

theorem degree_run {s : Nat} (two : el (ρ s) = 2) (ds : List Nat) (i : Nat)
    (holds : ∀ op ∈ degreeOps s i ds, op.holds perm pv ρ fun _ => True) :
    el (ρ (s + 1 + 3 * (i + ds.length))) =
      ds.foldl (fun a d => a * 2 + el (ρ d)) (el (ρ (s + 1 + 3 * i))) := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    simp only [degreeOps, List.cons_append, List.nil_append, List.forall_mem_cons] at holds
    obtain ⟨h1, h2, h3, rest⟩ := holds
    have h1 : el (ρ (s + 2 + 3 * i)) = el (ρ (s + 1 + 3 * i)) * el (ρ s) := h1 fun _ => trivial
    have h2 : el (ρ (s + 3 + 3 * i)) = el (ρ (s + 2 + 3 * i)) + el (ρ d) := h2 fun _ => trivial
    have h3 : el (ρ (s + 4 + 3 * i)) = el (ρ (s + 3 + 3 * i)) +
      el (fun i => ((compiler.Imm.e ⟨0, 0, 0, 0, 0⟩).block i : Base)) := h3 fun _ => trivial
    rw [const_small, Nat.cast_zero, add_zero] at h3
    have := ih (i + 1) rest
    rw [List.length_cons, show i + (ds.length + 1) = i + 1 + ds.length by omega, this, List.foldl_cons]
    congr 1
    rw [show s + 1 + 3 * (i + 1) = s + 4 + 3 * i by omega, h3, h2, h1, two]

theorem total_run {u b h n : Nat} (two : ρ u 0 = 2)
    (bits : ∀ i < n, ρ (b + i) 0 = ((h / 2 ^ (n - 1 - i) % 2 : Nat) : Base)) (m i : Nat) (hi : i + m = n)
    (start : ρ (u + 1 + 3 * i) 0 = ((h / 2 ^ (n - i) : Nat) : Base))
    (holds : ∀ op ∈ totalOps u b i m, op.holds perm pv ρ fun _ => True) :
    ρ (u + 1 + 3 * n) 0 = (h : Base) := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    simpa using start
  | succ m ih =>
    simp only [totalOps, List.cons_append, List.nil_append, List.forall_mem_cons] at holds
    obtain ⟨h1, h2, h3, rest⟩ := holds
    have h1 : ρ (u + 2 + 3 * i) 0 = ρ (u + 1 + 3 * i) 0 * ρ u 0 := h1.2.2.2 fun _ => trivial
    have h2 : ρ (u + 3 + 3 * i) 0 = ρ (u + 2 + 3 * i) 0 + ρ (b + i) 0 := h2.2.2.2 fun _ => trivial
    have h3 : ρ (u + 4 + 3 * i) 0 = ρ (u + 3 + 3 * i) 0 + ((0 : Nat) : Base) := h3.2.2.2 fun _ => trivial
    refine ih (i + 1) (by omega) ?_ rest
    rw [show u + 1 + 3 * (i + 1) = u + 4 + 3 * i by omega, h3, h2, h1, two, start, bits i (by omega),
      Nat.cast_zero, add_zero]
    have e : n - i = n - (i + 1) + 1 := by omega
    have e' : n - 1 - i = n - (i + 1) := by omega
    rw [e, e', pow_succ, ← Nat.div_div_eq_div_mul]
    have d := Nat.div_add_mod (h / 2 ^ (n - (i + 1))) 2
    conv_rhs => rw [← d]
    push_cast
    ring

/-- The base coordinate of the recomposed degree is the constant height. -/
theorem height_run {x : HeightNames} {h : Nat} (small : h < 2 ^ x.degree.length)
    (holds : ∀ op ∈ heightOps x h, op.holds perm pv ρ fun _ => True) {k : Nat}
    (value : Spec.Ziren.ChipHeight.horner (x.degree.map fun d => el (ρ d)) = (k : KoalaBear.Ext5)) :
    (h : KoalaBear.Ext5) = k := by
  simp only [heightOps, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true] at holds
  obtain ⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, deg⟩, limbs⟩, bits⟩, j1, j2⟩, tot⟩, last⟩ := holds
  have two : el (ρ x.sum) = 2 := by
    have : ρ x.sum = fun i => ((compiler.Imm.e ⟨2, 0, 0, 0, 0⟩).block i : Base) := i1
    rw [this, const_small]; norm_num
  have zero : el (ρ (x.sum + 1)) = 0 := by
    have : ρ (x.sum + 1) = fun i => ((compiler.Imm.e ⟨0, 0, 0, 0, 0⟩).block i : Base) := i2
    rw [this, const_small]; norm_num
  have sum := degree_run two x.degree 0 deg
  rw [Nat.zero_add, Nat.mul_zero, Nat.add_zero, zero] at sum
  have sum' : el (ρ (x.sum + 1 + 3 * x.degree.length)) = (k : KoalaBear.Ext5) := by
    rw [sum, ← value, Spec.Ziren.ChipHeight.horner, List.foldl_map]
  have top : ρ (x.sum + 1 + 3 * x.degree.length) = single (k : Base) := by
    apply element_inj.mp
    rw [sum', element_single, map_natCast]
  have limb : ρ (x.sum + 2 + 3 * x.degree.length) = single (ρ (x.sum + 1 + 3 * x.degree.length) 0) := limbs 0
  have tw : ρ x.total 0 = 2 := by
    have : ρ x.total = fun i => ((compiler.Imm.f 2).block i : Base) := j1
    rw [this]; simp [compiler.Imm.block]
  have tz : ρ (x.total + 1) 0 = 0 := by
    have : ρ (x.total + 1) = fun i => ((compiler.Imm.f 0).block i : Base) := j2
    rw [this]; simp [compiler.Imm.block]
  have bs : ∀ i < x.degree.length,
      ρ (x.bits + i) 0 = ((h / 2 ^ (x.degree.length - 1 - i) % 2 : Nat) : Base) := by
    intro i hi
    have := bits _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have : ρ (x.bits + i) =
      fun j => ((compiler.Imm.f (h / 2 ^ (x.degree.length - 1 - i) % 2)).block j : Base) := this
    rw [this]; simp [compiler.Imm.block]
  have t := total_run tw bs x.degree.length 0 (by omega)
    (by rw [Nat.mul_zero, Nat.add_zero, tz, Nat.sub_zero, Nat.div_eq_of_lt small, Nat.cast_zero]) tot
  have e : ρ (x.total + 1 + 3 * x.degree.length) = ρ (x.sum + 2 + 3 * x.degree.length) := by
    refine (last ?_).1
    funext i
    fin_cases i <;> simp [compiler.Arg.val, compiler.Imm.block, single]
  have : (h : Base) = (k : Base) := by
    rw [← t, e, limb, top]; simp [single]
  have := congrArg embed this
  simpa using this

end heights

/-! ### The end of the circuit -/

theorem copies_run {base : Nat} {g : Nat → Nat} (n k : Nat) (hg : ∀ i < k + n, g i < base)
    (h : Ir.Run (hostContext w) τ ((List.range' k n).map fun i => .AddFI (base + i) (g i) 0) τ') :
    (∀ i < base, τ'.felts i = τ.felts i) ∧ (∀ i < k, τ'.felts (base + i) = τ.felts (base + i)) ∧
      ∀ i, k ≤ i → i < k + n → τ'.felts (base + i) = τ.felts (g i) := by
  induction n generalizing τ k with
  | zero => cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [List.range'_succ] at h
    obtain ⟨ρ, s, h⟩ := h
    have s : ρ = τ.setF (base + k) (τ.felts (g k) + ((0 : Nat) : ZMod modulus)) := s
    obtain ⟨l, m, v⟩ := ih (k + 1) (fun i hi => hg i (by omega)) h
    have low : ∀ i < base, ρ.felts i = τ.felts i := fun i hi => by
      rw [s, Env.setF_felts, if_neg (by omega)]
    refine ⟨fun i hi => (l i hi).trans (low i hi), fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [m i (by omega), s, Env.setF_felts, if_neg (by omega)]
    · by_cases c : i = k
      · subst c
        rw [m i (by omega), s, Env.setF_felts, if_pos rfl]; simp
      · rw [v i (by omega) (by omega), low _ (hg i (by omega))]

/-- The values of a state whose names start at `q`. -/
def stateOf (τ : Values) (q : Nat) : Fin 16 → Base := fun i => τ.felts (q + i.val)

theorem chunk_run {q : Nat} {chunk : List Nat} (small : ∀ c ∈ chunk, c < q)
    (h : Ir.Run (hostContext w) τ (chunkOps q chunk) τ') :
    (∀ i < q, τ'.felts i = τ.felts i) ∧ stateOf τ' (q + 16) =
      hash fun i => if h : i.val < (chunk.map τ.felts).length then (chunk.map τ.felts)[i.val]
        else stateOf τ q i := by
  rw [chunkOps, irRun_append] at h
  obtain ⟨ρ, h1, _, ⟨-, s⟩, rfl⟩ := h
  rw [List.range_eq_range'] at h1
  obtain ⟨l, -, v⟩ := copies_run 16 0 (fun i hi => by
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ‹_›, Option.getD_some]
      exact lt_trans (small _ (List.getElem_mem _)) (by omega)
    · omega) h1
  have len : (List.range' (q + 16) 16).length = 16 := List.length_range'
  constructor
  · intro i hi
    have : τ'.felts i = assign ρ.felts (List.range' (q + 16) 16)
        ((hostContext w).perm16 ((List.range' (q + 16) 16).map ρ.felts)) i := by rw [s]; rfl
    rw [this, other _ _ _ fun k => by have := (List.mem_range'_1.mp k).1; omega]
    exact l i (by omega)
  · have arg : (fun i : Fin 16 => ((List.range' (q + 16) 16).map ρ.felts).getD i 0) =
        fun i : Fin 16 => if h : i.val < (chunk.map τ.felts).length then (chunk.map τ.felts)[i.val]
          else stateOf τ q i := by
      funext i
      have e : ((List.range' (q + 16) 16).map ρ.felts).getD i 0 = ρ.felts (q + 16 + i) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
        simp
      rw [e, v i (by omega) (by omega)]
      by_cases c : i.val < chunk.length
      · have m : i.val < (chunk.map τ.felts).length := by simpa using c
        rw [if_pos c]
        refine Eq.trans ?_ (dif_pos m).symm
        simp [List.getD_eq_getElem?_getD, c]
      · have m : ¬i.val < (chunk.map τ.felts).length := by simpa using c
        rw [if_neg c]
        refine Eq.trans ?_ (dif_neg m).symm
        rfl
    funext i
    have size : ((hostContext w).perm16 ((List.range' (q + 16) 16).map ρ.felts)).length = 16 := by
      exact List.length_ofFn
    have : stateOf τ' (q + 16) i = assign ρ.felts (List.range' (q + 16) 16)
        ((hostContext w).perm16 ((List.range' (q + 16) 16).map ρ.felts)) (q + 16 + i) := by
      rw [stateOf, s]; rfl
    rw [this, assign_range' ρ.felts (q + 16) 16 _ size i i.isLt]
    exact (List.getElem_ofFn _).trans (congrFun (congrArg Proofs.Ziren.ZkmRecursionCore.hash arg) i)

theorem chunks_run {q : Nat} {chunks : List (List Nat)} (small : ∀ c ∈ chunks, ∀ x ∈ c, x < q)
    (h : Ir.Run (hostContext w) τ (chunksOps q chunks) τ') :
    (∀ i < q, τ'.felts i = τ.felts i) ∧ stateOf τ' (q + 16 * chunks.length) =
      (chunks.map fun c => c.map τ.felts).foldl
        (fun s c => hash fun i => if h : i.val < c.length then c[i.val] else s i) (stateOf τ q) := by
  induction chunks generalizing τ q with
  | nil => cases h; exact ⟨fun _ _ => rfl, rfl⟩
  | cons c cs ih =>
    rw [chunksOps, irRun_append] at h
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨l1, s1⟩ := chunk_run (small c List.mem_cons_self) h1
    obtain ⟨l2, s2⟩ := ih (fun c hc x hx => lt_trans (small c (List.mem_cons_of_mem _ hc) x hx) (by omega)) h2
    refine ⟨fun i hi => (l2 i (by omega)).trans (l1 i hi), ?_⟩
    rw [List.length_cons, show q + 16 * (cs.length + 1) = q + 16 + 16 * cs.length by ring, s2, s1,
      List.map_cons, List.foldl_cons]
    congr 1
    refine List.map_congr_left fun c hc => List.map_congr_left fun x hx => ?_
    exact l1 x (small c (List.mem_cons_of_mem _ hc) x hx)

theorem constants_run {q c : Nat} (n k : Nat)
    (h : Ir.Run (hostContext w) τ ((List.range' k n).map fun i => .ImmF (q + i) c) τ') :
    (∀ i < q, τ'.felts i = τ.felts i) ∧ (∀ i < k, τ'.felts (q + i) = τ.felts (q + i)) ∧
      ∀ i, k ≤ i → i < k + n → τ'.felts (q + i) = (c : ZMod modulus) := by
  induction n generalizing τ k with
  | zero => cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [List.range'_succ] at h
    obtain ⟨ρ, s, h⟩ := h
    have s : ρ = τ.setF (q + k) (c : ZMod modulus) := s
    obtain ⟨l, m, v⟩ := ih (k + 1) h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [l i hi, s, Env.setF_felts, if_neg (by omega)]
    · rw [m i (by omega), s, Env.setF_felts, if_neg (by omega)]
    · by_cases e : i = k
      · subst e; rw [m i (by omega), s, Env.setF_felts, if_pos rfl]
      · exact v i (by omega) (by omega)

/-- The completion flag is one, and the digest is the sponge hash of the chunks. -/
theorem root_run {complete q digest : Nat} {chunks : List (List Nat)} (hc : complete < q)
    (hd : digest + 8 ≤ q) (small : ∀ c ∈ chunks, ∀ x ∈ c, x < q)
    (h : Ir.Run (hostContext w) τ (rootOps complete q digest chunks) τ') :
    τ'.felts complete = 1 ∧ (∀ i < q, τ'.felts i = τ.felts i) ∧
      ∀ i : Fin 8, τ'.felts (digest + i) =
        absorbChunks hash (chunks.map fun c => c.map τ'.felts) (i.castLE (by omega)) := by
  rw [rootOps, irRun_append] at h
  obtain ⟨ρ, h, h3⟩ := h
  obtain ⟨_, ⟨rfl, one⟩, h⟩ := h
  have h : Ir.Run (hostContext w) _ (hashOps q chunks) ρ := h
  rw [hashOps, irRun_append] at h
  obtain ⟨κ, h1, h2⟩ := h
  rw [List.range_eq_range'] at h1
  obtain ⟨l1, -, v1⟩ := constants_run 16 0 h1
  obtain ⟨l2, v2⟩ := chunks_run small h2
  obtain ⟨rfl, eq⟩ := asserts_run h3
  refine ⟨by rw [l2 _ hc, l1 _ hc, one]; simp, fun i hi => (l2 i hi).trans (l1 i hi), fun i => ?_⟩
  rw [eq i (List.mem_range.mpr i.isLt)]
  have z : stateOf κ q = 0 := by
    funext i
    exact (v1 i (by omega) (by omega)).trans Nat.cast_zero
  have same : (chunks.map fun c => c.map κ.felts) = chunks.map fun c => c.map τ'.felts :=
    List.map_congr_left fun c hc => List.map_congr_left fun x hx => (l2 x (small c hc x hx)).symm
  have := congrFun v2 (i.castLE (by omega))
  rw [z, same] at this
  exact this

theorem words_run {t f : Nat} (h : Ir.Run (hostContext w) τ (wordOps t f) τ') :
    τ'.vars (t + 1) = ((packWords ((List.range' f 8).map fun i => (τ.felts i).val) : Nat) : ZMod scalar) ∧
      τ'.felts = τ.felts := by
  obtain ⟨v, e⟩ := pack_run (by omega) (by omega) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega) h
  refine ⟨?_, e⟩
  rw [v]
  congr 2

/-- The three public inputs are the packings of the canonical values, if the first of the 32 values
is a byte. No field element changes. -/
theorem commit_run {a d v r : Nat} (h : Ir.Run (hostContext w) τ (commitOps a d v r) τ') :
    τ'.felts = τ.felts ∧
    ((τ.felts d).val < 256 → w.digest =
      ((packBytes ((List.range' d 32).map fun i => (τ.felts i).val) : Nat) : ZMod scalar)) ∧
    w.vkeyHash = ((packWords ((List.range' v 8).map fun i => (τ.felts i).val) : Nat) : ZMod scalar) ∧
    w.vkRoot = ((packWords ((List.range' r 8).map fun i => (τ.felts i).val) : Nat) : ZMod scalar) := by
  have hp : modulus < 2 ^ 31 := by norm_num [modulus]
  rw [commitOps, irRun_append] at h
  obtain ⟨ρ5, h, h6⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ4, h, h5⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ3, h, h4⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ2, h, h3⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ1, h1, h2⟩ := h
  have f1 := digest_felts hp h1
  obtain ⟨_, ⟨rfl, c2⟩, rfl⟩ := h2
  obtain ⟨v3, f3⟩ := words_run h3
  obtain ⟨_, ⟨rfl, c4⟩, rfl⟩ := h4
  obtain ⟨v5, f5⟩ := words_run h5
  obtain ⟨_, ⟨rfl, c6⟩, rfl⟩ := h6
  refine ⟨f5.trans (f3.trans f1), fun byte => ?_, ?_, ?_⟩
  · exact c2.symm.trans (digest_run hp byte h1).2
  · rw [f1] at v3; exact c4.symm.trans v3
  · rw [f3, f1] at v5; exact c6.symm.trans v5

end zkm_recursion_gnark.circuit
