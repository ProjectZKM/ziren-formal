module

public import Projects.Ziren.ZkmRecursionGnark.Proofs.PublicInputs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The operations of `felt_bytes_to_bn254_var` compute the packing of the committed-values digest. -/
namespace zkm_recursion_gnark
open packing

/-- `bits2num_v_circuit` from the bit `j`: the accumulator `acc` and the bits `b, b + 1, …`. -/
def sumOps (acc b : Nat) : Nat → Nat → List Ir
  | _, 0 => []
  | j, n + 1 => [.MulVI (acc + 1 + 2 * j) (b + j) (2 ^ j),
      .AddV (acc + 2 + 2 * j) acc (acc + 1 + 2 * j), .AddVI acc (acc + 2 + 2 * j) 0] ++
      sumOps acc b (j + 1) n

/-- The bits of a byte, whose names start at `b`, and their sum under the name `b + 31`. The names
in `clear` are set to the variable `zero` before the sum. -/
def byteOps (zero f b : Nat) (clear : List Nat) : List Ir :=
  .CircuitNum2BitsF f (List.range' b 31) :: clear.map (fun i => .AddVI (b + i) zero 0) ++
    .ImmV (b + 31) 0 :: sumOps (b + 31) b 0 31

/-- A byte after the first one. -/
def nextOps (base zero res : Nat) (x : Nat × Nat) : List Ir :=
  byteOps zero x.1 x.2 [] ++ [.MulV (x.2 + 94) res base, .AddV (x.2 + 95) (x.2 + 94) (x.2 + 31),
    .AddVI res (x.2 + 95) 0]

/-- The operations of `felt_bytes_to_bn254_var` for the field elements `f, …, f + n` and names
from `a`. -/
def digestOps (a f n : Nat) : List Ir :=
  [.ImmV a 256, .ImmV (a + 1) 0, .ImmV (a + 2) 0] ++ byteOps (a + 1) f (a + 3) [7, 6, 5] ++
    [.AddVI (a + 2) (a + 34) 0] ++
    ((List.range n).map fun i => (f + 1 + i, a + 97 + 96 * i)).flatMap (nextOps a (a + 1) (a + 2))

/-- The extracted program starts with the witness and these operations, and commits the result. -/
theorem publicInputs_head : emitted.publicInputsIr.take (emitted.publicInputsIr.length - 66) =
    (List.range 48).map (fun i => .WitnessFelt (i + 1) i) ++ digestOps 49 1 31 ++
      [.CircuitCommitCommittedValuesDigest 51] := by decide +kernel

variable {r p : Nat} [NeZero r] [NeZero p] {E : Type} [CommRing E] [Algebra (ZMod p) E]
  {ctx : Ctx r p E}

theorem assign_range (m : Nat → ZMod r) (b n : Nat) (xs : List (ZMod r)) (len : xs.length = n)
    (k : Nat) (h : k < n) : assign m (List.range' b n) xs (b + k) = xs[k] := by
  induction n generalizing m b xs k with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [List.range'_succ, assign]
      cases k with
      | zero =>
        refine (assign_other (id : Nat → Nat) (Function.update m b x) (List.range' (b + 1) n) xs b
          fun k hk e => ?_).trans (by simp)
        have := (List.mem_range'_1.mp hk).1
        have : b = k := e
        omega
      | succ k =>
        have := ih (Function.update m b x) (b + 1) xs (by simpa using len) k (by omega)
        rw [show b + (k + 1) = b + 1 + k by omega, this]
        simp

open Finset in
theorem sum_run {τ τ' : Env Nat r p E} {acc b : Nat} (n j : Nat) (hb : b + 31 = acc)
    (hj : j + n ≤ 31) (h : Ir.Run ctx τ (sumOps acc b j n) τ') :
    τ'.felts = τ.felts ∧ (∀ i < acc, τ'.vars i = τ.vars i) ∧
      τ'.vars acc = τ.vars acc + ∑ i ∈ range n, τ.vars (b + j + i) * ((2 ^ (j + i) : Nat) : ZMod r) := by
  induction n generalizing τ j with
  | zero =>
    simp only [sumOps, Ir.Run] at h
    subst h
    simp
  | succ n ih =>
    rw [sumOps, irRun_append] at h
    obtain ⟨ρ, h1, h2⟩ := h
    simp only [Ir.Run, Ir.step, exists_eq_left] at h1
    obtain ⟨f, o, v⟩ := ih (j + 1) (by omega) h2
    have n1 : ∀ i < acc, ρ.vars i = τ.vars i := by
      intro i hi
      subst h1
      have a1 : i ≠ acc := by omega
      have a2 : i ≠ acc + 2 + 2 * j := by omega
      have a3 : i ≠ acc + 1 + 2 * j := by omega
      simp [a1, a2, a3]
    have n2 : ρ.vars acc = τ.vars acc + τ.vars (b + j) * ((2 ^ j : Nat) : ZMod r) := by
      subst h1
      have a1 : acc ≠ acc + 1 + 2 * j := by omega
      have a2 : acc + 2 + 2 * j ≠ acc := by omega
      have a3 : acc + 1 + 2 * j ≠ acc + 2 + 2 * j := by omega
      simp [a1]
    have n3 : ρ.felts = τ.felts := by subst h1; rfl
    refine ⟨f.trans n3, fun i hi => (o i hi).trans (n1 i hi), ?_⟩
    rw [v, n2, sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [n1 _ (by have := mem_range.mp hi; omega), show b + (j + 1) + i = b + j + (i + 1) by omega,
      show j + 1 + i = j + (i + 1) by omega]

open Finset in
theorem digits_sum (v n : Nat) : ∑ i ∈ range n, v / 2 ^ i % 2 * 2 ^ i = v % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]; ring

open Finset in
/-- The sum after a byte is the value of the field element without its cleared bits. -/
theorem byte_run {τ τ' : Env Nat r p E} {zero f b : Nat} {clear : List Nat} (hz : zero < b)
    (hc : ∀ i ∈ clear, i < 31) (z : τ.vars zero = 0) (h : Ir.Run ctx τ (byteOps zero f b clear) τ') :
    τ'.felts = τ.felts ∧ (∀ i < b, τ'.vars i = τ.vars i) ∧ τ'.vars (b + 31) =
      ((∑ i ∈ range 31, (if i ∈ clear then 0 else (τ.felts f).val / 2 ^ i % 2) * 2 ^ i : Nat) :
        ZMod r) := by
  rw [byteOps, List.cons_append] at h
  obtain ⟨ρ, h1, h⟩ := h
  obtain ⟨-, h1⟩ := h1
  rw [irRun_append] at h
  obtain ⟨σ, h2, h3⟩ := h
  have bit : ∀ i < 31, ρ.vars (b + i) = (((τ.felts f).val / 2 ^ i % 2 : Nat) : ZMod r) := by
    intro i hi
    have g := fun k h => assign_range (r := r) τ.vars b 31
      ((bits (τ.felts f).val (List.range' b 31).length).map Nat.cast) (by simp [bits]) k h
    subst h1
    show assign τ.vars _ _ (b + i) = _
    rw [g i hi]
    simp [bits]
  have low : ∀ i < b, ρ.vars i = τ.vars i := by
    intro i hi
    subst h1
    exact assign_other id _ _ _ i fun k hk e => by
      have := (List.mem_range'_1.mp hk).1
      have : i = k := e
      omega
  have rf : ρ.felts = τ.felts := by subst h1; rfl
  have mid : ∀ (l : List Nat) (ρ σ : Env Nat r p E), (∀ i ∈ l, i < 31) → ρ.vars zero = 0 →
      Ir.Run ctx ρ (l.map fun i => .AddVI (b + i) zero 0) σ → σ.felts = ρ.felts ∧
        (∀ i < b, σ.vars i = ρ.vars i) ∧
        ∀ i < 31, σ.vars (b + i) = if i ∈ l then 0 else ρ.vars (b + i) := by
    intro l
    induction l with
    | nil => intro ρ σ _ _ h; cases h; simp
    | cons a l ih =>
      intro ρ σ hl hz' h
      obtain ⟨κ, s, h⟩ := h
      have s : κ = ρ.setV (b + a) (ρ.vars zero + ((0 : Nat) : ZMod r)) := s
      have kz : κ.vars zero = 0 := by
        rw [s, Env.setV_vars, if_neg (by omega)]; exact hz'
      obtain ⟨f1, l1, v1⟩ := ih κ σ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) kz h
      refine ⟨f1.trans (by rw [s]; rfl), fun i hi => ?_, fun i hi => ?_⟩
      · rw [l1 i hi, s, Env.setV_vars, if_neg (by omega)]
      · rw [v1 i hi]
        by_cases m : i ∈ l
        · simp [m]
        · rw [if_neg m, s, Env.setV_vars]
          by_cases e : i = a
          · subst e; simp [hz']
          · rw [if_neg (by omega), if_neg (by simp [e, m])]
  obtain ⟨f2, l2, v2⟩ := mid clear ρ σ hc ((low zero hz).trans z) h2
  obtain ⟨κ, s, h3⟩ := h3
  have s : κ = σ.setV (b + 31) ((0 : Nat) : ZMod r) := s
  obtain ⟨f3, l3, v3⟩ := sum_run 31 0 rfl (by omega) h3
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · rw [f3, s]; exact f2.trans rf
  · rw [l3 i (by omega), s, Env.setV_vars, if_neg (by omega), l2 i hi, low i hi]
  · rw [v3, s]
    simp only [Env.setV_vars, if_true, Nat.cast_zero, zero_add, Nat.add_zero]
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [if_neg (by omega), v2 i hi, Nat.cast_mul]
    congr 1
    split
    · simp
    · exact bit i hi

open Finset in
/-- The sum after a byte with no cleared bits is the canonical value. -/
theorem full_sum (v : Nat) (h : v < 2 ^ 31) :
    ∑ i ∈ range 31, (if i ∈ ([] : List Nat) then 0 else v / 2 ^ i % 2) * 2 ^ i = v := by
  simp only [List.not_mem_nil, if_false]
  rw [digits_sum, Nat.mod_eq_of_lt h]

open Finset in
/-- Without the bits 5, 6 and 7 a byte is its remainder modulo 32. -/
theorem first_sum (v : Nat) (h : v < 256) :
    ∑ i ∈ range 31, (if i ∈ [7, 6, 5] then 0 else v / 2 ^ i % 2) * 2 ^ i = v % 32 := by
  refine Eq.trans ?_ (digits_sum v 5)
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun i hi => ?_) fun i hi => ?_
  · have := mem_range.mp (mem_sdiff.mp hi).1
    have h5 := mt mem_range.mpr (mem_sdiff.mp hi).2
    by_cases c : i ∈ [7, 6, 5]
    · simp [c]
    · have : 8 ≤ i := by simp at c; omega
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      rw [if_neg c, Nat.div_eq_of_lt (by omega)]; simp
  · have := mem_range.mp hi
    rw [if_neg (by simp; omega)]

theorem next_run {τ τ' : Env Nat r p E} {base zero res : Nat} {x : Nat × Nat} (hp : p < 2 ^ 31)
    (hb : base < x.2) (hz : zero < x.2) (hr : res < x.2) (br : base ≠ res) (zr : zero ≠ res)
    (z : τ.vars zero = 0) (h : Ir.Run ctx τ (nextOps base zero res x) τ') :
    τ'.felts = τ.felts ∧ τ'.vars base = τ.vars base ∧ τ'.vars zero = 0 ∧
      τ'.vars res = τ.vars res * τ.vars base + ((τ.felts x.1).val : ZMod r) := by
  obtain ⟨f, b⟩ := x
  rw [nextOps, irRun_append] at h
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨fe, low, v⟩ := byte_run hz (by simp) z h1
  rw [full_sum _ (lt_trans (ZMod.val_lt _) hp)] at v
  simp only at hb hz hr
  simp only [Ir.Run, Ir.step, exists_eq_left] at h2
  subst h2
  have a1 : res ≠ b + 94 := by omega
  have a2 : base ≠ b + 94 := by omega
  have a3 : base ≠ b + 95 := by omega
  have a4 : zero ≠ b + 94 := by omega
  have a5 : zero ≠ b + 95 := by omega
  refine ⟨fe, ?_, ?_, ?_⟩
  · simp [a2, a3, br, low _ hb]
  · simp [a4, a5, zr, low _ hz, z]
  · simp [low _ hb, low _ hr, v]

theorem nexts_run {τ τ' : Env Nat r p E} {base zero res : Nat} (hp : p < 2 ^ 31)
    (br : base ≠ res) (zr : zero ≠ res) (l : List (Nat × Nat))
    (fresh : ∀ x ∈ l, base < x.2 ∧ zero < x.2 ∧ res < x.2) (z : τ.vars zero = 0)
    (h : Ir.Run ctx τ (l.flatMap (nextOps base zero res)) τ') :
    τ'.felts = τ.felts ∧ τ'.vars res =
      l.foldl (fun a x => a * τ.vars base + ((τ.felts x.1).val : ZMod r)) (τ.vars res) := by
  induction l generalizing τ with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    rw [List.flatMap_cons, irRun_append] at h
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨f0, f1, f2⟩ := fresh x List.mem_cons_self
    obtain ⟨fe, b, z', v⟩ := next_run hp f0 f1 f2 br zr z h1
    obtain ⟨fe', v'⟩ := ih (fun y hy => fresh y (List.mem_cons_of_mem _ hy)) z' h2
    exact ⟨fe'.trans fe, by rw [v', List.foldl_cons, v, b, fe]⟩

/-- The operations change no field element. -/
theorem digest_felts {τ τ' : Env Nat r p E} {a f n : Nat} (hp : p < 2 ^ 31)
    (h : Ir.Run ctx τ (digestOps a f n) τ') : τ'.felts = τ.felts := by
  rw [digestOps, irRun_append] at h
  obtain ⟨ρ3, h, h4⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ2, h, h3⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ1, h1, h2⟩ := h
  simp only [Ir.Run, Ir.step, exists_eq_left] at h1 h3
  have z1 : ρ1.vars (a + 1) = 0 := by subst h1; simp
  have e1 : ρ1.felts = τ.felts := by subst h1; rfl
  obtain ⟨e2, low, -⟩ := byte_run (by omega) (by simp) z1 h2
  have z3 : ρ3.vars (a + 1) = 0 := by subst h3; simp [low, z1]
  have e3 : ρ3.felts = τ.felts := by subst h3; exact e2.trans e1
  refine (nexts_run hp (by omega) (by omega) _ (fun x hx => ?_) z3 h4).1.trans e3
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  simp only
  omega

/-- On every run of these operations the result is the packing of the canonical values, if the
first of them is a byte. -/
theorem digest_run {τ τ' : Env Nat r p E} {a f n : Nat} (hp : p < 2 ^ 31)
    (byte : (τ.felts f).val < 256) (h : Ir.Run ctx τ (digestOps a f n) τ') :
    τ'.felts = τ.felts ∧ τ'.vars (a + 2) =
      ((packBytes ((List.range' f (n + 1)).map fun i => (τ.felts i).val) : Nat) : ZMod r) := by
  rw [digestOps, irRun_append] at h
  obtain ⟨ρ3, h, h4⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ2, h, h3⟩ := h
  rw [irRun_append] at h
  obtain ⟨ρ1, h1, h2⟩ := h
  simp only [Ir.Run, Ir.step, exists_eq_left] at h1 h3
  have z1 : ρ1.vars (a + 1) = 0 := by subst h1; simp
  have b1 : ρ1.vars a = ((256 : Nat) : ZMod r) := by subst h1; simp
  have e1 : ρ1.felts = τ.felts := by subst h1; rfl
  obtain ⟨e2, low, v⟩ := byte_run (by omega) (by simp) z1 h2
  rw [e1, first_sum _ byte] at v
  have z3 : ρ3.vars (a + 1) = 0 := by subst h3; simp [low, z1]
  have b3 : ρ3.vars a = ((256 : Nat) : ZMod r) := by subst h3; simp [low, b1]
  have e3 : ρ3.felts = τ.felts := by subst h3; exact e2.trans e1
  have v3 : ρ3.vars (a + 2) = (((τ.felts f).val % 32 : Nat) : ZMod r) := by
    subst h3
    rw [show a + 3 + 31 = a + 34 by omega] at v
    simp [v]
  obtain ⟨e4, v4⟩ := nexts_run hp (by omega) (by omega) _ (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only
    omega) z3 h4
  refine ⟨e4.trans e3, ?_⟩
  rw [v4, b3, v3, e3, List.foldl_map, foldl_cast 256 (fun i => (τ.felts (f + 1 + i)).val)]
  congr 1
  rw [List.range'_succ, List.map_cons, packBytes]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem commitTail_felts {τ τ' : Env Nat r p E} (h : Ir.Run ctx τ commitTail τ') :
    τ'.felts = τ.felts := by
  rw [commitTail, irRun_append] at h
  obtain ⟨ρ, h1, h2⟩ := h
  rw [irRun_append] at h1 h2
  obtain ⟨ρ1, p1, c1⟩ := h1
  obtain ⟨ρ2, p2, c2⟩ := h2
  simp only [Ir.Run, Ir.step] at c1 c2
  obtain ⟨_, ⟨e1, -⟩, e1'⟩ := c1
  obtain ⟨_, ⟨e2, -⟩, e2'⟩ := c2
  obtain ⟨-, f1⟩ := pack_run (by decide) (by decide) (by decide) p1
  obtain ⟨-, f2⟩ := pack_run (by decide) (by decide) (by decide) p2
  rw [e2', e2, f2, e1', e1, f1]

/-- Every run of the extracted program fixes the public input for the committed values as the
packing of the canonical values of the field elements 1 to 32, if the first of them is a byte. -/
theorem publicInputs_digest {τ τ' : Env Nat r p E} (hp : p < 2 ^ 31)
    (h : Ir.Run ctx τ emitted.publicInputsIr τ') (byte : (τ'.felts 1).val < 256) :
    ctx.digest = ((packBytes ((List.range' 1 32).map fun i => (τ'.felts i).val) : Nat) : ZMod r) := by
  rw [← List.take_append_drop (emitted.publicInputsIr.length - 66) emitted.publicInputsIr,
    publicInputs_tail, publicInputs_head, irRun_append] at h
  obtain ⟨ρ, head, tail⟩ := h
  have keep : τ'.felts = ρ.felts := commitTail_felts tail
  rw [irRun_append] at head
  obtain ⟨σ, head, commit⟩ := head
  rw [irRun_append] at head
  obtain ⟨κ, -, ops⟩ := head
  have commit : Ir.Run ctx σ [.CircuitCommitCommittedValuesDigest 51] ρ := commit
  simp only [Ir.Run, Ir.step] at commit
  obtain ⟨_, ⟨e1, c⟩, e2⟩ := commit
  have felts : ρ.felts = κ.felts := by rw [e2, e1]; exact digest_felts hp ops
  rw [keep, felts] at byte ⊢
  rw [← c]
  exact (digest_run hp byte ops).2

end zkm_recursion_gnark
