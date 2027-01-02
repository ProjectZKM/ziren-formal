module

public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Checker
public import Projects.Ziren.ZkmRecursionCore.Spec.Registers
public import Projects.Ziren.ZkmRecursionCore.Proofs.Extension
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The nodes of a checked trace have the values of its registers, and the assertions of the
trace are equations between nodes. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_core.equations Lib.StraightLine KoalaBear

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
  {ρ : Nat → Block Base} {live : Arg → Prop}

/-- The block of an operand. -/
def operand (ρ : Nat → Block Base) (k : Kind) (r : Nat) : Block Base :=
  match k with
  | .reg => ρ r
  | _ => single (r : Base)

theorem val_base (c : Nat) : Arg.val ρ (.const (.f c)) = single (c : Base) := by
  funext i
  fin_cases i <;> simp [Arg.val, Imm.block, single]

theorem val_ext (c : Nat) : Arg.val ρ (.const (.e (scalar c))) = single (c : Base) := by
  funext i
  fin_cases i <;> simp [Arg.val, Imm.block, single, scalar]

theorem val_reg (r : Nat) : Arg.val ρ (.reg r) = ρ r := rfl

/-- What an operation says about the blocks of its operands, by its code. -/
def Meaning (s : Shape) (ρ : Nat → Block Base) (live : Arg → Prop) (d x y : Nat) : Prop :=
  let a := operand ρ s.left x
  let b := operand ρ s.right y
  match s.code with
  | 1 => ρ d = a
  | 2 => element (ρ d) = element a + element b
  | 3 => element (ρ d) = element a - element b
  | 4 => element (ρ d) = element a * element b
  | 5 => element (ρ d) = -element a
  | 6 => live (.reg d) → element b * element (ρ d) = element a
  | 7 => a = b
  | 8 => a ≠ b
  | 9 => ρ d = single (a 0)
  | 10 => ρ d = fun i => (((Imm.e (basis x)).block i : Nat) : Base)
  | _ => True

theorem zero_block : (fun i => (((Imm.e ⟨0, 0, 0, 0, 0⟩).block i : Nat) : Base)) = single 0 := by
  funext i
  fin_cases i <;> simp [Imm.block, single]

theorem one_block : (fun i => (((Imm.e ⟨1, 0, 0, 0, 0⟩).block i : Nat) : Base)) = single 1 := by
  funext i
  fin_cases i <;> simp [Imm.block, single]

theorem single_zero : element (single (0 : Base)) = 0 := by rw [element_single, map_zero]

theorem base_op {o : Spec.Ziren.Machine.Arith} {d l r : Arg} (ne : o ≠ .div)
    (h : (Dsl.base o d l r).holds perm pv (Arg.val ρ) live) :
    o.holds (element (Arg.val ρ l)) (element (Arg.val ρ r)) (element (Arg.val ρ d)) := by
  obtain ⟨hl, hr, hd, h⟩ := h
  have h := h fun e => absurd e ne
  rw [hl, hr, hd, element_single, element_single, element_single]
  cases o
  · exact (congrArg embed h).trans (map_add _ _ _)
  · exact (congrArg embed h).trans (map_sub _ _ _)
  · exact (congrArg embed h).trans (map_mul _ _ _)
  · exact absurd rfl ne
  · exact (map_mul _ _ _).symm.trans (congrArg embed h)

theorem ext_op {o : Spec.Ziren.Machine.Arith} {d l r : Arg} (ne : o ≠ .div)
    (h : (Dsl.ext o d l r).holds perm pv (Arg.val ρ) live) :
    o.holds (element (Arg.val ρ l)) (element (Arg.val ρ r)) (element (Arg.val ρ d)) :=
  h fun e => absurd e ne

theorem shape_meaning {n : Nat} {s : Shape} (hs : equations.shape n = some s) {d x y : Nat}
    (h : (s.ir d x y).holds perm pv ρ live) : Meaning s ρ live d x y := by
  unfold equations.shape at hs
  split at hs <;> try simp only [reduceCtorEq] at hs
  all_goals
    obtain rfl := Option.some.inj hs
    simp only [Meaning, operand]
    simp only [Ir.holds, Ir.norm] at h
  -- Copies of constants.
  · exact h.trans (val_base _)
  · exact h.trans (val_ext _)
  -- Sums.
  · exact base_op (by decide) h
  · have := base_op (by decide) h; rwa [val_base] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_ext] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_base] at this
  · have := ext_op (by decide) h; rwa [val_ext] at this
  -- Differences.
  · exact base_op (by decide) h
  · have := base_op (by decide) h; rwa [val_base] at this
  · have := base_op (by decide) h; rwa [val_base] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_ext] at this
  · have := ext_op (by decide) h; rwa [val_ext] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_base] at this
  -- Products.
  · exact base_op (by decide) h
  · have := base_op (by decide) h; rwa [val_base] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_ext] at this
  · exact ext_op (by decide) h
  · have := ext_op (by decide) h; rwa [val_base] at this
  -- Negations.
  · have := base_op (by decide) h
    rw [val_base, Nat.cast_zero] at this
    exact (this.trans (by rw [single_zero, zero_sub]) :)
  · have := ext_op (by decide) h
    rw [show Arg.val ρ (.const (.e ⟨0, 0, 0, 0, 0⟩)) = single 0 from zero_block] at this
    exact (this.trans (by rw [single_zero, zero_sub]) :)
  -- A quotient.
  · exact fun l => h fun _ => l
  -- Equalities.
  · exact (h zero_block).1
  · split at h
    · rename_i e
      have e : y = 0 := congrArg Ext.c0 e
      subst e
      exact (h zero_block).trans (by rw [Nat.cast_zero])
    · exact ((h zero_block).1).trans (val_ext _)
  -- Inequalities.
  · exact (h one_block).1
  · have := (h one_block).1
    rwa [val_ext] at this
  -- A quotient of a constant.
  · intro l
    have := h fun _ => l
    rwa [val_ext] at this
  -- Equalities in the base field.
  · exact (h ((val_base 0).trans (by rw [Nat.cast_zero]))).1
  · have z : Arg.val ρ (.const (.f 0)) = single 0 := (val_base 0).trans (by rw [Nat.cast_zero])
    split at h
    · rename_i e
      subst e
      exact (h z).trans (by rw [Nat.cast_zero])
    · exact ((h z).1).trans (val_base _)
  -- Coordinates.
  · exact h 0
  · exact h

section
variable (t : Trace)

/-- The value of a node when the registers hold `ρ`. -/
noncomputable def value (ρ : Nat → Block Base) (c : Nat) : Ext5 :=
  t.nodes.value t.consts (fun _ r => element (ρ r)) c

theorem modulus_zero : ((Folder.modulus : Nat) : Ext5) = 0 :=
  Proofs.Ziren.ZkmRecursionCore.Folder.modulus_eq embed

variable {t}

theorem value_const {k c : Nat} (h : isConst t.nodes t.consts k c = true) :
    value t ρ c = element (single (k : Base)) := by
  rw [value, isConst_value _ h, element_single, map_natCast]

theorem kind_shape {i n : Nat} {s : Shape} (form : t.form i = n) (h0 : n ≠ 0) (h1 : n ≠ 1)
    (h2 : n ≠ 2) (hs : equations.shape n = some s) : t.kind i = s.kind := by
  rw [Trace.kind, form]
  split
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · simp only [hs]

/-- Every operation of a trace holds on the registers. -/
def Runs (t : Trace) (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (ρ : Nat → Block Base) (live : Arg → Prop) : Prop :=
  ∀ ir ∈ t.irs, ir.holds perm pv ρ live

theorem runs_ir (holds : Runs t perm pv ρ live) {i : Nat} {s : Shape} (hi : i < t.size)
    (hs : equations.shape (t.form i) = some s) :
    Meaning s ρ live (t.reg i) (t.reg (t.left i)) (t.reg (t.right i)) := by
  refine shape_meaning hs (holds _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩))
  rw [Trace.ir, hs]
  rfl

/-- The node of an entry has the value of its register or constant. -/
theorem node_value (ok : t.Checked) (holds : Runs t perm pv ρ live) :
    ∀ i < t.size, t.kind i ≠ .none → value t ρ (t.node i) = element (operand ρ (t.kind i) (t.reg i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hk
    have hc := below_iff ok i hi
    simp only [Trace.step, force_eq] at hc
    split at hc
    · rename_i e
      have k : t.kind i = .reg := by simp only [Trace.kind, e]
      rw [k]
      exact exactInput_value _ hc
    · rename_i e
      have k : t.kind i = .base := by simp only [Trace.kind, e]
      rw [k]
      exact value_const hc
    · rename_i e
      have k : t.kind i = .ext := by simp only [Trace.kind, e]
      rw [k]
      exact value_const hc
    · rename_i h0 h1 h2
      split at hc
      · exact absurd hc (by simp)
      · rename_i s hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨lx, ly⟩, kx⟩, ky⟩, hc⟩ := hc
        have lx : t.left i < i := by simpa using lx
        have ly : t.right i < i := by simpa using ly
        have ks := kind_shape rfl h0 h1 h2 hs
        have mean := runs_ir holds hi hs
        have vx (n : s.left ≠ .none) := ih _ lx (lx.trans hi) (by rwa [kx])
        have vy (n : s.right ≠ .none) := ih _ ly (ly.trans hi) (by rwa [ky])
        rw [kx] at vx
        rw [ky] at vy
        have sides : s.left ≠ .none ∧ s.right ≠ .none ∧
            (s.kind = .reg ∨ s.kind = .none) := by
          unfold equations.shape at hs
          split at hs <;> first
            | (simp only [reduceCtorEq] at hs)
            | (obtain rfl := Option.some.inj hs; decide)
        have vx := vx sides.1
        have vy := vy sides.2.1
        have kr : t.kind i = .reg := by
          rcases sides.2.2 with k | k
          · rw [ks, k]
          · exact absurd (ks.trans k) hk
        rw [kr]
        change _ = element (ρ (t.reg i))
        simp only [Meaning] at mean
        split at hc
        · rename_i c
          simp only [c] at mean
          rw [Nat.eq_of_beq_eq_true hc, vx, mean]
        · exact exactInput_value _ hc
        · exact exactInput_value _ hc
        · exact exactInput_value _ hc
        · rename_i c
          exact absurd (ks.symm.trans kr) (by
            unfold equations.shape at hs
            split at hs <;> first
              | (simp only [reduceCtorEq] at hs)
              | (obtain rfl := Option.some.inj hs; first | (exact absurd c (by decide)) | decide))
        · rename_i c
          exact absurd (ks.symm.trans kr) (by
            unfold equations.shape at hs
            split at hs <;> first
              | (simp only [reduceCtorEq] at hs)
              | (obtain rfl := Option.some.inj hs; first | (exact absurd c (by decide)) | decide))
        · have r := rule_value modulus_zero (fun _ r => element (ρ r)) hc
          change value t ρ _ = Lib.StraightLine.apply _ (value t ρ _) (value t ρ _) at r
          rw [r, vx, vy]
          generalize s.code = o at *
          unfold rule at hc
          split at hc
          · exact mean.symm
          · exact mean.symm
          · exact mean.symm
          · exact mean.symm
          · exact absurd hc (by simp)

/-- The values of the operands of a fact. -/
theorem fact_value (ok : t.Checked) (holds : Runs t perm pv ρ live) {o x y i : Nat}
    (h : t.fact o x y i = true) : ∃ s, equations.shape (t.form i) = some s ∧ s.code = o ∧ i < t.size ∧
      value t ρ x = element (operand ρ s.left (t.reg (t.left i))) ∧
      value t ρ y = element (operand ρ s.right (t.reg (t.right i))) := by
  simp only [Trace.fact, Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  have hi : i < t.size := by simpa using hi
  split at h
  · exact absurd h (by simp)
  · rename_i s hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ho, hx⟩, hy⟩ := h
    have hc := below_iff ok i hi
    simp only [Trace.step, force_eq] at hc
    split at hc
    · rename_i e; rw [e] at hs; exact absurd hs (by simp [equations.shape])
    · rename_i e; rw [e] at hs; exact absurd hs (by simp [equations.shape])
    · rename_i e; rw [e] at hs; exact absurd hs (by simp [equations.shape])
    · rw [hs] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨lx, ly⟩, kx⟩, ky⟩, -⟩ := hc
      have lx : t.left i < i := by simpa using lx
      have ly : t.right i < i := by simpa using ly
      have sides : s.left ≠ .none ∧ s.right ≠ .none := by
        unfold equations.shape at hs
        split at hs <;> first
          | (simp only [reduceCtorEq] at hs)
          | (obtain rfl := Option.some.inj hs; decide)
      refine ⟨s, hs, Nat.eq_of_beq_eq_true ho, hi, ?_, ?_⟩
      · rw [← Nat.eq_of_beq_eq_true hx, node_value ok holds _ (lx.trans hi) (by rw [kx]; exact sides.1), kx]
      · rw [← Nat.eq_of_beq_eq_true hy, node_value ok holds _ (ly.trans hi) (by rw [ky]; exact sides.2), ky]

theorem fact_eq (ok : t.Checked) (holds : Runs t perm pv ρ live) {x y i : Nat}
    (h : t.fact 7 x y i = true) : value t ρ x = value t ρ y := by
  obtain ⟨s, hs, ho, hi, hx, hy⟩ := fact_value ok holds h
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  rw [hx, hy, mean]

theorem fact_ne (ok : t.Checked) (holds : Runs t perm pv ρ live) {x y i : Nat}
    (h : t.fact 8 x y i = true) : value t ρ x ≠ value t ρ y := by
  obtain ⟨s, hs, ho, hi, hx, hy⟩ := fact_value ok holds h
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  rw [hx, hy]
  exact fun e => mean (element_inj.mp e)

theorem fact_limb (ok : t.Checked) (holds : Runs t perm pv ρ live) {x i : Nat}
    (h : t.fact 9 x x i = true) (b : Nat) (hb : value t ρ x = b) : value t ρ (t.node i) = b := by
  obtain ⟨s, hs, ho, hi, hx, -⟩ := fact_value ok holds h
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  have kind : t.form i = 36 ∧ s.kind = .reg := by
    generalize t.form i = n at hs
    unfold equations.shape at hs
    split at hs <;> first
      | (simp only [reduceCtorEq] at hs)
      | (obtain rfl := Option.some.inj hs; first | (exact absurd ho (by decide)) | exact ⟨rfl, rfl⟩)
  have k : t.kind i = .reg := by
    rw [kind_shape rfl ?_ ?_ ?_ hs, kind.2] <;> rw [kind.1] <;> decide
  have q := node_value ok holds i hi (by rw [k]; decide)
  rw [k] at q
  have single_cast : element (single (b : Base)) = (b : Ext5) := by rw [element_single, map_natCast]
  have block := element_inj.mp ((hx.symm.trans hb).trans single_cast.symm)
  rw [q, operand, mean, block]
  exact single_cast

/-- An entry with an operation of code `o` writes a register, whose value its node has. -/
theorem fact_written (ok : t.Checked) (holds : Runs t perm pv ρ live) {o x y i : Nat}
    (h : t.fact o x y i = true) (written : o = 2 ∨ o = 4 ∨ o = 10) :
    ∃ s, equations.shape (t.form i) = some s ∧ s.code = o ∧ i < t.size ∧ s.kind = .reg ∧
      value t ρ (t.node i) = element (ρ (t.reg i)) := by
  obtain ⟨s, hs, ho, hi, -, -⟩ := fact_value ok holds h
  have kind : s.kind = .reg := by
    have w : s.code = 2 ∨ s.code = 4 ∨ s.code = 10 := ho ▸ written
    generalize t.form i = n at hs
    unfold equations.shape at hs
    split at hs <;> first
      | (simp only [reduceCtorEq] at hs)
      | (obtain rfl := Option.some.inj hs; first | rfl | simp at w)
  have f (n : Nat) (hn : n < 3) : t.form i ≠ n := fun e => by
    rw [e] at hs
    interval_cases n <;> exact absurd hs (by simp [equations.shape])
  have k : t.kind i = .reg := by rw [kind_shape rfl (f 0 (by decide)) (f 1 (by decide)) (f 2 (by decide)) hs, kind]
  have q := node_value ok holds i hi (by rw [k]; decide)
  rw [k] at q
  exact ⟨s, hs, ho, hi, kind, q⟩

theorem fact_sum (ok : t.Checked) (holds : Runs t perm pv ρ live) {x y i : Nat}
    (h : t.fact 2 x y i = true) : value t ρ (t.node i) = value t ρ x + value t ρ y := by
  obtain ⟨s, hs, ho, hi, hx, hy⟩ := fact_value ok holds h
  obtain ⟨-, -, -, -, -, q⟩ := fact_written ok holds h (.inl rfl)
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  rw [q, mean, hx, hy]

theorem fact_product (ok : t.Checked) (holds : Runs t perm pv ρ live) {x y i : Nat}
    (h : t.fact 4 x y i = true) : value t ρ (t.node i) = value t ρ x * value t ρ y := by
  obtain ⟨s, hs, ho, hi, hx, hy⟩ := fact_value ok holds h
  obtain ⟨-, -, -, -, -, q⟩ := fact_written ok holds h (.inr (.inl rfl))
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  rw [q, mean, hx, hy]

theorem entry_reg (ok : t.Checked) (holds : Runs t perm pv ρ live) {i : Nat} (hi : i < t.size)
    (k : t.kind i = .reg) : value t ρ (t.node i) = element (ρ (t.reg i)) := by
  have q := node_value ok holds i hi (by rw [k]; decide)
  rwa [k] at q

/-- The operands of an addition in the base field are base field values. -/
theorem adds_base (holds : Runs t perm pv ρ live) {s l r : Nat} (h : t.adds s l r = true) :
    ρ l = single (ρ l 0) ∧ ρ r = single (ρ r 0) := by
  simp only [Trace.adds, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, f⟩, hl⟩, hr⟩ := h
  have f : t.form s = 5 := Nat.eq_of_beq_eq_true f
  have run := holds _ (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr (by simpa using hs), by
    rw [Trace.ir, f]; rfl⟩)
  simp only [Ir.holds, Ir.norm, Dsl.holds] at run
  rw [← Nat.eq_of_beq_eq_true hl, ← Nat.eq_of_beq_eq_true hr]
  exact ⟨run.1, run.2.1⟩

/-- The coordinate that a product multiplies. -/
theorem product_coordinate (ok : t.Checked) (holds : Runs t perm pv ρ live) {m k e : Nat}
    (h : t.product m k e = true) (small : k < 5) :
    value t ρ (t.node (t.left m)) = root ^ k ∧ value t ρ (t.node (t.right m)) = element (ρ (t.felt m)) := by
  simp only [Trace.product, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, -⟩, hr⟩, kr⟩, h⟩ := h
  refine ⟨?_, entry_reg ok holds (by simpa using hr) kr⟩
  split at h
  · rename_i k0
    subst k0
    rw [value_const h, element_single, Nat.cast_one, map_one, pow_zero]
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨he, hlt⟩, fe⟩, ke⟩ := h
    have fe : t.form e = 37 := Nat.eq_of_beq_eq_true fe
    have he : t.left m = e := Nat.eq_of_beq_eq_true he
    have hlt : e < t.size := by simpa using hlt
    have hs : equations.shape (t.form e) = some ⟨.reg, 10, .base, .base, fun d k _ => .ImmE d (basis k)⟩ := by
      rw [fe]; rfl
    have kr : t.kind e = .reg := by
      rw [kind_shape rfl (by rw [fe]; decide) (by rw [fe]; decide) (by rw [fe]; decide) hs]
    have mean := runs_ir holds hlt hs
    simp only [Meaning] at mean
    rw [he, entry_reg ok holds hlt kr, mean, Nat.eq_of_beq_eq_true ke, element_eq]
    interval_cases k <;> simp [basis, Imm.block]

/-- A split holds the first coordinate of `x` in a register. -/
theorem fact_split (ok : t.Checked) (holds : Runs t perm pv ρ live) {x : Nat} {p : Trace.Split}
    (h : t.splits x p = true) (b : Nat) (hb : value t ρ x = b) : value t ρ (t.splitOut p) = b := by
  simp only [Trace.splits, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hq, z, h0, h1, h2, h3, h4, p0, p1, p2, p3, p4, c0, c1, c2, c3, c4, d0, d1, d2⟩ := h
  obtain ⟨b0, b1⟩ := adds_base holds d0
  obtain ⟨b2, b3⟩ := adds_base holds d1
  obtain ⟨b4, -⟩ := adds_base holds d2
  obtain ⟨e0, f0⟩ := product_coordinate ok holds c0 (by decide)
  obtain ⟨e1, f1⟩ := product_coordinate ok holds c1 (by decide)
  obtain ⟨e2, f2⟩ := product_coordinate ok holds c2 (by decide)
  obtain ⟨e3, f3⟩ := product_coordinate ok holds c3 (by decide)
  obtain ⟨e4, f4⟩ := product_coordinate ok holds c4 (by decide)
  have sum := fact_eq ok holds hq
  rw [fact_sum ok holds h4, fact_sum ok holds h3, fact_sum ok holds h2, fact_sum ok holds h1,
    fact_sum ok holds h0, value_const z, fact_product ok holds p0, fact_product ok holds p1,
    fact_product ok holds p2, fact_product ok holds p3, fact_product ok holds p4,
    e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, b0, b1, b2, b3, b4, hb] at sum
  have block : (![ρ (t.felt p.m0) 0, ρ (t.felt p.m1) 0, ρ (t.felt p.m2) 0, ρ (t.felt p.m3) 0,
      ρ (t.felt p.m4) 0] : Block Base) = single (b : Base) := by
    refine element_inj.mp ?_
    rw [element_single (b : Base), map_natCast, ← sum]
    simp [element_eq, single]
    ring
  have first : ρ (t.felt p.m0) 0 = (b : Base) := congrFun block 0
  rw [Trace.splitOut, f0, b0, first, element_single, map_natCast]

theorem fact_quot (ok : t.Checked) (holds : Runs t perm pv ρ live)
    (read : ∀ i j, t.reads i j = true → live (.reg (t.reg i))) {x y i j : Nat}
    (h : t.fact 6 x y i = true) (used : t.reads i j = true) :
    value t ρ y * value t ρ (t.node i) = value t ρ x := by
  obtain ⟨s, hs, ho, hi, hx, hy⟩ := fact_value ok holds h
  have mean := runs_ir holds hi hs
  simp only [Meaning, ho] at mean
  have form : (t.form i = 28 ∨ t.form i = 33) ∧ s.kind = .reg := by
    generalize t.form i = n at hs
    unfold equations.shape at hs
    split at hs <;> first
      | (simp only [reduceCtorEq] at hs)
      | (obtain rfl := Option.some.inj hs; first | (exact absurd ho (by decide)) | exact ⟨.inl rfl, rfl⟩ | exact ⟨.inr rfl, rfl⟩)
  have k : t.kind i = .reg := by
    rw [kind_shape rfl ?_ ?_ ?_ hs, form.2] <;> rcases form.1 with f | f <;> rw [f] <;> decide
  have q := node_value ok holds i hi (by rw [k]; decide)
  rw [k] at q
  rw [hx, hy, q]
  exact mean (read i j used)

end

end Proofs.Ziren.ZkmRecursionCore.Equations
