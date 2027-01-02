module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Recursion
public import Projects.Ziren.ZkmRecursionGnark.Proofs.PublicInputs
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Shard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-! On every run of the builder operations, the operations with an image in the recursion compiler
hold there for the final values. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren.Machine chip packing Proofs.Ziren.ZkmRecursionCore

abbrev Values := Env Nat scalar modulus KoalaBear.Ext5

theorem element_surjective (x : KoalaBear.Ext5) : element (coefficients x) = x := by
  have sur : Function.Surjective element := fun x => by
    refine ⟨Proofs.Ziren.ZkmRecursionCircuit.Challenger.quintic.repr x, ?_⟩
    have h := Proofs.Ziren.ZkmRecursionCircuit.Challenger.quintic.sum_repr x
    rw [Fin.sum_univ_five] at h
    simp only [Proofs.Ziren.ZkmRecursionCircuit.Challenger.quintic_power, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq] at h
    refine ((element_eq _).trans ?_).trans h
    simp
  exact Function.invFun_eq (sur x)

theorem other {K V : Type} [DecidableEq K] (m : K → V) (l : List K) (xs : List V) {i : K}
    (h : i ∉ l) : assign m l xs i = m i :=
  assign_other id m l xs i fun k hk e => h ((show i = k from e) ▸ hk)

theorem assign_get {K V : Type} [DecidableEq K] (m : K → V) (l : List K) (xs : List V)
    (nodup : l.Nodup) (len : l.length = xs.length) (k : Nat) (h : k < l.length) :
    assign m l xs l[k] = xs[k] := by
  induction l generalizing m xs k with
  | nil => simp at h
  | cons a l ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨na, nl⟩ := List.nodup_cons.mp nodup
      cases k with
      | zero =>
        simp only [assign, List.getElem_cons_zero]
        rw [other _ _ _ na, Function.update_self]
      | succ k =>
        simp only [assign, List.getElem_cons_succ]
        exact ih _ xs nl (by simpa using len) k (by simpa using h)

/-- A step leaves every name that it does not assign. -/
theorem step_frame {ctx : Ctx scalar modulus KoalaBear.Ext5} {τ τ' : Values} {ir : Ir}
    (h : ir.step ctx τ τ') :
    (∀ i ∉ ir.writes.felts, τ'.felts i = τ.felts i) ∧
      (∀ i ∉ ir.writes.exts, τ'.exts i = τ.exts i) ∧
      ∀ i ∉ ir.writes.vars, τ'.vars i = τ.vars i := by
  cases ir
  all_goals simp only [Ir.step, Ir.writes] at h ⊢
  all_goals
    first
    | (subst h; refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
        simp_all [Env.setVs, Env.setFs, other]; done)
    | (obtain ⟨rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    | (obtain ⟨-, rfl⟩ := h; refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
        simp_all [Env.setVs, Env.setFs, other]; done)
    | (obtain ⟨_, -, rfl⟩ := h; refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
        simp_all [Env.setVs, Env.setFs, other]; done)
    | (obtain ⟨_, -, -, rfl⟩ := h; refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
        simp_all [Env.setVs, Env.setFs, other]; done)
    | (obtain ⟨_, -, -, -, -, rfl⟩ := h; refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;>
        simp_all [Env.setVs, Env.setFs, other]; done)

theorem run_frame {ctx : Ctx scalar modulus KoalaBear.Ext5} {τ τ' : Values} {irs : List Ir}
    (h : Ir.Run ctx τ irs τ') {a : Names} (d : ∀ ir ∈ irs, a.disjoint ir.writes = true) :
    (∀ i ∈ a.felts, τ'.felts i = τ.felts i) ∧ (∀ i ∈ a.exts, τ'.exts i = τ.exts i) ∧
      ∀ i ∈ a.vars, τ'.vars i = τ.vars i := by
  induction irs generalizing τ with
  | nil => cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons ir irs ih =>
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨f, e, v⟩ := step_frame h1
    obtain ⟨f', e', v'⟩ := ih h2 fun i hi => d i (List.mem_cons_of_mem _ hi)
    have := d ir List.mem_cons_self
    simp only [Names.disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨fun i hi => (f' i hi).trans (f i (this.1.1 i hi)),
      fun i hi => (e' i hi).trans (e i (this.1.2 i hi)),
      fun i hi => (v' i hi).trans (v i (this.2 i hi))⟩

theorem blocks_ext {ext : Nat → Bool} {τ : Values} {i : Nat} (h : ext i = true) :
    Spec.Ziren.Machine.element (blocks ext τ i) = τ.exts i := by
  have : blocks ext τ i = coefficients (τ.exts i) := by simp only [blocks, h]; rfl
  rw [this]; exact element_surjective _

theorem blocks_felt {ext : Nat → Bool} {τ : Values} {i : Nat} (h : ext i = false) :
    blocks ext τ i = single (K := Base) (τ.felts i) := by simp only [blocks, h]; rfl

theorem blocks_base {ext : Nat → Bool} {τ : Values} {i : Nat} (h : ext i = false) :
    Spec.Ziren.Machine.element (blocks ext τ i) =
      algebraMap (ZMod modulus) KoalaBear.Ext5 (τ.felts i) := by
  rw [blocks_felt h]; exact element_single _

theorem const_ext (c : Ext) : Spec.Ziren.Machine.element (fun i => ((compiler.Imm.e c.core).block i : Base)) =
    element (c.vec modulus) := by
  show Spec.Ziren.Machine.element _ = Spec.Ziren.Machine.element _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem const_base (c : Nat) :
    Spec.Ziren.Machine.element (fun i => ((compiler.Imm.f c).block i : Base)) =
      algebraMap (ZMod modulus) KoalaBear.Ext5 (c : ZMod modulus) := by
  have : (fun i => ((compiler.Imm.f c).block i : Base)) = single (c : Base) := by
    funext i
    fin_cases i <;> simp [compiler.Imm.block, single]
  rw [this]; exact element_single _

section shapes
open compiler
variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base} {ρ : compiler.Arg → Block Base}
  {o : Arith} {d l r : compiler.Arg}

theorem base_holds {x y z : Base} (hl : ρ l = single x) (hr : ρ r = single y) (hd : ρ d = single z)
    (h : o.holds x y z) : (Dsl.base o d l r).holds perm pv ρ fun _ => True := by
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  · rw [hl]; rfl
  · rw [hr]; rfl
  · rw [hd]; rfl
  · rw [hl, hr, hd]; exact h

theorem ext_holds {x y z : KoalaBear.Ext5} (hl : Spec.Ziren.Machine.element (ρ l) = x)
    (hr : Spec.Ziren.Machine.element (ρ r) = y) (hd : Spec.Ziren.Machine.element (ρ d) = z)
    (h : o.holds x y z) : (Dsl.ext o d l r).holds perm pv ρ fun _ => True := by
  intro _
  rw [hl, hr, hd]; exact h

theorem felt_eq_holds {z : compiler.Arg} {x : Base} (hl : ρ l = single x) (hr : ρ r = single x) :
    (Dsl.assertEq false l r z).holds perm pv ρ fun _ => True := fun _ =>
  ⟨hl.trans hr.symm, fun _ => by rw [hl]; rfl⟩

theorem ext_eq_holds {z : compiler.Arg}
    (h : Spec.Ziren.Machine.element (ρ l) = Spec.Ziren.Machine.element (ρ r)) :
    (Dsl.assertEq true l r z).holds perm pv ρ fun _ => True := fun _ =>
  ⟨element_inj.mp h, fun e => by simp at e⟩

theorem ext_ne_holds {z : compiler.Arg} {i : KoalaBear.Ext5}
    (h : (Spec.Ziren.Machine.element (ρ l) - Spec.Ziren.Machine.element (ρ r)) * i = 1) :
    (Dsl.assertNe true l r z).holds perm pv ρ fun _ => True := fun _ =>
  ⟨fun e => by rw [e, sub_self, zero_mul] at h; exact zero_ne_one h, fun e => by simp at e⟩

end shapes

theorem const_felt (c : Nat) : (fun i => ((compiler.Imm.f c).block i : Base)) = single (c : Base) := by
  funext i
  fin_cases i <;> simp [compiler.Imm.block, single]

/-- An operation with an image, whose names keep their values, holds in the recursion compiler. -/
theorem step_core {w : Assignment scalar} {τ τ' σ : Values} {ir : Ir} {op : compiler.Ir}
    {ext : Nat → Bool} {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    (h : ir.step (hostContext w) τ τ') (image : ir.core = some op)
    (kr : ir.reads.typed ext = true) (kw : ir.writes.typed ext = true)
    (rf : ∀ i ∈ ir.reads.felts, σ.felts i = τ.felts i) (re : ∀ i ∈ ir.reads.exts, σ.exts i = τ.exts i)
    (wf : ∀ i ∈ ir.writes.felts, σ.felts i = τ'.felts i)
    (we : ∀ i ∈ ir.writes.exts, σ.exts i = τ'.exts i) (nodup : ir.writes.felts.Nodup) :
    op.holds perm pv (blocks ext σ) fun _ => True := by
  cases ir <;> simp only [Ir.core, Option.some.injEq, reduceCtorEq] at image <;> subst image
  all_goals
    simp only [Ir.reads, Ir.writes, Names.typed, List.all_cons, List.all_nil, Bool.and_true,
      Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at kr kw rf re wf we
  all_goals simp only [Ir.step] at h
  case ImmF a c =>
    subst h
    refine (blocks_felt kw).trans ?_
    rw [wf, Env.setF_felts, if_pos rfl]
    exact (const_felt c).symm
  case ImmE a c =>
    subst h
    refine element_inj.mp (?_ : Spec.Ziren.Machine.element (blocks ext σ a) =
      Spec.Ziren.Machine.element (fun i => ((compiler.Imm.e c.core).block i : Base)))
    refine (blocks_ext kw).trans ?_
    rw [we, Env.setE_exts, if_pos rfl]
    exact (const_ext c).symm
  case AddF a b c | SubF a b c | MulF a b c =>
    subst h
    refine base_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .reg c)
      (x := (σ.felts b : Base)) (y := (σ.felts c : Base)) (blocks_felt kr.1) (blocks_felt kr.2) (blocks_felt kw) ?_
    rw [wf, rf.1, rf.2, Env.setF_felts, if_pos rfl]
    rfl
  case AddFI a b c | SubFI a b c | MulFI a b c =>
    subst h
    refine base_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .const (.f c))
      (x := (σ.felts b : Base)) (y := (c : Base)) (blocks_felt kr) (const_felt c) (blocks_felt kw) ?_
    rw [wf, rf, Env.setF_felts, if_pos rfl]
    rfl
  case SubFIN a b c =>
    subst h
    refine base_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .const (.f b)) (r := .reg c)
      (x := (b : Base)) (y := (σ.felts c : Base)) (const_felt b) (blocks_felt kr) (blocks_felt kw) ?_
    rw [wf, rf, Env.setF_felts, if_pos rfl]
    rfl
  case AddE a b c | SubE a b c | MulE a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .reg c)
      (x := σ.exts b) (y := σ.exts c) (blocks_ext kr.1) (blocks_ext kr.2) (blocks_ext kw) ?_
    rw [we, re.1, re.2, Env.setE_exts, if_pos rfl]
    rfl
  case AddEF a b c | SubEF a b c | MulEF a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .reg c)
      (x := σ.exts b) (y := algebraMap (ZMod modulus) KoalaBear.Ext5 (σ.felts c)) (blocks_ext kr.2) (blocks_base kr.1) (blocks_ext kw) ?_
    rw [we, re, rf, Env.setE_exts, if_pos rfl]
    rfl
  case AddEFI a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .const (.f c))
      (x := σ.exts b) (y := algebraMap (ZMod modulus) KoalaBear.Ext5 (c : ZMod modulus)) (blocks_ext kr) (const_base c) (blocks_ext kw) ?_
    rw [we, re, Env.setE_exts, if_pos rfl]
    rfl
  case AddEI a b c | SubEI a b c | MulEI a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .const (.e c.core))
      (x := σ.exts b) (y := element (c.vec modulus)) (blocks_ext kr) (const_ext c) (blocks_ext kw) ?_
    rw [we, re, Env.setE_exts, if_pos rfl]
    rfl
  case AddEFFI a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .const (.e c.core))
      (x := algebraMap (ZMod modulus) KoalaBear.Ext5 (σ.felts b)) (y := element (c.vec modulus)) (blocks_base kr) (const_ext c) (blocks_ext kw) ?_
    rw [we, rf, Env.setE_exts, if_pos rfl]
    exact add_comm _ _
  case SubEIN a b c =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .const (.e b.core)) (r := .reg c)
      (x := element (b.vec modulus)) (y := σ.exts c) (const_ext b) (blocks_ext kr) (blocks_ext kw) ?_
    rw [we, re, Env.setE_exts, if_pos rfl]
    rfl
  case DivE a b c =>
    obtain ⟨i, hi, rfl⟩ := h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .reg b) (r := .reg c)
      (x := σ.exts b) (y := σ.exts c) (blocks_ext kr.1) (blocks_ext kr.2) (blocks_ext kw) ?_
    rw [we, re.1, re.2, Env.setE_exts, if_pos rfl]
    show τ.exts c * (τ.exts b * i) = τ.exts b
    rw [mul_left_comm, hi, mul_one]
  case DivEIN a b c =>
    obtain ⟨i, hi, rfl⟩ := h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a) (l := .const (.e b.core)) (r := .reg c)
      (x := element (b.vec modulus)) (y := σ.exts c) (const_ext b) (blocks_ext kr) (blocks_ext kw) ?_
    rw [we, re, Env.setE_exts, if_pos rfl]
    show τ.exts c * (element (b.vec modulus) * i) = element (b.vec modulus)
    rw [mul_left_comm, hi, mul_one]
  case NegE a b =>
    subst h
    refine ext_holds (ρ := compiler.Arg.val (blocks ext σ)) (d := .reg a)
      (l := .const (.e ⟨0, 0, 0, 0, 0⟩)) (r := .reg b) (x := 0) (y := σ.exts b) ?_
      (blocks_ext kr) (blocks_ext kw) ?_
    · refine (const_ext ⟨0, 0, 0, 0, 0⟩).trans ?_
      have : element (Ext.vec modulus ⟨0, 0, 0, 0, 0⟩) = element (0 : Fin 5 → ZMod modulus) := by
        congr 1; funext i; fin_cases i <;> simp [Ext.vec]
      rw [this]
      have z := represents.sub 0 0
      rwa [sub_self, sub_self] at z
    · rw [we, re, Env.setE_exts, if_pos rfl]
      exact (zero_sub _).symm
  case AssertEqF a b =>
    obtain ⟨rfl, e⟩ := h
    exact felt_eq_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .reg b)
      (blocks_felt kr.1) ((blocks_felt kr.2).trans (by rw [rf.1, rf.2, e]))
  case AssertEqFI a b =>
    obtain ⟨rfl, e⟩ := h
    have v : blocks ext σ a = single (K := Base) (b : Base) := (blocks_felt kr).trans (by rw [rf, e]; rfl)
    show (if b = 0 then compiler.Dsl.assertZero false (.reg a) (.const (.f 0))
      else compiler.Dsl.assertEq false (.reg a) (.const (.f b)) (.const (.f 0))).holds perm pv
        (compiler.Arg.val (blocks ext σ)) fun _ => True
    by_cases z : b = 0
    · subst z
      rw [if_pos rfl]
      intro _
      refine v.trans ?_
      rw [Nat.cast_zero]
    · rw [if_neg z]
      exact felt_eq_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .const (.f b)) v
        (const_felt b)
  case AssertEqE a b =>
    obtain ⟨rfl, e⟩ := h
    exact ext_eq_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .reg b)
      ((blocks_ext kr.1).trans (by rw [re.1, e, ← re.2]; exact (blocks_ext kr.2).symm))
  case AssertEqEI a b =>
    obtain ⟨rfl, e⟩ := h
    have v : Spec.Ziren.Machine.element (blocks ext σ a) = element (b.vec modulus) :=
      (blocks_ext kr).trans (by rw [re, e]; rfl)
    have v' := v.trans (const_ext b).symm
    show (if b.core = ⟨0, 0, 0, 0, 0⟩ then
        compiler.Dsl.assertZero true (.reg a) (.const (.e ⟨0, 0, 0, 0, 0⟩))
      else compiler.Dsl.assertEq true (.reg a) (.const (.e b.core)) (.const (.e ⟨0, 0, 0, 0, 0⟩))).holds
        perm pv (compiler.Arg.val (blocks ext σ)) fun _ => True
    by_cases z : b.core = ⟨0, 0, 0, 0, 0⟩
    · rw [if_pos z]
      intro _
      refine (element_inj.mp v').trans ?_
      rw [z]
      funext i
      fin_cases i <;> simp [compiler.Imm.block, single]
    · rw [if_neg z]
      exact ext_eq_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .const (.e b.core)) v'
  case AssertNeE a b =>
    obtain ⟨rfl, i, hi⟩ := h
    refine ext_ne_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .reg b) (i := i) ?_
    show (Spec.Ziren.Machine.element (blocks ext σ a) -
      Spec.Ziren.Machine.element (blocks ext σ b)) * i = 1
    rw [blocks_ext kr.1, blocks_ext kr.2, re.1, re.2, hi]
  case AssertNeEI a b =>
    obtain ⟨rfl, i, hi⟩ := h
    refine ext_ne_holds (ρ := compiler.Arg.val (blocks ext σ)) (l := .reg a) (r := .const (.e b.core))
      (i := i) ?_
    have c := const_ext b
    show (Spec.Ziren.Machine.element (blocks ext σ a) -
      Spec.Ziren.Machine.element (fun i => ((compiler.Imm.e b.core).block i : Base))) * i = 1
    rw [blocks_ext kr, c, re]; exact hi
  case CircuitExt2Felt f0 f1 f2 f3 f4 e =>
    subst h
    have v : blocks ext σ e = coefficients (τ.exts e) := by
      have : blocks ext σ e = coefficients (σ.exts e) := by simp only [blocks, kr]; rfl
      rw [this, re]
    have a := fun k (h : k < 5) => assign_get τ.felts [f0, f1, f2, f3, f4]
      (List.ofFn (coefficients (τ.exts e))) nodup (by simp) k (by simpa using h)
    have a0 := a 0 (by omega)
    have a1 := a 1 (by omega)
    have a2 := a 2 (by omega)
    have a3 := a 3 (by omega)
    have a4 := a 4 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn] at a0 a1 a2 a3 a4
    obtain ⟨w0, w1, w2, w3, w4⟩ := wf
    obtain ⟨k0, k1, k2, k3, k4⟩ := kw
    show ∀ i : Fin 5, blocks ext σ ((![f0, f1, f2, f3, f4] : Fin 5 → Nat) i) =
      single (K := Base) (blocks ext σ e i)
    intro i
    rw [v]
    match i with
    | 0 => exact (blocks_felt k0).trans (congrArg (single (K := Base)) (w0.trans a0))
    | 1 => exact (blocks_felt k1).trans (congrArg (single (K := Base)) (w1.trans a1))
    | 2 => exact (blocks_felt k2).trans (congrArg (single (K := Base)) (w2.trans a2))
    | 3 => exact (blocks_felt k3).trans (congrArg (single (K := Base)) (w3.trans a3))
    | 4 => exact (blocks_felt k4).trans (congrArg (single (K := Base)) (w4.trans a4))

/-- On a run of a program, every operation that it carries holds for the final values. -/
theorem carried_holds {w : Assignment scalar} {τ τ' : Values} {prog : List Ir} {op : compiler.Ir}
    {ext : Nat → Bool} {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    (run : Ir.Run (hostContext w) τ prog τ') (h : Carries ext prog op) :
    op.holds perm pv (blocks ext τ') fun _ => True := by
  obtain ⟨pre, ir, post, rfl, image, kr, kw, nodup, hr, hw⟩ := h
  obtain ⟨ρ, -, ρ', step, rest⟩ := irRun_append.mp run
  have R := run_frame (show Ir.Run (hostContext w) ρ (ir :: post) τ' from ⟨ρ', step, rest⟩) hr
  have W := run_frame rest hw
  exact step_core step image kr kw R.1 R.2.1 W.1 W.2.1 nodup

end zkm_recursion_gnark.circuit
