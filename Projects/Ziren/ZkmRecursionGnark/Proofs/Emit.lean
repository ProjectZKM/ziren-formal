module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Semantics

@[expose] public section

/-! Assignments on which the emitted opcodes run execute the builder operations
on the values of the builder's names. -/
namespace zkm_recursion_gnark

variable {r p : Nat} {E : Type}

theorem assign_comp {K K' V : Type} [DecidableEq K] [DecidableEq K'] (g : K → K')
    (inj : Function.Injective g) (m : K' → V) (l : List K) (xs : List V) :
    (fun i => assign m (l.map g) xs (g i)) = assign (fun i => m (g i)) l xs := by
  induction l generalizing m xs with
  | nil => rfl
  | cons k ks ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, assign]
      rw [ih]
      congr 1
      funext i
      by_cases h : i = k
      · subst h; simp
      · simp [Function.update_of_ne h, Function.update_of_ne (fun e => h (inj e))]

theorem assign_other {K K' V : Type} [DecidableEq K'] (g : K → K') (m : K' → V) (l : List K')
    (xs : List V) (i : K) (h : ∀ k ∈ l, g i ≠ k) : assign m l xs (g i) = m (g i) := by
  induction l generalizing m xs with
  | nil => rfl
  | cons k ks ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [assign]
      rw [ih _ _ fun k hk => h k (List.mem_cons_of_mem _ hk)]
      exact Function.update_of_ne (h k List.mem_cons_self) _ _

namespace Env

@[simp] theorem restrict_setV_var (σ : Env Ref r p E) (a : Nat) (x : ZMod r) :
    (σ.setV (.var a) x).restrict = σ.restrict.setV a x := by
  ext i
  · by_cases h : i = a
    · subst h; simp [restrict, setV]
    · simp [restrict, setV, Function.update_apply, h]
  · rfl
  · rfl

@[simp] theorem restrict_setF_felt (σ : Env Ref r p E) (a : Nat) (x : ZMod p) :
    (σ.setF (.felt a) x).restrict = σ.restrict.setF a x := by
  ext i
  · rfl
  · by_cases h : i = a
    · subst h; simp [restrict, setF]
    · simp [restrict, setF, Function.update_apply, h]
  · rfl

@[simp] theorem restrict_setE_ext (σ : Env Ref r p E) (a : Nat) (x : E) :
    (σ.setE (.ext a) x).restrict = σ.restrict.setE a x := by
  ext i
  · rfl
  · rfl
  · by_cases h : i = a
    · subst h; simp [restrict, setE]
    · simp [restrict, setE, Function.update_apply, h]

@[simp] theorem restrict_setV_backend (σ : Env Ref r p E) (k : Nat) (x : ZMod r) :
    (σ.setV (.backend k) x).restrict = σ.restrict := by
  ext i <;> simp [restrict, setV]

@[simp] theorem restrict_setF_backend (σ : Env Ref r p E) (k : Nat) (x : ZMod p) :
    (σ.setF (.backend k) x).restrict = σ.restrict := by
  ext i <;> simp [restrict, setF]

@[simp] theorem restrict_setE_backend (σ : Env Ref r p E) (k : Nat) (x : E) :
    (σ.setE (.backend k) x).restrict = σ.restrict := by
  ext i <;> simp [restrict, setE]

theorem restrict_setVs (σ : Env Ref r p E) (l : List Nat) (xs : List (ZMod r)) :
    (σ.setVs (l.map .var) xs).restrict = σ.restrict.setVs l xs := by
  ext i
  · exact congrFun (assign_comp Ref.var (fun _ _ h => Ref.var.inj h) σ.vars l xs) i
  · rfl
  · rfl

theorem restrict_setFs (σ : Env Ref r p E) (l : List Nat) (xs : List (ZMod p)) :
    (σ.setFs (l.map .felt) xs).restrict = σ.restrict.setFs l xs := by
  ext i
  · rfl
  · exact congrFun (assign_comp Ref.felt (fun _ _ h => Ref.felt.inj h) σ.felts l xs) i
  · rfl

@[simp] theorem vars_restrict (σ : Env Ref r p E) (i : Nat) : σ.restrict.vars i = σ.vars (.var i) := rfl
@[simp] theorem felts_restrict (σ : Env Ref r p E) (i : Nat) :
    σ.restrict.felts i = σ.felts (.felt i) := rfl
@[simp] theorem exts_restrict (σ : Env Ref r p E) (i : Nat) : σ.restrict.exts i = σ.exts (.ext i) := rfl

section
variable {K : Type} [DecidableEq K]

@[simp] theorem setV_vars (σ : Env K r p E) (a b : K) (x : ZMod r) :
    (σ.setV a x).vars b = if b = a then x else σ.vars b := by
  simp [setV, Function.update_apply]
@[simp] theorem setV_felts (σ : Env K r p E) (a : K) (x : ZMod r) : (σ.setV a x).felts = σ.felts := rfl
@[simp] theorem setV_exts (σ : Env K r p E) (a : K) (x : ZMod r) : (σ.setV a x).exts = σ.exts := rfl
@[simp] theorem setF_felts (σ : Env K r p E) (a b : K) (x : ZMod p) :
    (σ.setF a x).felts b = if b = a then x else σ.felts b := by
  simp [setF, Function.update_apply]
@[simp] theorem setF_vars (σ : Env K r p E) (a : K) (x : ZMod p) : (σ.setF a x).vars = σ.vars := rfl
@[simp] theorem setF_exts (σ : Env K r p E) (a : K) (x : ZMod p) : (σ.setF a x).exts = σ.exts := rfl
@[simp] theorem setE_exts (σ : Env K r p E) (a b : K) (x : E) :
    (σ.setE a x).exts b = if b = a then x else σ.exts b := by
  simp [setE, Function.update_apply]
@[simp] theorem setE_vars (σ : Env K r p E) (a : K) (x : E) : (σ.setE a x).vars = σ.vars := rfl
@[simp] theorem setE_felts (σ : Env K r p E) (a : K) (x : E) : (σ.setE a x).felts = σ.felts := rfl

end

end Env

theorem map_ref_inj {l l' : List Ref} (h : l.map Arg.ref = l'.map Arg.ref) : l = l' :=
  List.map_injective_iff.mpr (fun _ _ h => Arg.ref.inj h) h

variable [NeZero r] [NeZero p] [CommRing E] [Algebra (ZMod p) E] {ctx : Ctx r p E}
  {σ σ' : Env Ref r p E}

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[simp] theorem run_nil : Run ctx σ [] σ' ↔ σ' = σ := Iff.rfl

@[simp] theorem run_cons {c : Constraint} {cs : List Constraint} :
    Run ctx σ (c :: cs) σ' ↔ ∃ ρ, c.step ctx σ ρ ∧ Run ctx ρ cs σ' := Iff.rfl

theorem run_append {cs ds : List Constraint} :
    Run ctx σ (cs ++ ds) σ' ↔ ∃ ρ, Run ctx σ cs ρ ∧ Run ctx ρ ds σ' := by
  induction cs generalizing σ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, run_cons, ih]
    constructor
    · rintro ⟨ρ, h, ρ', h1, h2⟩; exact ⟨ρ', ⟨ρ, h, h1⟩, h2⟩
    · rintro ⟨ρ', ⟨ρ, h, h1⟩, h2⟩; exact ⟨ρ, h, ρ', h1, h2⟩

/-- The opcodes of one operation execute it. -/
theorem one_sound (k : Nat) (ir : Ir) (h : Run ctx σ (emit.one k ir).2 σ') :
    ir.step ctx σ.restrict σ'.restrict := by
  cases ir
  all_goals
    simp [emit.one, emit.op3, emit.op2, emit.imm, emit.immE, emit.coeffs, Constraint.step] at h
  all_goals try (subst h; simp [Ir.step, Ext.vec]; done)
  all_goals try (obtain ⟨rfl, h⟩ := h; simp [Ir.step, Ext.vec]; try simpa using h)
  case DivFIN | DivF | DivEF | DivE | DivEIN =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, by simpa using hx, by simp [Ext.vec]⟩
  case CircuitSelectV | CircuitSelectF | CircuitSelectE =>
    obtain ⟨x, h1, h0, rfl⟩ := h
    exact ⟨x, by simpa using h1, by simpa using h0, by simp⟩
  case WitnessVar | WitnessFelt | WitnessExt =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, hx, by simp⟩
  case CircuitPoseidon2Permute s0 s1 s2 => exact Env.restrict_setVs σ [s0, s1, s2] _
  case CircuitExt2Felt f0 f1 f2 f3 f4 e => exact Env.restrict_setFs σ [f0, f1, f2, f3, f4] _
  case CircuitNum2BitsV value n output =>
    obtain ⟨out, ho, hlen, m, hm, hmr, hv, rfl⟩ := h
    have ho' : (output.map Ref.var).map Arg.ref = out.map Arg.ref := by
      rw [List.map_map]; exact ho
    obtain rfl := map_ref_inj ho'
    refine ⟨m, by simpa using hlen, hm, hmr, hv, ?_⟩
    rw [Env.restrict_setVs, List.length_map]
  case CircuitNum2BitsF value output =>
    obtain ⟨out, ho, hlen, rfl⟩ := h
    have ho' : (output.map Ref.var).map Arg.ref = out.map Arg.ref := by
      rw [List.map_map]; exact ho
    obtain rfl := map_ref_inj ho'
    refine ⟨by simpa using hlen, ?_⟩
    rw [Env.restrict_setVs, List.length_map]
    rfl
  case CircuitPoseidon2PermuteKoalaBear state =>
    obtain ⟨s, ho, hlen, rfl⟩ := h
    have ho' : (state.map Ref.felt).map (fun x => [Arg.ref x]) = s.map fun x => [Arg.ref x] := by
      rw [List.map_map]; exact ho
    obtain rfl := List.map_injective_iff.mpr (fun a b h => by simpa using h) ho'
    refine ⟨by simpa using hlen, ?_⟩
    rw [Env.restrict_setFs, List.map_map]
    rfl
  case CircuitVar2FieldOrderLimbs a limbs =>
    obtain ⟨out, ho, rfl⟩ := h
    have ho' : (limbs.map Ref.felt).map Arg.ref = out.map Arg.ref := by
      rw [List.map_map]; exact ho
    obtain rfl := map_ref_inj ho'
    show _ = _
    rw [Env.restrict_setFs, List.length_map]
    rfl

/-- Assignments on which the emitted opcodes run execute the builder operations
on the values of the builder's names. The backend's own names do not occur in
the statement. -/
theorem emit_sound (k : Nat) (irs : List Ir) (h : Run ctx σ (emit.run k irs).2 σ') :
    Ir.Run ctx σ.restrict irs σ'.restrict := by
  induction irs generalizing k σ with
  | nil => simpa [emit.run, Ir.Run] using congrArg Env.restrict h
  | cons ir rest ih =>
    obtain ⟨ρ, h1, h2⟩ := run_append.mp h
    exact ⟨ρ.restrict, one_sound k ir h1, ih _ h2⟩

/-- The allocator only moves forward, by one for each constant. -/
theorem one_next (k : Nat) (ir : Ir) : k ≤ (emit.one k ir).1 ∧ (emit.one k ir).1 ≤ k + 1 := by
  cases ir <;> simp [emit.one]

end zkm_recursion_gnark
