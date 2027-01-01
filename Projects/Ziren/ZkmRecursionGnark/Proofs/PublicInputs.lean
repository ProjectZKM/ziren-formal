module

public import Projects.Ziren.ZkmRecursionGnark.Generated.Emitted
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Emit
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Packing
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Limbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The model returns the constraints of the pinned backend on the samples, and
the operations that pack the verifying-key digest and the root of the
allow-list in the extracted program compute the packing. -/
namespace zkm_recursion_gnark

open packing

/-- The model of `emit` returns the constraints and the allocator state of the
pinned backend on the program with every accepted operation. -/
theorem coverage_eq : emit.run 0 emitted.coverageIr =
    (emitted.coverageNext, emitted.coverageConstraints) := by decide +kernel

/-- The same for the operations that pack and commit the three public inputs. -/
theorem publicInputs_eq : emit.run 0 emitted.publicInputsIr =
    (emitted.publicInputsNext, emitted.publicInputsConstraints) := by decide +kernel

/-- One round of `felts_to_bn254_var` after the first: the word as a native
value, the shifted accumulator, their sum, and the assignment. -/
def roundOps (base acc : Nat) (x : Nat × Nat × Nat × Nat) : List Ir :=
  [.CircuitFelt2Var x.1 x.2.1, .MulV x.2.2.1 acc base, .AddV x.2.2.2 x.2.2.1 x.2.1,
    .AddVI acc x.2.2.2 0]

/-- The operations of `felts_to_bn254_var` as the pinned builder emits them. -/
def packOps (base acc f0 v0 : Nat) (rest : List (Nat × Nat × Nat × Nat)) : List Ir :=
  [.ImmV base 2147483648, .ImmV acc 0, .CircuitFelt2Var f0 v0, .AddVI acc v0 0] ++
    rest.flatMap (roundOps base acc)

/-- The names of a round do not clash with the base and the accumulator. -/
def Fresh (base acc : Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 ≠ base ∧ x.2.1 ≠ acc ∧ x.2.2.1 ≠ base ∧ x.2.2.1 ≠ x.2.1 ∧ x.2.2.2 ≠ base

instance (base acc : Nat) (x : Nat × Nat × Nat × Nat) : Decidable (Fresh base acc x) := by
  unfold Fresh; infer_instance

variable {r p : Nat} [NeZero r] [NeZero p] {E : Type} [CommRing E] [Algebra (ZMod p) E]
  {ctx : Ctx r p E}

theorem irRun_append {τ τ' : Env Nat r p E} {xs ys : List Ir} :
    Ir.Run ctx τ (xs ++ ys) τ' ↔ ∃ ρ, Ir.Run ctx τ xs ρ ∧ Ir.Run ctx ρ ys τ' := by
  induction xs generalizing τ with
  | nil => simp [Ir.Run]
  | cons x xs ih =>
    simp only [List.cons_append, Ir.Run, ih]
    constructor
    · rintro ⟨ρ, h, ρ', h1, h2⟩; exact ⟨ρ', ⟨ρ, h, h1⟩, h2⟩
    · rintro ⟨ρ', ⟨ρ, h, h1⟩, h2⟩; exact ⟨ρ, h, ρ', h1, h2⟩

theorem round_run {τ τ' : Env Nat r p E} {base acc : Nat} {x : Nat × Nat × Nat × Nat}
    (ne : base ≠ acc) (fresh : Fresh base acc x) (h : Ir.Run ctx τ (roundOps base acc x) τ') :
    τ'.vars base = τ.vars base ∧ τ'.felts = τ.felts ∧
      τ'.vars acc = τ.vars acc * τ.vars base + ((τ.felts x.1).val : ZMod r) := by
  obtain ⟨f, v, m, s⟩ := x
  obtain ⟨h1, h2, h3, h4, h5⟩ := fresh
  simp only at h1 h2 h3 h4 h5
  simp only [roundOps, Ir.Run, Ir.step, exists_eq_left] at h
  subst h
  have h6 : acc ≠ v := fun e => h2 e.symm
  have h7 : v ≠ m := fun e => h4 e.symm
  simp [ne, h1.symm, h3.symm, h5.symm, h6, h7]

theorem rounds_run {τ τ' : Env Nat r p E} {base acc : Nat} (ne : base ≠ acc)
    (rest : List (Nat × Nat × Nat × Nat)) (fresh : ∀ x ∈ rest, Fresh base acc x)
    (h : Ir.Run ctx τ (rest.flatMap (roundOps base acc)) τ') :
    τ'.vars base = τ.vars base ∧ τ'.felts = τ.felts ∧
      τ'.vars acc = rest.foldl (fun a x => a * τ.vars base + ((τ.felts x.1).val : ZMod r))
        (τ.vars acc) := by
  induction rest generalizing τ with
  | nil =>
    simp only [List.flatMap_nil, Ir.Run] at h
    subst h
    simp
  | cons x rest ih =>
    rw [List.flatMap_cons, irRun_append] at h
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨b1, f1, a1⟩ := round_run ne (fresh x List.mem_cons_self) h1
    obtain ⟨b2, f2, a2⟩ := ih (fun y hy => fresh y (List.mem_cons_of_mem _ hy)) h2
    refine ⟨b2.trans b1, f2.trans f1, ?_⟩
    rw [a2, List.foldl_cons, a1, b1, f1]

theorem foldl_cast (B : Nat) (g : Nat → Nat) (l : List Nat) (init : Nat) :
    l.foldl (fun a x => a * (B : ZMod r) + ((g x : Nat) : ZMod r)) (init : ZMod r) =
      ((horner B init (l.map g) : Nat) : ZMod r) := by
  induction l generalizing init with
  | nil => simp [horner]
  | cons x xs ih =>
    have := ih (init * B + g x)
    simp only [Nat.cast_add, Nat.cast_mul] at this
    simpa [horner] using this

/-- On every run of the operations of `felts_to_bn254_var`, the accumulator
ends as the packing of the canonical values of the words, and no field element
changes. -/
theorem pack_run {τ τ' : Env Nat r p E} {base acc f0 v0 : Nat}
    {rest : List (Nat × Nat × Nat × Nat)} (ne : base ≠ acc) (nv : v0 ≠ base)
    (fresh : ∀ x ∈ rest, Fresh base acc x) (h : Ir.Run ctx τ (packOps base acc f0 v0 rest) τ') :
    τ'.vars acc = ((packWords ((f0 :: rest.map (·.1)).map fun f => (τ.felts f).val) : Nat) :
      ZMod r) ∧ τ'.felts = τ.felts := by
  rw [packOps, irRun_append] at h
  obtain ⟨ρ, h1, h2⟩ := h
  simp only [Ir.Run, Ir.step, exists_eq_left] at h1
  obtain ⟨b, f, a⟩ := rounds_run ne rest fresh h2
  have hb : ρ.vars base = ((2147483648 : Nat) : ZMod r) := by
    subst h1; simp [ne, nv.symm]
  have ha : ρ.vars acc = (((τ.felts f0).val : Nat) : ZMod r) := by
    subst h1; simp
  have hf : ρ.felts = τ.felts := by
    subst h1; rfl
  refine ⟨?_, f.trans hf⟩
  rw [a, hb, ha, hf]
  have := foldl_cast (r := r) 2147483648 (fun f => (τ.felts f).val) (rest.map (·.1))
    ((τ.felts f0).val)
  simp only [List.foldl_map, List.map_map] at this
  rw [this]
  congr 1
  simp only [packWords, List.map_cons, horner, List.foldl_cons, zero_mul, zero_add, List.map_map]
  norm_num

/-- The rounds of the verifying-key digest in the extracted program. -/
def vkeyRounds : List (Nat × Nat × Nat × Nat) :=
  [(34, 3125, 3126, 3127), (35, 3128, 3129, 3130), (36, 3131, 3132, 3133),
    (37, 3134, 3135, 3136), (38, 3137, 3138, 3139), (39, 3140, 3141, 3142),
    (40, 3143, 3144, 3145)]

/-- The rounds of the root of the allow-list in the extracted program. -/
def rootRounds : List (Nat × Nat × Nat × Nat) :=
  [(42, 3149, 3150, 3151), (43, 3152, 3153, 3154), (44, 3155, 3156, 3157),
    (45, 3158, 3159, 3160), (46, 3161, 3162, 3163), (47, 3164, 3165, 3166),
    (48, 3167, 3168, 3169)]

/-- The operations of the extracted program after the commitment of the
committed-values digest. -/
def commitTail : List Ir :=
  packOps 3122 3123 33 3124 vkeyRounds ++ [.CircuitCommitVkeyHash 3123] ++
    (packOps 3146 3147 41 3148 rootRounds ++ [.CircuitCommitVkRoot 3147])

/-- The extracted program ends in the two packings and their commitments. -/
theorem publicInputs_tail :
    emitted.publicInputsIr.drop (emitted.publicInputsIr.length - 66) = commitTail := by
  decide +kernel

/-- Every run of the end of the extracted program fixes the public inputs for
the verifying key and for the root as the packings of the canonical values of
the field elements 33 to 40 and 41 to 48. -/
theorem commitTail_run {τ τ' : Env Nat r p E} (h : Ir.Run ctx τ commitTail τ') :
    ctx.vkeyHash = ((packWords ((List.range' 33 8).map fun f => (τ.felts f).val) : Nat) : ZMod r) ∧
    ctx.vkRoot = ((packWords ((List.range' 41 8).map fun f => (τ.felts f).val) : Nat) : ZMod r) := by
  rw [commitTail, irRun_append] at h
  obtain ⟨ρ, h1, h2⟩ := h
  rw [irRun_append] at h1 h2
  obtain ⟨ρ1, p1, c1⟩ := h1
  obtain ⟨ρ2, p2, c2⟩ := h2
  simp only [Ir.Run, Ir.step] at c1 c2
  obtain ⟨σ1, ⟨e1, k1⟩, e1'⟩ := c1
  obtain ⟨σ2, ⟨-, k2⟩, -⟩ := c2
  have eρ : ρ = ρ1 := e1'.trans e1
  rw [eρ] at p2
  obtain ⟨a1, f1⟩ := pack_run (by decide) (by decide) (by decide) p1
  obtain ⟨a2, -⟩ := pack_run (by decide) (by decide) (by decide) p2
  refine ⟨by rw [← k1, a1]; rfl, ?_⟩
  rw [← k2, a2, f1]
  rfl

/-- Every run of the extracted program fixes the two public inputs as the
packings of the canonical values of its field elements 33 to 40 and 41 to 48. -/
theorem publicInputs_run {τ τ' : Env Nat r p E} (h : Ir.Run ctx τ emitted.publicInputsIr τ') :
    ctx.vkeyHash = ((packWords ((List.range' 33 8).map fun f => (τ'.felts f).val) : Nat) : ZMod r) ∧
    ctx.vkRoot = ((packWords ((List.range' 41 8).map fun f => (τ'.felts f).val) : Nat) : ZMod r) := by
  rw [← List.take_append_drop (emitted.publicInputsIr.length - 66) emitted.publicInputsIr,
    publicInputs_tail, irRun_append] at h
  obtain ⟨ρ, -, tail⟩ := h
  have keep : τ'.felts = ρ.felts := by
    have t := tail
    rw [commitTail, irRun_append] at t
    obtain ⟨ρ', h1, h2⟩ := t
    rw [irRun_append] at h1 h2
    obtain ⟨ρ1, p1, c1⟩ := h1
    obtain ⟨ρ2, p2, c2⟩ := h2
    simp only [Ir.Run, Ir.step] at c1 c2
    obtain ⟨σ1, ⟨e1, -⟩, e1'⟩ := c1
    obtain ⟨σ2, ⟨e2, -⟩, e2'⟩ := c2
    obtain ⟨-, f1⟩ := pack_run (by decide) (by decide) (by decide) p1
    obtain ⟨-, f2⟩ := pack_run (by decide) (by decide) (by decide) p2
    rw [e2', e2, f2, e1', e1, f1]
  rw [keep]
  exact commitTail_run tail

theorem run_of_eq {σ σ' : Env Ref r p E} {x : Nat × List Constraint} {n : Nat}
    {cs : List Constraint} (e : x = (n, cs)) (h : Run ctx σ cs σ') : Run ctx σ x.2 σ' := by
  subst e; exact h

/-- Every assignment that satisfies the constraints the pinned backend emits
for the extracted program has the two public inputs equal to the packings of
the canonical values of the field elements 33 to 40 and 41 to 48. -/
theorem publicInputs_sound {σ σ' : Env Ref r p E}
    (h : Run ctx σ emitted.publicInputsConstraints σ') :
    ctx.vkeyHash =
      ((packWords ((List.range' 33 8).map fun f => (σ'.felts (.felt f)).val) : Nat) : ZMod r) ∧
    ctx.vkRoot =
      ((packWords ((List.range' 41 8).map fun f => (σ'.felts (.felt f)).val) : Nat) : ZMod r) := by
  have h1 : Run ctx σ (emit.run 0 emitted.publicInputsIr).2 σ' := run_of_eq publicInputs_eq h
  have h2 : Ir.Run ctx σ.restrict emitted.publicInputsIr σ'.restrict :=
    emit_sound 0 emitted.publicInputsIr h1
  have h3 := publicInputs_run h2
  exact h3

end zkm_recursion_gnark
