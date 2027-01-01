module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Fast
public import Projects.Ziren.ZkmRecursionCore.Proofs.Linked

@[expose] public section

/-! Whole programs. The counted reads are bounded by the number of
instructions, so a compiled program of ordinary size needs no premise on its
read count. The completion checks and the commitment at the end of a Compose
program are those of the completion sample at other registers, after any
operations. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler BuilderIR
open zkm_recursion_circuit.machine

variable {prog : List Ir} {out : Output}

theorem reads_le : ∀ ops : List (Op Nat), (∀ op ∈ ops, ∀ a v k, op ≠ .read a v k) →
    (ops.flatMap ins).length ≤ 16 * ops.length
  | [], _ => by simp
  | op :: ops, h => by
    have rest := reads_le ops fun o ho => h o (List.mem_cons_of_mem _ ho)
    have one : (ins op).length ≤ 16 := by
      have no := h op List.mem_cons_self
      cases op <;> simp [ins] at no ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem bitRows_no_read : ∀ (a f : Nat) (rows : List (compiler.Bit Nat)),
    ∀ op ∈ bitRows a f rows, ∀ x v k, op ≠ .read x v k
  | _, _, [], _, h => by simp [bitRows] at h
  | a, f, b :: rows, op, h => by
    simp only [bitRows, List.mem_cons] at h
    rcases h with rfl | h
    · intro x v k e
      cases e
    · exact bitRows_no_read _ _ rows op h

theorem emit_no_read (t : List Nat) (d : Dsl Nat) :
    ∀ op ∈ d.emit t, ∀ a v k, op ≠ .read a v k := by
  intro op h a v k e
  subst e
  cases d with
  | prefixSum z u rows => exact bitRows_no_read _ _ rows _ h _ _ _ rfl
  | assertEq e' l r z => cases e' <;> simp [Dsl.emit, arith] at h
  | assertZero e' l z => cases e' <;> simp [Dsl.emit, arith] at h
  | assertNe e' l r o => cases e' <;> simp [Dsl.emit, arith] at h
  | _ => simp [Dsl.emit] at h

theorem step_no_read {d : Dsl Arg} {s s' : State} {ops : List (Op Nat)}
    (h : step d s = some (ops, s')) : ∀ op ∈ ops, ∀ a v k, op ≠ .read a v k := by
  unfold step at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, -, s2, -, rfl, -⟩ := h
    exact emit_no_read _ _
  · simp at h

theorem body_no_read : ∀ {ds : List (Dsl Arg)} {s s' : State} {ops : List (Op Nat)},
    body ds s = some (ops, s') → ∀ op ∈ ops, ∀ a v k, op ≠ .read a v k
  | [], s, s', ops, h => by
    simp only [body, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | d :: ds, s, s', ops, h => by
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨o1, s1⟩, h1, ⟨o2, s2⟩, h2, rfl, -⟩ := h
    intro op hop
    rcases List.mem_append.mp hop with m | m
    · exact step_no_read h1 op m
    · exact body_no_read h2 op m

/-- A compiled program logs at most sixteen reads for each instruction. -/
theorem read_bound (h : compile prog = some out) :
    out.state.log.length ≤ 16 * out.ops.length := by
  obtain ⟨ops, hb, eq⟩ := compile_body h
  obtain ⟨eff, -⟩ := body_spec hb start_wf
  obtain ⟨-, pi⟩ := prologue_outputs out.state
  have none : ∀ op ∈ prologue out.state ++ ops, ∀ a v k, op ≠ .read a v k := by
    intro op hop a v k e
    rcases List.mem_append.mp hop with m | m
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp m
      cases e
    · exact body_no_read hb op m a v k e
  have len : out.state.log.length = ((prologue out.state ++ ops).flatMap ins).length := by
    rw [List.flatMap_append, pi, List.nil_append]
    exact (by simpa using eff.log : out.state.log.Perm (ops.flatMap ins)).length_eq
  rw [len, eq, List.length_map]
  exact reads_le _ none

/-- The read count of a program with fewer than `2 ^ 26` instructions is below the characteristic. -/
theorem few_of_size (h : compile prog = some out) (small : out.ops.length < 2 ^ 26) :
    out.state.log.length < KoalaBear.fieldSize := by
  have := read_bound h
  unfold KoalaBear.fieldSize
  omega

/-- Satisfying, balanced rows that carry a compiled program of fewer than
`2 ^ 26` instructions execute every builder operation. -/
theorem program_sound (h : compile prog = some out) (small : out.ops.length < 2 ^ 26)
    (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live :=
  lowering_sound h (few_of_size h small) v rows valid balanced same

/-- The same registers under other names. -/
def rename (f : Nat → Nat) : Instr → Instr
  | .set d e => .set (f d) (e.bind fun x => .input (f x))
  | .check g => .check (g.map (Expr.bind fun x => .input (f x)))

theorem sat_rename (bits : Nat → Base → Prop) (f : Nat → Nat) (σ : Store Base) (i : Instr) :
    Sat bits σ (rename f i) ↔ Sat bits (σ ∘ f) i := by
  have comp : (Expr.eval σ ∘ fun x => Expr.input (f x)) = σ ∘ f := rfl
  cases i with
  | set d e => simp only [rename, Sat, eval_bind, comp, Function.comp_apply]
  | check g => simp only [rename, Sat, gate_bind, comp]

theorem toIr_rename (f : Nat → Nat) (i : Instr) (h : (toIr i).isSome) :
    (toIr (rename f i)).isSome := by
  unfold toIr at h
  split at h <;> first | rfl | simp at h

/-- The end of a Compose program: the completion checks at the registers
`f 1, …, f 249` and the commitment of the public values `f 1, …, f 248`. -/
def tailOf (f : Nat → Nat) : List Ir :=
  (completeCode.map (rename f)).filterMap toIr ++
    [.CircuitV2CommitPublicValues ((List.range' 1 248).map f)]

/-- Rows that carry a compiled program ending in the completion checks and the
commitment fix public values with the digest of the proof that pass the checks.
The public values are the values of the registers `f 1, …, f 248`. -/
theorem tail_lowered (f : Nat → Nat) (pre : List Ir) (h : compile (pre ++ tailOf f) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ pre, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (f (k.val + 1)) 0) ∧
        flag = out.values mem (f 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) := by
  obtain ⟨mem, -, holds⟩ := program_sound h small v rows valid balanced same
  refine ⟨mem, fun ir hir => holds ir (List.mem_append_left _ hir), ?_⟩
  let σ : Store Base := fun j => out.values mem j 0
  have sat : ∀ i ∈ completeCode, Sat (fun _ _ => True) (σ ∘ f) i := by
    intro i hi
    obtain ⟨ir, e⟩ := Option.isSome_iff_exists.mp
      (toIr_rename f i (List.all_eq_true.mp completion_scalar i hi))
    refine (sat_rename _ f σ i).mp (scalar_sat _ e (holds ir ?_))
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, e⟩))
  have checks := completion_checks _ (σ ∘ f) sat
  refine ⟨fun k => σ (f (k.val + 1)), σ (f 249), fun _ => rfl, rfl, fun i => ?_, checks,
    (Proofs.Ziren.ZkmRecursionCircuit.assert_complete_iff _ _).mp checks⟩
  have commit := holds (.CircuitV2CommitPublicValues ((List.range' 1 248).map f))
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  have word := commit i
  fin_cases i <;> exact congrFun word 0

end Proofs.Ziren.ZkmRecursionCore
