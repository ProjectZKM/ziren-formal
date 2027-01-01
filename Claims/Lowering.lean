module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Sample
public import Projects.Ziren.ZkmRecursionCore.Proofs.Tails
public import Projects.Ziren.ZkmRecursionCore.Proofs.Balance

/-! Claims about the compiler from builder operations to recursion instructions. -/
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open Proofs.Ziren.ZkmRecursionCore BuilderIR zkm_recursion_circuit.machine

namespace Formal

variable {prog : List Ir} {out : Output}

/-- On every memory on which the compiled instructions hold, each builder
operation holds for the blocks stored at the addresses of its registers. -/
public theorem lowering_operations {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    {mem : Base → Block Base} (h : compile prog = some out)
    (holds : ∀ op ∈ out.program, op.holds perm pv mem) :
    ∀ ir ∈ prog, ir.holds perm pv (out.values mem) out.live :=
  compile_sound h holds

/-- The compiled read counts are exact, every address has one writer and the
instructions read as often as the compiler counted. -/
public theorem lowering_counts (h : compile prog = some out) :
    Counted out.program ∧ (out.program.flatMap Op.outputs).Nodup ∧
      (out.program.map Op.demand).sum ≤ out.state.log.length :=
  ⟨compile_counted h, compile_once h, compile_demand h⟩

/-- Satisfying rows with a balanced memory argument that carry a compiled
program execute every builder operation on the register values. -/
public theorem lowering_memory (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live :=
  lowering_sound h few v rows valid balanced same

/-- The balance premise of `lowering_memory` replaced by the lookup check: satisfying
rows that carry a compiled program and pass on more challenges than unbalanced rows
can execute every builder operation on the register values. -/
public theorem lowering_checked {E : Type} [Field E] [Fintype E] [DecidableEq E]
    (cast : Base →+* E) (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (same : (program rows).Perm out.program)
    (many : (lookups rows - 1) * (4 * Fintype.card E ^ 3) <
      Finset.card {x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2}) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live :=
  Proofs.Ziren.ZkmRecursionCore.lowering_checked cast h few v rows valid same many

/-- For a compiled program in fitting rows, satisfying balanced rows exist if
and only if the instructions hold on some memory. -/
public theorem lowering_exact (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (frames : List Frame)
    (fits : ∀ f ∈ frames, f.Fits) (same : (instructions frames).Perm out.program) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ out.program, op.holds hash (digest v) mem :=
  Proofs.Ziren.ZkmRecursionCore.lowering_exact h few v frames fits same

/-- A destination is live exactly if a compiled instruction reads its address. -/
public theorem lowering_live (few : out.state.log.length < KoalaBear.fieldSize) (x : Arg) :
    out.live x ↔ out.state.res x ∈ out.state.log :=
  live_iff few x

/-- The model returns the instructions, addresses and read counts of the pinned
compiler on a program with every accepted operation and on the completion checks. -/
public theorem lowering_samples :
    (∃ out, compile compiled.coverageIr = some out ∧ out.ops = compiled.coverageOps ∧
      out.state.log.length < 2 ^ 30) ∧
    ∃ out, compile compiled.completionIr = some out ∧ out.ops = compiled.completionOps ∧
      out.state.log.length < 2 ^ 30 :=
  ⟨reproduces_spec coverage_eq, reproduces_spec completion_eq⟩

/-- A compiled program has satisfying, balanced rows. -/
public theorem lowering_example : ∃ out, compile Sample.prog = some out ∧
    out.state.log.length < KoalaBear.fieldSize ∧
    ∃ rows : List Row, (∀ r ∈ rows, r.Valid fun _ => 0) ∧ Balanced rows ∧
      (program rows).Perm out.program :=
  Sample.rows_exist

/-- Register values that satisfy the compiled form of every scalar instruction
are a fixed point of the scalar run, and all its checks hold. -/
public theorem lowering_scalar {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
    (bits : Nat → Base → Prop) (ρ : Nat → Block Base) (live : Arg → Prop) (code : List Instr)
    (holds : ∀ i ∈ code, ∃ ir, toIr i = some ir ∧ ir.holds perm pv ρ live) :
    (BuilderIR.run (fun j => ρ j 0) code).1 = (fun j => ρ j 0) ∧
      ∀ g ∈ (BuilderIR.run (fun j => ρ j 0) code).2, g.holds bits :=
  run_fixed bits _ code fun i hi => by
    obtain ⟨ir, e, h⟩ := holds i hi
    exact scalar_sat bits e h

/-- The compiled completion program is a hint for the public values and the
flag, the scalar instructions of the trace, and the commitment of the digest. -/
public theorem lowering_completion_shape : compiled.completionIr =
    .CircuitV2HintFelts (List.range' 1 249) ::
      (completeCode.filterMap toIr ++ [.CircuitV2CommitPublicValues (List.range' 1 248)]) ∧
    completeCode.all (fun i => (toIr i).isSome) = true :=
  ⟨completion_shape, completion_scalar⟩

/-- Satisfying rows with a balanced memory argument that carry the completion
instructions of the pinned compiler fix public values with the digest of the
proof that pass the completion checks. -/
public theorem lowering_completion (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm (compiled.completionOps.map lift)) :
    ∃ (p : Row Base) (flag : Base),
      (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
      FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
      (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  completion_lowered v rows valid balanced same

/-- What the implementation of the compiler model with tables returns, the
model returns: the same instructions after the same number of counted reads. -/
public theorem lowering_fast {ops : List (Op Nat)} {n : Nat} (h : fast.compile prog = some (ops, n)) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧ out.state.log.length = n :=
  fast_sound h

/-- A compiled program counts at most sixteen reads for each instruction, so
fewer than `2 ^ 26` instructions keep the count below the characteristic. -/
public theorem lowering_reads (h : compile prog = some out) :
    out.state.log.length ≤ 16 * out.ops.length ∧
      (out.ops.length < 2 ^ 26 → out.state.log.length < KoalaBear.fieldSize) :=
  ⟨read_bound h, few_of_size h⟩

/-- Satisfying, balanced rows that carry the instructions which the model
returns for a program, fewer than `2 ^ 26`, execute every builder operation
of the program on the register values. -/
public theorem lowering_program {ops : List (Op Nat)} {n : Nat}
    (h : fast.compile prog = some (ops, n)) (small : ops.length < 2 ^ 26) (v : Nat → Base)
    (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm (ops.map lift)) :
    ∃ out, compile prog = some out ∧ out.ops = ops ∧
      ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
        ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live := by
  obtain ⟨out, c, rfl, -⟩ := fast_sound h
  exact ⟨out, c, rfl, program_sound c small v rows valid balanced same⟩

/-- For the instructions of a program in fitting rows, fewer than `2 ^ 26`,
satisfying balanced rows exist if and only if the instructions hold on some memory. -/
public theorem lowering_program_exact {ops : List (Op Nat)} {n : Nat}
    (h : fast.compile prog = some (ops, n)) (small : ops.length < 2 ^ 26) (v : Nat → Base)
    (frames : List Frame) (fits : ∀ f ∈ frames, f.Fits)
    (same : (instructions frames).Perm (ops.map lift)) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ ops.map lift, op.holds hash (digest v) mem := by
  obtain ⟨out, c, rfl, -⟩ := fast_sound h
  exact Proofs.Ziren.ZkmRecursionCore.lowering_exact c (few_of_size c small) v frames fits same

/-- Rows that carry a compiled program which ends in the completion checks and
the commitment, at the registers `f 1, …, f 249` and after any operations,
execute those operations and fix public values with the digest of the proof
that pass the checks. The public values are the values of `f 1, …, f 248`. -/
public theorem lowering_tail (f : Nat → Nat) (pre : List Ir)
    (h : compile (pre ++ tailOf f) = some out) (small : out.ops.length < 2 ^ 26) (v : Nat → Base)
    (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ pre, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∃ (p : Row Base) (flag : Base), (∀ k : Fin 248, p k = out.values mem (f (k.val + 1)) 0) ∧
        flag = out.values mem (f 249) 0 ∧
        (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
        FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
        (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) :=
  tail_lowered f pre h small v rows valid balanced same

/-- The last 123 operations of the extracted Compose programs of arity one,
two and three are the completion checks and the commitment at their registers. -/
public theorem lowering_compose_tails :
    tails.compose1 = tailOf (tails.compose1Map.getD · 0) ∧
    tails.compose2 = tailOf (tails.compose2Map.getD · 0) ∧
    tails.compose3 = tailOf (tails.compose3Map.getD · 0) :=
  ⟨compose1_tail, compose2_tail, compose3_tail⟩

end Formal
