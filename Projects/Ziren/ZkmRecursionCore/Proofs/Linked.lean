module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Scalar

@[expose] public section

/-! From the constraints of the machine to the builder operations: rows that
carry a compiled program execute every operation on one memory. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler BuilderIR
open zkm_recursion_circuit.machine

variable {prog : List Ir} {out : Output}

/-- Satisfying rows with a balanced memory argument whose instructions are the
compiled program execute every operation on the blocks at its registers. -/
theorem lowering_sound (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live := by
  have demand : ((program rows).map Op.demand).sum < KoalaBear.fieldSize := by
    rw [(same.map Op.demand).sum_eq]
    exact Nat.lt_of_le_of_lt (compile_demand h) few
  obtain ⟨mem, holds⟩ := machine_sound v rows valid balanced
    ((same.flatMap_right _).nodup_iff.mpr (compile_once h)) demand
  have all : ∀ op ∈ out.program, op.holds hash (digest v) mem := fun op hop =>
    holds op (same.mem_iff.mpr hop)
  exact ⟨mem, all, compile_sound h all⟩

/-- For a compiled program in fitting rows, satisfying balanced rows exist if
and only if the program holds on some memory. No count is assumed. -/
theorem lowering_exact (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (frames : List Frame)
    (fits : ∀ f ∈ frames, f.Fits) (same : (instructions frames).Perm out.program) :
    (∃ rows : List Row, rows.map (fun r => (r.chip, r.ops)) = frames ∧
      (∀ r ∈ rows, r.Valid v) ∧ Balanced rows) ↔
    ∃ mem : Base → Block Base, ∀ op ∈ out.program, op.holds hash (digest v) mem := by
  have counted : Counted (instructions frames) := fun a =>
    ((same.map _).sum_eq).trans (compile_counted h a)
  have demand : ((instructions frames).map Op.demand).sum < KoalaBear.fieldSize := by
    rw [(same.map Op.demand).sum_eq]
    exact Nat.lt_of_le_of_lt (compile_demand h) few
  refine (machine_iff v frames fits counted
    ((same.flatMap_right _).nodup_iff.mpr (compile_once h)) demand).trans ?_
  exact exists_congr fun mem => ⟨fun a op hop => a op (same.mem_iff.mpr hop),
    fun a op hop => a op (same.mem_iff.mp hop)⟩

/-- A destination is live exactly if some instruction reads its address. -/
theorem live_iff (few : out.state.log.length < KoalaBear.fieldSize) (x : Arg) :
    out.live x ↔ out.state.res x ∈ out.state.log := by
  rw [Output.live, Ne, ZMod.natCast_eq_zero_iff, ← List.count_pos_iff]
  have le := List.count_le_length (a := out.state.res x) (l := out.state.log)
  constructor
  · intro ne
    exact Nat.pos_of_ne_zero fun z => ne (z ▸ Nat.dvd_zero _)
  · intro pos dvd
    exact absurd (Nat.le_of_dvd pos dvd) (by omega)

set_option maxRecDepth 100000 in
/-- The compiled completion program: a hint for the public values and the flag,
the 122 scalar instructions of the trace, and the commitment. -/
theorem completion_shape : compiled.completionIr =
    .CircuitV2HintFelts (List.range' 1 249) ::
      (completeCode.filterMap toIr ++ [.CircuitV2CommitPublicValues (List.range' 1 248)]) := by
  rfl

theorem completion_scalar : completeCode.all (fun i => (toIr i).isSome) = true := by
  decide +kernel

/-- End to end for the completion checks. Satisfying rows with a balanced memory
argument that carry the instructions emitted by the pinned compiler fix public
values whose digest words are those of the proof and which pass the checks. -/
theorem completion_lowered (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (balanced : Balanced rows)
    (same : (program rows).Perm (compiled.completionOps.map lift)) :
    ∃ (p : Row Base) (flag : Base),
      (∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = digest v i) ∧
      FeltAssertion.AllHold (assert_complete (boundary p) flag) ∧
      (flag = 0 ∨ (flag = 1 ∧ Complete (boundary p))) := by
  obtain ⟨out, h, ops, few⟩ := reproduces_spec completion_eq
  have few : out.state.log.length < KoalaBear.fieldSize :=
    Nat.lt_trans few (by unfold KoalaBear.fieldSize; norm_num)
  obtain ⟨mem, -, holds⟩ := lowering_sound h few v rows valid balanced
    (by rw [Output.program, ops]; exact same)
  let σ : Store Base := fun j => out.values mem j 0
  have sat : ∀ i ∈ completeCode, Sat (fun _ _ => True) σ i := by
    intro i hi
    obtain ⟨ir, e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp completion_scalar i hi)
    refine scalar_sat _ e (holds ir ?_)
    rw [completion_shape]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, hi, e⟩))
  have checks := completion_checks _ σ sat
  refine ⟨fun k => σ (k.val + 1), σ 249, fun i => ?_, checks,
    (Proofs.Ziren.ZkmRecursionCircuit.assert_complete_iff _ _).mp checks⟩
  have commit := holds (.CircuitV2CommitPublicValues (List.range' 1 248)) (by
    rw [completion_shape]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  have word := commit i
  fin_cases i <;> exact congrFun word 0

end Proofs.Ziren.ZkmRecursionCore
