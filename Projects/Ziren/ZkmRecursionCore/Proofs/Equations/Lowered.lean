module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Shard
public import Projects.Ziren.ZkmRecursionCore.Proofs.Whole

@[expose] public section

/-! From rows of the recursion machine that carry a compiled program to the equations of the
shard proofs that the program verifies. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_core.equations Lib.StraightLine

variable {prog : List Ir} {out : Output}

/-- A register that an operation of a compiled program reads has a live address. -/
theorem read_live (h : compile prog = some out) (few : out.state.log.length < KoalaBear.fieldSize)
    {ir : Ir} (mem : ir ∈ prog) {o : Spec.Ziren.Machine.Arith} {d l r x : Arg}
    (form : ir.norm = .ext o d l r) (side : x = l ∨ x = r) : out.live x := by
  rw [Proofs.Ziren.ZkmRecursionCore.live_iff few]
  obtain ⟨ops, hb, -⟩ := compile_body h
  obtain ⟨eff, each⟩ := body_spec hb start_wf
  obtain ⟨t, sub, -, -⟩ := each ir.norm (List.mem_map.mpr ⟨ir, mem, rfl⟩)
  have op := sub (.ext o (out.state.res d) (out.state.res l) (out.state.res r) 0)
    (by rw [form]; exact List.mem_singleton.mpr rfl)
  have log : out.state.log.Perm (ops.flatMap ins) := by simpa using eff.log
  refine log.mem_iff.mpr (List.mem_flatMap.mpr ⟨_, op, ?_⟩)
  rcases side with rfl | rfl <;> simp [ins]

theorem reads_live {t : Trace} (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (sub : ∀ ir ∈ t.irs, ir ∈ prog) {i j : Nat}
    (used : t.reads i j = true) : out.live (.reg (t.reg i)) := by
  simp only [Trace.reads, Bool.and_eq_true, Bool.or_eq_true] at used
  obtain ⟨hj, used⟩ := used
  have hj : j < t.size := by simpa using hj
  have member : ∀ s, equations.shape (t.form j) = some s →
      s.ir (t.reg j) (t.reg (t.left j)) (t.reg (t.right j)) ∈ prog := fun s hs =>
    sub _ (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, by rw [Trace.ir, hs]; rfl⟩)
  generalize t.form j = n at used member
  unfold Trace.reader at used
  rcases used with ⟨side, same⟩ | ⟨side, same⟩
  · rw [← Nat.eq_of_beq_eq_true same]
    split at side <;> first
      | exact read_live h few (member _ rfl) rfl (.inl rfl)
      | exact read_live h few (member _ rfl) rfl (.inr rfl)
      | exact absurd side (by simp)
  · rw [← Nat.eq_of_beq_eq_true same]
    split at side <;> first
      | exact read_live h few (member _ rfl) rfl (.inr rfl)
      | exact absurd side (by simp)

/-- Satisfying, balanced rows that carry a compiled program execute it on one memory. Every shard
proof with a certificate whose operations occur in the program satisfies there the equations of
the recursive verifier, and its observed heights are native if the certificate reads them. -/
theorem shards_lowered (h : compile prog = some out) (small : out.ops.length < 2 ^ 26)
    (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base, (∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∀ c : Certificate, c.Checked → (∀ ir ∈ c.trace.irs, ir ∈ prog) →
        Recursive omega c.members c.publics c.order (c.registers.map fun r => element (out.values mem r)) ∧
          (c.Heights → Observed (c.registers.map fun r => element (out.values mem r))) := by
  obtain ⟨mem, -, holds⟩ := program_sound h small v rows valid balanced same
  refine ⟨mem, holds, fun c ok sub => ?_⟩
  have runs : Runs c.trace _ _ _ _ := fun ir hir => holds ir (sub ir hir)
  have read := fun i j (used : c.trace.reads i j = true) => reads_live h (few_of_size h small) sub used
  exact ⟨certificate_sound ok runs read, fun more => certificate_observed ok more runs read⟩

end Proofs.Ziren.ZkmRecursionCore.Equations
