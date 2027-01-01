import Projects.Ziren.ZkmCoreMachine.HashSample.Rows

/-! The generated KeccakSponge rows satisfy their constraints, and their outputs are four
rounds of their input bits. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

theorem sponge_valid : tableValid .keccakSponge = true := by decide +kernel

/-- The rounds of one worker row. -/
def rowLayered (m : Row) : Bool :=
  (List.range 6).all fun i => !decide (m (1600 + i) = 1) ||
    decide (columns m 1606 100 = (List.range 100).map
      (stateLimb (Keccak.rounds (4 * i) 4 (limbState fun k => bitLimb m (16 * k)))))

theorem sample_layered : sample.Layered := by
  have all : (Sample.keccakSponge.all fun n => rowLayered (digits n)) = true := by decide +kernel
  intro m hm i hi flag j hj
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp (List.all_eq_true.mp all n hn) i (List.mem_range.mpr hi)
  simp only [flag, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  have := congrArg (fun l => l.getD j 0) h
  simpa [columns, List.getD, hj] using this

end Ziren.Hash
