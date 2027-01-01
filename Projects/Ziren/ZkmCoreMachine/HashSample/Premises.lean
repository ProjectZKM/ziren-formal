import Projects.Ziren.ZkmCoreMachine.HashSample.Extend
import Projects.Ziren.ZkmCoreMachine.HashSample.Compress
import Projects.Ziren.ZkmCoreMachine.HashSample.Sponge
import Projects.Ziren.ZkmCoreMachine.HashSample.Chain
import Projects.Ziren.ZkmCoreMachine.HashSample.Memory

/-! The premises of the three call theorems hold together on rows that the pinned executor
and chips generate for one program. The kernel evaluates the extracted constraints, the
byte table, both buses and the four rounds of every worker row on these rows. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

theorem sample_valid : sample.Valid := by
  have table (c : Chip) : tableValid c = true := by
    cases c
    · exact extend_valid
    · exact extend_control_valid
    · exact compress_valid
    · exact compress_control_valid
    · exact sponge_valid
    · exact sponge_control_valid
  have row (c : Chip) (m : Row) (hm : m ∈ sample.rows c) : rowValid c m = true := by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    exact List.all_eq_true.mp (table c) n hn
  refine ⟨fun c m hm x hx => ?_, fun c m hm l hl byte live => ?_, by decide +kernel⟩
  · have := row c m hm
    rw [rowValid, Bool.and_eq_true] at this
    exact of_decide_eq_true (List.all_eq_true.mp this.1 x hx)
  · have := row c m hm
    rw [rowValid, Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 l hl
    simp only [byte, live, decide_true, decide_false, Bool.not_true, Bool.false_or] at this
    exact byteRow_sound this

/-- All premises of the three call theorems hold on the generated rows. -/
theorem sample_premises :
    sample.Valid ∧ sample.Balanced ∧ sample.Layered ∧ sample.OneCall ∧
      Consistent sampleAccesses sampleInit sampleFinal ∧ (sampleInit.map Cell.addr).Nodup ∧
      sample.Recorded sampleAccesses ∧
      (∃ c ∈ sample.rows .shaExtendControl, c 3 = 1 ∧ (c 1).val + 48 < 2130706433 ∧
        ExtendQuiet sample c sampleAccesses) ∧
      (∃ c ∈ sample.rows .shaCompressControl, c 4 = 1 ∧ (c 1).val + 1 < 2130706433) ∧
      ∃ c ∈ sample.rows .keccakSpongeControl, c 4 = 1 ∧ (c 1).val + 1 < 2130706433 := by
  have row (c : Chip) (h : (sampleRows c).getD 0 0 ∈ sampleRows c) : callRow c ∈ sample.rows c :=
    List.mem_map.mpr ⟨_, h, rfl⟩
  exact ⟨sample_valid, sample_balanced, sample_layered, sample_one_call, sample_history, sample_once,
    sample_recorded,
    ⟨_, row .shaExtendControl (by decide +kernel), by decide +kernel, by decide +kernel, sample_quiet⟩,
    ⟨_, row .shaCompressControl (by decide +kernel), by decide +kernel, by decide +kernel⟩,
    ⟨_, row .keccakSpongeControl (by decide +kernel), by decide +kernel, by decide +kernel⟩⟩

end Ziren.Hash
