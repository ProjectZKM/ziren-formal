import Projects.Ziren.ZkmCoreMachine.HashSample.Rows

/-! The generated rows of the small tables satisfy their constraints and byte lookups. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

theorem extend_valid : tableValid .shaExtend = true := by decide +kernel
theorem extend_control_valid : tableValid .shaExtendControl = true := by decide +kernel
theorem compress_control_valid : tableValid .shaCompressControl = true := by decide +kernel
theorem sponge_control_valid : tableValid .keccakSpongeControl = true := by decide +kernel

end Ziren.Hash
