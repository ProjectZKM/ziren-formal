import Projects.Ziren.ZkmCoreMachine.HashSample.Rows

/-! The generated ShaCompress rows satisfy their constraints and byte lookups. -/
namespace Ziren.Hash
open Spec.Ziren.Core Lib.Memory

theorem compress_valid : tableValid .shaCompress = true := by decide +kernel

end Ziren.Hash
