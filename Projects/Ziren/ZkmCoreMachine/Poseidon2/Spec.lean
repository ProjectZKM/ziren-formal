module

public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-! Lookups of the chips of the core machine. -/
namespace Spec.Ziren.Core

/-- The kinds of lookup of the pinned machine. -/
inductive Bus where
  | memory | program | instruction | byte | range | syscall | syscallResult | state
  | memoryGlobalInitControl | memoryGlobalFinalizeControl | precompileChain | memoryImage
  deriving DecidableEq, Repr

/-- One lookup of a row, within its shard. -/
structure Lookup (K : Type) where
  bus : Bus
  values : List K
  mult : K

end Spec.Ziren.Core
