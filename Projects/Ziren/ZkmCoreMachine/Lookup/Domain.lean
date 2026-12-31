import Std

namespace Ziren.Lookup

/-- Canonical natural representatives of one local Byte interaction. -/
structure Message where
  tag : Nat
  a1 : Nat
  a2 : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

/-- Register accesses use the local Memory bus. -/
structure Register where
  shard : Nat
  previous : Nat
  clock : Nat
  address : Nat
  prior : Vector Nat 4
  value : Vector Nat 4

end Ziren.Lookup
