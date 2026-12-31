/-! The observable GPU projection at one serialized ledger operation. -/

namespace Fleet.GPU

structure Claim where
  holder : String
  cpus : Nat
  gpus : List String
  memory_bytes : Nat
  disk_bytes : Nat
  deriving DecidableEq, Repr

structure Need where
  cpus : Nat
  gpus : Nat
  memory_bytes : Nat
  disk_bytes : Nat
  deriving DecidableEq, Repr

/-- CPU labels preserve equality. The scalar shortage test is an input because
the GPU projection does not implement floating-point arithmetic. -/
structure Snapshot where
  capacity : List String
  claims : List Claim
  busy : List String
  scalarShort : Bool
  deriving Repr

inductive Decision where
  | conflict
  | noRoom
  | replay (old : Claim)
  | write (fresh : Claim)
  deriving DecidableEq, Repr

end Fleet.GPU
