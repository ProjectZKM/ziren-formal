module

public import Composition.Ziren.Normalize.Interface

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren

/-- What the assertions of a single-shard Normalize call read besides `Input`.
The three flags are fixed when the program is built: whether the shard holds the
`MemoryGlobalInit` and the `MemoryGlobalFinalize` chip, and whether the machine has
lookups across shards. The eight heads of the global hash chain are listed in order. -/
structure Witness where
  init : Bool
  finalize : Bool
  crossShard : Bool
  first : F
  entry : F
  heads : Fin 64 → F
  origin : Digest F

end Composition.Ziren.Normalize
