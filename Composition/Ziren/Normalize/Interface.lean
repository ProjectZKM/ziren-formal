module

public import Composition.Ziren.Tree

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren

/-- Inputs at the return of single-shard verification. Chain and key digests
are values at their respective hash boundaries. -/
structure Input where
  core : Fin 200 → F
  cpu : Bool
  sum : Fin 5 → F
  key : Digest F
  root : Digest F
  left : Digest F
  right : Digest F
  flag : F

/-- Independent specification in the Core PublicValues layout. -/
def entry (x : Input) : Point where
  pc := x.core 40
  shard := x.core 43
  programKey := x.key
  deferred _ := 0
  init i := x.core ⟨45 + i.val, by omega⟩
  finalize i := x.core ⟨109 + i.val, by omega⟩
  chain := x.left

def exit (x : Input) : Point where
  pc := x.core 41
  shard := x.core 43 + 1
  programKey := x.key
  deferred _ := 0
  init i := x.core ⟨77 + i.val, by omega⟩
  finalize i := x.core ⟨141 + i.val, by omega⟩
  chain := x.right

end Composition.Ziren.Normalize
