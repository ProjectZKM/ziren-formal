-- Generated from the pinned Normalize commit registers.
module

public import Composition.Ziren.Normalize.Interface

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren BuilderIR

def projected (x : Input) : Summary F where
  committed i := Expr.eval id (.input (x.core ⟨0 + i.val, by omega⟩))
  deferred i := Expr.eval id (.input (x.core ⟨32 + i.val, by omega⟩))
  startPC := Expr.eval id (.input (x.core 40))
  nextPC := Expr.eval id (.input (x.core 41))
  startShard := Expr.eval id (.input (x.core 43))
  nextShard := Expr.eval id (.add (.add (.input (x.core 43)) (.imm 1)) (.imm 0))
  startExec := Expr.eval id (.input (x.core 44))
  nextExec := Expr.eval id (if x.cpu then (.add (.add (.input (x.core 44)) (.imm 1)) (.imm 0)) else (.input (x.core 44)))
  prevInit i := Expr.eval id (.input (x.core ⟨45 + i.val, by omega⟩))
  lastInit i := Expr.eval id (.input (x.core ⟨77 + i.val, by omega⟩))
  prevFinalize i := Expr.eval id (.input (x.core ⟨109 + i.val, by omega⟩))
  lastFinalize i := Expr.eval id (.input (x.core ⟨141 + i.val, by omega⟩))
  startDeferred i := Expr.eval id (.imm 0)
  endDeferred i := Expr.eval id (.imm 0)
  programKey i := Expr.eval id (.input (x.key ⟨0 + i.val, by omega⟩))
  vkRoot i := Expr.eval id (.input (x.root ⟨0 + i.val, by omega⟩))
  chainStart i := Expr.eval id (.input (x.left ⟨0 + i.val, by omega⟩))
  chainEnd i := Expr.eval id (.input (x.right ⟨0 + i.val, by omega⟩))
  challenge i := Expr.eval id (.imm 0)
  pow := Expr.eval id (.imm 0)
  globalSum i := Expr.eval id (.input (x.sum ⟨0 + i.val, by omega⟩))
  units := Expr.eval id (.imm 0)
  complete := Expr.eval id (.input (x.flag))
  execution := Expr.eval id (if x.cpu then (.imm 1) else (.imm 0))
  exitCode := Expr.eval id (.input (x.core 42))

end Composition.Ziren.Normalize
