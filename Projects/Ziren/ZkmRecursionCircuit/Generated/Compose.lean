-- Generated from Builder IR.
module

public import Lib.BuilderIR
public import Projects.Ziren.ZkmRecursionCircuit.Fold

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren BuilderIR

variable {F : Type}

def summary (p : Row F) : Summary F where
  committed i := p ⟨0 + i.val, by omega⟩
  deferred i := p ⟨32 + i.val, by omega⟩
  startPC := p 40
  nextPC := p 41
  startShard := p 42
  nextShard := p 43
  startExec := p 44
  nextExec := p 45
  prevInit i := p ⟨46 + i.val, by omega⟩
  lastInit i := p ⟨78 + i.val, by omega⟩
  prevFinalize i := p ⟨110 + i.val, by omega⟩
  lastFinalize i := p ⟨142 + i.val, by omega⟩
  startDeferred i := p ⟨174 + i.val, by omega⟩
  endDeferred i := p ⟨182 + i.val, by omega⟩
  programKey i := p ⟨190 + i.val, by omega⟩
  vkRoot i := p ⟨198 + i.val, by omega⟩
  chainStart i := p ⟨206 + i.val, by omega⟩
  chainEnd i := p ⟨214 + i.val, by omega⟩
  challenge i := p ⟨222 + i.val, by omega⟩
  pow := p 230
  globalSum i := p ⟨231 + i.val, by omega⟩
  units := p 236
  complete := p 237
  execution := p 238
  exitCode := p 239

variable [Field F]

def firstChecks (k d source : Digest F) (b : Summary F) : Prop :=
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (source i)) (.input (d i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (k i)) (.input (b.vkRoot i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (b.startDeferred i)) (.input (b.startDeferred i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (b.programKey i)) (.input (b.programKey i))))) ∧
  BuilderIR.check bits (.compare (.eq (.input (b.startPC)) (.input (b.startPC)))) ∧
  BuilderIR.check bits (.compare (.eq (.input (b.startShard)) (.input (b.startShard)))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (b.chainStart i)) (.input (b.chainStart i))))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.pow)) (.sub (.input (b.pow)) (.input (b.pow)))) (.imm 0))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.mul (.input (b.pow)) (.sub (.input (b.challenge i)) (.input (b.challenge i)))) (.imm 0)))) ∧
  BuilderIR.check bits (.range 16 (.input (b.startShard))) ∧
  BuilderIR.check bits (.range 16 (.input (b.nextShard))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.execution)) (.sub (.imm 1) (.input (b.execution)))) (.imm 0))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.execution)) (.sub (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))) (.mul (.input (b.startExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))))) (.imm 0)) (.input (b.startExec)))) (.imm 0))) ∧
  (∀ i : Fin 32, BuilderIR.check bits (.compare (.eq (.input (b.prevInit i)) (.input (b.prevInit i))))) ∧
  (∀ i : Fin 32, BuilderIR.check bits (.compare (.eq (.input (b.prevFinalize i)) (.input (b.prevFinalize i))))) ∧
  (∀ i j : Fin 32, BuilderIR.check bits (.compare (.eq (.mul (.input (b.committed i)) (.sub (.input (b.committed j)) (.input (b.committed j)))) (.imm 0)))) ∧
  (∀ i j : Fin 8, BuilderIR.check bits (.compare (.eq (.mul (.input (b.deferred i)) (.sub (.input (b.deferred j)) (.input (b.deferred j)))) (.imm 0)))) ∧
  BuilderIR.check bits (.range 21 (.add (.sub (.imm 2080768) (.add (.add (.imm 0) (.input (b.units))) (.imm 0))) (.imm 0)))

def firstOutput (k : Digest F) (flag : F) (b : Summary F) : Summary F where
  committed i := Expr.eval id (.input (b.committed i))
  deferred i := Expr.eval id (.input (b.deferred i))
  startPC := Expr.eval id (.input (b.startPC))
  nextPC := Expr.eval id (.input (b.nextPC))
  startShard := Expr.eval id (.input (b.startShard))
  nextShard := Expr.eval id (.input (b.nextShard))
  startExec := Expr.eval id (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))) (.mul (.input (b.startExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))))) (.imm 0))
  nextExec := Expr.eval id (.add (.add (.mul (.input (b.nextExec)) (.input (b.execution))) (.mul (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))) (.mul (.input (b.startExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0))) (.imm 0))))) (.imm 0)) (.sub (.imm 1) (.input (b.execution))))) (.imm 0))
  prevInit i := Expr.eval id (.input (b.prevInit i))
  lastInit i := Expr.eval id (.input (b.lastInit i))
  prevFinalize i := Expr.eval id (.input (b.prevFinalize i))
  lastFinalize i := Expr.eval id (.input (b.lastFinalize i))
  startDeferred i := Expr.eval id (.input (b.startDeferred i))
  endDeferred i := Expr.eval id (.input (b.endDeferred i))
  programKey i := Expr.eval id (.input (b.programKey i))
  vkRoot i := Expr.eval id (.input (k i))
  chainStart i := Expr.eval id (.input (b.chainStart i))
  chainEnd i := Expr.eval id (.input (b.chainEnd i))
  challenge i := Expr.eval id (.input (b.challenge i))
  pow := Expr.eval id (.input (b.pow))
  globalSum i := Expr.eval id (.add (.add (.imm 0) (.input (b.globalSum i))) (.imm 0))
  units := Expr.eval id (.add (.add (.imm 0) (.input (b.units))) (.imm 0))
  complete := Expr.eval id (.input (flag))
  execution := Expr.eval id (.add (.add (.imm 0) (.mul (.input (b.execution)) (.sub (.imm 1) (.imm 0)))) (.imm 0))
  exitCode := Expr.eval id (.input (b.exitCode))

def stepChecks (k d source : Digest F) (a b : Summary F) : Prop :=
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (source i)) (.input (d i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (k i)) (.input (b.vkRoot i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (a.endDeferred i)) (.input (b.startDeferred i))))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (a.programKey i)) (.input (b.programKey i))))) ∧
  BuilderIR.check bits (.compare (.eq (.input (a.nextPC)) (.input (b.startPC)))) ∧
  BuilderIR.check bits (.compare (.eq (.input (a.nextShard)) (.input (b.startShard)))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.input (a.chainEnd i)) (.input (b.chainStart i))))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.pow)) (.sub (.input (b.pow)) (.input (a.pow)))) (.imm 0))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.mul (.input (b.pow)) (.sub (.input (a.challenge i)) (.input (b.challenge i)))) (.imm 0)))) ∧
  BuilderIR.check bits (.range 16 (.input (b.startShard))) ∧
  BuilderIR.check bits (.range 16 (.input (b.nextShard))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.execution)) (.sub (.imm 1) (.input (b.execution)))) (.imm 0))) ∧
  BuilderIR.check bits (.compare (.eq (.mul (.input (b.execution)) (.sub (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))) (.mul (.input (a.nextExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))))) (.imm 0)) (.input (b.startExec)))) (.imm 0))) ∧
  (∀ i : Fin 32, BuilderIR.check bits (.compare (.eq (.input (a.lastInit i)) (.input (b.prevInit i))))) ∧
  (∀ i : Fin 32, BuilderIR.check bits (.compare (.eq (.input (a.lastFinalize i)) (.input (b.prevFinalize i))))) ∧
  (∀ i : Fin 32, BuilderIR.check bits (.compare (.eq (.mul (.add (.sub (.imm 1) (.input (b.execution))) (.imm 0)) (.sub (.input (a.committed i)) (.input (b.committed i)))) (.imm 0)))) ∧
  (∀ i : Fin 8, BuilderIR.check bits (.compare (.eq (.mul (.add (.sub (.imm 1) (.input (b.execution))) (.imm 0)) (.sub (.input (a.deferred i)) (.input (b.deferred i)))) (.imm 0)))) ∧
  (∀ i j : Fin 32, BuilderIR.check bits (.compare (.eq (.mul (.input (a.committed i)) (.sub (.input (a.committed j)) (.input (b.committed j)))) (.imm 0)))) ∧
  (∀ i j : Fin 8, BuilderIR.check bits (.compare (.eq (.mul (.input (a.deferred i)) (.sub (.input (a.deferred j)) (.input (b.deferred j)))) (.imm 0)))) ∧
  BuilderIR.check bits (.range 21 (.add (.sub (.imm 2080768) (.add (.add (.input (a.units)) (.input (b.units))) (.imm 0))) (.imm 0)))

def stepOutput (k : Digest F) (flag : F) (a b : Summary F) : Summary F where
  committed i := Expr.eval id (.input (b.committed i))
  deferred i := Expr.eval id (.input (b.deferred i))
  startPC := Expr.eval id (.input (a.startPC))
  nextPC := Expr.eval id (.input (b.nextPC))
  startShard := Expr.eval id (.input (a.startShard))
  nextShard := Expr.eval id (.input (b.nextShard))
  startExec := Expr.eval id (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))) (.mul (.input (a.startExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))))) (.imm 0))
  nextExec := Expr.eval id (.add (.add (.mul (.input (b.nextExec)) (.input (b.execution))) (.mul (.add (.add (.mul (.input (b.startExec)) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))) (.mul (.input (a.nextExec)) (.sub (.imm 1) (.add (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution)))) (.imm 0))))) (.imm 0)) (.sub (.imm 1) (.input (b.execution))))) (.imm 0))
  prevInit i := Expr.eval id (.input (a.prevInit i))
  lastInit i := Expr.eval id (.input (b.lastInit i))
  prevFinalize i := Expr.eval id (.input (a.prevFinalize i))
  lastFinalize i := Expr.eval id (.input (b.lastFinalize i))
  startDeferred i := Expr.eval id (.input (a.startDeferred i))
  endDeferred i := Expr.eval id (.input (b.endDeferred i))
  programKey i := Expr.eval id (.input (a.programKey i))
  vkRoot i := Expr.eval id (.input (k i))
  chainStart i := Expr.eval id (.input (a.chainStart i))
  chainEnd i := Expr.eval id (.input (b.chainEnd i))
  challenge i := Expr.eval id (.input (a.challenge i))
  pow := Expr.eval id (.input (a.pow))
  globalSum i := Expr.eval id (.add (.add (.input (a.globalSum i)) (.input (b.globalSum i))) (.imm 0))
  units := Expr.eval id (.add (.add (.input (a.units)) (.input (b.units))) (.imm 0))
  complete := Expr.eval id (.input (flag))
  execution := Expr.eval id (.add (.add (.input (a.execution)) (.mul (.input (b.execution)) (.sub (.imm 1) (.input (a.execution))))) (.imm 0))
  exitCode := Expr.eval id (.input (b.exitCode))

def composeFold := @runFold F summary firstChecks stepChecks firstOutput stepOutput

end zkm_recursion_circuit.machine
