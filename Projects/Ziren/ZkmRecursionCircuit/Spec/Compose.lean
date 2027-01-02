module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shrink
public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace Spec.Ziren

/-- The accumulator before the parent digest is written. -/
structure Summary (F : Type) where
  committed : Fin 32 → F
  deferred : Digest F
  startPC : F
  nextPC : F
  startShard : F
  nextShard : F
  startExec : F
  nextExec : F
  prevInit : Fin 32 → F
  lastInit : Fin 32 → F
  prevFinalize : Fin 32 → F
  lastFinalize : Fin 32 → F
  startDeferred : Digest F
  endDeferred : Digest F
  programKey : Digest F
  vkRoot : Digest F
  chainStart : Digest F
  chainEnd : Digest F
  challenge : Digest F
  pow : F
  globalSum : Fin 5 → F
  units : F
  complete : F
  execution : F
  exitCode : F

variable {F : Type} [Field F]

def bits (n : Nat) (x : F) : Prop := ∃ v : Nat, v < 2^n ∧ x = v

def Bit (x : F) : Prop := x = 0 ∨ x = 1

/-- Once any component is nonzero the entire vector is fixed. -/
def Stable {n : Nat} (x y : Fin n → F) : Prop := (∃ i, x i ≠ 0) → x = y

def First (k d source : Digest F) (b : Summary F) : Prop :=
  source = d ∧ k = b.vkRoot ∧ bits 16 b.startShard ∧ bits 16 b.nextShard ∧
  Bit b.execution ∧ bits 21 (2080768 - b.units)

/-- The checks of a child after the first. A child without an execution shard leaves both digests as
the children before it left them. -/
def Adjacent (k d source : Digest F) (a b : Summary F) : Prop :=
  source = d ∧ k = b.vkRoot ∧ a.endDeferred = b.startDeferred ∧
  a.programKey = b.programKey ∧ a.nextPC = b.startPC ∧ a.nextShard = b.startShard ∧
  a.chainEnd = b.chainStart ∧ (b.pow ≠ 0 → b.pow = a.pow) ∧
  (b.pow ≠ 0 → a.challenge = b.challenge) ∧
  bits 16 b.startShard ∧ bits 16 b.nextShard ∧ Bit b.execution ∧
  (a.execution = 1 → b.execution = 1 → a.nextExec = b.startExec) ∧
  a.lastInit = b.prevInit ∧ a.lastFinalize = b.prevFinalize ∧
  (b.execution = 0 → a.committed = b.committed ∧ a.deferred = b.deferred) ∧
  Stable a.committed b.committed ∧ Stable a.deferred b.deferred ∧
  bits 21 (2080768 - (a.units + b.units))

variable [DecidableEq F]

def beginSegment (k : Digest F) (flag : F) (b : Summary F) : Summary F :=
  { b with vkRoot := k, complete := flag,
           nextExec := if b.execution = 1 then b.nextExec else b.startExec }

def joinSegments (k : Digest F) (flag : F) (a b : Summary F) : Summary F :=
  { a with
    committed := b.committed, deferred := b.deferred
    nextPC := b.nextPC, nextShard := b.nextShard
    startExec := if a.execution = 0 ∧ b.execution = 1 then b.startExec else a.startExec
    nextExec := if b.execution = 1 then b.nextExec else a.nextExec
    lastInit := b.lastInit, lastFinalize := b.lastFinalize
    endDeferred := b.endDeferred, vkRoot := k, chainEnd := b.chainEnd
    globalSum := fun i => a.globalSum i + b.globalSum i
    units := a.units + b.units, complete := flag
    execution := if b.execution = 1 then 1 else a.execution
    exitCode := b.exitCode }

/-- An ordered fold. Each child must pass its checks before it contributes
to the summary. The last accumulator must equal the claimed output. -/
def foldRest (accept : Summary F → Row F → Prop) (next : Summary F → Row F → Summary F)
    (out : Summary F) (a : Summary F) : List (Row F) → Prop
  | [] => a = out
  | p :: ps => accept a p ∧ foldRest accept next out (next a p) ps

def Compose (view : Row F → Summary F) (H : HashWords F) (k : Digest F) (flag : F)
    (out : Summary F) : List (Row F) → Prop
  | [] => False
  | p :: ps =>
    First k (H (reduceWords p)) (stored p) (view p) ∧
    foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (view q))
      (fun a q => joinSegments k flag a (view q)) out (beginSegment k flag (view p)) ps

end Spec.Ziren
