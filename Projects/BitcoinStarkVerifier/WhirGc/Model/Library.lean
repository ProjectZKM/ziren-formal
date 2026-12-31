import Projects.BitcoinStarkVerifier.WhirGc.Generated.Mixer
import Projects.BitcoinStarkVerifier.WhirGc.Generated.Tower
import Projects.BitcoinStarkVerifier.WhirGc.Model.Gadgets
import Projects.BitcoinStarkVerifier.WhirGc.Model.Hasher
import Projects.BitcoinStarkVerifier.WhirGc.Netlist

/-! The large gadgets behind the tape translator, assembled from the recorded
gate and call lists. -/
open whir_gc.binary_tape

namespace BitcoinTape

/-- Gadgets that the translator calls. A word of wires starts with its lowest
bit. The compression function takes and returns lists of 32-bit words. -/
structure Library where
  product : List Nat → List Nat → M (List Nat)
  square : List Nat → M (List Nat)
  arith : KbOp → List Nat → List Nat → M (List Nat)
  canonical : List Nat → M Nat
  compress : List (List Nat) → List (List Nat) → Nat → Nat → Nat → M (List (List Nat))

def foldWires {α σ : Type} (f : σ → α → M σ) : σ → List α → M σ
  | s, [] => pure s
  | s, a :: rest => do
    let s ← f s a
    foldWires f s rest

/-! ### Inversion -/

/-- One recorded call. `env` holds the words computed so far. -/
def Library.link (L : Library) (env : List (List Nat)) (l : Link) : M (List (List Nat)) := do
  let w ← match l with
    | .square x => L.square (env.getD x [])
    | .product x y => L.product (env.getD x []) (env.getD y [])
  pure (env ++ [w])

def Library.inverse (L : Library) (x : List Nat) : M (List Nat) := do
  let env ← foldWires L.link [x] inversion
  pure (env.getLastD [])

/-! ### Compression -/

def Entry.wires (cv : List (List Nat)) (counter len flags : Nat) : Entry → List Nat
  | .chain i => cv.getD i []
  | .literal n => constant (BitVec.ofNat 32 n)
  | .counterLow => constant (BitVec.ofNat 32 counter)
  | .counterHigh => constant (BitVec.ofNat 32 (counter / 2^32))
  | .length => constant (BitVec.ofNat 32 len)
  | .flags => constant (BitVec.ofNat 32 flags)

/-- One recorded call of the mixing gadget, which updates four state words. -/
def turnWires (block state : List (List Nat)) :
    Nat × Nat × Nat × Nat × Nat × Nat → M (List (List Nat))
  | (a, b, c, d, i, j) => do
    let out ← place mixer (state.getD a [] ++ state.getD b [] ++ state.getD c [] ++ state.getD d [] ++
      block.getD i [] ++ block.getD j [])
    pure ((((state.set a (out.take 32)).set b ((out.drop 32).take 32)).set c
      ((out.drop 64).take 32)).set d (out.drop 96))

/-- The recorded final additions. -/
def finishWires (env : List (List Nat)) : List (Nat × Nat) → M (List (List Nat))
  | [] => pure []
  | (i, j) :: rest => do
    let w ← xorWords (env.getD i []) (env.getD j [])
    let ws ← finishWires env rest
    pure (w :: ws)

def compressWires (cv block : List (List Nat)) (counter len flags : Nat) : M (List (List Nat)) := do
  let state ← foldWires (turnWires block) (entries.map (Entry.wires cv counter len flags)) mixes
  let out ← finishWires (state ++ cv) finishes
  pure ((List.range 8).map (fun i => out.getD (2*i) []) ++
    (List.range 8).map (fun i => out.getD (2*i+1) []))

/-- The gadgets recorded from the pinned source. -/
def recorded : Library where
  product x y := place towerProduct (x ++ y)
  square x := place towerSquare x
  arith op x y := place (circuit op) (x ++ y)
  canonical x := do
    let out ← place canonicalTest x
    pure (out.headD 0)
  compress := compressWires

/-! ### Hashing

A message is a flat list of wires with eight wires for each byte. -/

/-- The sixteen words of a block. Missing wires carry zero. -/
def wireWords (ws : List Nat) : List (List Nat) :=
  (List.range 16).map fun i =>
    let w := (ws.drop (32*i)).take 32
    w ++ List.replicate (32 - w.length) 0

def wireChunks (msg : List Nat) : List (List (List (List Nat) × Nat)) :=
  (Blake3.pieces 8192 msg.length msg).map fun chunk =>
    (Blake3.pieces 512 chunk.length chunk).map fun b => (wireWords b, b.length / 8)

/-- The digest as eight words of wires. -/
def Library.hash (L : Library) (msg : List Nat) : M (List (List Nat)) :=
  Blake3.hashFrom L.compress (Blake3.iv.map constant) 0 [] (wireChunks msg)

end BitcoinTape
