import Projects.BitcoinStarkVerifier.WhirGc.Model.Translate

/-! Comparison of the Lean translator with the pinned Rust `translate`. Both
sides use the same stand-ins for the large gadgets. A stand-in emits one row for
each argument wire and each result wire, so the comparison covers the operands
and the position of every call. -/
open whir_gc.binary_tape

namespace BitcoinTape

/-- Fingerprint of a circuit, from its rows in order of emission. -/
structure Print where
  rows : Nat
  first : Nat
  second : Nat
  out : Nat
  deriving DecidableEq

def Item.code : Item → Nat
  | .input _ b => 3 + 4 * b.toNat
  | .gate g => (match g.op with | .xor => 0 | .or => 1 | .and => 2) + 4 * g.x + 2^32 * g.y

/-- Two polynomial hashes modulo 2^61 - 1. -/
def digest : List Item → Nat → Nat → Nat × Nat
  | [], a, b => (a, b)
  | i :: is, a, b =>
    digest is ((a * 1000003 + i.code + 1) % 2305843009213693951)
      ((b * 998244353 + i.code + 1) % 2305843009213693951)

def results (tag : Nat) : Nat → Nat → M (List Nat)
  | 0, _ => pure []
  | n+1, i => do
    let w ← emitGate .or tag i
    let ws ← results tag n (i+1)
    pure (w :: ws)

def arguments (op : Op) (tag : Nat) : List Nat → M Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← emitGate op x tag
    arguments op tag xs

/-- A stand-in with the given argument and result wires. -/
def call (tag : Nat) (args : List Nat) (n : Nat) : M (List Nat) := do
  arguments .xor tag args
  results tag n 0

def probe : Library where
  product x y := call 1 (x ++ y) 128
  square x := call 2 x 128
  arith op x y := call (match op with | .Add => 3 | .Sub => 4 | .Mul => 5) (x ++ y) 31
  canonical x := do
    let out ← call 6 x 1
    pure (out.headD 0)
  compress cv block counter len flags := do
    arguments .and 7 [counter, len, flags]
    let out ← call 7 (cv.flatten ++ block.flatten) 512
    pure ((List.range 16).map fun i => (out.drop (32*i)).take 32)

structure Case where
  tape : List TOp
  inputs : List Nat
  result : Print

def Case.runWith (L : Library) (c : Case) : Print :=
  match translate L c.tape (fun n => BitVec.ofNat 128 (c.inputs.getD n 0)) .empty with
  | (out, s) =>
    let (a, b) := digest s.items.reverse 0 0
    ⟨s.next - 2, a, b, out⟩

def Case.run (c : Case) : Print := c.runWith probe

end BitcoinTape
