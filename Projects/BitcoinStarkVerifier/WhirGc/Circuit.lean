/-! Boolean netlists recorded from the Rust gadgets. Wires 0 and 1 carry the
constants. The inputs follow, and each gate names the wire it drives. -/
namespace BitcoinTape

inductive Op where
  | xor | or | and
  deriving DecidableEq

def Op.eval : Op → Bool → Bool → Bool
  | .xor => Bool.xor
  | .or => Bool.or
  | .and => Bool.and

structure Gate where
  op : Op
  x : Nat
  y : Nat
  out : Nat

structure Circuit where
  inputs : Nat
  gates : List Gate
  out : List Nat

/-- An assignment of all wires agrees with the constants and with every gate.
Composing a host assignment with a placement of the wires gives the same
predicate for a gadget inside a larger circuit. -/
def Circuit.Holds (c : Circuit) (v : Nat → Bool) : Prop :=
  v 0 = false ∧ v 1 = true ∧ ∀ g ∈ c.gates, v g.out = g.op.eval (v g.x) (v g.y)

/-- The unsigned integer on a list of little-endian wires. -/
def word (v : Nat → Bool) : List Nat → Nat
  | [] => 0
  | w :: ws => (v w).toNat + 2 * word v ws

/-- Operands of the arithmetic gadgets. The canonicality test reads `lhs`. -/
def lhs : List Nat := List.range' 2 31
def rhs : List Nat := List.range' 33 31

/-- The upper 97 bits of a tape word, read by the zero test. -/
def high : List Nat := List.range' 2 97

/-- Drive the gates in order. Bit `i` of the memory is the value of wire `i`. -/
def drive (m : Nat) : List Gate → Nat
  | [] => m
  | g :: gs => drive (m ||| (g.op.eval (m.testBit g.x) (m.testBit g.y)).toNat <<< g.out) gs

/-- All wire values for an input word on the consecutive input wires. -/
def Circuit.wires (c : Circuit) (input : Nat) : Nat → Bool :=
  (drive (2 + 4 * (input % 2^c.inputs)) c.gates).testBit

def Circuit.run (c : Circuit) (input : Nat) : Nat :=
  word (c.wires input) c.out

end BitcoinTape
