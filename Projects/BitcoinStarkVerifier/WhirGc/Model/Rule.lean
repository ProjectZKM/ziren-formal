import Projects.BitcoinStarkVerifier.WhirGc.Circuit

/-! What a circuit builder can do with a requested gate. The builders compare
the two operands with the constant wires 0 and 1 and with each other. -/
namespace BitcoinTape

/-- The outcomes of these comparisons. `same` and `distinct` concern wires
other than the two constants. -/
inductive Pair where
  | zeroZero | zeroOne | zeroWire | oneZero | oneOne | oneWire | wireZero | wireOne
  | same | distinct
  deriving DecidableEq

def Pair.of : Nat → Nat → Pair
  | 0, 0 => .zeroZero
  | 0, 1 => .zeroOne
  | 0, _+2 => .zeroWire
  | 1, 0 => .oneZero
  | 1, 1 => .oneOne
  | 1, _+2 => .oneWire
  | _+2, 0 => .wireZero
  | _+2, 1 => .wireOne
  | x+2, y+2 => if x = y then .same else .distinct

/-- Return a constant, return an operand, or emit the gate. -/
inductive Fold where
  | zero | one | left | right | gate
  deriving DecidableEq

end BitcoinTape
