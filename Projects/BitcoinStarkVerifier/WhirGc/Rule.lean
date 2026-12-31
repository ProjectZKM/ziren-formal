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

/-- Return a constant, return an operand, or emit the gate. -/
inductive Fold where
  | zero | one | left | right | gate
  deriving DecidableEq

end BitcoinTape
