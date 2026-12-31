import Projects.BitcoinStarkVerifier.WhirGc.Circuit

/-! Compact storage of recorded gate lists. A gate takes 36 bits, two for its
operation and 17 for each operand. Its output is the next wire. -/
namespace BitcoinTape

/-- Read `count` gates from `code`. The first one drives wire `n`. -/
def unpack (n : Nat) : Nat → Nat → List Gate
  | 0, _ => []
  | count+1, code =>
    ⟨match code % 4 with | 0 => .xor | 1 => .or | _ => .and, code / 2^2 % 2^17, code / 2^19 % 2^17, n⟩
      :: unpack (n+1) count (code / 2^36)

/-- One step of the inversion chain. The operands are positions in the list of
words computed so far, which starts with the argument. -/
inductive Link where
  | square (x : Nat)
  | product (x y : Nat)

/-- A word on entry to the Blake3 rounds. -/
inductive Entry where
  | chain (i : Nat)
  | literal (n : Nat)
  | counterLow | counterHigh | length | flags
  deriving DecidableEq

end BitcoinTape
