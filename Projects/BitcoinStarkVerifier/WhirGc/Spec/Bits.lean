/-! Words as lists of bits, lowest first. -/
namespace BitcoinTape

/-- The bits of a word, lowest first. -/
def bitsOf {n : Nat} (x : BitVec n) : List Bool := List.ofFn fun i : Fin n => x.getLsbD i

/-- The number with the given binary digits, lowest first. -/
def digits : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * digits bs

/-- The word with the given bits. Missing bits are zero. -/
def ofBits (n : Nat) (bs : List Bool) : BitVec n := BitVec.ofNat n (digits bs)

end BitcoinTape
