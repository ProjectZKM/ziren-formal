import Projects.BitcoinStarkVerifier.WhirGc.Model.Builder

/-! The small gadgets of binary_tape.rs and the conjunction of its checks. -/
namespace BitcoinTape

/-- `not` flips a wire. -/
def notWire (x : Nat) : M Nat := request .xor x 1

/-- One pass of `or_all` over chunks of two wires. -/
def orRound : List Nat → M (List Nat)
  | x :: y :: rest => do
    let w ← request .or x y
    let ws ← orRound rest
    pure (w :: ws)
  | ws => pure ws

/-- `or_all` repeats the pass while two wires remain. Each pass shortens the
list, so its length bounds the number of passes. -/
def orLoop : Nat → List Nat → M Nat
  | _, [w] => pure w
  | n+1, x :: y :: rest => do
    let ws ← orRound (x :: y :: rest)
    orLoop n ws
  | _, _ => pure 0

def orAll (ws : List Nat) : M Nat := orLoop ws.length ws

def isZero (ws : List Nat) : M Nat := do
  let o ← orAll ws
  notWire o

/-- `tower::add` XORs two words bit by bit. -/
def xorWords : List Nat → List Nat → M (List Nat)
  | x :: xs, y :: ys => do
    let w ← request .xor x y
    let ws ← xorWords xs ys
    pure (w :: ws)
  | _, _ => pure []

/-- `mux_words` selects the second word if `sel` is one. -/
def muxWords (sel : Nat) : List Nat → List Nat → M (List Nat)
  | p :: ps, q :: qs => do
    let d ← request .xor p q
    let t ← request .and sel d
    let w ← request .xor p t
    let ws ← muxWords sel ps qs
    pure (w :: ws)
  | _, _ => pure []

/-- The translator folds the checks of an operation into its output wire. -/
def conjoin (ok : Nat) : List Nat → M Nat
  | [] => pure ok
  | c :: cs => do
    let w ← request .and ok c
    conjoin w cs

/-- The bits of a word, lowest first. -/
def bitsOf {n : Nat} (x : BitVec n) : List Bool := List.ofFn fun i : Fin n => x.getLsbD i

/-- The number with the given binary digits, lowest first. -/
def digits : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * digits bs

/-- The word with the given bits. Missing bits are zero. -/
def ofBits (n : Nat) (bs : List Bool) : BitVec n := BitVec.ofNat n (digits bs)

/-- A literal operand. -/
def constant {n : Nat} (x : BitVec n) : List Nat := (bitsOf x).map Bool.toNat

end BitcoinTape
