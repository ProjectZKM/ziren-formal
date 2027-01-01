/-! Keccak-f[1600] and its sponge (FIPS 202) on lanes as natural numbers, with arithmetic
that the kernel evaluates. Lane `(x, y)` is at position `x + 5 y`. This is a reviewed
definition, checked below against published digests. -/
namespace Ziren.Hash.Keccak

/-- The round constants. -/
def RC : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation offsets by position. -/
def offsets : List Nat := [
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

def rotl (x n : Nat) : Nat := ((x <<< n) % 2 ^ 64) ||| (x >>> (64 - n))

/-- The state with lanes `f 0` to `f 24`, reduced to 64 bits. -/
def lanes (f : Nat → Nat) : List Nat := (List.range 25).map fun i => f i % 2 ^ 64

def lane (s : List Nat) (i : Nat) : Nat := s.getD i 0

def theta (s : List Nat) : List Nat :=
  let c := (List.range 5).map fun x =>
    lane s x ^^^ lane s (x + 5) ^^^ lane s (x + 10) ^^^ lane s (x + 15) ^^^ lane s (x + 20)
  lanes fun i => lane s i ^^^ lane c ((i + 4) % 5) ^^^ rotl (lane c ((i + 1) % 5)) 1

/-- Rotate the lanes and move lane `(x, y)` to `(y, 2 x + 3 y)`. -/
def rhoPi (s : List Nat) : List Nat :=
  lanes fun i => let j := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5); rotl (lane s j) (offsets.getD j 0)

def chi (s : List Nat) : List Nat :=
  lanes fun i => let y := 5 * (i / 5)
    lane s i ^^^ ((2 ^ 64 - 1 - lane s (y + (i + 1) % 5)) &&& lane s (y + (i + 2) % 5))

def iota (r : Nat) (s : List Nat) : List Nat :=
  lanes fun i => if i = 0 then lane s 0 ^^^ RC.getD r 0 else lane s i

def round (s : List Nat) (r : Nat) : List Nat := iota r (chi (rhoPi (theta s)))

/-- Rounds `r` to `r + n - 1`. -/
def rounds (r n : Nat) (s : List Nat) : List Nat := (List.range' r n).foldl round s

/-- The permutation. -/
def permute (s : List Nat) : List Nat := rounds 0 24 s

/-- Add a block of 32-bit words, two words for a lane. -/
def absorb (s block : List Nat) : List Nat :=
  lanes fun i => lane s i ^^^ (block.getD (2 * i) 0 + block.getD (2 * i + 1) 0 * 2 ^ 32)

/-- The state after the blocks. -/
def sponge (blocks : List (List Nat)) : List Nat :=
  blocks.foldl (fun s b => permute (absorb s b)) (List.replicate 25 0)

/-- Word `i` of a state. -/
def stateWord (s : List Nat) (i : Nat) : Nat := lane s (i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ 32

/-- The little-endian words of a byte string. -/
def words : List Nat → List Nat
  | a :: b :: c :: d :: rest => (a + b * 256 + c * 65536 + d * 16777216) :: words rest
  | _ => []

/-- The bytes of a word. -/
def wordBytes (w : Nat) : List Nat := [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216]

/-- The digest of a message with the padding byte `suffix`, for a rate of `rate` bytes and
a message that leaves room for two bytes of padding in its last block. -/
def digest (rate suffix length : Nat) (message : List Nat) : List Nat :=
  let p := message ++ suffix :: List.replicate (rate - message.length % rate - 2) 0 ++ [0x80]
  let blocks := (List.range (p.length / rate)).map fun i => words ((p.drop (rate * i)).take rate)
  (((List.range 16).map (stateWord (sponge blocks))).flatMap wordBytes).take length

def hex (s : String) : List Nat :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List Nat
    | a :: b :: r => (d a * 16 + d b) :: go r
    | _ => []
  go s.toList

/-- The permutation of the zero state, lanes 0, 1 and 24. -/
example : (permute (List.replicate 25 0)).getD 0 0 = 0xF1258F7940E1DDE7 ∧
    (permute (List.replicate 25 0)).getD 1 0 = 0x84D5CCF933C0478A ∧
    (permute (List.replicate 25 0)).getD 24 0 = 0xEAF1FF7B5CECA249 := by decide +kernel

/-- SHA3-256 of the empty message (FIPS 202). -/
example : digest 136 0x06 32 [] =
    hex "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a" := by decide +kernel

/-- SHA3-256 of "abc" (FIPS 202). -/
example : digest 136 0x06 32 [0x61, 0x62, 0x63] =
    hex "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532" := by decide +kernel

/-- SHA3-224 of "abc", whose rate is the 36 words of the chip. -/
example : digest 144 0x06 28 [0x61, 0x62, 0x63] =
    hex "e642824c3f8cf24ad09234ee7d3c766fc9a3a5168d0c94ad73b46fdf" := by decide +kernel

/-- SHA3-224 of 200 bytes `A3`, two blocks (NIST example for 1600 bits). -/
example : digest 144 0x06 28 (List.replicate 200 0xa3) =
    hex "9376816aba503f72f96ce7eb65ac095deee3be4bf9bbc2a1cb7e11e0" := by decide +kernel

/-- Keccak-256 of the empty message, with the original padding. -/
example : digest 136 0x01 32 [] =
    hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470" := by decide +kernel

end Ziren.Hash.Keccak
