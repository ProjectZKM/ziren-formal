import Projects.BitVMNode.Circuits.Sha256

/-! Bitcoin header consensus rules, written from Bitcoin Core (`pow.cpp`,
`arith_uint256.cpp`, `chain.cpp`, `validation.cpp`) and independent of the
bitvm-node sources. Mainnet and signet use the plain retarget rule. The
testnet minimum-difficulty exception and BIP94 are not specified here. -/

namespace BitVM.Circuits.Consensus
open Sha256

/-- An 80-byte block header. Integer fields hold their unsigned 32-bit pattern. -/
structure Header where
  version : Nat
  prev : Bytes
  root : Bytes
  time : Nat
  bits : Nat
  nonce : Nat
deriving DecidableEq, Repr

def le4 (n : Nat) : Bytes := [n % 256, n / 2 ^ 8 % 256, n / 2 ^ 16 % 256, n / 2 ^ 24 % 256]

/-- Network serialization of a header. -/
def serialize (h : Header) : Bytes :=
  le4 h.version ++ h.prev ++ h.root ++ le4 h.time ++ le4 h.bits ++ le4 h.nonce

/-- The block hash in internal byte order. -/
def blockHash (h : Header) : Bytes := sha256d (serialize h)

/-- Value of a little-endian byte string. -/
def leNat : Bytes → Nat
  | [] => 0
  | b :: r => b + 256 * leNat r

/-- Value of a big-endian byte string. -/
def beNat (l : Bytes) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

/-- A block hash as the 256-bit integer compared with the target. -/
def hashValue (h : Header) : Nat := leNat (blockHash h)

/-! ### Compact targets (`arith_uint256::SetCompact` and `GetCompact`) -/

def size (bits : Nat) : Nat := bits / 2 ^ 24

/-- `nCompact & 0x007fffff`. -/
def mantissa (bits : Nat) : Nat := bits % 2 ^ 23

def target (bits : Nat) : Nat :=
  if size bits ≤ 3 then mantissa bits / 2 ^ (8 * (3 - size bits))
  else mantissa bits * 2 ^ (8 * (size bits - 3)) % 2 ^ 256

/-- `nWord != 0 && (nCompact & 0x00800000) != 0`. -/
def Negative (bits : Nat) : Prop := mantissa bits ≠ 0 ∧ bits / 2 ^ 23 % 2 = 1

def Overflow (bits : Nat) : Prop :=
  mantissa bits ≠ 0 ∧ (34 < size bits ∨ (0xff < mantissa bits ∧ 33 < size bits) ∨
    (0xffff < mantissa bits ∧ 32 < size bits))

/-- `GetCompact` for a non-negative value. The test `nCompact & 0x00800000` is
written as a parity of the quotient by `2^23`. -/
def compact (x : Nat) : Nat :=
  let n := (Nat.size x + 7) / 8
  let c := if n ≤ 3 then x * 2 ^ (8 * (3 - n)) else x / 2 ^ (8 * (n - 3))
  if c / 2 ^ 23 % 2 = 1 then c / 256 + (n + 1) * 2 ^ 24 else c + n * 2 ^ 24

/-- Network parameters used by the header rules. -/
structure Params where
  powLimit : Nat
  timespan : Nat := 14 * 24 * 60 * 60
  interval : Nat := 2016

def mainnet : Params :=
  { powLimit := 0x00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff }

def signet : Params :=
  { powLimit := 0x00000377ae000000000000000000000000000000000000000000000000000000 }

/-- `CheckProofOfWork`. -/
def CheckProofOfWork (p : Params) (hash bits : Nat) : Prop :=
  ¬ Negative bits ∧ target bits ≠ 0 ∧ ¬ Overflow bits ∧ target bits ≤ p.powLimit ∧
    hash ≤ target bits

/-- `GetBlockProof` for a target that passed `CheckProofOfWork`:
`(~target / (target + 1)) + 1`. -/
def blockProof (t : Nat) : Nat := (2 ^ 256 - 1 - t) / (t + 1) + 1

/-- `CalculateNextWorkRequired`. The time difference is signed. The product
wraps at 256 bits as `arith_uint256` does. -/
def nextWork (p : Params) (bits first last : Nat) : Nat :=
  let actual : Int := max (p.timespan / 4 : Nat) (min (p.timespan * 4 : Nat) ((last : Int) - first))
  let new := target bits * actual.toNat % 2 ^ 256 / p.timespan
  compact (if p.powLimit < new then p.powLimit else new)

/-- `GetMedianTimePast` over the times of a chain, oldest first: the median of
the last eleven, or of all of them when there are fewer. -/
def medianTimePast (times : List Nat) : Nat :=
  let w := times.drop (times.length - 11)
  (w.insertionSort (· ≤ ·)).getD (w.length / 2) 0

/-- `GetNextWorkRequired` without the testnet exception: the bits required of
the block that extends `chain`, given the bits of the genesis block. -/
def nextBits (p : Params) (genesisBits : Nat) (chain : List Header) : Nat :=
  match chain.getLast? with
  | none => genesisBits
  | some last =>
    if chain.length % p.interval ≠ 0 then last.bits
    else nextWork p last.bits ((chain.getD (chain.length - p.interval) last).time) last.time

/-- The hash a block must name as its parent. The genesis block names zero. -/
def tip (chain : List Header) : Bytes :=
  match chain.getLast? with
  | none => List.replicate 32 0
  | some last => blockHash last

/-- The contextual rules for a block `h` that extends `chain`. The median rule
does not apply to the genesis block. -/
structure Extends (p : Params) (genesisBits : Nat) (chain : List Header) (h : Header) : Prop where
  link : h.prev = tip chain
  bits : h.bits = nextBits p genesisBits chain
  work : CheckProofOfWork p (hashValue h) h.bits
  time : chain ≠ [] → medianTimePast (chain.map (·.time)) < h.time

/-- A chain, newest block first, in which every block extends its ancestors. -/
def ValidRev (p : Params) (genesisBits : Nat) : List Header → Prop
  | [] => True
  | h :: older => ValidRev p genesisBits older ∧ Extends p genesisBits older.reverse h

/-- A header chain from genesis, oldest block first, that follows the rules. -/
def Valid (p : Params) (genesisBits : Nat) (chain : List Header) : Prop :=
  ValidRev p genesisBits chain.reverse

theorem valid_nil (p : Params) (g : Nat) : Valid p g [] := trivial

theorem valid_snoc (p : Params) (g : Nat) (chain : List Header) (h : Header) :
    Valid p g (chain ++ [h]) ↔ Valid p g chain ∧ Extends p g chain h := by
  simp [Valid, ValidRev]

/-- Total chain work: the sum of the per-block proofs. -/
def chainWork (chain : List Header) : Nat := (chain.map fun h => blockProof (target h.bits)).sum

/-- The mainnet genesis header. -/
def genesis : Header :=
  { version := 1, prev := List.replicate 32 0,
    root := hex "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a",
    time := 1231006505, bits := 0x1d00ffff, nonce := 2083236893 }

/-- The specified serialization and hash give the known genesis block hash. -/
theorem genesis_hash : blockHash genesis =
    hex "6fe28c0ab6f1b372c1a6a246ae63f74f931e8365e15a089c68d6190000000000" := by decide +kernel

theorem genesis_target :
    target 0x1d00ffff = 0x00000000ffff0000000000000000000000000000000000000000000000000000 := by
  decide +kernel

theorem compact_genesis : compact (target 0x1d00ffff) = 0x1d00ffff := by decide +kernel

/-- The genesis block satisfies the specified rules, so `Valid` is inhabited. -/
theorem valid_genesis : Valid mainnet 0x1d00ffff [genesis] := by
  refine (valid_snoc _ _ [] genesis).2 ⟨valid_nil _ _, rfl, rfl, ?_, fun h => absurd rfl h⟩
  unfold CheckProofOfWork Negative Overflow
  rw [show hashValue genesis = leNat (hex
    "6fe28c0ab6f1b372c1a6a246ae63f74f931e8365e15a089c68d6190000000000") from
      congrArg leNat genesis_hash]
  decide +kernel

end BitVM.Circuits.Consensus
