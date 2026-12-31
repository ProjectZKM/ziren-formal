import Projects.BitVMNode.Circuits.Consensus

/-! Reviewed Lean models of `circuits/crates/header-chain` at the pinned
bitvm-node revision. Each definition names the Rust item it follows.
`modules.toml` registers the digest of this file and of the Rust lines.
Unsigned Rust integers are natural numbers. Wrapping and truncation are written
out where the Rust code has them. A panic is `none`. -/

namespace BitVM.Circuits.Model
open Sha256 Consensus

/-! ### `utils.rs` -/

/-- `calculate_double_sha256`. -/
def doubleSha (b : Bytes) : Bytes := sha256 (sha256 b)

/-- `hash_pair`: a single SHA-256 of the concatenation. -/
def hashPair (l r : Bytes) : Bytes := sha256 (l ++ r)

/-! ### `header_chain.rs` -/

inductive Network
  | mainnet | testnet4 | signet | regtest
deriving DecidableEq, Repr

/-- `NETWORK_CONSTANTS.max_bits`. -/
def maxBits : Network → Nat
  | .signet => 0x1E0377AE
  | .regtest => 0x207FFFFF
  | _ => 0x1D00FFFF

/-- `NETWORK_CONSTANTS.max_target`, also the value of `max_target_bytes`. -/
def maxTarget : Network → Nat
  | .signet => 0x00000377AE000000000000000000000000000000000000000000000000000000
  | .regtest => 0x7FFFFF0000000000000000000000000000000000000000000000000000000000
  | _ => 0x00000000FFFF0000000000000000000000000000000000000000000000000000

/-- `MINIMUM_WORK_TESTNET`. -/
def minimumWorkTestnet : Nat := 0x100010001

/-- `CircuitBlockHeader::compute_block_hash`: two SHA-256 passes over the six
fields in declaration order, integers little-endian. -/
def computeBlockHash (h : Header) : Bytes :=
  sha256 (sha256 (le4 h.version ++ h.prev ++ h.root ++ le4 h.time ++ le4 h.bits ++ le4 h.nonce))

/-- Big-endian bytes of fixed width, `U256::to_be_bytes` at width 32. -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, t => beBytes n (t / 256) ++ [t % 256]

/-- `bits_to_target` before `to_be_bytes`. The mantissa keeps bit 23. The
crypto-bigint 0.5.5 shift truncates to 256 bits and is zero from 256 on. -/
def bitsToTarget (bits : Nat) : Nat :=
  let size := bits / 2 ^ 24
  let mantissa := bits % 2 ^ 24
  if size ≤ 3 then mantissa / 2 ^ (8 * (3 - size)) else mantissa * 2 ^ (8 * (size - 3)) % 2 ^ 256

/-- The loop of `check_hash_valid` over the remaining byte pairs: the hash is
read from its last byte and the target from its first. -/
def lexLe : Bytes → Bytes → Bool
  | h :: hs, t :: ts => if h < t then true else if t < h then false else lexLe hs ts
  | _, _ => true

/-- `check_hash_valid`: `true` when the function returns, `false` when it panics. -/
def checkHashValid (hash targetBytes : Bytes) : Bool := lexLe hash.reverse targetBytes

/-- `calculate_work`: `U256::MAX / (target saturating+ 1)`. -/
def calculateWork (t : Nat) : Nat := (2 ^ 256 - 1) / min (t + 1) (2 ^ 256 - 1)

/-- `median`: element five of the sorted array. -/
def median (arr : List Nat) : Nat := (arr.insertionSort (· ≤ ·)).getD 5 0

/-- `validate_timestamp`. -/
def validateTimestamp (time : Nat) (arr : List Nat) : Bool := median arr < time

/-- rust-bitcoin 0.32.8 `Target::from_compact`: a mantissa above `0x7FFFFF` gives
zero, and the shift amount is taken modulo 256. -/
def fromCompact (bits : Nat) : Nat :=
  let size := bits / 2 ^ 24
  let m := if size ≤ 3 then bits % 2 ^ 24 / 2 ^ (8 * (3 - size)) else bits % 2 ^ 24
  let e := if size ≤ 3 then 0 else 8 * (size - 3)
  if 0x7FFFFF < m then 0 else m * 2 ^ (e % 256) % 2 ^ 256

/-- `Params::max_attainable_target` of rust-bitcoin 0.32.8 for the network. -/
def maxAttainable : Network → Nat
  | .signet => 0x0377ae * 2 ^ 216
  | .regtest => 0x7fffff * 2 ^ 232
  | _ => 0xffff * 2 ^ 208

/-- `pow_target_timespan`, the same on every network. -/
def timespan : Nat := 14 * 24 * 60 * 60

/-- `calculate_new_difficulty`: a saturating subtraction followed by
rust-bitcoin 0.32.8 `CompactTarget::from_next_work_required`. Release builds
wrap the 256-bit product. `to_compact_lossy` is the algorithm of `GetCompact`
and is written with the same function. -/
def calculateNewDifficulty (n : Network) (epochStart last bits : Nat) : Nat :=
  let actual := max (timespan / 4) (min (timespan * 4) (last - epochStart))
  let prev := fromCompact bits
  let maximum := min (prev * 4 % 2 ^ 256) (maxAttainable n)
  let retarget := prev * actual % 2 ^ 256 / timespan
  if maximum ≤ retarget then compact maximum else compact retarget

/-! ### `mmr.rs` -/

/-- `MMRGuest`. The list is the vector, oldest and largest peak first. -/
structure MMR where
  subroots : List Bytes
  size : Nat
deriving DecidableEq, Repr

/-- The loop of `MMRGuest::append`. Popping an empty vector panics. -/
def appendLoop (v : List Bytes) (current : Bytes) (size : Nat) : Option (List Bytes × Bytes) :=
  if _h : size % 2 = 1 then
    match v.getLast? with
    | none => none
    | some sibling => appendLoop v.dropLast (hashPair sibling current) (size / 2)
  else some (v, current)
termination_by size
decreasing_by omega

/-- `MMRGuest::append`. A size that leaves `u32` is treated as a failure. -/
def MMR.append (m : MMR) (leaf : Bytes) : Option MMR :=
  if 2 ^ 32 ≤ m.size + 1 then none
  else (appendLoop m.subroots leaf m.size).map fun r => ⟨r.1 ++ [r.2], m.size + 1⟩

/-- `u32::count_ones`. -/
def popcount (n : Nat) : Nat :=
  if _h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n
decreasing_by omega

/-- `MMRInclusionProof::position` for sizes below `2^32`: the peak index, the
index inside the peak and the path length. -/
def position (leafIndex size : Nat) : Option (Nat × Nat × Nat) :=
  if size = 0 ∨ size ≤ leafIndex then none
  else
    let peak := Nat.log2 (size ^^^ leafIndex)
    some (popcount (size / 2 ^ (peak + 1)), leafIndex % 2 ^ peak, peak)

/-- The fold of `get_subroot`. Bit `i` of the index is read by halving. -/
def climb : Bytes → Nat → List Bytes → Bytes
  | c, _, [] => c
  | c, i, s :: r => climb (if i % 2 = 0 then hashPair c s else hashPair s c) (i / 2) r

/-- `MMRInclusionProof::get_subroot`. -/
def getSubroot (leafIndex : Nat) (path : List Bytes) (size : Nat) (leaf : Bytes) :
    Option (Nat × Bytes) :=
  match position leafIndex size with
  | none => none
  | some (subroot, internal, len) =>
    if path.length ≠ len then none else some (subroot, climb leaf internal path)

/-- `MMRGuest::verify_proof`. -/
def MMR.verifyProof (m : MMR) (leaf : Bytes) (leafIndex : Nat) (path : List Bytes) : Bool :=
  match getSubroot leafIndex path m.size leaf with
  | none => false
  | some (subroot, root) => m.subroots[subroot]? = some root

/-! ### `merkle_tree.rs`, `spv.rs` -/

/-- `BlockInclusionProof::get_root`: a fold over the supplied path. -/
def getRoot : Bytes → Nat → List Bytes → Bytes
  | c, _, [] => c
  | c, i, s :: r => getRoot (if i % 2 = 0 then doubleSha (c ++ s) else doubleSha (s ++ c)) (i / 2) r

/-- `verify_merkle_proof`. -/
def verifyMerkleProof (txid : Bytes) (idx : Nat) (path : List Bytes) (root : Bytes) : Bool :=
  getRoot txid idx path = root

/-- `SPV::verify` for a transaction with the given txid: the authenticated
height when both proofs verify. -/
def spvVerify (txid : Bytes) (idx : Nat) (path : List Bytes) (header : Header)
    (leafIndex : Nat) (mmrPath : List Bytes) (mmr : MMR) : Option Nat :=
  if getRoot txid idx path ≠ header.root then none
  else if mmr.verifyProof (computeBlockHash header) leafIndex mmrPath then some leafIndex
  else none

/-! ### `ChainState` -/

/-- `ChainState`. `height` is `u32::MAX` before the genesis block. -/
structure ChainState where
  height : Nat
  totalWork : Nat
  best : Bytes
  bits : Nat
  epochStart : Nat
  times : List Nat
  mmr : MMR
deriving DecidableEq, Repr

/-- `ChainState::new`. -/
def ChainState.new (n : Network) : ChainState :=
  { height := 2 ^ 32 - 1, totalWork := 0, best := List.replicate 32 0, bits := maxBits n,
    epochStart := 0, times := List.replicate 11 0, mmr := ⟨[], 0⟩ }

/-- The locals that `apply_blocks` carries through its loop. -/
structure Loop where
  state : ChainState
  target : Nat
  work : Nat
  lastTime : Nat

/-- The testnet4 branch that allows a minimum-difficulty block. The sum
`last_block_time + 1200` is a `u32` sum. -/
def MinimumDifficulty (n : Network) (lastTime time height : Nat) : Prop :=
  n = .testnet4 ∧ (lastTime + 1200) % 2 ^ 32 < time ∧ height % 2016 ≠ 0

instance (n : Network) (a b c : Nat) : Decidable (MinimumDifficulty n a b c) := by
  unfold MinimumDifficulty; infer_instance

/-- One iteration of the loop in `apply_blocks`. -/
def step (n : Network) (l : Loop) (h : Header) : Option Loop :=
  let s := l.state
  let height := (s.height + 1) % 2 ^ 32
  let minimum := MinimumDifficulty n l.lastTime h.time height
  let target := if minimum then maxTarget n else l.target
  let expected := if minimum then maxBits n else s.bits
  let work := if minimum then minimumWorkTestnet else calculateWork l.target
  let hash := computeBlockHash h
  if h.prev ≠ s.best then none
  else if h.bits ≠ (if n = .regtest then maxBits n else expected) then none
  else if ¬ checkHashValid hash (beBytes 32 target) then none
  else if ¬ validateTimestamp h.time s.times then none
  else
    match s.mmr.append hash with
    | none => none
    | some mmr =>
      let epochStart := if n ≠ .regtest ∧ height % 2016 = 0 then h.time else s.epochStart
      let retarget := n ≠ .regtest ∧ height % 2016 = 2015
      let bits := if retarget then calculateNewDifficulty n epochStart h.time s.bits else s.bits
      some
        { state := { height, totalWork := s.totalWork, best := hash, bits, epochStart,
                     times := s.times.set (height % 11) h.time, mmr }
          target := if retarget then bitsToTarget bits else l.target
          work := (l.work + work) % 2 ^ 256
          lastTime := if n = .testnet4 then h.time else l.lastTime }

/-- The loop state on entry to `apply_blocks`. -/
def enter (n : Network) (s : ChainState) : Loop :=
  { state := s
    target := if n = .regtest then maxTarget n else bitsToTarget s.bits
    work := s.totalWork
    lastTime := if n = .testnet4 then
        (if s.height = 2 ^ 32 - 1 then 0 else s.times.getD (s.height % 11) 0) else 0 }

def run (n : Network) : Loop → List Header → Option Loop
  | l, [] => some l
  | l, h :: hs => (step n l h).bind fun l' => run n l' hs

/-- The end of `apply_blocks`: store the work and require the MMR size to be
the height plus one, computed without overflow. -/
def leave (l : Loop) : Option ChainState :=
  if l.state.height + 1 < 2 ^ 32 ∧ l.state.mmr.size = l.state.height + 1 then
    some { l.state with totalWork := l.work }
  else none

/-- `ChainState::apply_blocks`. -/
def applyBlocks (n : Network) (s : ChainState) (headers : List Header) : Option ChainState :=
  (run n (enter n s) headers).bind leave

end BitVM.Circuits.Model
