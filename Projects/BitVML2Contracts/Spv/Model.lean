import Projects.BitVMNode.Circuits.Model

/-! Reviewed model of the Gateway's Bitcoin inclusion check and of the input
parser of `BitvmTxParser`, bitvm-L2-contracts at
`3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24`: `MerkleProof.sol`,
`Gateway._verifyMerkleInclusion` and the functions that walk an input vector.
`modules.toml` holds the digest of this file and of the Solidity lines. Byte
strings are the lists of `Sha256`, and SHA-256 is the function defined there,
which stands for the precompile at address 2. -/

namespace Gateway.Spv
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Consensus (leNat)

/-! ### `MerkleProof.sol` -/

/-- `_hash256`, which `parseBtcBlockHeader` and `_computeTxid` apply. -/
def hash256 (raw : Bytes) : Bytes := sha256 (sha256 raw)

/-- `_doubleSha256Pair`. `abi.encodePacked` of two `bytes32` is their
concatenation. -/
def pair (a b : Bytes) : Bytes := sha256 (sha256 (a ++ b))

/-- The loop of `verifyMerkleProof`. -/
def fold : Bytes → Nat → List Bytes → Bytes
  | c, _, [] => c
  | c, i, s :: r => fold (if i % 2 = 0 then pair c s else pair s c) (i / 2) r

/-- `verifyMerkleProof`. -/
def verifyMerkleProof (root : Bytes) (proof : List Bytes) (leaf : Bytes) (index : Nat) : Bool :=
  fold leaf index proof = root

/-- `BitcoinTxProof`. -/
structure TxProof where
  rawHeader : Bytes
  height : Nat
  proof : List Bytes
  index : Nat

/-- The 32 bytes that `_memLoad(rawHeader, 0x44)` reads when the header has at
least 68 bytes: the offset counts the length word, so they start at byte 36.
For a shorter header the EVM reads memory behind the array, which the model
does not describe. `Loads` is what every theorem assumes of the read. -/
def rootField (raw : Bytes) : Bytes := (raw.drop 36).take 32

def Loads (load : Bytes → Bytes) : Prop := ∀ raw, 68 ≤ raw.length → load raw = rootField raw

/-- `_verifyMerkleInclusion` returns without reverting. `oracle` is
`bitcoinSPV.blockHash`. The flag `disproveContext` selects the error only. -/
def verifyInclusion (oracle : Nat → Bytes) (load : Bytes → Bytes) (p : TxProof) (txid : Bytes) :
    Bool :=
  oracle p.height = hash256 p.rawHeader ∧ verifyMerkleProof (load p.rawHeader) p.proof txid p.index

/-! ### The input vector in `BitvmTxParser.sol` -/

/-- `_parseCompactSize`: the value and the bytes after it. A read past the end
reverts, and so does an encoding longer than needed. -/
def compactSize : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: r =>
    if b = 255 then
      if r.length < 8 then none
      else if leNat (r.take 8) ≤ 4294967295 then none else some (leNat (r.take 8), r.drop 8)
    else if b = 254 then
      if r.length < 4 then none
      else if leNat (r.take 4) ≤ 65535 then none else some (leNat (r.take 4), r.drop 4)
    else if b = 253 then
      if r.length < 2 then none
      else if leNat (r.take 2) < 253 then none else some (leNat (r.take 2), r.drop 2)
    else some (b, r)

/-- One input: `_parseInputOutpointAt` and `_nextTxInOffset`. The outpoint is
the 32 bytes of the transaction id as they stand and the little-endian output
index. The script and the sequence are skipped. -/
def txIn (d : Bytes) : Option ((Bytes × Nat) × Bytes) :=
  if d.length < 36 then none
  else match compactSize (d.drop 36) with
    | none => none
    | some (n, r) =>
      if r.length < n then none
      else if (r.drop n).length < 4 then none
      else some ((d.take 32, leNat ((d.drop 32).take 4)), (r.drop n).drop 4)

/-- The loop over `inputCount` inputs. -/
def txIns : Nat → Bytes → Option (List (Bytes × Nat) × Bytes)
  | 0, d => some ([], d)
  | k + 1, d =>
    match txIn d with
    | none => none
    | some (o, r) =>
      match txIns k r with
      | none => none
      | some (l, r') => some (o :: l, r')

/-- The count and the inputs, with the bytes that follow. -/
def inputVector (d : Bytes) : Option (List (Bytes × Nat) × Bytes) :=
  match compactSize d with
  | none => none
  | some (count, r) => if count = 0 then none else txIns count r

/-- All outpoints of an input vector as `_parseInputOutpoint` and
`_hasInputOutpoint` walk it. Both require a positive count and that the walk
ends at the end of the bytes. -/
def parseInputs (d : Bytes) : Option (List (Bytes × Nat)) :=
  match inputVector d with
  | some (l, []) => some l
  | _ => none

end Gateway.Spv
