# Gateway inclusion check and input parser

The target is [bitvm-L2-contracts at 3fff0bc2](https://github.com/GOATNetwork/bitvm-L2-contracts/tree/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24):
[`MerkleProof.sol`](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/libraries/MerkleProof.sol#L7-L48),
[`Gateway._verifyMerkleInclusion`](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/Gateway.sol#L199-L211)
and the functions of [`BitvmTxParser.sol`](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/libraries/BitvmTxParser.sol#L97-L141)
that walk an input vector. The settlement claims take two premises about
them, `spv` and `parsed`. This component proves both from weaker premises.

## The check

`_verifyMerkleInclusion` takes a raw header, a height, a list of siblings and
an index. It

1. hashes the raw header twice and reads 32 bytes at offset 36 as the root,
2. compares the hash with `bitcoinSPV.blockHash(height)`,
3. folds the siblings into the transaction id, left or right by the low bit
   of the index, and compares the result with the root.

## Results

[Model.lean](Model.lean) is a reviewed hand model of these lines and
[Proofs.lean](Proofs.lean) proves the following. Collision resistance is not
assumed. Each statement concludes its claim or an explicit collision of
SHA-256, as in the [circuit results](../../BitVMNode/Circuits/README.md).

- `verify_eq`: the fold is the one of the guest programs, so their Merkle
  lemmas apply.
- `header_eq`: a raw header whose double hash is the hash of a serialized
  80-byte header is that header, or SHA-256 collides.
- `inclusion_path`: if the oracle reports the hash of a header `b` at the
  height of an accepted proof, the fold of the proof reaches `b.root`.
- `inclusion_node`: the accepted id is then a node of the block's Merkle tree
  exactly `proof.length` levels below the root, or the proof is longer than
  the tree is deep and a transaction id of the block is the hash of 64 bytes,
  or SHA-256 collides.
- `inclusion_transaction`, `inclusion_listed`: if the proof is as long as the
  tree is deep, the id is a transaction id of the block. The second form
  names one level at which the root stands alone and can be checked on a
  given block.
- `verify_high`: index bits above the proof length do not change the result.
- `parseInputs_prefix`: an accepted input vector has one reading. Two
  accepted vectors that begin the same longer string are equal and give the
  same outpoints.

[`Composition/BitVM/GatewaySpv.lean`](../../../Composition/BitVM/GatewaySpv.lean)
derives the two premises, and [`Claims/GatewaySpv.lean`](../../../Claims/GatewaySpv.lean)
states them as `gateway_spv_listed` and `gateway_parsed_premise`.

The inclusion premise needs the proof length. `gateway_spv_premise` gives a
Merkle path of any length, and the root of every block has the empty one
(`circuit_inclusion_root`, `gateway_spv_length`). A premise that every value
with a path is confirmed and named on the ledger cannot hold for a block of
two or more transactions. The settlement claims therefore use `Exact`: the
id was accepted with a proof as long as the tree of the block is deep. The
contract does not check this, so a claim that uses `gateway_spv_listed` says
nothing about a call whose proof has another length. `gateway_spv_premises`
gives a block with two transactions, a ledger and a call for which all
premises of `gateway_spv_disprove` hold together.

## What the contract does not check

These are limits of the statements above. Each is a hypothesis of a theorem
or a premise that stays open.

- The header chain. The contract reads a block hash from `IBitcoinSPV`. The
  premise `Tracks` says that a reported hash with a preimage is the hash of
  the header at that height of one list of headers. It is not derived from a
  contract of this repository. Validity and work of that list are not part of
  it. They belong to the premises `depth` and `finality`.
- Confirmations. No function compares the height of a proof with the latest
  height of the oracle. The premises `depth` and `finality` of the settlement
  claims stay premises.
- The length of the proof. It is not compared with the depth of the tree, and
  the block's transaction count is not an input. `inclusion_node` states what
  follows without it, and `inclusion_transaction` and `inclusion_listed` take
  the length as a hypothesis. It is the premise `Exact` of the claims.
- The index. It is not bounded by the proof length or by a transaction count
  (`verify_high`).
- The length of the raw header. The model describes the read of the root for
  headers of at least 68 bytes (`Loads`). For an accepted proof the length
  follows from `header_eq` up to a collision. The read behind a shorter array
  is not modelled.
- Proof of work, the target and the time of the header.

## What is modelled and what is not

- Modelled: the three steps above, `_computeTxid` as the double hash of the
  four concatenated parts, compact sizes with the canonical-encoding checks,
  the 36-byte outpoint, the skipped script and sequence, the nonzero input
  count and the check that no byte follows the last input.
- Parameters: the oracle, and the memory read of the root (`Loads`).
- Not modelled: the output vector and the other parsers of `BitvmTxParser`,
  the `sha256` precompile beyond the Lean definition of SHA-256, memory
  layout, gas and revert data.
- `Serialized` is the correspondence between the ledger of the settlement
  claims and Bitcoin: every entry has a stripped serialization whose double
  hash is its id and whose input vector parses to its inputs. It is assumed.
  Under it, the premise `named` and collision resistance, `parsed` follows.

`example_accepted`, `example_rejected`, `example_parsed` and
`example_unparsed` evaluate the model on the mainnet genesis block and on
small input vectors.

## Reproduction

```sh
make check-operator-settlement
```

[check.py](check.py) verifies the pinned archive, checks 3 file digests and
the digests of 8 line ranges, and applies 10 changes to the Solidity text,
each of which must be detected inside the registered lines. It then prints
the axioms of 19 theorems and applies 8 changes to the model, each of which
must break the named theorem. The model is not compared with an execution of
the contract here. The [settlement replay](../../../Composition/BitVM/README.md#source-correspondence)
runs the actual Merkle path on a single-leaf header.
