# bitvm-node circuits

The zkVM guest programs of GOATNetwork/bitvm-node at
`06a5c0159df2d94c66c72f1e8696365521c96aee`, directory `circuits/`. The graph,
timelock and settlement proofs elsewhere in this repository assume inclusion
facts and correct proofs. These programs are what produces those facts.

## Guest programs

|Program|Input|Committed output|Must guarantee|
|---|---|---|---|
|header-chain|Optional previous proof, own program id, header batch|`BlockHeaderCircuitOutput`: chain state, program id, program history hash, upgrade checkpoint|The state is the result of applying valid Bitcoin headers from the network genesis. Total work is the sum of the per-block work|
|commit-chain|Optional previous proof, own program id, commit transactions|`CommitChainCircuitOutput`: latest commit transaction, genesis txid, sequencer set, publisher keys and threshold, checkpoint root, authorized program ids|Each commit spends the previous one with a publisher multisignature and commits to the sequencer set and program ids|
|state-chain|Optional previous proof, own program id, GOAT blocks|`StateChainCircuitOutput`: EVM height, genesis and latest block hash, latest consensus block, withdrawal MMR, program id, history, checkpoint|EVM blocks execute and link. Withdrawals are read from the post-state|
|watchtower|Genesis commit txid, the three chain proofs, an SPV proof of the commit transaction|Total work, inclusion height of the commit transaction, genesis commit txid|The commit transaction is in the proved Bitcoin chain and its sequencer set signed the proved GOAT state with more than two thirds of the power|
|operator|Graph data, watchtower challenges, the three chain proofs, SPV proofs|Best block hash, graph constant, watchtower bitmap|As the watchtower. No valid watchtower claim from the same genesis has more work or a higher commit height. The withdrawal is in the state|

The shared crates are `header-chain` (headers, Merkle, MMR, SPV),
`commit-chain`, `state-chain`, `bitcoin-light-client-circuit` (watchtower and
operator logic) and `verifier` (Groth16 recursion and program identities).

Upstream's `audit/tla` models cover the transaction graph, timelocks, challenge
layout and watchtower genesis binding. `WatchtowerGenesisBinding.tla` assumes
SPV ("must pass SPV"). None models the header rules, Merkle trees or the MMR.

## Order of verification

1. `header-chain` crate: targets, proof of work, work, median time, retarget,
   block hash layout, `apply_blocks`. Done.
2. Merkle inclusion, the MMR and SPV. Done.
3. The header-chain guest and its recursion. Done.
4. Consensus and publisher thresholds, and the comparison of a watchtower claim
   with the operator's chain. Done.
5. The commit-chain guest and its recursion. Done.
6. The state-chain guest and its recursion, with the EVM executor as a
   parameter. Done.
7. The watchtower guest. Done.
8. The operator guest. Done.
9. The inclusion premise of the settlement claims for the guest programs. Done.

## What is proved

All statements are about the Lean definitions named. `Model.lean` and
`Guest.lean` are reviewed models of the Rust. `Generated/` is Hax output.

### Header chain (`Consensus.lean`, `Target.lean`, `HeaderChain.lean`)

`Consensus.lean` states the Bitcoin Core rules independently of the code:
`SetCompact`, `GetCompact`, `CheckProofOfWork`, `GetBlockProof`,
`CalculateNextWorkRequired`, `GetMedianTimePast`, `GetNextWorkRequired` without
the testnet exception, and the 80-byte header hash. SHA-256 is defined in
[Lib/Sha256.lean](../../../Lib/Sha256.lean) and evaluated by the kernel, so the genesis block and block 1
are checked with their real hashes.

- `checkHashValid_iff`: `check_hash_valid` returns exactly when the hash as a
  little-endian integer is at most the target.
- `bitsToTarget_eq`: `bits_to_target` is `SetCompact` when the sign bit is clear.
- `calculateWork_eq`, `calculateWork_even`: `calculate_work` is `GetBlockProof`
  unless `target + 1` divides `2^256`.
- `window_median`, `median_padded`: the median over the eleven-slot array is the
  median of the last eleven block times, with zeros standing in for blocks
  before genesis.
- `calculateNewDifficulty_eq`: the retarget equals `CalculateNextWorkRequired`,
  including both clamps, a last timestamp before the first, and the cap at the
  limit. `compact_canonical`: `GetCompact` never sets the sign bit and never
  rounds up.
- `HeaderChain.sound`: for mainnet and signet, after any sequence of successful
  `apply_blocks` calls from the genesis state, every header names its parent's
  hash, has the bits Bitcoin Core requires, meets its target, and passed the
  median rule in the padded form. The state holds the tip hash, the height,
  the wrapping sum of the per-block work and the MMR of all block hashes.
- `accepted_valid`: with the first eleven blocks valid and no zero target the
  chain is valid for the specified Bitcoin Core rules. `workSum_eq`: the work
  is Bitcoin Core's when every target is even and positive.

### Merkle, MMR and SPV (`Merkle.lean`, `Mmr.lean`, `Spv.lean`)

Soundness is relative to the concrete hash: each theorem concludes its claim or
an explicit collision.

- `Merkle.verify_sound`: a verified value is a node of the block's tree exactly
  `path.length` levels below the root, or a transaction id of the block is the
  hash of a 64-byte string.
- `Merkle.verify_transaction`: with a path of the tree's depth, a verified id
  is a transaction of the block. `Merkle.verify_node`: for any path length and
  no 64-byte transaction in the block, a verified value is a node of the tree.
  The depth and the transaction sizes are hypotheses of these theorems.
- `Mmr.build_tops`, `Mmr.verifyProof_sound`: the MMR holds the peaks of its
  leaves, and a verified leaf is the leaf at the proof's index.
- `Spv.spv_sound`: `SPV::verify` against a reached header-chain state returns
  the height of a block of the proved chain whose Merkle root the transaction
  proof verified against.

### Guest and recursion (`Guest.lean`)

- `Guest.main_commits`: the committed bytes are the encoding of the circuit
  output and nothing else.
- `Guest.certified_reach`, `Guest.proof_sound`: under the stated zkVM soundness
  assumption, an accepted header-chain proof whose program history is the
  initial one certifies a state reached from the genesis block of the network.

### Thresholds and composition (`Thresholds.lean`)

- `Thresholds.tally_sound`, `quorum_intersection`: the tendermint tally used by
  `verify_sequencer_commit` accepts only distinct validators holding more than
  two thirds of the power, and two accepted sets share a validator.
- `Thresholds.multisig_sound`: the publisher check accepts only when at least
  `threshold` distinct keys, in key order, signed.
- `Thresholds.claim_check`: the operator proof fails exactly when a claim from
  the same genesis has more work or a higher commit height.

### Commit chain (`CommitModel.lean`, `CommitChain.lean`)

`CommitChain.lean` states the protocol on transactions, without the state
machine of the code. A commitment record is well formed when its transaction
has two outputs: the update connector, paying to the BIP141 script hash of the
BIP11 multisignature of the record's publisher set, and a zero-value
`OP_RETURN` with the SHA-256 commitment to the validator-set hash, the EVM
genesis hash, the program history root, the proof checkpoint root and the four
authorized program ids. The roots and ids are non-zero, and the publisher set
has one to twenty distinct keys with a threshold among them. A record succeeds
another when its first input spends output 0 of the other and a threshold of
distinct publisher keys of the other verified a signature over it. A lineage
is a list of such records that starts at the genesis commitment.

- `CommitChain.step_sound`, `apply_sound`: every accepted commit extends the
  lineage, and the state is the summary of its latest record: the transaction
  without witnesses, the genesis id, the sequencers, the publisher set, the
  checkpoint root and the program ids.
- `CommitChain.proof_sound`, `certified_lineage`: under the stated zkVM
  assumption an accepted proof whose output names its own program holds such a
  summary. The commit-chain program does not change along a chain.
- `CommitChain.commitment_inj`, `record_determined`: the transaction fixes the
  committed fields and the publisher script, unless SHA-256 collides.
- `CommitChain.example_accepted`, `example_rejected`: a genesis commitment and
  a signed successor pass. A foreign signer, another outpoint, another genesis
  and a changed sequencer list fail.

Limits of these statements:

- Transaction ids, the validator-set hash, the BIP143 signature hash, DER
  parsing and ECDSA verification are parameters. The theorems use one law, that
  a transaction id does not cover witnesses.
- A signature counts when verification accepts it for the signature hash under
  the sighash byte the signature carries, as `OP_CHECKMULTISIG` does. That a
  key holder made it is the unforgeability of ECDSA, which is neither assumed
  nor used. A signature whose sighash type leaves outputs out does not cover
  the commitment output.
- The program does not check that a commitment is in the Bitcoin chain. The
  watchtower and operator programs check the latest one.
- The stored `block_height` is copied from the input and no theorem refers to
  it. The other programs use the height of the inclusion proof.
- Equal publisher scripts give equal publisher sets by the script layout, and
  equal validator-set hashes give equal sequencer lists by collision
  resistance of that hash. Neither step is proved.

### State chain (`StateModel.lean`, `StateChain.lean`)

`StateChain.lean` specifies a history of EVM blocks: a genesis block, then
blocks that are valid executions, carry consecutive numbers, name the hash of
their parent, and are announced by a consensus block whose data hash is the
RFC 6962 root of a transaction list whose first transaction carries the
number, hash and parent hash of the block. A withdrawal of a block is a
Gateway and a graph id for which the first storage slot of
`withdrawDataMap[graph]` holds 1 in the post-state of that block. The map is at
slot 16 of the pinned Gateway layout and 1 is `WithdrawStatus.Processing`.

- `StateChain.step_sound`, `apply_sound`, `start_sound`: accepted blocks
  extend the history, and the state is its summary: the genesis hash, the next
  block number, the tip hash, the consensus block of the tip and the
  accumulator of all withdrawal leaves in block order.
- `StateChain.proof_sound`, `certified_history`: under the stated zkVM
  assumption an accepted proof with the initial program history holds such a
  summary, unless SHA-256 collides or two headers share a hash.
- `StateChain.withdrawal_sound`, `history_steps`: a leaf that verifies against
  the accumulator is a withdrawal of a block of the history.
- `StateChain.example_accepted`, `example_rejected`: a genesis block and a
  block with a processed withdrawal pass, and the leaf verifies. An unset
  slot, a slot outside the map and a block that is not a child fail.

Limits of these statements:

- The EVM executor of `reth-processor` is a parameter. `Faithful` is the
  assumption about it: it returns only valid executions, checks each listed
  slot against the post-state, and derives a header with the hash of the input
  block. Keccak, the header hash, JSON and protobuf decoding are parameters.
- The expected slot value is the constant 1 of the source. A leaf records that
  the status was `Processing` after one block, not what it is later.
- The program compares the data hash and the payload of each consensus block
  and verifies no signature. The watchtower and operator programs verify the
  commit of the tip block. Earlier blocks are tied to the tip by parent
  hashes.
- The consensus block stored with a state that holds only the genesis block
  is not related to that block.
- That the data-hash root determines the transaction list is not proved.
- An output with another program history has passed through another program
  id. Its trust rests on the history root that the publishers commit.

### Watchtower (`LightModel.lean`, `Watchtower.lean`)

`Watchtower.Attested` specifies what a chain claim for a genesis commitment
says. The latest record of a lineage from that genesis passed the inclusion
check against the header-chain output. The commit-chain proof is of the pinned
program, and the header and state outputs come from accepted proofs of the
programs the record authorizes. The record commits to the EVM genesis of the
state output, to the program histories of both outputs and to their upgrade
checkpoints. The consensus block of the state tip passed the tendermint commit
check, and its validator-set hash is the hash of the committed sequencers.

- `Watchtower.base_sound`, `watch_sound`: an accepted run commits the work of
  the header output, the inclusion height of the commitment and the genesis it
  was given, and that claim is attested.
- `Watchtower.attested_header`: for the authorized header program with the
  initial history, the header state was reached from the genesis header and
  the commitment verified against the Merkle root of the block at the claimed
  height.
- `Watchtower.attested_state`: for the authorized state program with the
  initial history, the state output summarizes an EVM history.
- `Watchtower.attested_bound`: the EVM genesis and history root of the record
  are those of the two proofs, unless SHA-256 collides.
- `Watchtower.attested_quorum`: under `Tendermint`, the stated reading of
  `verify_sequencer_commit`, distinct valid votes of more than two thirds of
  the power of a set with the committed hash cover the tip block.
- `Watchtower.Toy.example_accepted`, `example_rejected`.

Limits of these statements:

- Groth16 verification, the decoders, the tendermint checks and the hash of a
  validator set are parameters. `ZkSound` is assumed for the pinned
  commit-chain program, and for the header and state programs where a theorem
  names them. The Merkle step keeps the limits of `Merkle.verify_sound`.
- The claim does not name a graph or a watchtower. The operator program reads
  the graph id next to the proof in the challenge transaction.
- The work is the wrapping sum of the header chain, as stated above.

### Operator (`OperatorModel.lean`, `Operator.lean`)

The specification gives the three public values a meaning. The best block
hash is the tip of the header chain behind an attested claim for the
operator's genesis. The constant is the SHA-256 commitment to the graph id,
the genesis, the Gateway, the challenge-init transaction id and the watchtower
keys. The bitmap is the set of watchtowers with an answered challenge.
`Operator.Answered` says that the challenge transaction passed the inclusion
check at a height of the operator's chain, that one input spends the
watchtower's connector of the challenge-init transaction with the Taproot
script-path check for the watchtower's key, and that a carried proof of the
authorized watchtower program for this graph and genesis claims at most the
operator's work and commitment height.

- `Operator.propose_sound`, `bitmap_iff`: an accepted run has an attested
  claim, commits these values, verified the withdrawal leaf of its Gateway and
  graph against the accumulator of the state output, and answered exactly the
  challenges the bitmap names.
- `Operator.answered_claim`: with the zkVM assumption for the watchtower
  program, a carried proof has an attested claim, and for the operator's
  genesis the operator has at least its work and commitment height.
- `Operator.constant_inj`: the constant determines what it commits to, unless
  SHA-256 collides.
- `Operator.example_accepted`, `example_rejected`: a request that answers one
  challenge passes. A claim with more work, a bitmap that omits the challenge,
  a bitmap without a challenge and another graph fail.

Limits of these statements:

- The Taproot signature check, x-only key parsing and the layout of a
  challenge commitment are parameters. That the bitmap lists every watchtower
  that challenged on Bitcoin is enforced by the transaction graph, not by this
  program.
- A challenge whose commitment does not parse, whose proof does not verify,
  or which names another program or graph constrains nothing. The compared
  program is the watchtower program of the operator's own commitment.
- Work and height are compared separately. Equal values pass.

## Relation to the settlement claims

The settlement claims in `Claims/` take their facts about Bitcoin from the
structures `Chain` and `View` of `Composition/BitVM`. Their `verified`
predicate is the Gateway's light client on GOAT.

|Premise|Status for the guest programs|
|---|---|
|`spv`: a verified id is included|`Composition/BitVM/Circuits.lean`, `spv_listed` (`circuit_inclusion_listed`): an id verified against a header state reached by the header-chain program with a path as long as the tree is deep is a transaction id of a block, up to hash collisions. The programs do not check the path length. It is the premise `Exact`. `view` builds a `View` from it. Without the length, `spv_premise` gives a Merkle path only, which also the root of a block has (`circuit_inclusion_root`)|
|`depth`, `finality`|Premises. A proof has no notion of confirmations beyond the work it reports, and the Gateway compares no height with the latest one. `depth` is asked of the verified transaction ids of the blocks, not of every value with a Merkle path|
|`single`, `named`, `represented`|Premises about the ledger. Neither the guest programs nor the Gateway see a ledger|
|`spv` for the Gateway's own verifier|`gateway_spv_listed`: proved for the [Solidity inclusion check](../../BitVML2Contracts/Spv/README.md) against a block-hash oracle that tracks a list of headers (`Tracks`), for proofs as long as the tree is deep (`Exact`), up to hash collisions|
|`parsed`|`gateway_parsed_premise`: proved for the Gateway's input parser on a ledger of serialized transactions (`Serialized`) from `named`, up to hash collisions|
|A correct operator proof|`circuit_operator`, `circuit_operator_claim`, `circuit_operator_withdrawal`: what an accepted proof attests, under the zkVM assumptions named there|
|The three public values on Bitcoin|`operator_assertion`, `operator_settlement`, `operator_settlement_withdrawal`: behind a confirmed Take2 the values signed on Bitcoin are the output of an accepted run for the graph's own constant, under the assumptions of the [assertion scripts](../Assert/README.md) and of [`Claims/OperatorSettlement.lean`](../../../Claims/OperatorSettlement.lean)|

What remains open on this path: soundness of Ziren and of the Groth16 wrapper
(`ZkSound`, `WatchSound`), the executor (`Faithful`), tendermint-rs
(`Tendermint`), the parameters of `Crypto`, the agreement of each reviewed
model with all executions of the Rust, and the publishers and sequencers
themselves. The link to the assertion transactions adds the proof system for
the operator program together with the commitment `x_d` (`Operator.Sound`),
the garbled-circuit verifier (`Garbled`), the honest challengers
(`Challengers`) and the oracle behind the Gateway (`Tracks`).

## Stated deviations from Bitcoin Core

None of these lets a chain with less work pass as one with more. Each is
proved or exhibited in Lean where a theorem is named.

- Median time below eleven blocks. The array starts as eleven zeros, so for
  heights 1 to 5 the rule is only that the time is positive, and up to height
  10 it is weaker than Bitcoin Core's (`median_short`, `median_deviation`).
- No upper bound on block time. Bitcoin Core rejects a block more than two
  hours ahead of network time. A proof has no clock.
- Work for targets of the form `2^k - 1`: one unit less than `GetBlockProof`
  (`calculateWork_deviation`). Such targets need a compact size of at most
  three and do not occur.
- Zero target. Bitcoin Core rejects it. The code accepts a hash equal to zero.
- Sign bit. `bits_to_target` keeps bit 23 in the mantissa where Bitcoin Core
  rejects the block (`bitsToTarget_negative`). Not reachable through
  `apply_blocks`, whose expected bits are canonical (`Inv.canonical`).
- Retarget window. The code measures 2015 intervals, block 0 to block 2015 of
  each period, exactly as Bitcoin Core does. This is not a deviation.
- Testnet4 and regtest are modelled but have no soundness theorem. The
  testnet minimum-difficulty exception and BIP94 are not specified.
- Signet. The block signature is not checked. It is in the coinbase, which a
  header proof does not see.
- Version, checkpoint and minimum chain work rules are not checked.

## Extracted and modelled code

Hax (`cargo hax into lean`, the pinned commit of `Plonky3-lean`) extracts a
slice of the crate built by `pinned.py`: the function verbatim, made public.

|Rust|Lean|
|---|---|
|`check_hash_valid`|`Generated/Funs.lean`|

`Extracted.lean` proves that the extracted `check_hash_valid` returns exactly
when the model accepts and panics otherwise.

Everything else is a reviewed model, with the digest of the model and of the
Rust lines in `modules.toml`: `Model.lean`, `Guest.lean`, `Thresholds.lean`, `CommitModel.lean`, `StateModel.lean`, `LightModel.lean` and `OperatorModel.lean`.
Hax also translates `get_root`, `position`, `MMRGuest::append`, `verify_proof`,
`median` and `validate_timestamp`, but leaves `sha2`, `sort_unstable` and
`checked_shr` as axioms, which this repository does not admit. Aeneas fails on
the iterator chain in `get_subroot`. `bits_to_target`, `calculate_work`,
`calculate_new_difficulty`, `compute_block_hash` and `apply_blocks` call
crypto-bigint, rust-bitcoin and sha2. The models of those calls follow
crypto-bigint 0.5.5 and bitcoin 0.32.8 as fixed by the hashed `Cargo.lock`.
`Thresholds.lean` models the tendermint-rs tally at the locked revision and
the publisher loop.

## Checks

`make check-circuits` runs `check.py`: pinned source digests, the slice
digest, the model registry, the build, the axiom audit, and source mutations
and negative Lean cases that must fail in the intended theorem.
`python3 Projects/BitVMNode/Circuits/upstream.py` reruns Hax where `cargo hax`
is installed and compares the output with `Generated/`.
