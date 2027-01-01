# Operator assertion scripts

The target is the crate `goat` of [bitvm-node at 06a5c015](https://github.com/GOATNetwork/bitvm-node/tree/06a5c0159df2d94c66c72f1e8696365521c96aee).
The operator proof has three public values: the best block hash, the operator
constant and the watchtower bitmap. This component models the scripts through
which they reach Bitcoin and the one script that contests them.

## Where the values stand

| Transaction | Script | Content |
|---|---|---|
| Operator commitment, Connector E leaf 0 | [`verify_prover_pubin_script`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/assert_scripts.rs#L59-L64) | A Winternitz signature on 96 bytes, the guest public input `best block hash \| constant \| bitmap` |
| Assert, Connector C leaf 1 | [`verify_prover_assert_script_768_wire`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/assert_scripts.rs#L49-L57) | A Winternitz signature on 96 bytes, the assertion `pi1.x \| pi1.y \| x_d`. Two more proof elements are dropped unread |
| Verifier assert, verifier connector leaf 0 | [`verify_verifier_assert_script_768_wire`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/assert_scripts.rs#L66-L98) | The same signed assertion and one label per bit |
| Spend of a prover connector, leaf 0 | [`wrongly_challenged_hashlocks_script`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/assert_scripts.rs#L34-L47) | A preimage of one hashlock of the verifier's final messages |
| Spend of Connector D, leaf 2 | [`verify_guest_pubin_commitment`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/pubin_disprove_scripts.rs#L14-L79) | Both signed messages and one slot per watchtower acknowledgement hashlock |

`x_d` is the commitment of the scripts to the guest public input. The other
two leaves of Connector D are the operator's Take2 lock and the committee key
of the pre-signed Disprove.

## Results

[Model.lean](Model.lean) gives the decision of each script as a function of
its witness. [Proofs.lean](Proofs.lean) proves the following.

- `disputable_false`: leaf 2 of Connector D is not satisfiable with a given
  public input, assertion and preimage slots exactly when part 1 of the public
  input is the constant of the script, `x_d` is the commitment to the public
  input, and the bitmap has the bit of every hashlock that a slot opens.
- `pubinLeaf_iff`: the whole leaf, with both signature checks and the slot
  count.
- `labels_sound`: accepted labels are the labels of the bits of the signed
  assertion. Wire `k` carries bit `k % 8` of byte `k / 8`.
- `mapBit_leBytes`, `publicValues_parts`: the bitmap bit that the script reads
  for watchtower `i` is bit `i` of the number the guest commits, and the three
  parts of the committed bytes are the three outputs of the operator model.

`Setup.constant` is the constant of a graph that passed
[`validate_watchtower_selection`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/node/src/utils/graph_validate.rs#L86-L105):
the operator constant of the graph's own id, of the node's genesis commitment
and Gateway, of the challenge-init transaction and of the watchtower keys.
[`Composition/BitVM/Operator.lean`](../../../Composition/BitVM/Operator.lean)
and [`Claims/OperatorSettlement.lean`](../../../Claims/OperatorSettlement.lean)
use these results to connect an uncontested assertion with the
[operator theorems](../Circuits/README.md).

## What is modelled and what is not

The model is a reviewed hand model. [modules.toml](modules.toml) registers
its digest and the digest of the Rust lines it follows.

- Modelled: the order and the polarity of the checks of each script, the
  parts of the two messages that they compare, the bit order of the bitmap and
  of the wires, and which leaf stands in which connector.
- Parameters (`Prims`): HASH160, the Winternitz signature check and the
  commitment `generate_guest_pubin_commitment`, which is BLAKE3 of the 96
  bytes with the three highest bits cleared. The Bitcoin script that computes
  it is not related to BLAKE3 here. The claims need the commitment only up to
  a collision, which appears as an alternative in their conclusions.
- Not modelled: stack handling and the script interpreter, the Winternitz
  scripts, script size and standardness, Taproot commitment of the leaves,
  and the signature hashes of the pre-signed transactions.
- Not derived: that `x_d` of an accepted proof is this commitment to the
  bytes the guest commits. It is a field of the assumption `Operator.Sound`.
  That the graph was built with the validated constant is the hypothesis
  under which `Setup.constant` is the constant of the script. The committee
  checks it when it signs. A graph signed without that check is outside the
  results.
- Bits of the bitmap beyond the number of hashlocks are not read by the
  script and are not constrained.

The stand-in functions in `example_clean`, `example_disputed` and
`example_labels` show accepted and rejected witnesses. They are not test
vectors of the Rust.

## Reproduction

```sh
make check-operator-settlement
```

[check.py](check.py) unpacks the pinned archive, checks 11 file digests and
the digests of the 22 line ranges, and applies 13 changes to the Rust text,
each of which must be detected inside the registered lines. It then prints
the axioms of 9 theorems and applies 8 changes to the model, each of which
must break the named theorem.
