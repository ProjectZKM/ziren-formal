# Metis settlement and Outbox checkpoints

[Five public claims](../../Claims/MetisBridge.lean) connect the successful output of the Metis aggregation guest to the public bytes constructed for a settlement and to the checkpoint kept in its Accepted record. Their proof statements identify the conditions on the verifier, configuration, commitments and external evidence.

## Source correspondence

The [local pins](../../Projects/ZirenMetis/Bridge/pins.py) fix five public archives by commit and SHA256. The checker reads both the workspace and aggregation guest lockfiles.

| Component | Revision and scope |
|---|---|
| [ziren-metis](https://github.com/ProjectZKM/ziren-metis/tree/c81d3a277b15b63262e8b3759a43791074123791) | The selected Rust files, locks, guest, verifier and fixture match [main at f7505ad2](https://github.com/ProjectZKM/ziren-metis/tree/f7505ad2109c46f8306a048e8575d0a0bb6b0260) byte for byte. The original Hax inputs remain fixed by the repository manifest. |
| [Metis protocol](https://github.com/metisl2/metis/tree/3a67f1470f8d76902b03a809a5cacabb3b6d36b9) | Cargo resolves `metis-da-blob` and `metis-protocol` through the `felicityin/metis` patch at this commit. The selected files match [main at 78c17d34](https://github.com/metisl2/metis/tree/78c17d3428dbe4d914fc4533866397822b3a49d2), including the bridge specification, settlement and dispatcher contracts, Accepted fixture and FreshERC20Bridge test. |
| [Ziren v2.2.2](https://github.com/ProjectZKM/Ziren/tree/e19220def7bf0619e6053d8f69a4fc3f4763284c) | The workspace prover and guest runtime use this commit. Its `crates/prover/src/utils.rs` matches the extracted file at `72bd054c`. This comparison applies only to that file. The workspace also resolves separate library dependencies at `359a26fc`. |

The [extractor](../../Projects/ZirenMetis/Bridge/layout.py) parses delimiter trees and the static struct subset shared by Rust `sol!` and Solidity. It compares field names, types and order across the guest, protocol and L1. It checks selected constructor arguments, key sources, encoding order, adapter guards, verifier arguments and the Accepted write. It generates the [typed fields and ordered word lists](../../Projects/ZirenMetis/Bridge/Layout.lean). Parsing and the reviewed [success-path projections](../../Projects/ZirenMetis/Bridge/Model.lean) are trusted. The check does not interpret arbitrary Rust, Solidity or deployed bytecode.

## Proven data flow

[Settlement.lean](Settlement.lean) uses the two existing key-encoding results and the extracted range proof. Four big-endian 64-bit values form the range word. It enters the publication commitment with the bitmap words. The proof treats the commitment function and bitmaps as inputs. Each child key is the common big-endian encoding of eight 32-bit words.

| Zero-based words | Contents |
|---|---|
| 0–7 | Network, settlement instance, proof configuration, schedule, batch, replay, range publication and history checkpoint |
| 8–17 | Parent consensus and execution anchors followed by its Outbox checkpoint |
| 18–27 | Post-state anchor, with Outbox presence, identity, root and count in 24–27 |
| 28–31 | Range, DA and signature key commitments followed by the network configuration hash |

The L1 prefix is 896 bytes. The adapter reads the proof configuration from bytes 64 through 95 and appends 128 bytes. Equality of the resulting 1,024 bytes and the guest journal is equivalent to equality of all typed fields. The aggregation program key is a separate argument to `verifyProof`. The 384-byte Accepted record keeps the batch commitment, proof configuration and post-state. The shared `Lib.Bridge.compose` theorem preserves this record together with its network and settlement instance.

* **Metis to Ethereum** uses `L1Settlement.acceptRange`, `L1BridgeDispatcher._authenticate` and `OutboxStorage.verifyAccepted`. The exact-count case requires a 64-byte opening and the committed root. A smaller count requires a completed epoch and a separate storage opening at the committed execution state. That historical root can differ from the checkpoint root.
* **Ethereum to Metis** uses `L2BridgeDispatcher._state` and `OutboxStorage.verifyApplied`. The supplied origin and Ethereum network must select the L1 state against which the hub storage opening is verified.

The relevant source locations are [the guest output](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/aggregation/src/lib.rs#L551-L586), [the adapter](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/contracts/metis-verifier/src/MetisZirenVerifier.sol#L106-L127), [the settlement write](https://github.com/metisl2/metis/blob/3a67f1470f8d76902b03a809a5cacabb3b6d36b9/contracts/contracts/l1/L1Settlement.sol#L401-L470) and [the two Outbox checks](https://github.com/metisl2/metis/blob/3a67f1470f8d76902b03a809a5cacabb3b6d36b9/contracts/contracts/shared/proofs/OutboxStorage.sol#L75-L135).

## Premises

`SoundFor` requires a successful verifier call under the approved aggregation key to have a corresponding issued journal. Correct deployment, route selection and contract upgrades, the static-call result, subproof verification, DA completeness, history authentication and cryptographic commitments remain external. The projection retains the endpoint write and Outbox continuity from an already successful transaction. It assumes a consistent record read, a trusted origin, canonical evidence and valid deployment and storage proofs. Consensus finality, bridge message membership, ERC20 execution and balance changes need separate arguments. The FreshERC20Bridge file is checked for source correspondence only.

## Reproduction

Run `make check-metis-bridge` from the repository root. The target builds the claims, regenerates the layout in memory, checks the two independent upstream `accepted-range.json` fixtures against their calldata and public words, and rejects 14 extraction mutations. Both fixtures use one batch and absent Outboxes. They provide consistency examples only. The Lean statements quantify over arbitrary typed checkpoints.

The dedicated checker requires an exact `#print axioms` report for all 21 named theorems. It permits only `propext`, `Classical.choice` and `Quot.sound`. The source cache is `.work/sources/<commit>.tgz`. To refresh the generated module after a reviewed change, run `python3 -m Projects.ZirenMetis.Bridge.layout` and inspect the resulting diff.
