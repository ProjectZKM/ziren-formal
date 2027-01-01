# Mainnet observations for the legacy Metis bridge

[Three public transactions](evidence/) provide bounded evidence about
the older standard bridge. The current ERC20 protocol verdict is
**Unknown**. At the two sampled Metis blocks, `eth_getCode` for
`0x4200000000000000000000000000000000002000` returned `0x`. This says
nothing about other blocks, other addresses or present deployment.

## Observed principal

| Operation | Network and block | Transaction | Token base units |
| --- | --- | --- | ---: |
| LINK lock | Ethereum 26754660 | [0x9fa01425…](https://etherscan.io/tx/0x9fa014254694c87f34777183bfaec558410a3b5665a535f4fda77533c33b44bd) | 296317761233803264 |
| LINK mint | Metis 23719758 | [0xf916ccdf…](https://andromeda-explorer.metis.io/tx/0xf916ccdfb4ebe8b51857f30da0db0a44d953f4b649cc36e042c76054d1c27300) | 296317761233803264 |
| USDT burn | Metis 23716896 | [0x750e9f88…](https://andromeda-explorer.metis.io/tx/0x750e9f887357f80e124a2f92768f0f7f609a87dce5c0cedcaaa40596e6e3fabd) | 3098420557 |

The [Lean checker](Legacy.lean) reads the amount and beneficiary from
calldata. It reconstructs the selectors, ABI words, dynamic offsets and
padding, the bridge events, ERC20 transfers and nested messages. The
LINK queue record includes the exact L2 relay bytes. Its origin, nonce
and timestamp agree with the L2 transaction. The L2 `l1BlockNumber`
agrees with the Ethereum block number. The corresponding block hash
comes from the Ethereum receipt and block query. The relay event topic
is pinned as observed. Its Keccak derivation is outside Lean.

All balance reads use block-end states at heights h − 1 and h. The
Ethereum payer started with zero LINK. An earlier transaction at index
124 transferred 297209389402009305 units to that account. The lock at
index 126 left 891628168206041. [Both movements](evidence/lock.json)
are required for reconciliation. The independent measurements were

| LINK book | Before | After |
| --- | ---: | ---: |
| Ethereum LINK balance of the bridge | 114481348074015142196 | 114777665835248945460 |
| Ethereum bridge `deposits(LINK,1088,l2LINK)` | 114479938074015142196 | 114776255835248945460 |
| Metis LINK supply | 114479938074015142196 | 114776255835248945460 |
| Metis recipient balance | 0 | 296317761233803264 |

Actual custody exceeded the recorded balance by 1410000000000000 at
both endpoints. Its origin is unresolved. The paired samples do not
establish global solvency, synchronized finality or full historical
coverage. For USDT, the sender balance fell from 3098420557 to zero
and supply fell from 1296946514058 to 1293848093501. The burn and
outbound request are observed. Ethereum payment remains **Unknown**.
Native value and gas are outside these ERC20 equations.

## Historical deployment checks

The [captures](capture.py) include hashes of the runtime bytes at all
receipt emitters, bridge storage and the two blocks bounding each
balance interval. The following SHA-256 digests include Solidity CBOR.

| Chain | Address | Contract | SHA-256 |
| --- | --- | --- | --- |
| 1 | `0x3980c9ed79d2c191a89e02fa3529c60ed6e9c04b` | [L1ChugSplashProxy](https://sourcify.dev/server/v2/contract/1/0x3980c9ed79d2c191a89e02fa3529c60ed6e9c04b?fields=all) | `7b10142b7b93c3be7291db24cde9f80fdc7d3a8a35d4ac089cff044745edb347` |
| 1 | `0xa0cfe8af2ab5c9232714647702dbacf862ea4798` | [L1StandardBridge](https://sourcify.dev/server/v2/contract/1/0xa0cfe8af2ab5c9232714647702dbacf862ea4798?fields=all) | `8be226e8eb824e3fbd573a83498951ca8ff075cd3bf81873e5aa830e93cce461` |
| 1088 | `0x4200000000000000000000000000000000000010` | [L2StandardBridge](https://sourcify.dev/server/v2/contract/1088/0x4200000000000000000000000000000000000010?fields=all) | `ad1bd7e8cf51a3bd63f6cd735aa3556c8864698b04a2b352b200876df94dbe71` |

The ChugSplash source uses the EIP-1967 implementation and admin slots.
Both agreed with its custom `getImplementation()` and `getOwner()`
getters. The EIP-1967 beacon and old
`org.zeppelinos.proxy.implementation` slots were zero. The L2 runtime
matched L2StandardBridge directly, with all four proxy slots zero.
On both chains slot 0 agreed with `messenger()` and slot 1 with the
opposite bridge getter and address. The implementation slot and bridge
runtime agreed at both ends of each one-block interval.

Each event query covers the 50 blocks ending at the sampled height,
the public provider's range limit. No bridge log matched
`Upgraded(address)`, `Upgraded(address,address)` or
`ImplementationChanged(address,address)`. ChugSplash can change code
without these events. These bounded searches cannot establish upgrade
history or rule out intrablock changes.

The [rebuild](rebuild.py) pins all three compiler inputs by digest.
Sourcify records 13857111, 2831563 and 7418428 supply source content.
For L2 the [Metis explorer settings](https://andromeda-explorer.metis.io/api/v2/smart-contracts/0x4200000000000000000000000000000000000010)
supply `metadata.useLiteralContent = true`, required to match the final
53 bytes. With solc 0.8.9+commit.e5eed63a, London and 10000 optimizer
runs, all three compiled runtimes match the historical fingerprints.
No Git revision for the deployments is assumed. Messenger and token
runtimes are recorded without a source equivalence claim.

## Reproduction

```sh
make check-metis-mainnet
python3 Composition/Metis/Mainnet/capture.py
python3 Composition/Metis/Mainnet/rebuild.py
```

The first command runs offline after Lean setup. It verifies the three
JSON digests, rejects altered deployments, serializes the raw byte
lengths and integers to `.work/metis-mainnet/Replay.lean` and audits
seven declarations. Five concrete kernel checks, including eleven
mutations, require no axioms. The two arithmetic lemmas permit only
`propext` and `Quot.sound`. Results are in
`.work/metis-mainnet/report.json`.

The other commands are optional public comparisons. Capture queries
`eth-pokt.nodies.app` and `metis-pokt.nodies.app` for the transaction,
receipt, block headers, code, storage, logs and historical contract
reads. It checks the reduced records without rewriting them. Rebuild
downloads verified source bundles and a SHA-256 pinned Linux solc
binary. The observations depend on these RPC providers and the
reduction to the recorded fields. No authenticated state proofs or
general EVM equivalence proof are included.
