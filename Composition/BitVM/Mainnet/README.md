# GOAT mainnet observations

**BitVM Gateway and StakeManagement remain Unknown.** The
[official address list](https://docs.goat.network/docs/build/contracts) identifies
the native Bridge. No authenticated BitVM proxy address was available for
this sample. The [upstream deployment script](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/script/deploy/DeployGateway.sol)
takes environment-specific addresses and deploys a transparent proxy.

## Scope

The [snapshot](snapshot.json) covers GOAT chain 2345, blocks 17,908,009 through
[18,022,496](https://explorer.goat.network/block/18022496), inclusive. A single
`eth_getLogs` request without an address filter used the union of the ten
Gateway and seven StakeManagement event signatures in [templates.json](templates.json).
The shared initialization event was excluded. The response contained no matches.
The same range returned the two expected events for native withdrawal 5030.
These observations depend on RPC indexing and range support. They establish
neither an absence of deployments nor the identities of any future emitters.

The pinned [build](build.py) uses solc 0.8.28 via IR, optimizer 100 runs and
the repository's Prague profile. Byte lengths include compiler metadata.

| Artifact | Runtime bytes | Unbound inputs |
| --- | ---: | --- |
| GatewayUpgradeable | 23,587 | MerkleProof address at offsets 18,693 and 19,094 |
| StakeManagement | 5,080 | No compiler substitutions |
| UpgradeableProxy | 903 | Admin immutable at offsets 71 and 128 |
| MerkleProof | 866 | No compiler substitutions |

The template hash zeros only compiler-reported ranges. A deployment comparison
requires provenance for the proxy, its implementation and admin, upgrade
order at the transaction index, the deployed library and corresponding
linked runtime. Storage configuration, Bitcoin graph identity, committee
and SPV evidence, finality, and independent token and stake balance changes
are also open. The [principal proofs](../Principal/README.md) apply under
their own premises. A local chain with ID 2345 supplies no deployment evidence.

## Native Bridge control

[Withdrawal 5030](../NativeBridge/README.md) targets
`0xbc10000000000000000000000000000000000003`. The new sample reads code
at block 18,022,496. Its 7,484 bytes have the same SHA-256 as the earlier
archived observations at the request and payment. Both EIP-1967 implementation
and beacon slots are zero at the new height. Historical balances, parameters
and runtime hashes at the two transaction heights come from the pinned archive.
The public RPC lacked historical state for those two blocks during this check.

The independent capture reads both transactions, block transaction lists,
gas usage, receipts and logs. It compares the foundation credit and token
units with the archived balance changes. The Bitcoin
[previous output 1](https://blockstream.info/tx/8faf2431ed5efb612924e9146105de23bcd9bcb2c2a81b48dffcb7284d08c05c)
has 27,046,954 sats. The [spending transaction](https://blockstream.info/tx/a14e79640eab935c1c2dd8c2ea186ddedba1d30a158c53012649917570816609)
pays 51,643 sats to the requested address and 26,995,006 sats to a second
output, leaving a 305 sat miner fee. Charging the entire fee to this withdrawal
gives 52,000 sats = 51,643 paid + 305 miner fee + 52 foundation tax. The
request also cost 17,055,098,302 wei in gas. Ownership of the second output,
Bitcoin inclusion and chain finality remain assumptions. The receipt match
does not establish BitVM principal, operator rewards or collateral flows.

## Reproduction

Run the offline checks from the repository root. A zero exit verifies the
sample and its scope guards. The BitVM result remains `Unknown`.

```sh
python3 Composition/BitVM/Mainnet/review.py
python3 Composition/BitVM/Mainnet/test_mainnet.py
make check-goat-mainnet
```

Rebuild with the [pinned Foundry tools](../../../Projects/BitVML2Contracts/README.md).
The existing source manager fetches missing digest-pinned dependencies.

```sh
python3 Composition/BitVM/Mainnet/build.py
```

Optional read-only recapture uses `https://rpc.goat.network` and
`https://blockstream.info/api`. The output file must be new. A missing
archive or RPC error stops capture. The reviewed evidence stays unchanged.

```sh
mkdir -p .work
python3 Composition/BitVM/Mainnet/capture.py --online .work/goat-fresh.json
python3 Composition/BitVM/Mainnet/review.py .work/goat-fresh.json
```
