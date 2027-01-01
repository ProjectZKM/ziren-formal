# GOAT Native Bridge, withdrawal 5030

This is the [native bridge](https://docs.goat.network/docs/build/contracts)
at `0xbc10000000000000000000000000000000000003` on GOAT mainnet (2345).
The project uses the fixed [account projection](mainnet.json) and a
second [receipt and Bitcoin projection](Mainnet/snapshot.json).
The [BitVM protocol](../BitVM/README.md) has separate evidence.
The registry source revision identifies the original account fixture.

## Recorded evidence

`make check-goat-mainnet` checks the [offline projection](mainnet.json).
The two blocks contain one transaction each. The request's value and receiver,
the prior withdrawal parameters, independent BTC output and transaction fee,
GOAT events and balance changes are separate observations.

| Observation | Block | Result |
|---|---:|---|
| [Withdraw](https://explorer.goat.network/tx/0xfd3060636fff3d099462d41cdf6c0c4c0d57a6a673a2979875356ffbfa8ca11c) | 17908009 | The bridge acquired 52,000 sats. The caller also paid gas. The active tax was 10 basis points. |
| [Bitcoin output 0](https://blockstream.info/tx/a14e79640eab935c1c2dd8c2ea186ddedba1d30a158c53012649917570816609) | 981876 | The requested receiver obtained 51,643 sats. Inputs less outputs equal the reported 305 sat miner fee. |
| [Paid](https://explorer.goat.network/tx/0x4a273468c48faa381568f2e93bb63c2b13dbb98e8a593804be6909503e9693a7) | 17909985 | The native bridge released 52,000 sats. The foundation received 52 sats. The little-endian transaction ID and output index agree. |

Use `eth_getTransactionByHash` and `eth_getTransactionReceipt` on
`https://rpc.goat.network` and the Blockscout `/api/v2/transactions/{hash}/state-changes`
endpoint. For the Bitcoin input values and decoded destination use
`https://blockstream.info/api/tx/{txid}`. The Lean receipt theorem assumes one
withdrawal bears the whole Bitcoin fee. It does not establish BTC inclusion,
the canonical chain, ownership of change, physical coin burning or a refund
policy. RPC authentication, event decoding and the transaction association
are external evidence. Two kernel tests include a recorded example and four
counterfactual receipts. Five additional projection mutations must fail.

## Deployment

The public RPC lacked historical state for these blocks. The archive endpoint
`https://explorer.goat.network/api/eth-rpc` returned identical `eth_getCode`
bytes at each target and predecessor. `eth_getStorageAt` returned zero for
the EIP-1967 implementation and beacon slots at both target heights. The
explorer lists no proxy implementation. The bridge's `eth_getLogs` over the
inclusive interval contains only Withdraw and Paid. This is evidence for
these endpoints and blocks, without a claim about other deployments or
upgrades before or after the interval.

Call `withdrawParam()` (`0x5c6650ac`) and `REQUEST_PER_BLOCK()` (`0x3396c809`)
at the predecessor heights. Pre- and post-block `eth_getBalance` changes agree
with the explorer. The [explorer source](https://explorer.goat.network/address/0xbc10000000000000000000000000000000000003)
is marked partially verified. Independently rebuild the 14 source units with
`python3 Composition/GOATNative/rebuild.py /path/to/solc-0.8.27`.
The script pins the Linux compiler, canonical standard JSON and runtime digests.
Settings are Cancun, optimizer 800 runs, literal content, no metadata hash.
The constructor's `RateLimiter(32, false)` values are inserted only at the
compiler's named immutable references. All 7,484 runtime bytes agree.
There is no authenticated link to an upstream Git revision or deployment transaction.

## Scope of conservation

`Goat.Native.reconcile` is an identity for one matching receipt.
`Goat.Native.total` sums that identity over a list. The list must be
complete, deduplicated and have fees allocated once to apply this to an
accounting period. The observed sample is one transaction pair, not an
audit of all outstanding bridge liabilities.

The offline checker reconciles the caller debit, bridge and foundation
balance changes, fee receipt, Bitcoin prevout and actual output. To refresh
only the native receipt evidence, run

```sh
python3 Composition/GOATNative/Mainnet/capture.py --online /tmp/native-5030.json
python3 Composition/GOATNative/Mainnet/review.py /tmp/native-5030.json
```

See the [batch reconciliation](Mainnet/Batch/README.md) for the 122-request historical window, per-transaction fees and the replay commands.
