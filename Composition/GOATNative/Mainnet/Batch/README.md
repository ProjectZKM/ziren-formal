# Native bridge withdrawal reconciliation

This fixed sample spans GOAT chain 2345, blocks 14,127,939 through 18,027,938 inclusive.
The scan restricts both event topics to the native bridge at
`0xbc10000000000000000000000000000000000003`. The two topics cover withdrawal
requests and recorded payments. There are 122 distinct requests (4909–5030),
120 matching payment events and 113 distinct confirmed Bitcoin transactions.
Requests 4990 and 4991 have no matching payment in this window.
Their combined 1,540,000,000,000,000 wei stays outside the settled sample.
The later disposition of these requests is unknown.

## Observations

| Matched amounts | Value |
|---|---:|
| Gross requested, wei | 7,491,242,867,617,162,318 |
| Delivered, satoshis | 748,343,985 |
| Miner fees, satoshis | 31,137 |
| Observed treasury credits, wei | 7,491,647,617,162,318 |
| Request gas, wei, accounted separately | 7,821,764,139,938 |

Retain all 18 decimals because nine gross values contain fractions of a
satoshi. The bridge rounds its principal down to whole satoshis after tax.
In this sample the gross amount equals the treasury credit plus delivered
value and miner fees converted at 10,000,000,000 wei per satoshi.

## Reproduction

From the repository root, with Lean on the path, run

```sh
g=Composition/GOATNative
b=$g/Mainnet/Batch
out=$(mktemp -d)
mkdir -p "$out/$g"
lean -o "$out/$g/Receipt.olean" "$g/Receipt.lean"
LEAN_PATH="$out" python3 "$b/reconcile.py"
python3 "$b/test_batch.py"
```

To compare with the public sources again, run
`python3 Composition/GOATNative/Mainnet/Batch/collect.py --compare`.
An optional `--cache DIRECTORY` retains replies for retries. Use an empty
directory for independent readings. Archive RPC and explorer availability
can change. The command does not replace the reviewed snapshot.

## Evidence boundary

- The collector queries 39 consecutive ranges of 100,000 blocks on
  rpc.goat.network. It joins logs to transactions, successful receipts,
  blocks, historical balances and pre-block withdrawParam results using
  explorer.goat.network. It reads per-transaction custody and treasury
  changes from the explorer state changes endpoint. A block-wide treasury
  delta also includes unrelated credits.
- Request block balances agree with the gross deposit and the payer debit
  including gas. Each request has a distinct block. Block differences are
  aggregate observations. They cannot rule out offsetting changes inside a block.
  Request 4932 has a noncanonical call layout. Its observed address and price
  agree with its event. The test binds this record independently and makes no
  general claim about decoder behavior.
- Blockstream supplies confirmed transaction inputs, outputs and fees. The
  checker binds each distinct output by transaction ID and index, matches
  its address and value, and checks the Bitcoin input sum. There are 109
  single-payment transactions and four shared transactions containing
  11 payments. For each payment, net less delivered value defines its fee
  allocation. The allocations must sum to the observed miner fee once per
  Bitcoin transaction. All settlement deltas must also match by GOAT block.
- Lean checks the supplied numeric receipts with `decide +kernel` and
  specializes `Goat.Native.total`. The ground check uses no axioms. The
  aggregate theorem uses `propext` and `Quot.sound`. Python supplies the
  joins, identities, distinctness and fee allocation checks. Source
  completeness, explorer attribution, Bitcoin confirmation and the
  projection from public RPC responses remain external assumptions.
  This is a bounded observation of native withdrawals. BitVM protocol
  proofs, historical deployment equivalence and bridge-wide solvency
  remain separate.
