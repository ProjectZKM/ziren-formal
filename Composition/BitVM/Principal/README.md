# GOAT principal accounting

This check covers one peg-in, one posted graph and repeated initialization
attempts on that graph. Each record describes an observed effect in satoshis.
A deployment, committee, confirmed ledger and authorized graph binding must
be supplied by the observer. The local test uses the pinned synthetic graph.

## Asset flows

The [Gateway](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/Gateway.sol)
uses the parsed depositor and amount in `postPeginData` (lines 358–393).
For principal *P*, the initialized policy charges
`F = 5000 + floor(50 P / 10000)` and pays the operator
`R = 3000 + floor(30 P / 10000)` on successful completion (lines 76–81,
187–189 and 213–243). The model admits only `50 P < 2^64` and `F < P`.
The fixture token has 18 decimals. The adapter requires exact conversion
at 10¹⁰ token units per satoshi, as in lines 706–712.

| Effect | Authorized party and amount |
| --- | --- |
| Deposit | Output zero of the authorized peg-in places P in Bitcoin custody |
| Issue | The parsed depositor receives P − F pegBTC and the Gateway receives F |
| Initialize | The operator transfers P pegBTC into escrow |
| Cancel | That attempt returns P to the operator and permits reinitialization |
| Proceed | That attempt burns P from escrow |
| Take | Output zero pays the operator script, retiring P of BTC liability |
| Finish | The Gateway transfers R pegBTC from fees to the operator |

The two Take constructors direct BTC to the **operator**.
[Take1](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/take1.rs#L85-L106)
and [Take2](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/take2.rs#L80-L100)
combine the peg-in with additional inputs. Output zero must equal
`P + other inputs − miner fee − anchor`, with the additional inputs covering
both deductions. A Bitcoin payment to an end user would require its own
independent recipient, amount and finality evidence. The reward is a
separate L2 transfer. StakeManagement holds separate collateral.

## Proof obligations

[Model.lean](Model.lean) assigns a fresh attempt ordinal at each successful
initialization. [Proofs.lean](Proofs.lean) shows that every matched effect
has the authorized identity, ordinal, account, amount and fee at its actual
position. A refunded ordinal strictly precedes any released ordinal in the
same history. Each prefix reconciles its cumulative movements to a canonical
account, including prefixes between the BTC and pegBTC effects.

- BTC in custody equals issuance due plus outstanding pegBTC plus BTC payment due.
- Cumulative escrow equals refunds plus burns plus currently locked pegBTC.
- Charged fees equal rewards plus retained fees.
- The single principal bounds issuance, release, burn and active escrow.
  Cumulative escrow can exceed that principal after a cancellation.

[Gateway.lean](Gateway.lean) transports the existing reachable-state event
bounds to fixed units. Its `confirmed` theorem uses [Bridge.consumes](../Bridge.lean)
to bind a projected reward to the unique confirmed spend of peg-in output
zero. This requires a reachable state, correspondence of the projected log,
peg-in and Take identities, a finalized single-spend view and graph coverage.
The transaction decoder must independently authenticate the output fields.
[The public claims](../../../Claims/GoatPrincipal.lean) concern records
accepted under this accounting policy. They provide safety for accepted
prefixes. Arbitrary Gateway traces need not realize the assumed ordering.
An unsettled burn retains a liability. Disputes, losses, alternative fee
policies, additional graphs and liveness are outside this profile.

## Independent observations

Run `make check-goat-principal` with the existing BitVM Rust and Foundry
prerequisites. The target audits 21 Lean declarations, permits only
`propext`, `Classical.choice` and `Quot.sound`, and writes
`.work/goat-principal.json`. The script also accepts `--revision` for an
archived checkout. The report carries the source pins, axiom lists,
per-call prefix indices, balances, Bitcoin amounts and control verdicts.

[Observe.sol](Observe.sol) runs 13 calls each on two fresh proxy deployments
on local chain 2345. The profile includes reverts, cancellation, retry,
burn and either Take. It records Gateway statuses, storage identities,
beneficiary, Gateway and operator pegBTC balances, total supply and stake.
[observe.py](observe.py) reads actual deltas and checks the pinned graph
and transaction bytes. The model receives independently normalized movements.
The check compares every status and projected event log with the executable
Gateway, translating the single instance and graph to fixture identifiers
zero. A shifted cancellation boundary must diverge. Every rejected call
must leave all measured state unchanged.

[The fixture](fixture.json) fixes the principals and scripts for the first
upstream graph, including the 600 sat relay fee and 240 sat anchor. Take1's
additional inputs are the first four kickoff outputs. The fixture lacks
the raw D and F parents for Take2. Its 1,200 and 870 sat values come from
[the connector rules](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/base.rs#L77-L95)
and remain explicit test assumptions. The guardian input comes from kickoff
output three. The two operator outputs are 1,096,660 and 1,001,560 sats.
Both carry 1,000,000 sats of principal. The user mint is 990,000, fees
10,000, the operator reward 6,000 and retained fees 4,000.

There are nine checked account prefixes per route, including the empty
prefix. Each route has 24 controls covering quantities, identities, fees,
beneficiaries, attempt reuse, duplicate reward and missing evidence.
[The executable adapter](../../../tests/GoatPrincipal.lean) reads JSON lines
with `terms`, `moves`, `output` and `evidence`. It emits two fixture status
tables followed by one verdict per line. `evidence` asserts completeness,
authentication and finality for that prefix. Absent evidence or missing
release output returns `Unknown`. A conflicting movement returns `Mismatch`.
This fixture assumes finality and uses recorded headers. It cannot certify
a production ledger or prove the truth of an external evidence flag.
