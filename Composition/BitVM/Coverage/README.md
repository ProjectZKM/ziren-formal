# Gateway guard coverage

The [projected programs](../Machine/Extraction.lean) for eight ordinary
Gateway entries contain 15 guard sites. A site is identified by the entry
and the zero-based operation index, including writes in the numbering.
Each site contributes two outcomes. A compound check such as
`graphBound` contributes one site. The three settling entries have separate
semantics and remain in the 462-cell comparison.

The [Lean test](../../../tests/GatewayCoverage.lean) executes `Op.allow`
and `Op.apply` in source order and stops at the first rejection. It checks
success against `Machine.allowed` and compares the bytes for all
8 × 6 × 7 ordinary cells with the corresponding prefix of
[GatewayTable.lean](../../../tests/GatewayTable.lean). These cells vary
withdrawal and peg-in statuses independently, including combinations
outside normal call histories.

| Sample | Guard passes | First failures | Distinct outcomes |
| --- | ---: | ---: | ---: |
| 336 status cells | 167 | 218 | 22 / 30 |
| Eight additional calls | 12 | 8 | 8 new rejections |
| Combined | 179 | 226 | 30 / 30 |

The [per-site report](coverage.tsv) counts visits. For each added call
the trace must contain exactly the preceding successful guards and then
the designated failing guard. The call must have no committed successor.
By `Machine.exec_iff`, failure of `allowed` excludes every successful
projected output. Setup calls are excluded from the counts.

## Contract comparison

[Guards.sol](Guards.sol) uses the first Bitcoin fixture from the pinned
[client](../src/main.rs) and the existing [proxy harness](../Machine/Replay.sol).
The test runner pairs each new rejection with a Foundry test by entry and
operation index. The checks run on the compiled
[Gateway at 3fff0bc2](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/Gateway.sol).

| Entry | Op | Projected guard | Condition in the fixture | Expected error |
| --- | ---: | --- | --- | --- |
| `postPeginData` | 1 | `instanceParsed` | A different instance is pending | `InstanceMismatch` |
| `postPeginData` | 2 | `verified` | The header is absent | `InvalidHeader` |
| `postGraphData` | 0 | `graphUnposted` | The graph is already posted | `GraphAlreadyPosted` |
| `postGraphData` | 1 | `graphOnPegin` | The signed graph references a different transaction | `GraphPeginTxidMismatch` |
| `initWithdraw` | 2 | `graphBound.pegin` | The requested graph is unposted | `GraphPeginTxidMismatch` |
| `proceedWithdraw` | 1 | `graphBound.withdrawal` | The initialized withdrawal has a synthetic zero reference | `GraphPeginTxidMismatch` |
| `proceedWithdraw` | 2 | `txidIs.kickoffTxid` | The supplied transaction is Take1 | `TxidMismatch` |
| `proceedWithdraw` | 3 | `verified` | The supplied height has no recorded header | `InvalidHeader` |

Seven pre-states carry a Lean `Reachable` witness constructed from
`initial` by successful entries in the same `World`. Their Foundry setups
use ordinary calls. For `proceedWithdraw[1]` both tests explicitly change
one withdrawal reference after initialization. Foundry uses the location
reported by the compiler storage layout. This synthetic state carries no
reachability claim.

Each Foundry test requires a revert with the expected error selector. It
compares the selected peg-in, graph list, graph and withdrawal, token supply,
and Gateway and operator balances before and after the call. These are
observations of rollback on the fixture. Lean alone computes the full
projected guard trace and checks each preceding result. The contract tests
observe the error at the boundary. The light client is a test double and
`World.accepted` abstracts inclusion. The counts cover the projected guard
outcomes. Solidity branches outside the projection, individual disjuncts,
SPV soundness and exhaustive path coverage remain outside this result.

## Reproduction

Use the [settlement prerequisites](../README.md#reproduction). From the repository root run

```sh
lake build +Claims.Gateway
lake env python3 Composition/BitVM/check.py
```

The runner checks the original 17 machine tests, the unchanged status
table, the checked-in report and the eight additional tests. To inspect
the Lean counts alone, run `lake env lean --run tests/GatewayCoverage.lean`.
The first line contains the ordinary table bytes in hexadecimal. The
remaining lines form the report.
