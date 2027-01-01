# Comparing ordinary Gateway calls

[compare.py](compare.py) compares the eight ordinary entry programs in
[Machine/Extraction.lean](../Machine/Extraction.lean) at two local Git commits.
The unit of comparison is a single call with a fixed initial state, arguments
and external responses. The report gives the inputs for each changed observation
and groups them by business condition.

## Reproduction

Run from the repository root with Git, Python 3.11+ and the pinned Lean toolchain.

```sh
lake build +Composition.BitVM.Machine.Proofs
D=Composition/BitVM/SemanticDiff
lake env python3 "$D/compare.py" 06e3059 4dd18fa --json /tmp/gateway.json
lake env python3 "$D/compare.py" 06e3059 4dd18fa \
  --case committeeCancelWithdraw/otherInstance/locked/initialized
lake env python3 "$D/check.py"
```

Both example commits contain the same extracted equations. The full comparison
reports 4,032 unchanged calls. The single call refunds instance 2 on graph 7 in
both versions. Supply other commits to review a proposed program change.

The command exits with 0 for agreement on the selected cases, 1 for a difference
and 2 for invalid inputs or a failed comparison. Each group includes a command
with full commit IDs. The case key orders the entry, fixture, peg-in status and
withdrawal status. Single-case mode prints both outcomes even for agreement.
The JSON report includes the program and matrix digests and the exact changed
observations. Each group describes the Cartesian product of its listed conditions.

## Model and inputs

The tool reads both Git blobs without changing the checkout. It accepts the
generated list equations for all eight entries and places each declaration
unchanged in a separate Lean namespace. It requires the same toolchain pin and
the same definitions of the machine, raw transaction, packing and graph data as
the checkout. [The matrix](Matrix.lean) passes both lists of operations to
[`Machine.allowed` and `Machine.after`](../Machine/Proofs.lean) in one Lean process.
`Machine.exec_iff` relates this evaluator to the projected execution relation.
A rejected call retains its initial state.

Each entry runs over all seven peg-in and six withdrawal statuses, crossed with
twelve fixtures. Instance 1 has peg-in ID 11. Instance 2 is locked with ID 33.
The call names instance 1 and graph 7. In the matching fixture the withdrawal
belongs to instance 1, all peg-in IDs are 11, the owner parser returns 1 and the
inclusion predicate holds. The digest reads a tag from the raw transaction.
The tag and posted kickoff ID both equal 22. The graph supplied to a post uses
distinct payloads to expose writes.

| Fixture | Change from matching |
|---|---|
| `unverified` | The inclusion predicate is false. |
| `unknownOwner`, `otherOwner` | Parsing returns no owner or instance 2. |
| `otherKickoff` | The digest tag is 23. |
| `otherInstance` | The withdrawal names instance 2. |
| `unposted` | The stored graph peg-in ID is zero. |
| `unpostedOtherInstance` | The stored ID is zero and the withdrawal names instance 2. |
| `unpostedWrongData` | The stored ID is zero and the supplied ID is 44. |
| `otherGraphPeg`, `otherWithdrawalPeg` | Only the named record has peg-in ID 44. |
| `otherGraphAndWithdrawalPeg` | Both records have peg-in ID 44. |

Observations include success, both instance records, the withdrawal, seven
graph fields, both transaction ID arrays and the ordered event log. Event order,
multiplicity and recipients are observable. Graph 7 and the two instances cover
all locations these programs can write under these inputs.

## Regression checks and limits

[check.py](check.py) constructs a temporary local Git history. Moving the burn
before the inclusion check preserves all observations, including rollback on
failure. A second revision combines four independent program edits.

| Edit | Changed cases |
|---|---:|
| Change cancellation from Initialized to Processing | 168 |
| Omit the posted graph write | 84 |
| Emit one mint instead of two | 54 |
| Omit the peg-in lock at withdrawal initialization | 14 |

The test checks all 320 differences, expands the reported groups back to their
case keys and replays one example. It rejects changes to the evaluator context
and unsupported program syntax. It runs under `make check-settlement`.

This finite comparison can include unreachable states. Agreement leaves other
inputs and sequences open. It covers the stored projection of ordinary calls.
Take1, Take2, disputes, actual token balances, unprojected guards and execution
of the deployed contracts are outside its scope. For example, an empty projected
`unlockOperatorStake` program has no effect here. The tool trusts each committed
projection. Use [the extraction checks](../README.md#reproduction) separately to
establish its correspondence with the pinned source.
