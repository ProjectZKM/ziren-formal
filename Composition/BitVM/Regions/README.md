# Gateway regions

A region is a path through one [extracted program](../Machine/Extraction.lean).
It records the tests evaluated by each operation, the commit decision and the
ordered writes visible after the call. The partition covers the eight
non-settling entries in the [Gateway projection](../Machine/Domain.lean).

| Entry | Paths | Reachable witnesses | Excluded |
| --- | ---: | ---: | ---: |
| `postPeginRequest` | 2 | 2 | 0 |
| `answerPeginRequest` | 2 | 2 | 0 |
| `postPeginData` | 4 | 4 | 0 |
| `postGraphData` | 3 | 3 | 0 |
| `initWithdraw` | 9 | 8 | 1 |
| `committeeCancelWithdraw` | 2 | 2 | 0 |
| `proceedWithdraw` | 6 | 4 | 2 |
| `unlockOperatorStake` | 1 | 1 | 0 |
| **Total** | **29** | **26** | **3** |

## Semantics

In [the report](regions.json), each row of `tests` corresponds to the
operation at the same position in `ops`. A simple guard contributes one
Boolean. For `withdrawIn`, comparison stops at the first matching status.
For `graphBound`, the first test asks whether the posted identifier is
nonzero. Only a nonzero identifier is compared with the selected owner.
A write contributes an empty row. A failed guard ends the trace and
discards all writes. A successful program may itself have no visible writes.

[Proofs.lean](Proofs.lean) establishes the following results.

- `partition`, `exclusive` and `no_duplicates` give a unique region for
  every input, including states outside the reachable set.
- `commits` equates the commit bit with `Machine.allowed`. The theorem
  `outcome` equates `Machine.exec` with executing the committed write
  sequence via `Machine.after` and proves rollback on rejection.
  A shared region fixes the symbolic effects. Their concrete values
  can depend on the supplied state and arguments.
- `reachable_bound` proves that an initialized or canceled withdrawal
  retains a nonzero posted peg-in identifier equal to its recorded
  identifier. The induction covers every `Machine.Step`, including both
  Takes and disputes. Consequently `reachable_region` rules out a missing
  graph after cancellation in `initWithdraw` and both a missing graph and
  a mismatched withdrawal identifier in `proceedWithdraw`.

## Witnesses and limits

[Samples.lean](Samples.lean) starts at `Machine.initial` and explores
successful prefixes of at most eight calls in breadth-first order. It
uses one graph, instances 1 and 2, and 24 argument tuples per entry.
Deduplication keeps 51 distinct storage projections. It omits the log
from the search key. Every returned history is replayed from the initial
state without that pruning.

Each `history` lists calls in chronological order. The terminal call
uses `input` and the enclosing entry. Arguments are
`[instance, posted peg-in id, posted kickoff id, raw transaction id]`.
The symbolic world reads the raw identifier from the first input byte,
associates identifier 2 with instance 2 and the others with instance 1,
and accepts identifiers 1 and 2. The snapshots show the two peg-ins as
status and identifier pairs, the posted pair, the withdrawal status,
identifier and instance, and the length of the event log.

A `witness` certifies existence in this world. An `infeasible` path
requires a proof of exclusion from all reachable states. A search miss
without such a proof is `unknown`. The depth-zero control leaves 18
paths unknown, all witnessed by the deeper search. The partition and
exclusion proofs are independent of the depth and sample world.

The abstraction inherits the [machine limits](../README.md#call-sequences).
Its traces describe the ordered projected guards. They do not certify
calldata, EVM execution, cryptographic digests, SPV acceptance or real
Bitcoin histories. The three settling entries participate in reachability
but have no independent region catalogs here.

## Reproduction

Run `make check-gateway-regions` from the repository root. This isolated
target consumes the checked-in Lean projection. The full
`make check-settlement` also checks its correspondence to the pinned
Solidity AST before checking the regions.

[check.py](check.py) regenerates the catalog, checks both search depths
and asks the Lean kernel to check each representative or exclusion.
It also checks that flipping only the commit bit invalidates each of
the 26 witnesses. The 73 axiom reports cover 18 shared results, 29
certificates and 26 controls. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. To refresh the reviewed data after building
the modules, run `lake env python3 Composition/BitVM/Regions/check.py --write`.
