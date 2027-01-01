# Metis transition adapter

This adapter runs the existing [settlement model](../Settlement/Model.lean)
on both standard ERC20 fixtures. The scope is one successful send of 30
units, a prepared route, strict and non-strict execution, recipient
cancellation, and refunds with an opening immediately available after
cancellation. External payments are assumed successful when applicable.

[Emit.lean](Emit.lean) obtains four reachable histories by replaying the
empty suffix, strict delivery, cancellation and cancellation followed by
refund. Every state and action pair executes on the actual bridge model.
The exporter checks distinctness, closure under all four actions and full
state restoration after rejection. Both directions must give exactly the
same projected table. The resulting 16 rows cover this finite profile.

The default `make check-metis-transitions` checks the generated table
against [rules.json](rules.json) and replays every cell in Lean. With
the pinned TLC jar available through `TLA2TOOLS`, run
`make check-metis-transitions-native` for the baseline, injected
counterexample, control and native replays. The report is written to
`.work/transition-metis/report.json`. The following commands can also
run individual stages.

```sh
lake build +Composition.Metis.Settlement.Model
P=Composition/Metis/Transitions
lake env python3 "$P/adapter.py" export .work/metis-rules.json
lake env python3 "$P/adapter.py" replay .work/metis-rules.json TRACE.json --native
lake env python3 "$P/test_adapter.py" --native
```

The indexed trace selects actions by their order in the exported rules.
Replay verifies that the table still matches the executor. It then runs
the complete action list through the Lean model. With `--native` the
[adapter](adapter.py) passes only the action bytes and the direction to
two tests based on the [pinned Foundry fixture](../Settlement/Settlement.t.sol).
It compares the observed success flag, debit, destination result, escrow,
supply, recipient balances and outstanding amount with the trace.
The last JSON line reports the first zero-based divergence in each
executor. A null value indicates agreement. Invalid indices, missing
evidence and setup failures raise errors.

The injected case flips the result of the refund from the cancelled
state. Reaching that state requires a preceding cancellation. The
shortest example has action indices 2 and 3, with divergence at step 1.
The regression also exercises a failed repeat refund, a successful skip,
an incorrect target state and a one-sided native supply discrepancy.
The fixture uses synthetic anchors. This is a bounded conformance check
for the specified profile.
