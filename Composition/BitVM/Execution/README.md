# Executable BitVM calls

[Model.lean](Model.lean) pairs the extracted Gateway state with the StakeManagement storage and an abstract token. A command selects one entry, its arguments and any external inputs. The environment supplies the Gateway interpretation, contract address and token semantics. Identifiers are natural numbers. A transaction executes its ordered calls atomically. Failure restores both states, including the token state and Gateway event log. The caller supplies the sequence and assumes that subcall failures propagate. This model does not infer nested calls from EVM bytecode.

[Proofs.lean](Proofs.lean) relates the ordinary Gateway branch to `Machine.exec` in both directions and the stake branch to `Code.after`. The settlement projection checks withdrawal status and an external Boolean. Its simulation theorem additionally requires a witness of the matching Take1, Take2 or dispute success predicate at the intermediate state. For supported transactions starting in a reachable Gateway state with sound stake storage, the history theorem preserves the Gateway invariants and the lock and uint256 bounds. It does not establish token solvency, ledger validity or authorization.

## Execution interface

[Lib.Execution](../../../Lib/Execution.lean) imports only
[Lib.Transaction](../../../Lib/Transaction.lean), which supplies atomic
commit and rollback over [Lib.StateMachine](../../../Lib/StateMachine.lean).
The model fixes the meaning of a command. A separate view determines the
transaction boundaries and the observation format.

| Interface | Semantics |
| --- | --- |
| `Model S C` | `commit : S → C → Option S` is one partial update. |
| `Model.run` | A list of commands forms one transaction. All commands must succeed to commit. Failure restores the full input state. The empty transaction succeeds. |
| `View S C I O` | `calls` maps an input to a transaction. `read` maps that input and its result to one observation. |
| `Model.trace` | Each input contributes exactly one observation. Later inputs see the previous committed or restored state. The return value contains all observations and the final state. |
| `Model.Observed` | A recorded pair of input and observation is valid when the next state agrees with `Transaction.Atomic` and the observation agrees with the view. |

`batch_iff` characterizes a successful transaction by a run of successful
commands. `trace_sound` and `trace_complete` relate execution and labelled
runs in both directions. `trace_length` excludes dropped observations.
`observed_invariant` lifts invariants of successful commands through atomic
rollback and recorded traces. `Supported` and `preserves` also cover
commands with external premises at their intermediate states. An
observation may omit state, so matching observations alone does not
determine an arbitrary initial state or establish external premises.

[Adapters.lean](Adapters.lean) instantiates the interface twice.
`gatewayModel` accepts an ordinary call exactly when `Machine.exec` holds
for its successor. `stakeModel` agrees with `Entry.succeeds` and
`Code.after` for every call, including token state after rejection.
The adapter proofs preserve Gateway reachability and stake storage
soundness along observed traces. The product dispatches through these
adapters and keeps its own conditional settlement branch. Its
`observationView` uses the existing `Observation` type. The differential
generators use separate views over the same product, retaining their
original wire formats.

## Reproduction

Run `make check-settlement` with the [pinned contract tools](../../../Projects/BitVML2Contracts/README.md). This audits eight generic theorems, four adapter theorems and eight product
theorems alongside the settlement claims. The [framework tests](../../../tests/ExecutionFramework.lean)
exercise an independent debit model, both adapters and the product,
including failed prefixes and subsequent calls. The matrix compares
success, withdrawal status and peg-in status per cell.

For the framework checks alone run

```sh
lake build +Composition.BitVM.Execution.Proofs +Composition.BitVM.Execution.Fixture
lake env lean tests/ExecutionFramework.lean
```

The original [Gateway table](../../../tests/GatewayTable.lean) and the [executor](../../../tests/ExecutionTable.lean) compute 11 × 6 × 7 cells separately. The checker requires byte equality and sends the result to the existing Foundry matrix against the pinned proxies. The fixture fixes graph identifiers, parsing, verification and unrelated guards to their successful cases. It uses the dispute kind `disprove`. These synthetic status pairs need not be reachable. No production trace or deployment is assumed.

## Generated differential tests

`make check-settlement` also runs [Generate.lean](Generate.lean). For the raw deterministic vectors use

```sh
lake build +Composition.BitVM.Execution.Generate
lake env lean --run tests/Generate.lean
```

Each line is one path from deployment. Each row contains the input followed by the expected observations after that call. A rejection is a separate transaction and the next call sees the restored state. The first seven paths use Gateway action IDs from `Action.input`, then success and the two status bytes in matrix order. They cover graph reuse, cancellation, reinitialization, both Take paths and a dispute. The EVM harness fixes committee credentials, external proofs, operator stake and response time. Only Gateway status is compared on these paths.

The remaining 166 paths use operation ID, sender role (3 Gateway, 4 operator, 5 other), amount, success, stake, lock, custody, operator wallet and Gateway wallet. One lifecycle and 165 boundary paths exercise 11 operation and role pairs at 15 amounts. A deposit of 100 and a lock of 60 leave a wallet of 20 and free stake of 40. The harness grants unlimited allowance and uses an exact token. Only the amount requires a full uint256 in the wire encoding. Balances are bounded by the initial supply of 120.

[Traces.sol](Traces.sol) runs the pinned proxies without writing their storage. The runner checks the case grid, exact test names and every intermediate result. A failure reports the suite, zero-based path, first failing step and complete input. Rerun the deterministic suite with the same source pins. These are bounded tests of selected observations.
