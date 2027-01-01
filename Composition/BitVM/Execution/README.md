# Executable BitVM calls

[Model.lean](Model.lean) pairs the extracted Gateway state with the StakeManagement storage and an abstract token. A command selects one entry, its arguments and any external inputs. The environment supplies the Gateway interpretation, contract address and token semantics. Identifiers are natural numbers. A transaction executes its ordered calls atomically. Failure restores both states, including the token state and Gateway event log. The caller supplies the sequence and assumes that subcall failures propagate. This model does not infer nested calls from EVM bytecode.

[Proofs.lean](Proofs.lean) relates the ordinary Gateway branch to `Machine.exec` in both directions and the stake branch to `Code.after`. The settlement projection checks withdrawal status and an external Boolean. Its simulation theorem additionally requires a witness of the matching Take1, Take2 or dispute success predicate at the intermediate state. For supported transactions starting in a reachable Gateway state with sound stake storage, the history theorem preserves the Gateway invariants and the lock and uint256 bounds. It does not establish token solvency, ledger validity or authorization.

## Reproduction

Run `make check-settlement` with the [pinned contract tools](../../../Projects/BitVML2Contracts/README.md). This audits the seven execution theorems alongside the existing claims, checks mixed-call commit and rollback and compares three observations per cell (success, withdrawal status and peg-in status).

The original [Gateway table](../../../tests/GatewayTable.lean) and the [executor](../../../tests/ExecutionTable.lean) compute 11 × 6 × 7 cells separately. The checker requires byte equality and sends the result to the existing Foundry matrix against the pinned proxies. The fixture fixes graph identifiers, parsing, verification and unrelated guards to their successful cases. It uses the dispute kind `disprove`. These synthetic status pairs need not be reachable. No production trace or deployment is assumed.
