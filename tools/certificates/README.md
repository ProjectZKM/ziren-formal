# Independent SMT certificate checks

The optional `check-smt-certificates` target checks all five normal
disagreement queries from [the solver adapters](../solvers/README.md).
cvc5 produces a proof in the Cooperating Proof Calculus (CPC). A separate
[Ethos](https://github.com/cvc5/ethos/tree/ea487f3da6424b92acd068e5611fc6e10c732962)
executable validates its derivation against the original SMT-LIB query.
A solver answer alone cannot pass this target.

| Query | Property under the encoded premises | Assertions | Definitions | Proof steps |
|---|---|---:|---:|---:|
| Hyperliquid/margin-normal | Leverage admission and continuous maintenance at the BTC tier boundary | 2 | 5 | 680 |
| Hyperliquid/funding-normal | Signed payment and truncation of an input gross numerator | 1 | 7 | 1,254 |
| Hyperliquid/liquidation-normal | Strict maintenance and backstop thresholds at a common scale | 2 | 4 | 269 |
| BitVM/goat-normal | Exported state balances, authorization, rollback and immediate retry | 18 | 10 | 17,199 |
| Metis/metis-normal | Exported delivery and refund accounting, rollback and immediate retry | 18 | 10 | 11,185 |

The counts record the tested cvc5 1.3.2 proofs. Steps include discharges of
local assumptions and exclude term aliases, global premises and definitions.

## Run and replay

Use Linux with Python 3.11 or later, a C++17 compiler, CMake, Make, GMP
development headers and curl. Install the pinned solver requirements in a
separate environment. Run from the repository root.

```sh
python3 -m venv .work/proof-env
.work/proof-env/bin/python -m pip install -r tools/solvers/requirements.txt
make check-smt-certificates SOLVER_PYTHON=.work/proof-env/bin/python
python3 tools/certificates/accept.py --offline --replay
```

The initial run fetches the two public source archives into
`.work/certificates/archives`. Each run verifies the source archive digests,
checks the CPC rule tree and rebuilds Ethos in a fresh directory. The tree
digest hashes each path relative to `proofs/eo/cpc`, a NUL byte and the
binary SHA-256 of its contents in sorted path order. [The lock](lock.json)
also pins the complete UTF-8 input of each query by project and ID.

The portable inputs for replay are `archives/` and
`evidence/<project>/<id>/{query.smt2,proof.cpc}` under the work directory.
Use `--work DIR` to select a different directory. Offline replay runs with
the standard Python library and the native build dependencies. It reads
neither the solver answer nor a previous verdict. The new `report.json`
records the exact input and proof digests, the final disagreement formula,
the checked step count, the conclusion and the rejected controls.

## What binds the certificate

1. The runner obtains the five UNSAT obligations from the same task
   enumerator as the Z3 and cvc5 runs. It checks the complete inventory and
   digests before generation or replay. The bytes in each `query.smt2` must
   equal the adapter output. The final assertion expresses disagreement.
2. [The producer](produce.py) requests reference-mode CPC with trust steps
   disabled. [The checker](checker.py) reads only the restricted command
   grammar emitted for these queries. It expands shared term aliases when
   comparing each global assumption to its original assertion in order.
3. The raw CPC API represents a source definition as a reflexive step on its
   expanded body. Ethos reads SMT-LIB definitions as equalities in
   `--reference-define-fun=ho` mode. The adapter removes the outer list and
   turns just those initial reflexive steps into references to the corresponding
   defining equalities. The name, order and repeated right-hand term must
   match. Ethos independently checks each equality against the source,
   including the lambda and its binders for parameterized functions. A changed
   body fails even if both copies in the proof agree.
4. Ethos receives the exact original bytes followed by one `(check-sat)`
   delimiter through `--reference`. It loads only the standard
   [CPC signature](https://github.com/cvc5/cvc5/tree/cvc5-1.3.2/proofs/eo/cpc).
   The wrapper requires balanced scopes and a final explicit `false`.
   Ethos enforces `--require-proof-of-false`. Acceptance requires a zero exit
   code, a single `correct` verdict and empty stderr.
5. [Thirteen controls](controls.py) check input changes, proof substitution,
   absence, forged premises, missing conclusions, reference reset and
   unsupported rules. Three controls require an explicit diagnostic from
   Ethos for a changed definition, an unknown rule and an invalid inference.

## Scope

The checker, the CPC rule definitions, the reference translation, the
SMT-LIB encoding, and the native build environment remain trusted.
The derivations establish unsatisfiability of the specified arithmetic
disagreements. They do not establish the soundness of the calculus, a
correspondence between the inputs and deployed systems, general reachability
or liveness. Run the [bridge checks](../solvers/BRIDGES.md) separately for
the finite table exports. Solver evidence introduces no Lean axioms.

In a format comparison on the three Hyperliquid inputs, cvc5 1.3.2 LFSC
output contained `trust` steps and its Alethe output contained `hole`
rules. This target accepts only complete CPC derivations.
