# Kernel proofs for the emitted bridge queries

Run `make check-bridge-query-kernel` from the repository root with the prerequisites
of [the transition checks](../README.md). The target regenerates both
`equivalence/query.smt2` files through `check-transition-semantics`.
To replay just the proofs against an existing pair of files, use

```sh
lake env python3 tools/transitions/kernel/verify.py --inputs .work/transition-semantics
```

The input directory must contain `Goat/equivalence/query.smt2` and
`Metis/equivalence/query.smt2`. Only those two files are read from the run.
The SHA-256 digests in [verify.py](verify.py) bind the exact emitted bytes,
including the order of the declarations. The [shared translator](../../solvers/kernel/render.py)
generates a universally quantified proposition from each query. Lean imports
the two compiled proofs in a fresh module to check their types and audit
their axioms. Only `propext`, `Quot.sound` and `Classical.choice` are permitted.

| Theorem | Integer inputs | Ordinary state/action pairs | Stutter choice |
| --- | ---: | ---: | ---: |
| `Kernel.goat_unsat` | 29 | 12 | 3 |
| `Kernel.metis_unsat` | 25 | 16 | 4 |

The assertion in each file asks whether either the opening frame or a step
can disagree with the indexed reference. [Proofs.lean](Proofs.lean) proves
this impossible for every assignment of all integer inputs. It first aligns
the validity guards. Only valid frames require case analysis on the four
states. The proof covers ordinary actions, unchanged frames on stutter, and
integer choices outside the domain. Each action case compares the entire
record, including acceptance, rollback, tick, arguments and observations.

The tests check both XORs and reject altered query bytes. A separate control
changes one accepted row per bridge in disposable copies. Even when the test
temporarily accepts their new digests, both proof bodies fail.

The restricted SMT-LIB translation remains a trust boundary. The proof uses
no solver verdict or certificate. Its scope is the emitted finite models.
Production state extraction, liveness and the intended protocol requirements
need their own evidence.
