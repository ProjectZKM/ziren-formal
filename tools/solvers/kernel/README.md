# Reconstructing solver obligations in Lean

`make check-query-kernel` is part of `make check`. It needs Lean 4.35 and
Python, with no solver installation. From the repository root, run
`python3 tools/solvers/kernel/render.py` to inspect the generated propositions.
Review the definitions and the source SHA-256 before accepting any change to
[Queries.lean](Queries.lean). The audit regenerates the file byte for byte
and compiles it in a fresh directory.

## Scope

Each proposition closes the full disagreement query as
`∀ inputs, assertion₁ → … → assertionₙ → False`. The three arithmetic
proofs handle arbitrary integers satisfying the stated premises. They
cover the BTC leverage cap and continuous deduction, signed funding
truncation at the fixed positive scale and strict liquidation boundaries.
The two bridge proofs split on every possible first row, simplify the
immediate retry and discharge the resulting closed laws by kernel reduction.
They cover the GOAT and Metis finite fixtures, including rollback, principal
and repeated calls. Source correspondence for these fixtures is checked
separately by `make check-goat-transitions check-metis-transitions`.

[Proofs.lean](Proofs.lean) uses no solver verdicts or external proof rules.
The audit checks the five exact theorem types and their transitive axioms.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The restricted Python reader and its translation remain trusted. In
particular it maps SMT Bool to Prop, Boolean equality to equivalence,
integer arithmetic to unbounded Int, and div/mod to Euclidean division
with a positive constant denominator. It rejects shadowing and unsupported
operators. No theorem about parsing arbitrary SMT-LIB is claimed.

## Solver evidence

With the [pinned dependencies](../requirements.txt), run
`make check-query-witnesses SOLVER_PYTHON=/path/to/venv/bin/python`.
Alternatively, use an existing run with
`lake env python3 tools/solvers/kernel/audit.py --evidence .work/solvers/linear.json`.
Each of the 22 obligations requires one result per backend with the
original input digest. All 34 SAT models in this suite are intentional
mutations. Lean instantiates every assertion with the reported values
and checks each concrete witness by kernel reduction. The five original
UNSAT propositions are independently reproved. This does not establish
production reachability, source equivalence or a historical oracle price.

## Generated query grammar

`make check-smt-codec` checks the character reader, canonical printer and
[command representation](../../../Lib/SmtCodec.lean). The grammar covers
unquoted ASCII atoms, whitespace and nested lists. The accepted commands
are `set-logic QF_LIA` followed by integer declarations, definitions and
assertions. There is no support for comments, string literals, quoted
symbols, interactive commands or multiple solver contexts.

For every command list with valid atoms, `read_serialize` proves exact
round-trip equality. For accepted input with that invariant, `syntax_preserved`
shows that canonical printing preserves the full parsed tree, including
all assumptions and their order. `model_iff` and `preserve_unsat` lift the
result to the [executable interpretation](../../../Lib/SmtEval.lean).
The driver checks the invariant for each concrete input.

The evaluator assumes well-sorted, collision-free inputs from the restricted
emitters. It supports integer and Boolean operations, positive divisors,
integer parameters and single-binding `let`. A query without assertions,
a missing assignment or evaluator failure cannot establish a witness.
The depth limit is 256. The driver compares the canonical syntax with
the independent Python reader and evaluates actual assignments. The
universal preservation theorem concerns the Lean command language. It
does not verify arbitrary SMT-LIB, the Python reader, translation into Lean
propositions, or third-party parsers. A separate proof of each proposition
is required for UNSAT.

[Generated queries](GENERATED.md) use a separate target to prove the business correspondence and successful evaluation of eight actual SMT inputs.
