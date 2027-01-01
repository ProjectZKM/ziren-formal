# Checking generated SMT certificates

`make check-generated-certificates` consumes existing semantic comparison
queries. It uses the pinned [CPC and Ethos toolchain](README.md). It does
not regenerate inputs or change the five fixed obligations.

## Inputs

Paths are relative to `.work`. Each directory must contain `query.smt2`.

| Profile | Query directories | Requirement |
|---|---|---|
| GOAT | `transition-semantics/Goat/equivalence` | Required |
| Metis | `transition-semantics/Metis/equivalence` | Required |
| Funding | `funding-semantics/solver/{symbolic,samples}` | Required |
| Margin | `margin-semantics/solver/{symbolic,samples}` | Required if the profile directory exists or `--require-all` is set |
| Liquidation | `liquidation-semantics/solver/{symbolic,samples}` | Required if the profile directory exists or `--require-all` is set |

The default mode reports absent profiles explicitly. A partial pair fails.
Use the strict mode to require all eight proofs.

```sh
make check-generated-certificates SOLVER_PYTHON=.work/proof-env/bin/python \
  GENERATED_CERTIFICATE_FLAGS=--require-all
python3 tools/certificates/generated.py --require-all --offline --replay
```

The first run needs the solver environment and native build dependencies
in the [setup instructions](README.md). Offline replay needs the two pinned
archives, generated inputs and raw evidence. Use `--inputs` to supply a
different input root, `--archives` for the checker source cache and `--out`
for the evidence root.

## What is checked

The producer receives each file byte for byte. Offline replay compares the
saved query with the current input. Ethos checks the original declarations,
all definition equalities, assertion membership, local scopes, each proof
step and a final contradiction. The wrapper also checks assertion order.
A missing input, solver failure, unsupported rule, incomplete proof or
changed input during the run fails the target.

The Metis transition contains sixteen single-argument conjunctions.
cvc5 simplifies `(and p)` to `p` while reading the definitions. Ethos
retains the original reference term. [The adapter](singletons.py) preserves
the original defining equality as the reference assumption and supplies a
checked equality between the two bodies. It uses `aci_norm` for singleton
elimination, `refl` and `nary_cong` for the surrounding Boolean expression,
and `trans` to recover the equality required by the remaining proof. All
165 additional steps in the tested Metis query run through Ethos. A control
alters one of these equalities and requires a specific external rejection.

The default report is `.work/generated-certificates/report.json`. Under
`evidence/<profile>/<mode>/`, `query.smt2` and `proof.cpc` are the original
files. The report records their digests, the digest after adding equality
proofs, the digest of the script checked by Ethos, the disagreement formula,
the conclusion and the checked step count including linking steps. No
derived proof or previous verdict is required to replay the evidence.

Each verdict establishes unsatisfiability for the reported query. Authenticity
of the emitted inputs, their correspondence to source models and the
alignment of other solver reports require separate checks. Sample queries
cover only their explicit examples. SAT mutation witnesses remain part of
the semantic comparison targets.
