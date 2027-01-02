# Replaying immediate-instruction proofs

This check evaluates reuse at two Ziren revisions. The historical source is
`ziren-fv-lean-20261001b` at base `f20eafb2`. The current source is the
repository pin `0d7c47dcfb833e0b526dcb24a2374244f17e2d16`.
The experiment checks archived proofs and regenerated proofs separately
in Lean 4.37. It also tests the two archived selector proofs directly on
the regenerated selector relations.

Run the check from the repository root.

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Legacy/Reuse/check.py
```

The checker downloads both archives using locked digests and builds the
current `zkm-picus` with its Cargo lock. It invokes `--derive --format lean`
with an empty snippet directory for the three chips. Generated modules
are compiled in isolated Lean invocations. The only changes to the full
files are import adaptation and trailing `#print axioms` commands. Both
sets use the pinned field, tactics and canonical-word helper with a
reduced Mathlib import list. All historical proof bodies remain intact.

## Results

| Chip | Archive theorems | Current theorems | Determinism per revision | Selector per revision |
| --- | ---: | ---: | ---: | ---: |
| AddSubImm | 43 | 41 | 2 | 1 |
| BitwiseImm | 58 | 55 | 3 | 1 |
| ShiftLeftImm | 28 | 27 | 1 | 0 |
| Total | 129 | 123 | 6 | 2 |

Each revision has eight interface claims. The other 121 historical and
115 current theorems are intermediate proof steps. Every theorem is
audited against the project axiom list. The two revisions describe
different AIRs, so their totals are reported separately.

The vendored [pin_statements.py](../../ZirenDet/lean4/check/pin_statements.py) scanner reports equal
theorem headers, ordered outputs and port aliases. Each opcode has 14
outputs. Input arities fell from 20 to 19 for AddSubImm and BitwiseImm
and from 17 to 16 for ShiftLeftImm. The current input origins omit
`program.opcode` and preserve the remaining order. The witness layouts
and constraints changed in all eight modules. Header agreement
alone cannot establish equivalence of the relations. All `assumed` lists
are empty. Each of the three BitwiseImm determinism statements additionally
requires determinism of its corresponding abstract byte helper (AND, OR
or XOR). These hypotheses remain explicit.

## Direct transfer

The selector tests retain the regenerated witness type, constraints and
ports. Each test copies the entire archived `top.postconditions` theorem
verbatim into that context.

* The AddSubImm proof passes the axiom audit on the new relation.
* The BitwiseImm proof invokes `picus_safe`. Lean can exit successfully
  while the resulting theorem depends on `sorryAx`. The negative test
  requires the audit to reject this transfer. The regenerated selector
  proof passes the positive audit.

These transfers do not increase the claim count. Determinism of a selected
opcode establishes uniqueness of the output given satisfying witnesses
with equal inputs. ISA agreement, witness existence, selector dispatch
and lookup consistency are separate obligations.

[results.json](results.json) records the file digests, counts, theorem
header digests, port changes, explicit helper hypotheses and direct transfer
outcomes. A normal run must reproduce it. Use `--record` when updating a
reviewed source pin. That option writes the report only after all positive
audits and the negative control have passed.
