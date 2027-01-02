# Replaying archived determinism proofs

The unit of reuse is the main proof of one Picus `deterministic` theorem.
The 55 shared chips have 102 such theorems. Each concerns two witnesses
satisfying the **current** constraints and their named helper premises.
Equal inputs imply equal outputs. Both declarations have empty `assumed`
ports. Selector coverage, existence of a witness and instruction semantics
require separate proofs.

## Reproduction

Run from the repository root with the pinned Lean 4.37.0 toolchain and
the source archives used by `current.py`.

```sh
set -eu
batch=Projects/Ziren/ZkmCoreMachine/Legacy/Batch
lake env python3 "$batch/replay_test.py"
lake env python3 "$batch/current.py" --workers 4 --run-file .work/current-result
run=$(cat .work/current-result)
lake env python3 "$batch/replay.py" "$run" --workers 4 --timeout 600
```

An existing successful run can be supplied directly to `replay.py`. Each
invocation writes `historical-*/<chip>.<module>/Replay.lean` and
`Replay.log` below the run directory. Workers execute Lean with `-j1`.
The timeout applies to each selected historical proof.

## Migration plan

| Mode | Count | Evidence required |
| --- | ---: | --- |
| `direct` | 6 | Original main tactic body after disabling admission, rechecked against current definitions and step lemmas |
| `adapted` | 40 | Archived goal order and substitutions relinked to the current interface, rechecked by Lean |
| `current` | 56 | Current proof audit only, with no historical reuse claim |

All modes require a matching, successful `current.json` for all 102
statements. The checker enforces the three mode counts above. A changed
selected proof, failed audit or timeout fails the historical gate. There
is no fallback to the freshly generated proof.

The `archive` entries in `replay.json` pin each archived file. For each
claim, `archive_ports` gives input and output counts in that order.
`changed_origins` records changes to the ordered origin lists. Current
AIR, port identities, premise fingerprints and axioms are in
`current.json`. The checker compares the full theorem headers and
recomputes port summaries. A shared header may refer to changed
definitions. In particular, 70 statements have different input origins
and three of these also have different output origins.

The `trial` and `relink` fields record the original selection experiment.
The gate repeats the selected successful historical proofs. Of 74 direct
trials, six passed, 67 returned errors and `SyscallInstrs` timed out after
600 seconds. Two contexts were unavailable and 26 were untested.
Of the remaining 68 candidates after six successes, 27 had no mapping,
40 adapted proofs passed and `MiscInstrs_is_sext` failed in Lean.
These outcomes characterize the attempted scripts. They do not establish
that further proof reuse is impossible.

## Correspondence and trust

The adapter accepts the pinned Picus syntax. It removes `picus_safe` and
replaces admission alternatives with `fail`. Direct replay retains the
resulting tactic body. Adaptation uses the current witness destructuring
and constraint setup. It aligns equal-multiplicity port origins, field
labels and matching internal goals, renames clauses by their expressions,
and drops a local opcode assignment and its substitution when that input
has disappeared. Calls to current step lemmas require matching renamed
goals. Case proofs can retain the archived tactic when search alternatives
differ. Each resulting Lean source is pinned by SHA-256.

The checker consumes the local build from `current.py`, including its
audited support library and individual object digests. It relies on the
integrity of that local build and its logs. Each historical proof declares
`archived` in a fresh module. Lean checks equality of its type with
`deterministic` and requires that theorem to belong to `Current`. Starting
from every new declaration, the checker traverses dependencies in the
replay module and `Current` once per name. It rejects any path to
`deterministic`, including paths through imported aliases. Earlier imports
cannot depend on `Current` under Lean's module ordering.

The audit requires a successful exit, a unique dependency check and
the exact recorded axiom set within `propext`,
`Classical.choice` and `Quot.sound`. Current step lemmas and helper
premises remain part of the proof context. Historical auxiliary lemma
bodies are outside the reuse count.
