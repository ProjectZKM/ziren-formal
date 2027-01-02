# Determinism of current Ziren rows

## Claims

The scope is the 55 chips for which the archive and the pinned Ziren
machine have the same nonempty set of determinism theorem names. Each
of the 102 declarations is checked against Ziren at `bf38a7e3`. The
archive identifies the overlap and supplies the upstream snippet recipes.
Proofs in this batch come from a fresh `zkm-picus --derive` run, with one
[corrected step](#replay-results) in `SyscallInstrs`.

The [inventory](../INVENTORY.md) contains 104 archived determinism
declarations and 131 current ones. The archive includes one declaration
for the retired `Global` chip and one for the former `KeccakSponge`
interface. The current `KeccakSponge` has six distinct declarations.
Those cases and the other 23 current declarations outside the overlap
are excluded from this batch. The [second batch](second.md) covers them.

For a fixed module and rows `w` and `w'`, the conclusion is
`outputs w = outputs w'`. Both rows must satisfy the generated AIR.
Their input ports and assumed-value lists must agree. All 102
assumed-value lists are empty. In 32 theorems at least one opaque byte
relation is required to be deterministic. These are explicit theorem
hypotheses, listed by name in [the receipt](current.json). The remaining
70 have no extra helper premise. The proof concerns uniqueness of the
output list under the stated assumptions. Row existence, ISA semantics,
cross-table consistency, selector postconditions and reuse of archived
proof bodies require separate checks.

## Replay results

All 102 declarations passed two independent import audits. Each
reported exactly `propext`, `Classical.choice` and `Quot.sound`.

Lean 4.35 checked the 18 upstream support modules and audited 1,073
theorems in them. The initial batch completed 77 determinism proofs
directly. We moved 17 large proofs to the upstream splitter before
the time limit. Eight more exceeded 1,800 seconds in a single process
and were retried as separate modules.

| Initial timeout | Namespace suffix |
| --- | --- |
| `Bls12381FpOpAssign` | `_is_add`, `_is_mul` |
| `Bn254FpOpAssign` | `_is_add`, `_is_mul` |
| `Bls12831Fp2AddSubAssign` | none |
| `Bn254Fp2AddSubAssign` | none |
| `Bn254Fp2MulAssign` | none |
| `MiscInstrs` | `_is_ins` |

The default schedule splits these 25 proofs from the outset. Independent
generation produced identical source digests for all 8,634 parts and
their 25 import modules. Only the final, individually audited
`deterministic` declarations count toward the 102 claims.

One generated proof does not check as it is written. In the case of a
`SyscallInstrs` row that the commit chain counts, Picus derives that a flag
of a range check is zero, and the two lemmas that it writes for this step
leave out the constraint that makes the row a commit. Without it they are
false, because the flag of a row that neither halts nor calls a table is not
determined. The flag is no output of the chip. [counted.py](counted.py)
proves the step from the four constraints it uses and replaces the two
lemmas and their only uses. The statement, the relation and the ports
stay as extracted and are compared like those of every other chip.

The final `U256XU2048Mul` module, `C455`, reached the original
1,800-second limit during elaboration. After the process exited, we
checked the source digests, reimported the 595 completed modules for
this proof and audited their 10,675 theorem declarations. We then
replayed only `C455` with the same input and a 7,200-second limit.
The recovery took 2,230.1 seconds, including compilation of the
import module and the first axiom audit. The second import audit
checked the same compiled object in a fresh Lean process.

The initial batch reused the checked support library and retained
completed modules across scheduling changes. Before resuming it checked
the source and object hashes and audited the imported proof dependencies.
The command below builds a fresh support library and all proof modules
in a new directory.

## Reproduction

Run from the repository root in the pinned Rust and Lean environments.
The first command checks the audit, scheduling and input validation code.

```sh
B=Projects/Ziren/ZkmCoreMachine/Legacy/Batch
python3 "$B/current_test.py"
ulimit -s unlimited
lake env python3 "$B/current.py" --workers 64 --timeout 7200 \
  --output .work/current-dets --run-file .work/current.path
```

The example allows 64 parallel processes and extra time for the largest
declarations. Choose `--workers` for the available CPU and memory.
The defaults are four workers and 7,200 seconds. On Linux, `--cpus 8-71`
binds each of 64 workers to one CPU. Each Lean process
runs with `-j1`, a 64 MB thread stack and `-DElab.async=false`. On Lean
v4.37.0 `grind` can return a ring certificate that the kernel rejects only
by exhausting its stack. The synchronous check makes that rejection fail
the attempt, so the next one in the generated `first` runs. The smaller
stack than in upstream `check/run_mod.sh` keeps the rejection short. The timeout applies to a single Lean build,
including each part of a split proof. Each reimport audit has a separate
120-second limit. The run directory is retained under the requested output
path. After a successful comparison the path file contains the absolute
path of this directory. The history checker can reuse its compiled objects.

Pass `--stage /path/to/derived` to reuse generated source. The directory
must contain both `base/ZirenDet/Chips` and `ZirenDet/Chips`. The base
is checked against the [pinned inventory](../pins.json). All 72 derived
files must match the combined SHA-256 digest in
[current_inputs.py](current_inputs.py). Lean still replays every proof.
Use `--record` only when reviewing a new receipt. Any failed, timed out
or unaudited claim makes the command fail.

`--sample CHIP...` replays only the named chips with the same preparation,
statement comparison and axiom audit. It neither compares nor writes the
receipt and cannot publish a run.

## Evidence

1. The pinned statement scanner compares witness columns, ordered
   constraints, input and output expressions and provenance, opaque
   helper contracts, binders and conclusions between base extraction,
   proof generation and the isolated Lean input. The receipt records
   hashes of these projections and the complete isolated source.
2. [current.py](current.py) keeps the generated lemmas and tactic search,
   except for the two lemmas that [counted.py](counted.py) replaces.
   It removes the admission wrapper and changes the final admitting
   alternative to tactic failure. Lean checks the resulting proofs.
   [library.py](library.py) builds and audits the 18 upstream support
   modules. For wide witness records the proof process disables executable
   code emission after imports. The pinned compiler and kernel control is
   available through `lake env python3 "$B/library/proof_only.py" --check`.
3. [current_split.py](current_split.py) applies the upstream splitting
   and proof passes to the explicit set of large modules in `SPLIT`.
   [split_interface.py](split_interface.py) compares declarations across
   the resulting prelude and theorem files to the complete input.
   Every dependency must elaborate. The final import module includes all
   parts. For each split, the receipt records the SHA-256 of a sorted
   mapping from part names to source digests. Direct proofs and all parts
   share the same worker limit.
4. A fresh Lean process imports each result and prints the axioms of the
   exact qualified theorem. Only `propext`, `Classical.choice` and
   `Quot.sound` are allowed. A missing or duplicated report, an admission
   diagnostic or a failed process rejects the result.

The run contains `support/`, `interfaces.json` and `direct/results.json`.
Each `direct/<chip>/<module>/` retains the full input and `result.json`,
including timing and the SHA-256 of the compiled object on success.
For large proofs, the corresponding objects, import facade and module logs
are under `split/`. Timings and binary object hashes are local to a run.
The committed receipt compares source hashes, statements, outcomes and
axioms across runs.
