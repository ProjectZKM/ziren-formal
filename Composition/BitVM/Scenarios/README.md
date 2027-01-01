# Scenario discovery for Gateway

The [suite](spec.json) specifies the eight non-settling Gateway entries
in the [projected machine](../Machine/Domain.lean). Its 26 rules express
expectations about guard outcomes and ordered effects. They are a
reviewable specification for this model. They do not establish protocol
intent, the correctness of the projection or EVM behavior.

The [reviewed report](report.json) covers all 26 witnessed regions.
Three more regions are excluded by the reachable-state invariant. Of the
26 rules, 24 have reachable examples. The two defensive rules about an
unposted or mismatched withdrawal at `proceedWithdraw` match only excluded
paths. A third excluded path shares a rule with a reachable case at
`initWithdraw`. No witnessed region has a missing rule, a conflict or an
unexpected result in this suite.

## Executable rules

```json
{
  "id": "proceed-and-burn",
  "given": {"withdrawalInitialized": true, "matchesWithdrawal": true, "kickoffMatches": true, "inclusionAccepted": true},
  "when": "proceedWithdraw",
  "then": {"commit": true, "writes": ["process", "burn"]}
}
```

- **Given** requires every named test to have run with the indicated
  Boolean result. An empty object accepts any trace. Short-circuited tests
  satisfy neither Boolean value. For instance, a fresh withdrawal skips
  the second comparison with the canceled status.
- **When** names exactly one projected entry.
- **Then** specifies the commit bit and the complete sequence of visible
  writes. Order and multiplicity matter, including the two mints during a
  deposit. A successful call with no projected writes differs from a
  rejection.

[discover.py](discover.py) maps the names to typed machine operations and
test positions. The [analysis](../../../tools/scenarios.py) selects rules
using only Given and When. The complement of this union within witnessed
regions gives the missing cases. Multiple matches agree if their entire
Then values coincide. Conflicting expectations take priority over
violations in the summary. The report retains both the conflicting pairs
and the individual rules that disagree with the observed result.

Each region uses its entry and zero-based index in
[regions.json](../Regions/regions.json). Its evidence points to the
replayable history and arguments or names the Lean exclusion theorem.
An unwitnessed region remains `unknown` unless there is an exclusion
proof. A scenario with no matching catalog path also remains `unknown`.
Only scenarios with a nonempty set of entirely excluded matches receive
the label `unreachable`.

## Verification

[Policy.lean](Policy.lean) checks the finite catalog of each entry.
For any reachable state, arguments and external world in the machine
model, `policy_sound` gives at least one applicable rule and proves that
every matching rule agrees with the commit decision, writes, execution
and rollback. It uses the [partition and exclusion proofs](../Regions/Proofs.lean).
The proof quantifies over reachable inputs independently of the bounded
witness search. The suite is confined to the guard and effect vocabulary.
It does not specify token amounts, timing or any of the three settlement
programs.

[check.py](check.py) translates data to Lean terms using a fixed table of
constructors. The 45 axiom reports cover two general theorems, eight
entry certificates, 29 checks of the reported paths, selections and
effects, two scenario exclusions and four regression controls.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The translation and the human-readable names remain review boundaries.

## Reproduction

```sh
make check-gateway-scenarios
D=Composition/BitVM/Scenarios
lake env python3 "$D/check.py" --emit-lean /tmp/GatewayScenarios.lean
python3 "$D/discover.py" --spec "$D/spec.json" --output /tmp/review.json
lake env python3 "$D/discover.py" --control missing --output /tmp/missing.json
```

The Make target checks the region witnesses before the scenario suite.
The broader `make check-settlement` also verifies source correspondence.
Use a new path for `--emit-lean`. To refresh the reviewed report, run
`lake env python3 "$D/check.py" --write` after building the modules.

`discover.py` analyzes alternate suites against the catalog without
building new Lean certificates. It exits with 0 for a complete review,
1 for findings or unknowns and 2 for invalid input. The following
synthetic controls are separate from the reviewed results.

| Control | Expected finding |
| --- | --- |
| `missing` | Omitting the successful processing rule leaves `proceedWithdraw` region 4 uncovered. |
| `overlap` | A second matching rule with identical effects is compatible. |
| `conflict` | A second matching rule requires rollback. |
| `violation` | The expected effects omit the burn. |
| `unknown` | The depth-zero search leaves 18 paths unseen. The three exclusions still hold. |

The reviewed report hashes the original files. Control reports carry a
`control` field and hash their actual inputs after transformation.
Their JSON encoding uses Python `json.dumps` with sorted keys, compact
separators and UTF-8.
