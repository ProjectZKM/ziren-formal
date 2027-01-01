# Bounded checks with TLC and Apalache

[bounded.py](bounded.py) compiles one validated finite bridge relation to one typed TLA+ module. TLC explores it explicitly. Apalache checks the same bytes symbolically. Every action including rejection advances `tick`. All actions are available at every tick below the bound. At the bound only a stutter is possible. The module itself limits TLC, and Apalache also receives the same limit via `--length`.

The invariant compares the observed success bit and target to the original table and checks rollback on rejection. The controlled mutation flips the observed bit at exactly the specified source/action pair and leaves the transition target intact. State and action indices refer to the same rule snapshot. Its digest is in the module. Arithmetic, balances and unrelated contract inputs are outside this finite relation.

## Reproduction

Set `APALACHE` to the path of `apalache-mc`, set `TLA2TOOLS` to the selected TLC 1.8.0 jar, and put a compatible Java runtime on `PATH`. The adapter checks the TLC digest and records the actual solver version from the log. The Apalache executable is supplied by the caller. The reference run used Apalache 0.63.0 (release archive SHA-256 `a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df`) and TLC build 2026.12.31.003343, revision 209da27 (jar SHA-256 `649f217632db06cd5ae2f6e4fc82a0ea0872e6471f7b6b59fe19a3e02db5abdf`).

Run from the repository root to check both snapshots.

```sh
python3 tools/solvers/test_bounded.py
python3 - <<'PY'
import json
from pathlib import Path
from tools.solvers.bounded import compare
for project in ("BitVM", "Metis"):
    rules = json.loads(Path(f"Composition/{project}/Transitions/rules.json").read_bytes())
    for depth in (1, 3):
        for mutated in (False, True):
            out = Path(f".work/bounded/{project}/{depth}-{mutated}")
            for result in compare(rules, depth, mutated, out, timeout=30):
                print(out, json.dumps(result))
PY
```

Each result has a unique `artifacts` subdirectory relative to the supplied output path. It retains the input, rule snapshot, solver log, raw counterexample when present and `result.json`. The `trace` field gives a normalized JSON path relative to the output path, or `null`. Both trace decoders verify indices, field types, step numbers, entry state, all transitions and the location of the first deliberate difference. Use `lake env python3 Composition/<project>/Transitions/adapter.py replay <artifacts>/rules.json <artifacts>/trace.json` after the corresponding Lean build.

A `bounded-safe` result requires affirmative completion at the requested bound. A `counterexample` requires a validated solver trace. A subprocess deadline produces `timeout`. Inconclusive or unrecognized successful output produces `unknown`. Missing tools, malformed traces and failed invocations produce `error`. The per-backend elapsed time includes setup, process startup and trace parsing.

## Reference observations

One paired run per setting on a remote host gave the following elapsed milliseconds. The observations include startup costs. A performance comparison would require repeated measurements.

| Projection | Depth | Mutation | TLC ms | Apalache ms | Both solvers |
|---|---:|---|---:|---:|---|
| GOAT | 1 | Off | 620 | 1931 | Bounded-safe |
| GOAT | 1 | On | 573 | 1979 | Bounded-safe |
| GOAT | 3 | Off | 572 | 1884 | Bounded-safe |
| GOAT | 3 | On | 525 | 2293 | Counterexample at index 1 |
| Metis | 1 | Off | 521 | 1821 | Bounded-safe |
| Metis | 1 | On | 623 | 2021 | Bounded-safe |
| Metis | 3 | Off | 676 | 2428 | Bounded-safe |
| Metis | 3 | On | 674 | 2195 | Counterexample at index 1 |

GOAT requires Init then Proceed. Metis requires Cancel then Refund. Both mutations first appear on the second action and are invisible at depth one. The four normalized counterexamples replayed through the original Lean project adapters with first difference at zero-based index 1. The result concerns these finite tables and bounds only.
