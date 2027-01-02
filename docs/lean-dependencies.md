# Lean declaration dependencies

Run `make check-lean-dependencies` to check the extractor and write the public claim graph to `.work/dependencies.json`. The property table links each catalog fingerprint to its root theorems.

The reader inspects the compiled Lean environment. Build the public modules in
the checkout being measured. Use a separate build directory for each revision.

```sh
python3 tools/reports/test_lean_dependencies.py
python3 tools/reports/claim_evidence.py
lake env python3 - <<'PY'
import json
from pathlib import Path
from tools.reports import lean_dependencies as deps

root = Path.cwd()
claims = deps.claims(root)
snap = deps.extract(root, {"Hyperliquid.Funding.payment": "Projects.Hyperliquid.Funding.Model"})
assert set(snap["targets"]) == set(claims) | {"Hyperliquid.Funding.payment"}
assert all(snap["symbols"][n]["bodyHash"] for n in claims)
assert "Hyperliquid.Funding.payment" in snap["targets"]["Formal.hyperliquid_funding_direction"]["symbols"]
print(len(claims), "claims,", len(snap["symbols"]), "reachable declarations")
Path(".work").mkdir(exist_ok=True)
Path(".work/dependencies.json").write_text(json.dumps(snap, sort_keys=True))
PY
```

By default the roots are the 16 claims of the seven registered properties.
Optional model entries map fully qualified declarations to their defining module
or repository-relative Lean file. Pass `targets={}` to select only model roots.
The import and root syntax accepts ordinary ASCII Lean names. A missing root,
an incorrect module or an incomplete edge fails extraction.

Each target includes its own name in its closure. Follow `typeUses`, `bodyUses`
and `related` in `symbols` to inspect individual edges. The reader follows
expressions in declaration types, definition bodies and theorem proofs, including
available bodies of opaque declarations. It records constructor, inductive and
recursor dependencies separately. An axiom has no body. Inspect `kind` and
`unsafe` when assessing a dependency.

Use `deps.compare(before, after)` on two decoded snapshots. Added and removed
names describe **reachability**. An unreachable helper may still exist in the
source. A rename produces a removal and an addition. Modified names have
different direct records. Affected targets have different transitive records
or entered or left the set of roots.

## Scope

The fingerprint uses SHA-256 over the elaborated expression graph and declaration
metadata, ignoring source positions and local binder names. An unrelated edit in
the same file need not affect a claim. A changed proof term, generated helper or
name can affect it even if the statement is equivalent. This comparison does
not decide semantic equivalence.

The reader assumes trusted up-to-date Lean 4.37 build artifacts and ordinary
repository-root module paths. It does not establish which source produced an
arbitrary supplied `.olean`. Modules outside the local source roots are terminal
references. Their bodies, native implementations, tactics, build scripts and
non-Lean inputs require separate provenance checks. The Lean version and Lake
manifest digest enter every target fingerprint to conservatively account for
toolchain or package changes. This graph does not replace the claim audit,
kernel checking or validation of the upstream implementation.
