"""Determine when a reviewed command cannot consume another property's Lean model."""
from hashlib import sha256
import json
from pathlib import Path

from . import impact

# Additional entry points used by the Make recipes and their Python drivers.
# Claims and model modules come directly from the target catalog.
EXTRA = {
    "goat-principal": ["tests/GoatPrincipal.lean", "Composition/BitVM/Execution/Generate.lean"],
    "goat-settlement": ["Composition/BitVM/Settlement/Schedules.lean"],
    "metis-principal": ["Composition/Metis/Principal/Tests.lean"],
    "metis-settlement": ["Composition/Metis/Settlement/Model.lean"],
    "hyperliquid-margin": ["Projects/Hyperliquid/Margin/Probe.lean"],
    "hyperliquid-liquidation": ["Projects/Hyperliquid/Liquidation/Boundary.lean"],
    "hyperliquid-funding": ["Projects/Hyperliquid/Funding/Examples.lean"],
}
LOCK = Path(__file__).with_name("model_inputs.json")


def signature(files):
    return sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def program(path):
    return (path in {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"}
            or path.startswith("registry/properties/")
            or path.endswith(".py") and path.startswith((
                "Composition/", "Projects/BitVM", "Projects/Metis/", "Projects/Hyperliquid/",
                "tools/transitions/", "tests/")))


def inspect_tree(tree, catalog, imports):
    """Match a reviewed recipe, its drivers and the entire module closure it reads."""
    blobs = {}
    for line in tree.split(b"\0")[:-1]:
        header, path = line.split(b"\t", 1)
        blobs[path.decode()] = header.decode()
    commands = {p:h for p,h in blobs.items() if program(p)}
    record = {"makefile":blobs.get("Makefile"), "drivers":signature(commands), "modules":{}}
    closures = {}
    for key, entry in catalog.items():
        if key not in EXTRA:
            continue
        roots = [entry["declaration"], *EXTRA[key],
                 *(p for p in entry["model"] if p.endswith(".lean"))]
        used = set()
        while roots:
            name = roots.pop()
            if name in used or name == "Std.lean" or name.startswith(("Init/", "Lean/", "Std/", "Mathlib/")):
                continue
            if name not in imports or name not in blobs:
                break
            used.add(name)
            roots.extend(imports[name])
        else:
            closures[key] = used
            record["modules"][key] = signature({p:blobs[p] for p in used})
    return record, closures


def exclusions(tree, catalog, imports):
    """Only independent models may be omitted. A changed consumer loses every exclusion."""
    record, closures = inspect_tree(tree, catalog, imports)
    models = {name for item in catalog.values() for name in item["model"] if name.endswith(".lean")}
    reviewed = json.loads(LOCK.read_text())
    if record["makefile"] not in reviewed["makefiles"] or record["drivers"] != reviewed["drivers"]:
        return {}
    return {key: models-used for key,used in closures.items()
            if record["modules"][key] == reviewed["modules"].get(key)}


if __name__ == "__main__":
    import sys
    root = Path.cwd()
    for arg in sys.argv[1:]:
        commit = impact._resolve(root, arg)
        catalog, _, imports = impact._snapshot(root, commit)
        data, closures = inspect_tree(impact._git(root, "ls-tree", "-rz", commit), catalog, imports)
        if closures.keys() != EXTRA.keys():
            raise SystemExit(f"Unresolved entry points {EXTRA.keys()-closures.keys()}")
        print(json.dumps(data, indent=2, sort_keys=True))
