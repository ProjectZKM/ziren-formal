"""Snapshot reachable declarations in a compiled Lean environment, without Git."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from tools.reports import properties

EXTRACTOR = Path(__file__).with_name("LeanDependencies.lean")
SCHEMA = "lean-dependencies/v1"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def _sha(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def claims(root: Path) -> dict[str, str]:
    """All public theorem names mapped to their cataloged declaration files."""
    return {name: prop["declaration"] for prop in properties.load(root).values()
            for name in prop["claims"]}


def _module(path):
    module = path.removesuffix(".lean").replace("/", ".")
    if not NAME.fullmatch(module):
        raise ValueError(f"invalid Lean module: {path!r}")
    return module


def _closure(symbols, start):
    seen, todo = set(), [start]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in symbols:
            raise ValueError(f"incomplete Lean dependency graph: {name}")
        todo.extend(symbols[name]["uses"])
    return sorted(seen)


def _read(output, root, targets):
    symbols = {}
    toolchain = None
    for line in output.split("\n"):
        if line.startswith("ZF-LEAN "):
            toolchain = line.removeprefix("ZF-LEAN ")
        elif line.startswith("ZF-DECL "):
            entry = json.loads(line.removeprefix("ZF-DECL "))
            name = entry.pop("name")
            if name in symbols:
                raise ValueError(f"duplicate Lean symbol: {name}")
            entry["file"] = None
            if not entry["external"]:
                path = entry["module"].replace(".", "/") + ".lean"
                if not (root / path).is_file():
                    raise ValueError(f"missing source of {name}: {path}")
                entry["file"] = path
                for part in ("type", "body", "extra"):
                    term = entry.pop(part)
                    entry[part+"Hash"] = None if term is None else _sha(term)
            edges = ("typeUses", "bodyUses", "related")
            entry["uses"] = sorted({n for key in edges for n in entry.get(key, [])} - {name})
            entry["fingerprint"] = _sha([name, entry])
            symbols[name] = entry
    if not toolchain:
        raise ValueError("missing Lean environment version")
    manifest = root / "lake-manifest.json"
    context = {"lean": toolchain, "manifest": hashlib.sha256(manifest.read_bytes()).hexdigest()
               if manifest.exists() else None}
    results = {}
    for name, module in sorted(targets.items()):
        refs = _closure(symbols, name)
        if symbols[name]["module"] != module or symbols[name]["external"]:
            raise ValueError(f"{name} does not belong to {module}")
        digest = _sha([context, [(s, symbols[s]["fingerprint"]) for s in refs]])
        results[name] = {"module": module, "symbols": refs, "fingerprint": digest}
    return {"schema": SCHEMA, "context": context, "targets": results, "symbols": symbols}


def extract(root: Path, models: dict[str, str] | None = None, *,
            targets: dict[str, str] | None = None) -> dict:
    """Read prebuilt .oleans on LEAN_PATH. Pass targets={} for models only."""
    root = root.resolve()
    public = claims(root) if targets is None else {}
    selected = dict(public if targets is None else targets)
    for name, module in (models or {}).items():
        if name in selected and _module(selected[name]) != _module(module):
            raise ValueError(f"conflicting modules for {name}")
        selected[name] = module
    if not selected or not all(NAME.fullmatch(name) for name in selected):
        raise ValueError("expected one or more qualified Lean declaration names")
    modules = {name: _module(path) for name, path in selected.items()}
    imports = sorted(set(modules.values()))
    # Only modules rooted in the source tree are traversed. In particular,
    # dependencies installed below .lake/packages are external leaves.
    local = {p.stem for p in root.glob("*.lean") if NAME.fullmatch(p.stem)}
    local.update(p.name for p in root.iterdir() if p.is_dir() and NAME.fullmatch(p.name))
    code = "\n".join([*(f"import {m}" for m in imports), EXTRACTOR.read_text(),
                      "run_cmd ZFDependencies.emit (← getEnv) "
                      f"{json.dumps(sorted(selected))} {json.dumps(sorted(local))}", ""])
    run = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=root, input=code,
                         text=True, capture_output=True, timeout=300)
    if run.returncode:
        errors = [line for line in run.stdout.split("\n") if not line.startswith("ZF-DECL ")]
        raise ValueError("Lean dependency extraction failed: " + run.stderr + "\n".join(errors))
    snapshot = _read(run.stdout, root, modules)
    for name in public:
        if snapshot["symbols"][name]["kind"] != "theorem":
            raise ValueError(f"expected a theorem: {name}")
    return snapshot


def compare(before: dict, after: dict) -> dict:
    """Report graph membership changes, direct edits and affected root closures."""
    if before.get("schema") != SCHEMA or after.get("schema") != SCHEMA:
        raise ValueError("incompatible Lean dependency snapshot")
    old, new = before["symbols"], after["symbols"]
    a, b = before["targets"], after["targets"]
    return {
        "added": sorted(new.keys() - old.keys()),
        "removed": sorted(old.keys() - new.keys()),
        "modified": sorted(s for s in old.keys() & new.keys()
                           if old[s]["fingerprint"] != new[s]["fingerprint"]),
        "affected": sorted(s for s in a.keys() | b.keys() if a.get(s) != b.get(s)),
    }


def main():
    import argparse
    from tempfile import TemporaryDirectory
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path, default=Path(".work/dependencies.json"))
    args = parser.parse_args()
    catalog = properties.load(args.root)
    graph = extract(args.root)
    graph["properties"] = {k: {"fingerprint": p["fingerprint"], "claims": p["claims"]}
                           for k,p in catalog.items()}
    if not all(graph["symbols"][n]["bodyHash"] for n in graph["targets"]):
        raise ValueError("unavailable theorem proof")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.output.parent) as tmp:
        staged = Path(tmp)/"graph.json"
        staged.write_text(json.dumps(graph, sort_keys=True)+"\n")
        staged.replace(args.output)
    print(len(graph["targets"]), "claims,", len(graph["symbols"]), "reachable declarations")


if __name__ == "__main__":
    main()
