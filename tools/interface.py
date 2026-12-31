"""Compare sorted public Lean signatures and axiom dependencies across two builds."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def snapshot(text):
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    result = {}
    # Lean can emit identical equation lemmas in independent modules.
    for line in set(text.splitlines()):
        if not line.startswith("INTERFACE\t"):
            continue
        _, name, deps, declaration = line.split("\t", 3)
        axioms = set(filter(None, deps.removeprefix("#[").removesuffix("]").split(", ")))
        if name in result or axioms - allowed:
            raise SystemExit(f"Duplicate theorem or unexpected axioms in {name} {deps}")
        result[name] = sha256(declaration.encode()).hexdigest() + "\t" + deps
    if not result:
        raise SystemExit("No theorems found")
    return result


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("output", type=Path)
    args.add_argument("--baseline", type=Path)
    opts = args.parse_args()
    if opts.baseline and opts.baseline.resolve() == opts.output.resolve():
        args.error("Use distinct files for the two builds")
    output = subprocess.check_output(["lake", "env", "lean", "tools/Interface.lean"], cwd=ROOT, text=True)
    rows = snapshot(output)
    text = "".join(f"{name}\t{rows[name]}\n" for name in sorted(rows))
    print(f"{len(rows)} theorem signatures {sha256(text.encode()).hexdigest()}")
    opts.output.write_text(text)
    if opts.baseline:
        old = dict(line.split("\t", 1) for line in opts.baseline.read_text().splitlines())
        changed = [name for name, value in old.items() if rows.get(name) != value]
        if not old or changed:
            raise SystemExit(f"Missing baseline or changed theorem signatures {changed}")
        print(f"PASS {len(old)} unchanged, {len(rows) - len(old)} additional theorems")


if __name__ == "__main__":
    main()
