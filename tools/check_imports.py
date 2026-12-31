"""Check Lean import direction without compiling the independent project suites."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# The legacy roots keep the check usable during the directory migration.
PROJECTS = {"Projects", "Spec", "Extraction", "Proofs", "BitVM", "Fleet", "VM", "Solidity"}
LAYERS = {"Lib": 0, **dict.fromkeys(PROJECTS, 1), "Composition": 2, "Claims": 3}


def files(root):
    for name in sorted(LAYERS):
        path = root / name
        if path.with_suffix(".lean").is_file():
            yield path.with_suffix(".lean").relative_to(root)
        if path.is_dir():
            for child in sorted(path.rglob("*.lean")):
                rel = child.relative_to(root)
                if not any(p.startswith(".") or p == "target" for p in rel.parts):
                    yield rel


def headers(root, paths):
    # Lean's own header parser recognizes public, meta and multiline imports.
    # It reads the sources directly, so vendor files need no Lake registration.
    names = "".join(f"{path}\n" for path in paths)
    raw = subprocess.check_output(["lean", "--deps-json", "--stdin"], cwd=root,
                                  text=True, input=names)
    for path, row in zip(paths, json.loads(raw)["imports"], strict=True):
        if row["errors"] or not row.get("result"):
            raise ValueError(f"Invalid Lean header in {path} {row['errors']}")
        yield path, {item["module"] for item in row["result"]["imports"]}


def check(root):
    paths = list(files(root))
    if not paths:
        raise ValueError("No Lean files found")
    violations = []
    for path, imports in headers(root, paths):
        source = path.with_suffix("").parts[0]
        for module in sorted(imports):
            target = module.split(".", 1)[0]
            if target not in LAYERS or LAYERS[target] <= LAYERS[source]:
                continue
            violations.append(f"{path} imports {module}")
    if violations:
        raise ValueError("Invalid Lean import direction\n" + "\n".join(violations))
    return len(paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict-lib", action="store_true",
                        help="check the library boundary (always enforced)")
    args = parser.parse_args()
    try:
        total = check(ROOT)
    except ValueError as exc:
        raise SystemExit(str(exc)) from None
    print(f"PASS import direction for {total} Lean files")
