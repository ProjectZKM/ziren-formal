"""Compare statements and AIR coordinates with the vendored Ziren pin_statements scanner."""
from collections import Counter
import json
from pathlib import Path
import sys

from archive import require
from vm import zirendet

HERE = Path(__file__).resolve().parent
GROUPS = ("AIR", "ports", "assumptions", "statement")


def fingerprint(value):
    from hashlib import sha256
    return sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def summarize(directory, pins):
    report = {}
    for path in sorted(directory.glob("*.lean")):
        chip, modules, axioms, _ = pins.scan_file(path)
        require(chip == path.stem and chip not in report, f"Unexpected chip at {path}")
        counts = Counter()
        signatures = {key: {} for key in GROUPS}
        helpers = 0
        for mod in modules:
            key = mod.namespace
            require(key not in signatures["AIR"], f"Duplicate {chip}/{key}")
            counts.update(mod.theorems.keys())
            helpers += mod.helper is not None
            # Retain concrete variable numbers. Even a consistent renumbering
            # requires a review before a proof can move across revisions.
            signatures["AIR"][key] = (mod.fields, mod.constraint_lines, mod.defs.get("constraints"),
                                      mod.defs.get("rel"), mod.helper)
            signatures["ports"][key] = (mod.origins, mod.ports.get("inputs"), mod.ports.get("outputs"))
            signatures["assumptions"][key] = (mod.ports.get("assumed"), mod.helper,
                {name: [b for b in pins.split_binders(stmt)[0] if b.startswith("(h_")]
                 for name, stmt in mod.theorems.items()})
            signatures["statement"][key] = mod.theorems
        hashes = {k: fingerprint(v) for k, v in signatures.items()}
        hashes["assumptions"] = fingerprint([hashes["assumptions"], axioms])
        report[chip] = dict(deterministic=counts["deterministic"], selectors=counts["postconditions"],
                            opaque=helpers, hashes=hashes)
    return report


def totals(source):
    return (len(source), *(sum(entry[field] for entry in source.values())
                           for field in ("deterministic", "selectors", "opaque")))


def scanner():
    """Load pin_statements.py from the vendored tree, never from a Ziren checkout."""
    source = zirendet() / "check"
    sys.path.insert(0, str(source))
    import pin_statements as pins
    require(Path(pins.__file__).resolve() == source / "pin_statements.py",
            "Unexpected Picus statement scanner")
    return pins


def inventory(snapshot, chips):
    pins = scanner()
    old = summarize(snapshot / "generated", pins)
    new = summarize(chips, pins)
    print("chips, determinism, selectors, opaque helpers", flush=True)
    print("archive", totals(old), "current", totals(new), flush=True)
    return {"archive": old, "current": new}


if __name__ == "__main__":
    snapshot, chips, out = map(Path, sys.argv[1:])
    out.write_text(json.dumps(inventory(snapshot, chips), indent=2, sort_keys=True) + "\n")
