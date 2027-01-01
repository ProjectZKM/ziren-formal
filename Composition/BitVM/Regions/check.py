"""Check projected Gateway regions and certify the generated inputs in Lean."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REPORT = HERE / "regions.json"
NS = "Composition.BitVM.Regions"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CORE = [
    "entries_complete", "entries_unique", "catalog_size", "status_member", "tests_member",
    "no_duplicates", "follows_iff", "coverage", "exclusive", "partition",
    "commits", "filtered", "outcome", "reachable_bound", "reachable_region",
    "replay_reachable", "witnessed", "impossible",
]


def require(test, message):
    if not test:
        raise ValueError(message)


def lean(*args):
    result = subprocess.run(["lean", "-j2", *args], cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    require(result.returncode == 0 and not re.search(r"sorryAx|declaration uses .sorry|: error", result.stdout),
            result.stdout)
    return result.stdout


def generate(depth):
    return json.loads(lean("--run", HERE / "Generate.lean", str(depth)))


def catalog(data):
    entries = [p["entry"] for p in data["programs"]]
    require(len(set(entries)) == len(entries) == 8, "Expected eight distinct Gateway programs")
    found = {}
    for program in data["programs"]:
        name = program["entry"]
        require(re.fullmatch(r"[a-zA-Z0-9_]+", name), "Invalid entry name")
        for row in program["regions"]:
            checks = row["tests"]
            ops = program["ops"]
            require(len(checks) <= len(ops), "Trace exceeds program length")
            if row["commit"]:
                require(len(checks) == len(ops), "Commit with missing suffix")
            else:
                require(checks and checks[-1], "Rejected without a guard")
            effects = [op for op, tests in zip(ops, checks) if not tests] if row["commit"] else []
            require(row["writes"] == effects, "Unexpected committed effects")
            if "sample" in row and not effects:
                sample = row["sample"]
                require(sample["before"] == sample["after"], "Effect-free call changed the snapshot")
            key = (name, json.dumps(checks), row["commit"])
            require(key not in found, "Duplicate region")
            found[key] = row
    return found


def constructor(parts):
    return "⟨" + ", ".join(parts) + "⟩"


def value(values):
    require(len(values) == 4 and all(type(v) is int and 0 <= v < 256 for v in values),
            "Bad representative")
    return constructor(map(str, values))


def proof_cases(rows):
    # Encode data only. The imported classifier and replay semantics check every certificate.
    for index, ((name, checks, commit), row) in enumerate(rows.items()):
        outcome = constructor([checks, json.dumps(commit)])
        goal = f"Available .{name} {outcome}"
        if row["status"] == "infeasible":
            yield f"excluded{index}", f"¬ {goal}", "impossible _ _ (by decide)"
            continue
        require(row["status"] == "witness" and row["sample"]["validated"], "Unresolved region")
        sample = row["sample"]
        calls = []
        for entry, fields in reversed(sample["history"]):
            require(re.fullmatch(r"[a-zA-Z0-9_]+", entry), "Bad prefix entry")
            calls.append(constructor(["." + entry, value(fields)]))
        args = f"[{', '.join(calls)}] {value(sample['input'])}"
        yield f"witness{index}", goal, f"witnessed {args} _ _ (by decide)"
        flipped = constructor([checks, json.dumps(not commit)])
        yield f"opposite{index}", f"validates {args} .{name} {flipped} = false", "by decide"


def audit(rows):
    lines = [f"import {NS}.Samples", f"namespace {NS}", "set_option maxRecDepth 4096"]
    names = list(CORE)
    for name, goal, proof in proof_cases(rows):
        lines.append(f"theorem {name} : {goal} := {proof}")
        names.append(name)
    lines += [f"#print axioms {name}" for name in names]
    lines.append(f"end {NS}")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Witnesses.lean"
        path.write_text("\n".join(lines) + "\n")
        output = lean(path)
    reports = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])$", output, re.M)
    require(Counter(key for key, _ in reports) == Counter(f"{NS}.{n}" for n in names),
            "Missing or duplicated region audit")
    for key, axioms in reports:
        require({a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED,
                f"Unexpected axiom for {key}")
    return len(reports)


def render(value, depth=0):
    """Keep short input tuples and storage snapshots on one line."""
    single = json.dumps(value, sort_keys=True)
    if len(single) <= 154 or not isinstance(value, (list, dict)):
        return single
    if isinstance(value, dict):
        left, right = "{", "}"
        items = [json.dumps(k) + ": " + render(v, depth + 1) for k, v in sorted(value.items())]
    else:
        left, right = "[", "]"
        items = [render(v, depth + 1) for v in value]
    pad = "\n" + "  " * depth
    return left + pad + "  " + ("," + pad + "  ").join(items) + pad + right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the audited report")
    args = parser.parse_args()
    data = generate(8)
    rows = catalog(data)
    require(Counter(r["status"] for r in rows.values()) == {"witness": 26, "infeasible": 3},
            "Review the region inventory")
    shallow = catalog(generate(0))
    require(rows.keys() == shallow.keys(), "Search depth changed the partition")
    missing = {k for k, v in shallow.items() if v["status"] == "unknown"}
    require(len(missing) == 18 and all(rows[k]["status"] == "witness" for k in missing),
            "Bounded search misses must remain unknown")
    reports = audit(rows)
    text = render(data) + "\n"
    require(json.loads(text) == data, "Region output failed its JSON round trip")
    if args.write:
        REPORT.write_text(text)
    require(REPORT.read_text() == text, "Region report changed")
    print(f"PASS 8 entries, 29 regions, 26 reachable, 3 excluded, {reports} axiom reports")


if __name__ == "__main__":
    main()
