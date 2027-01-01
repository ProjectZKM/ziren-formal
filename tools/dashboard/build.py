"""Render an offline project dashboard from repository reports and optional run artifacts."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from Composition.BitVM.History import replay
from Composition.BitVM.Regions.check import catalog, require
from Composition.BitVM.SemanticDiff import compare

BITVM = ROOT / "Composition/BitVM"
STAKE = ROOT / "Projects/BitVML2Contracts/Lifecycle"
REGIONS = BITVM / "Regions/regions.json"
COVERAGE = BITVM / "Coverage/coverage.tsv"
STATUS = ("covered", "missing", "conflict", "violation", "infeasible", "unknown")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def sections(data):
    catalog(data)
    for program in data["programs"]:
        for i, row in enumerate(program["regions"]):
            status = row["status"]
            require(status in {"witness", "infeasible", "unknown"}, "Invalid reachability")
            if status == "witness":
                require(row["sample"]["validated"] is True, "Unvalidated example")
            else:
                require("sample" not in row, "Unexpected witness")
            yield (program["entry"], i), row


def coverage(data, path=COVERAGE):
    with path.open(newline="") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    sites = {(program["entry"], i): op.split()[0].split(".")[1]
             for program in data["programs"] for i, op in enumerate(program["ops"])
             if any(len(row["tests"]) > i and row["tests"][i] for row in program["regions"])}
    for row in rows:
        for key in ("op", "pass", "fail", "addedPass", "addedFail"):
            row[key] = int(row[key])
            require(row[key] >= 0, "Negative coverage count")
        op = sites.pop((row["entry"], row["op"]), None)
        require(op == row["guard"].split(".")[0], "Coverage site does not match the region catalog")
        require(row["rejectionSetup"] in {"calls", "synthetic", "-"}, "Unknown rejection setup")
        require(bool(row["addedFail"]) == (row["rejectionSetup"] != "-"), "Missing rejection origin")
    require(not sites, "Incomplete coverage table")
    return rows


def scenario_rows(report, data, region_file=REGIONS):
    regions = dict(sections(data))
    require(report["schema_version"] == 1, "Expected scenario schema 1")
    inputs = report["inputs"]
    control = report.get("control")
    if control is None:
        fingerprint = digest(region_file)
        require(inputs["encoding"] == "file-bytes", "Unexpected scenario input encoding")
    else:
        require(control in {"missing", "overlap", "conflict", "violation", "unknown"}
                and inputs["encoding"] == "canonical-json", "Unexpected scenario control")
        canonical = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
        fingerprint = sha256(canonical).hexdigest()
    require(inputs["regions_sha256"] == fingerprint and inputs["depth"] == data["depth"],
            "Scenario report describes a different catalog")
    require(len(regions) == len(report["regions"]), "Incomplete scenario analysis")
    rules = {s["id"]: s for s in report["scenarios"]}
    require(len(rules) == len(report["scenarios"]), "Duplicate scenario rule")
    for rule in rules.values():
        require(isinstance(rule["id"], str) and rule["entry"] in compare.ENTRIES
                and isinstance(rule["given"], dict) and isinstance(rule["then"], dict),
                "Invalid scenario rule")
        expected = [r["index"] for r in report["regions"]
                    if rule["entry"] == r["entry"] and rule["id"] in r["matches"]]
        require(expected == rule["indices"], "Inconsistent scenario cross-references")
    for row in report["regions"]:
        key = (row["entry"], row["index"])
        require(type(key[1]) is int and key in regions, "Duplicate or unknown scenario region")
        current = regions.pop(key)
        require(row["reachability"] == current["status"]
                and row["observed"]["commit"] is current["commit"], "Inconsistent scenario evidence")
        status = row["status"]
        require(status in STATUS, "Unknown scenario status")
        require(isinstance(row["conflicts"], list) and isinstance(row["violations"], list),
                "Invalid scenario findings")
        if current["status"] == "witness":
            require(status != "infeasible", "A witness contradicts the exclusion")
        else:
            require(status == current["status"], "Unjustified scenario classification")
        require(isinstance(row["matches"], list)
                and all(m in rules and rules[m]["entry"] == row["entry"] for m in row["matches"]),
                "Invalid scenario references")
        if current["status"] == "witness":
            outcome = ("missing" if not row["matches"] else "conflict" if row["conflicts"]
                       else "violation" if row["violations"] else "covered")
            require(status == outcome, "Incorrect complement or classification")
    require(set(report["summary"]) == set(STATUS), "Unexpected scenario counts")
    for status in STATUS:
        n = sum(row["status"] == status for row in report["regions"])
        require(n == report["summary"][status], f"Stale scenario count for {status}")
    return report


def differences(report):
    for rev in (report["base"], report["candidate"]):
        require(re.fullmatch("[a-f0-9]{40}", rev["commit"]) and
                re.fullmatch("[a-f0-9]{64}", rev["program_sha256"]), "Bad version identity")
    require(report["matrix_sha256"] == digest(compare.MATRIX), "Different comparison matrix")
    require(report["compared"] == len(compare.CASES), "Supply a full comparison, not one case")
    cases = report["cases"]
    keys = {(r["entry"], r["fixture"], r["pegin"], r["withdrawal"]) for r in cases}
    require(keys <= compare.CASES and len(keys) == len(cases) == report["differences"],
            "Inconsistent revision comparison")
    for r in cases:
        require(r["changed"] and r["changed"] == list(compare.changes(r["before"], r["after"])),
                "Invalid observation changes")
    require(report["conditions"] == list(compare.summarize(cases)), "Invalid change groups")
    return report


def history(trace):
    plan = replay.profile()
    rows = replay.expected(plan)
    verdict = replay.compare(trace, plan, rows)
    # Do not render unbound input, and stringify uint256 values before JavaScript reads them.
    limit = verdict.get("index", len(rows)) + int(verdict["result"] == "Mismatch")
    calls = []
    for i, cmd in enumerate(plan["calls"][:limit]):
        calls.append({**cmd, "amount": str(cmd["amount"]),
                      "expected": list(map(str, rows[i])),
                      "actual": list(map(str, trace["calls"][i]["observed"]))})
    return {"result": verdict["result"], "reason": verdict.get("reason"),
            "index": verdict.get("index"), "calls": calls, "fields": replay.FIELDS,
            "binding": plan["binding"], "evidence": plan["evidence"]}


def models():
    # Exact source previews only. No business semantics are inferred from Lean text.
    for title, path, scope in [
        ("Gateway", BITVM / "Machine/Extraction.lean",
         "Eight projected entry programs with ordered checks and storage effects. Settlement is separate."),
        ("StakeManagement", STAKE / "Extracted.lean",
         "Eight entry points compiled from the Solidity AST. Token transfers use an abstract token."),
        ("Atomic execution", BITVM / "Execution/Model.lean",
         "A transaction couples the two states. External results and call order are explicit inputs."),
    ]:
        yield dict(title=title, scope=scope, source=path.read_text(), path=str(path.relative_to(ROOT)))


def properties():
    claims = tomllib.loads((ROOT / "claims.toml").read_text())["claims"]
    status = (ROOT / "STATUS.md").read_text()
    results = []

    def prop(name, path, description, group):
        lines = path.read_text().splitlines()
        line, = [i for i, s in enumerate(lines, 1) if s.startswith(f"theorem {name} ")]
        results.append(dict(name=name, path=str(path.relative_to(ROOT)), line=line,
                            description=description, group=group))

    gate = ROOT / "Claims/Gateway.lean"
    for name in re.findall(r"^theorem (\w+)", gate.read_text(), re.M):
        key = "Formal." + name
        require(f"|`{key}`|{claims[key]}|" in status, f"Missing status for {name}")
        prop(name, gate, claims[key], "Gateway")
    audit = (STAKE / "Audit.lean").read_text()
    for name, file, description in [
        ("locked_le_total", "Invariants", "Locked funds never exceed an operator’s total stake."),
        ("configuration_fixed", "Invariants", "A successful initialization fixes the token and the Gateway."),
        ("registry_inverse", "Invariants", "Each registered public key has a unique owner from blank storage."),
        ("stake_covered", "Accounting", "Custody covers each operator’s stake under exact transfers and passive external changes."),
    ]:
        require(f"#print axioms Stake.Lifecycle.{name}\n" in audit, f"Missing audit for {name}")
        prop(name, STAKE / f"{file}.lean", description, "StakeManagement")
    return results


# These are explicit slices of the registered claims. Only GOAT has execution reports here.
PORTFOLIO = {
    "metis": ("Metis Bridge", "ProjectZKM/ziren-metis", ("Encoding",),
              "Range encoding and verification key serialization.",
              "The selected proofs cover byte encodings. Accepted ranges, Applied origins, message delivery and reserves require separate evidence.",
              "make proof"),
    "ziren": ("Ziren zkVM", "ProjectZKM/Ziren",
              ("Memory", "CoreBalance", "Normalize", "Programs", "Recursion", "Lowering", "Composition", "WrapOuter"),
              "Selected memory, lookup, recursive program and wrapper claims.",
              "These statements have local hypotheses. They do not establish full VM correctness or the soundness of the proof system.",
              "make proof check-vm check-recursion-programs"),
    "fleet": ("ZKM Fleet", "ProjectZKM/zkm-fleet", ("Fleet", "Placement"),
              "GPU allocation, lease confirmation, placement, preemption and retry.",
              "The model assumes serialized ledger updates and valid snapshots. Resource safety alone does not guarantee progress or physical availability.",
              "make proof check-fleet"),
}


def registered_projects(revision):
    claims = tomllib.loads((ROOT / "claims.toml").read_text())["claims"]
    status = (ROOT / "STATUS.md").read_text().splitlines()
    audit = (ROOT / "tests/Audit.lean").read_text().splitlines()
    pins = replay.load(ROOT / "sources.json")
    seen = set()
    for key, (label, source, modules, scope, limits, command) in PORTFOLIO.items():
        pin = pins[source]["rev"]
        require(re.fullmatch("[a-f0-9]{40}", pin), f"Invalid source pin for {source}")
        properties = []
        files = ["claims.toml", "STATUS.md", "tests/Audit.lean", "sources.json"]
        for group in modules:
            path = f"Claims/{group}.lean"
            files.append(path)
            start = len(properties)
            for line, text in enumerate((ROOT / path).read_text().splitlines(), 1):
                match = re.match(r"^(?:public )?(?:theorem|alias) (\w+)\b", text)
                if not match:
                    continue
                name = match[1]
                full = f"Formal.{name}"
                require(full not in seen, f"Duplicate assignment for {full}")
                seen.add(full)
                check = f"#print axioms {full}"
                require(audit.count(check) == 1, f"Missing or duplicate audit for {full}")
                prefix = f"|`{full}`|{claims[full]}|"
                row, = [s for s in status if s.startswith(prefix)]
                properties.append(dict(group=group, name=name, description=claims[full], path=path,
                                       line=line, audit_line=audit.index(check) + 1,
                                       status_line=status.index(row) + 1, axioms=row[len(prefix):].rstrip("|")))
            require(len(properties) > start, f"No registered statements in {path}")
        yield key, dict(label=label, revision=revision, scope=scope, limits=limits, command=command,
                        repository=source, pin=pin, properties=properties, runs=None,
                        hashes={path: digest(ROOT / path) for path in files})


def snapshot(revision, scenarios=None, diff=None, trace=None, regions=REGIONS):
    require(re.fullmatch("[0-9a-f]{40}", revision), "Expected a full source revision")
    data = replay.load(regions)
    require(all(type(data[k]) is int and data[k] >= 0 for k in ("depth", "states", "inputs")),
            "Invalid search parameters")
    list(sections(data))
    files = {"regions": regions, "coverage": COVERAGE, "claims": ROOT / "STATUS.md",
             "scenarios": scenarios, "comparison": diff, "history": trace}
    goat = {"label": "GOAT BitVM Bridge", "revision": revision, "regions": data,
            "coverage": coverage(data), "properties": properties(), "models": list(models()),
            "scenarios": scenario_rows(replay.load(scenarios), data, regions) if scenarios else None,
            "comparison": differences(replay.load(diff)) if diff else None,
            "history": history(replay.load(trace)) if trace else None,
            "hashes": {k: digest(v) for k, v in files.items() if v}}
    return {"schema_version": 2, "projects": {"goat": goat, **dict(registered_projects(revision))}}


def render(data):
    body = (HERE / "index.html").read_text()
    encoded = json.dumps(data, ensure_ascii=True, allow_nan=False, separators=(",", ":")).replace("<", "\\u003c")
    return (body.replace("/* STYLE */", (HERE / "style.css").read_text())
            .replace("/* APP */", (HERE / "app.js").read_text())
            .replace("/* DATA */", encoded))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="Full repository commit for a git archive")
    parser.add_argument("--regions", type=Path, default=REGIONS)
    parser.add_argument("--scenarios", type=Path)
    parser.add_argument("--diff", type=Path)
    parser.add_argument("--history", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / ".work/dashboard.html")
    args = parser.parse_args()
    revision = args.revision or subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    canonical = BITVM / "Scenarios/report.json"
    data = snapshot(revision, args.scenarios or (canonical if canonical.exists() else None),
                    args.diff, args.history, args.regions)
    html = render(data)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(html)
    print(f"Wrote {args.output} for {', '.join(data['projects'])}")


if __name__ == "__main__":
    main()
