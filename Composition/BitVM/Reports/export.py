"""Export validated GOAT BitVM evidence and a data-only transition graph."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import tomllib

from Composition.BitVM.History import replay
from Composition.BitVM.Regions.check import catalog, require
from Composition.BitVM.SemanticDiff import compare

BITVM = Path(__file__).resolve().parent.parent
ROOT = BITVM.parents[1]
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
            require(type(row["commit"]) is bool, "Invalid commit indicator")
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


# Center positions in each layout. Indices are stable even if the search
# depth leaves some states without witnesses.
NODES = (
    ("Initial", 80, (60, 78), (86, 66)),
    ("Pending", 93, (189, 78), (257, 66)),
    ("Withdrawable", 117, (333, 78), (257, 147)),
    ("Graph posted", 116, (484, 78), (86, 147)),
    ("Initialized", 108, (642, 78), (86, 230)),
    ("Canceled", 99, (484, 178), (257, 230)),
    ("Processing", 110, (642, 178), (86, 314)),
)

# Path coordinates and label centers, indexed by the projected state pair.
ROUTES = {
    (0, 1): ("Request", ("M100 78 H137.5", 124.5, 119), ("M126 66 H205", 166, 55)),
    (1, 2): ("Post data", ("M235.5 78 H269.5", 261, 119), ("M257 85 V124", 291, 108)),
    (2, 3): ("Post graph", ("M391.5 78 H421", 408.5, 119), ("M198 147 H149", 174, 116)),
    (3, 4): ("Initialize", ("M542 78 H583", 563, 46), ("M86 166 V207", 121, 190)),
    (4, 5): ("Cancel", ("M600 97 V114 Q600 124 590 124 H480 Q470 124 470 134 V156", 528, 117),
             ("M140 220 H203", 172, 209)),
    (5, 4): ("Retry", ("M500 159 V153 Q500 141 512 141 H604 Q616 141 616 129 V101", 558, 157),
             ("M208 241 H145", 176, 257)),
    (4, 6): ("Proceed", ("M642 97 V155", 670, 134), ("M86 249 V291", 121, 273)),
}


def state_index(sample):
    """Project a Gateway snapshot in the same order as Regions/Generate.lean."""
    try:
        withdraw = sample["withdraw"][0]
        graph = sample["graph"][0]
        pegin = sample["pegins"][0][0]
    except (KeyError, IndexError, TypeError) as exc:
        raise ValueError("Invalid Gateway snapshot") from exc
    require(isinstance(withdraw, str) and isinstance(pegin, str)
            and type(graph) is int and graph >= 0, "Invalid Gateway snapshot")
    require(pegin in {f"PeginStatus.{name}" for name in compare.PEGINS}, "Invalid peg-in state")
    if withdraw != "WithdrawStatus.none":
        states = {"WithdrawStatus.initialized": 4, "WithdrawStatus.canceled": 5, "WithdrawStatus.processing": 6}
        require(withdraw in states, "Unmapped withdrawal state")
        return states[withdraw]
    if graph:
        return 3
    states = {"PeginStatus.none": 0, "PeginStatus.pending": 1, "PeginStatus.withdrawable": 2}
    require(pegin in states, "Unmapped peg-in state")
    return states[pegin]


def route(a, b, entry):
    if a == b:
        def loop(x, y):
            return (f"M{x - 19} {y - 19}c-19-35 57-35 38-2", x, y - 53)
        labels = {"unlockOperatorStake": "Unlock", "answerPeginRequest": "Answer"}
        require(entry in labels, "Unmapped self transition")
        return labels[entry], loop(*NODES[a][2]), loop(*NODES[a][3])
    require((a, b) in ROUTES, "Unmapped Gateway transition")
    return ROUTES[a, b]


def topology(rows):
    def line(d, x, y):
        return dict(d=d, x=x, y=y)

    nodes = [dict(name=name, width=width, wide=list(wide), compact=list(compact))
             for name, width, wide, compact in NODES]
    edges = []
    for i, ((entry, _), row) in enumerate(rows):
        if not row["commit"] or "sample" not in row:
            continue
        sample = row["sample"]
        a, b = state_index(sample["before"]), state_index(sample["after"])
        label, wide, compact = route(a, b, entry)
        edges.append(dict(a=a, b=b, i=i, name=entry, label=label, wide=line(*wide), compact=line(*compact)))
    points = {e[key] for e in edges for key in ("a", "b")}
    selected = 4 if 4 in points else edges[0]["a"] if edges else None
    return dict(nodes=nodes, edges=edges, selected=selected,
                viewBox={"wide": "0 0 724 215", "compact": "0 0 342 356"},
                description="Nodes group observed states by the first peg-in status, graph presence "
                            "and withdrawal status. Multiple concrete states can share one node.")


def collect(revision, scenarios=None, diff=None, trace=None, regions=REGIONS):
    """Return GOAT project evidence, leaving project metadata to the registry."""
    require(re.fullmatch("[0-9a-f]{40}", revision), "Expected a full source revision")
    data = replay.load(regions)
    require(all(type(data[k]) is int and data[k] >= 0 for k in ("depth", "states", "inputs")),
            "Invalid search parameters")
    graph = topology(sections(data))
    files = {"regions": regions, "coverage": COVERAGE, "claims": ROOT / "STATUS.md",
             "scenarios": scenarios, "comparison": diff, "history": trace}
    return {
        "regions": data, "coverage": coverage(data), "properties": properties(), "models": list(models()),
        "scenarios": scenario_rows(replay.load(scenarios), data, regions) if scenarios else None,
        "comparison": differences(replay.load(diff)) if diff else None,
        "history": history(replay.load(trace)) if trace else None,
        "hashes": {k: digest(v) for k, v in files.items() if v},
        "topology": graph,
    }
