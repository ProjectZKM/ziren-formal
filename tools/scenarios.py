"""Evaluate conjunctive Given/When/Then rules on a finite partition of traces."""
from collections import Counter
from itertools import combinations

STATES = ("covered", "missing", "conflict", "violation", "infeasible", "unknown")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(rules, guards, effects):
    """A missing predicate in a short-circuited trace is distinct from false."""
    ids = set()
    for rule in rules:
        require(set(rule) == {"id", "given", "when", "then"}, "Invalid scenario fields")
        key, entry = rule["id"], rule["when"]
        require(isinstance(key, str) and key.strip() and key not in ids, f"Invalid scenario id {key}")
        ids.add(key)
        require(entry in guards, f"Unknown entry {entry}")
        clause = rule["given"]
        require(isinstance(clause, dict) and clause.keys() <= guards[entry] and
                all(type(value) is bool for value in clause.values()), f"Invalid Given in {key}")
        out = rule["then"]
        require(isinstance(out, dict) and set(out) == {"commit", "writes"} and
                type(out["commit"]) is bool and isinstance(out["writes"], list) and
                all(name in effects for name in out["writes"]) and
                (out["commit"] or not out["writes"]), f"Invalid Then in {key}")


def applies(rule, region):
    return rule["when"] == region["entry"] and all(
        region["facts"].get(field) is value for field, value in rule["given"].items())


def evaluate(region, rules):
    """Keep overlap, conflicting requirements and observed disagreement separate."""
    matches = [q for q in rules if applies(q, region)]
    status = region["reachability"]
    require(status in {"witness", "infeasible", "unknown"}, "Invalid reachability")
    conflicts, violations = [], []
    if status == "witness":
        conflicts = [[a["id"], b["id"]] for a, b in combinations(matches, 2)
                     if a["then"] != b["then"]]
        violations = [q["id"] for q in matches if q["then"] != region["observed"]]
        if not matches:
            status = "missing"
        elif conflicts:
            status = "conflict"
        elif violations:
            status = "violation"
        else:
            status = "covered"
    return dict(region, status=status, matches=[q["id"] for q in matches],
                conflicts=conflicts, violations=violations)


def result(rule, regions):
    name = rule["id"]
    selected = [r for r in regions if name in r["matches"]]
    conflicts = [r["index"] for r in selected if any(name in pair for pair in r["conflicts"])]
    violations = [r["index"] for r in selected if name in r["violations"]]
    if conflicts:
        status = "conflict"
    elif violations:
        status = "violation"
    elif not selected or any(r["status"] == "unknown" for r in selected):
        status = "unknown"
    elif all(r["status"] == "infeasible" for r in selected):
        status = "unreachable"
    else:
        status = "covered"
    return dict(id=name, entry=rule["when"], status=status, given=rule["given"], then=rule["then"],
                indices=[r["index"] for r in selected], conflicts=conflicts, violations=violations)


def analyze(regions, spec, guards, effects):
    require(set(spec) == {"schema_version", "scenarios"} and
            type(spec["schema_version"]) is int and spec["schema_version"] == 1,
            "Unsupported scenario schema")
    rules = spec["scenarios"]
    require(isinstance(rules, list), "Expected a scenario list")
    validate(rules, guards, effects)
    keys = {(r["entry"], r["index"]) for r in regions}
    require(len(keys) == len(regions) and {entry for entry, _ in keys} == guards.keys(),
            "Duplicate regions or missing entries")
    checked = [evaluate(r, rules) for r in regions]
    counts = Counter(r["status"] for r in checked)
    return {"schema_version": 1, "summary": {status: counts[status] for status in STATES},
            "regions": checked, "scenarios": [result(q, checked) for q in rules]}
