"""Certify the reviewed suite and compare its report with the Lean partition."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from discover import (CATALOG, ENTRIES, GUARDS, HERE, REPORT, SPEC, WRITES, complete,
                      control, read, require, review)

NS = "Composition.BitVM.Scenarios"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TESTS = {name: (op, n) for op, fields in GUARDS.items() for n, name in enumerate(fields)}


def literal(value):
    require(type(value) is bool, "Expected a Boolean")
    return "true" if value else "false"


def items(values):
    return "[" + ", ".join(values) + "]"


def typed(rule):
    # No scenario text is evaluated as code. Only closed Machine.Op constants,
    # checked Booleans and numeric test positions enter the Lean expressions.
    conditions = []
    for key, value in rule["given"].items():
        op, index = TESTS[key]
        conditions.append(f"⟨{op}, {index}, {literal(value)}⟩")
    out = rule["then"]
    writes = items(WRITES[key] for key in out["writes"])
    return f"⟨{items(conditions)}, {literal(out['commit'])}, {writes}⟩"


def certificates(data, spec, report):
    lines = [f"import {NS}.Policy", "open Composition.BitVM Composition.BitVM.Machine",
             "open Composition.BitVM.Regions", f"namespace {NS}", "set_option maxRecDepth 4096"]
    names = ["policy_sound", "exclusion_sound"]

    def certify(claim):
        name = f"case{len(names)}"
        names.append(name)
        lines.append(f"theorem {name} : {claim} := by decide")

    rules = spec["scenarios"]
    definitions = {q["id"]: f"rule{i}" for i, q in enumerate(rules)}
    for q in rules:
        lines.append(f"def {definitions[q['id']]} : Rule := {typed(q)}")
    for entry in ENTRIES:
        subset = items(definitions[q["id"]] for q in rules if q["when"] == entry)
        certify(f"checks .{entry} {subset} = true")
        for rule in report["scenarios"]:
            if rule["entry"] == entry and rule["status"] == "unreachable":
                certify(f"unreachable .{entry} {definitions[rule['id']]} = true")
        program, = [p for p in data["programs"] if p["entry"] == entry]
        actual = [r for r in report["regions"] if r["entry"] == entry]
        for i, (r, row) in enumerate(zip(actual, program["regions"], strict=True)):
            require(r["index"] == i, "Unexpected region order")
            tests = items(items(map(literal, step)) for step in row["tests"])
            path = f"⟨{tests}, {literal(row['commit'])}⟩"
            matches = items(definitions[key] for key in r["matches"])
            expected = items(WRITES[w] for w in r["observed"]["writes"])
            certify(f"(regions (program .{entry}))[{i}]? = some {path} ∧ "
                    f"selected .{entry} {subset} {path} = {matches} ∧ "
                    f"excluded .{entry} {path} = {literal(r['status'] == 'infeasible')} ∧ "
                    f"effects (program .{entry}) {path} = {expected}")

    for variant in ["missing", "overlap", "conflict", "violation"]:
        _, altered = control(data, spec, variant)
        subset = items(typed(q) for q in altered["scenarios"] if q["when"] == "proceedWithdraw")
        certify(f"checks .proceedWithdraw {subset} = {literal(variant == 'overlap')}")

    lines += [f"#print axioms {n}" for n in names]
    lines.append(f"end {NS}")
    return names, "\n".join(lines) + "\n"


def audit(names, source):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Suite.lean"
        path.write_text(source)
        proc = subprocess.run(["lean", "-j2", path], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, cwd=HERE.parents[2])
    output = proc.stdout
    require(proc.returncode == 0 and not re.search(r"sorryAx|declaration uses .sorry|: error", output),
            output)
    results = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])$", output, re.M)
    require(Counter(key for key, _ in results) == Counter(f"{NS}.{n}" for n in names),
            "Unexpected or missing scenario certificate")
    for name, axioms in results:
        require({s.strip() for s in axioms.split(",") if s.strip()} <= ALLOWED,
                f"Unexpected axiom for {name}")
    return len(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the reviewed report")
    parser.add_argument("--emit-lean", type=Path, help="save the audited finite certificates")
    args = parser.parse_args()
    report = review(SPEC)
    require(complete(report), f"Review scenario findings {report['summary']}")
    require(Counter(q["status"] for q in report["scenarios"]) == {"covered": 24, "unreachable": 2}
            and report["summary"]["covered"] == 26 and report["summary"]["infeasible"] == 3,
            "Unexpected scenario inventory")
    subprocess.run([sys.executable, HERE / "test_discovery.py"], check=True)
    names, source = certificates(read(CATALOG), read(SPEC), report)
    count = audit(names, source)
    if args.emit_lean:
        require(not args.emit_lean.exists(), "Choose a new path for the Lean certificates")
        args.emit_lean.write_text(source)
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write:
        REPORT.write_text(text)
    require(REPORT.read_text() == text, "Regenerate the reviewed scenario report")
    print(f"PASS 26 witnessed regions, 3 exclusions, 2 unreachable scenarios, {count} axiom reports")


if __name__ == "__main__":
    main()
