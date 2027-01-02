"""Replay the generated proofs of the current claims without an archived counterpart."""
import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import current
import current_inputs as inputs
from current import ALLOWED, digest, modules, require
from current_split import batch, capacity
import library
import shift

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
MACHINE = HERE.parents[1].relative_to(ROOT)
RECEIPT = HERE / "second.json"

# Determinism and selector statements per chip. The first batch and transfer.py
# cover the other 102 and 23 statements of the machine.
CLAIMS = {
    "KeccakSponge": (6, 1), "MemoryImage": (1, 0), "MemoryProgram": (1, 0),
    "ShaCompressControl": (1, 0), "ShaExtendControl": (1, 0), "U256AddSub": (2, 1),
    "U256Bitwise": (4, 1), "U256Compare": (6, 1), "U256Copy": (1, 0), "U256RevCopy": (1, 0),
    "U256Set": (1, 0), "U256Shl": (1, 1), "U256Shr": (2, 1), "U256Swap": (1, 0),
}
TOTALS = (29, 6)
THEOREMS = ("deterministic", "postconditions")
# The generated proofs of these three take 24 to 57 MB of source. shift.py writes a
# short proof of the same statement.
SHIFTS = {"U256Shl_is_plain", "U256Shr_is_plain", "U256Shr_is_sar"}

# Byte helpers with a definition in ByteTables.lean, and the proof that each is a function.
TABLES = {
    **{f"byte_{op}": (f"ZirenDet.ByteTable.bitwise .is_{op}", f"ZirenDet.ByteTable.bitwise_unique .is_{op}")
       for op in ("and", "or", "xor", "nor")},
    "byte_shr_carry": ("ZirenDet.ByteTable.shrCarry", "ZirenDet.ByteTable.shrCarry_unique"),
}
TABLE_LIBRARY = (HERE / "ByteTables").relative_to(ROOT)
SHIFT_LIBRARY = (HERE / "ShiftRow").relative_to(ROOT)
LEMMAS = [*(MACHINE / "Lookup" / name for name in ("Domain", "Extraction", "Proofs")),
          TABLE_LIBRARY, SHIFT_LIBRARY]
AUDIT_SECONDS = 1200
OPAQUE = "opaque rel : List F → List F → Prop\n"
ROW = ["(w : W)", "(hw : constraints w)"]
PAIR = ["(w w' : W)", "(hw : constraints w)", "(hw' : constraints w')",
        "(hin : inputs w = inputs w')", "(hassume : assumed w = assumed w')"]
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|picus_safe|native_decide)\b")


def strict(body, theorem):
    """Keep the generated proof and turn each admitting alternative into a failure."""
    require(len(re.findall(rf"^theorem {theorem}\b", body, re.M)) == 1, "Unexpected claim")
    if "  picus_safe (\n" in body:
        return current.strict(body)
    text, count = re.subn(r"^  \| picus_safe \((picus_det \[[\w, ]+\])\)$", r"  | \1", body, flags=re.M)
    require(count == body.count("picus_safe") and count <= 1, "Unexpected replay grammar")
    require(not BANNED.search(text), "Unexpected admission")
    return text


def premises(binders):
    """Named hypotheses beyond the constraints and the equality of the ports."""
    return [b.split()[0][1:] for b in binders if b.startswith("(h_")]


def signatures(pins, path, chip):
    actual, mods, axioms, _ = pins.scan_file(path)
    require(actual == chip and not axioms, f"Invalid declarations in {path}")
    require(len({m.namespace for m in mods}) == len(mods), f"Duplicate namespaces in {path}")
    helpers = {m.namespace: m.helper for m in mods if m.helper}
    texts = modules(path.read_text())
    result = {}
    for m in mods:
        for theorem in THEOREMS:
            if theorem not in m.theorems:
                continue
            statement = m.theorems[theorem]
            binders, conclusion = pins.split_binders(statement)
            named = premises(binders)
            plain = [b for b in binders if not b.startswith("(h_")]
            if theorem == "deterministic":
                require(conclusion == "outputs w = outputs w'" and m.ports["outputs"],
                        f"Review conclusion for {m.namespace}")
                require(plain == PAIR, f"Review binders of {m.namespace}")
            else:
                require(plain == binders == ROW and not m.ports["inputs"] and not m.ports["assumed"],
                        f"Review binders of {m.namespace}")
            layer = re.findall(r"^def layerRel \(w : W\) : Prop :=\n(?:  .*\n)+",
                               texts[m.namespace] + "\n", re.M)
            require(len(layer) == ("h_layerRel" in named), f"Review the layer relation of {m.namespace}")
            result[f"{m.namespace}.{theorem}"] = {
                "air": inputs.fingerprint([m.fields, m.constraint_lines, m.defs["constraints"]]),
                "ports": inputs.fingerprint([m.origins, m.ports, m.defs]),
                "statement": inputs.fingerprint([statement, helpers, layer]),
                "inputs": len(m.ports["inputs"]),
                "outputs": len(m.ports["outputs"]),
                "assumed": len(m.ports["assumed"]),
                # Outputs that are not already an input or assumed column of the row.
                "computed": len(set(m.ports["outputs"]) - set(m.ports["inputs"]) - set(m.ports["assumed"])),
                "premises": named,
            }
    return result


def importing(program, module):
    before = "import ZirenDet.Basic\n"
    require(program.count(before) == 1, "Unexpected imports")
    return program.replace(before, before + "import " + ".".join(module.parts) + "\n")


def tabulate(program, helpers):
    """Define each opaque helper by its table."""
    text = importing(program, TABLE_LIBRARY)
    for name in helpers:
        opaque = re.compile(rf"^namespace {name}\n\n/-- Abstract helper: [^\n]*\n[^\n]*-/\n" + re.escape(OPAQUE), re.M)
        text, count = opaque.subn(f"namespace {name}\n\ndef rel : List F → List F → Prop := {TABLES[name][0]}\n", text)
        require(count == 1, f"Unexpected helper {name}")
    require("opaque" not in text, "A helper is still opaque")
    return text


def corollary(helpers):
    """The claim without its helper premises, for a module whose helpers are tables."""
    return f"""
/-- The same conclusion with every byte helper read from the extracted table. -/
theorem deterministic_table
    {" ".join(PAIR[:3])}
    {" ".join(PAIR[3:])} :
    outputs w = outputs w' :=
  deterministic {" ".join(f"({TABLES[name][1]})" for name in helpers)} w w' hw hw' hin hassume
"""


def helpers_of(body):
    header = body[body.index("theorem deterministic\n"):].split(":= by", 1)[0]
    used = re.findall(r"^    \(h_(byte_\w+) :", header, re.M)
    require(set(used) <= TABLES.keys() and len(set(used)) == len(used), "No table for a helper")
    return used


def table_source(chip, text, key, body, data, used):
    """The replay input with only the helpers of this claim, each defined by its table."""
    relevant = {k: v for k, v in data.items() if k in used or "\nopaque rel " not in v}
    return tabulate(current.source(chip, text, key, body, relevant), used)


def job(folder, chip, key, theorem, program, body, timeout, name=None):
    name = name or f"ZirenDet.Chips.{chip}.{key}.{theorem}"
    source = folder / "Current.lean"
    if source.is_file() and source.read_text() != program:
        # An object of another input must not be imported for this claim.
        (folder / "Current.olean").unlink(missing_ok=True)
    folder.mkdir(parents=True, exist_ok=True)
    source.write_text(program)
    (folder / "Check.lean").write_text(f"import Current\n#print axioms {name}\n")
    row = dict(chip=chip, module=key, name=name, module_sha256=digest(body),
               source_sha256=digest(program), bytes=len(program.encode()))
    return folder, row, timeout


def prepare(base, generated, dest, timeout):
    """One isolated Lean input per claim, and a second one per claim with a byte helper."""
    jobs = []
    for chip, expected in CLAIMS.items():
        text = (generated / f"{chip}.lean").read_text()
        data = modules(text)
        found = []
        for theorem in THEOREMS:
            claims = [k for k, v in data.items() if re.search(rf"^theorem {theorem}\b", v, re.M)]
            found.append(len(claims))
            for key in claims:
                if key in SHIFTS:
                    original = modules((base / f"{chip}.lean").read_text())[key]
                    body = shift.prove(original)
                    program = importing(current.source(chip, text, key, body, data), SHIFT_LIBRARY)
                else:
                    body = strict(data[key], theorem)
                    program = current.source(chip, text, key, body, data)
                require(not BANNED.search(program), f"Unexpected admission in {chip}.{key}")
                jobs.append(job(dest / chip / key, chip, key, theorem, program, body, timeout))
                used = helpers_of(body) if theorem == "deterministic" else []
                if used:
                    end = f"\nend {key}\n"
                    table = table_source(chip, text, key, body, data, used)
                    require(table.count(end) == 1, f"Unexpected namespace {key}")
                    name = f"ZirenDet.Chips.{chip}.{key}.deterministic_table"
                    jobs.append(job(dest / chip / f"{key}.table", chip, key, theorem,
                                    table.replace(end, corollary(used) + end), body, timeout, name))
        require(tuple(found) == expected, f"Unexpected claims for {chip}")
    require(tuple(map(sum, zip(*CLAIMS.values()))) == TOTALS, "Unexpected claim totals")
    return sorted(jobs, key=lambda j: -j[1]["bytes"])


def correspondence(pins, base, generated, jobs):
    """Every replayed statement, relation and port list is the one Picus extracted."""
    expected = {}
    for chip in CLAIMS:
        before = signatures(pins, base / f"{chip}.lean", chip)
        require(signatures(pins, generated / f"{chip}.lean", chip) == before,
                f"Unexpected generated statement in {chip}")
        expected.update({f"ZirenDet.Chips.{chip}.{k}": v for k, v in before.items()})
    for folder, row, _ in jobs:
        name = row["name"].removesuffix("_table")
        [actual] = signatures(pins, folder / "Current.lean", row["chip"]).values()
        wanted = dict(expected[name])
        if name != row["name"]:
            # Only the meaning of the helpers may differ, so compare the rest.
            del actual["statement"], wanted["statement"]
        require(actual == wanted, f"Replay changes the current declaration {name}")
    require(len(expected) == sum(TOTALS), "Unexpected claim inventory")
    return expected


def compile_lemmas(build):
    """Add the extracted byte table, the helper relations and the shift lemmas to the library."""
    env = library.environment(build)
    for module in LEMMAS:
        path = module.with_suffix(".lean")
        (build / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, build / path)
        proc = subprocess.run(["lean", "-j1", "-DElab.async=false", "-o", module.with_suffix(".olean"), path], cwd=build,
                              env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(not proc.returncode and not current.UNSOUND.search(proc.stdout),
                f"Failed to build {module}\n{proc.stdout}")
    return {module.name: digest((build / module.with_suffix(".lean")).read_text()) for module in LEMMAS}


def report(rows, expected, lemmas):
    """Count each statement once. A table corollary only discharges premises of its claim."""
    claims = {row["name"]: row for row in rows if row["name"] in expected}
    extra = {row["name"]: row for row in rows if row["name"] not in expected}
    require(len(rows) == len(claims) + len(extra) and claims.keys() == expected.keys(),
            "Missing or duplicated result")
    require(extra.keys() == {n + "_table" for n, v in expected.items()
                             if any(p.startswith("h_byte_") for p in v["premises"])},
            "Unexpected table corollaries")
    results = {}
    for name, row in claims.items():
        results[name] = dict(expected[name], **evidence(row))
        if name + "_table" in extra:
            results[name]["table"] = evidence(extra[name + "_table"])
    return dict(generated=inputs.DERIVED, lemmas=lemmas, results=results)


def evidence(row):
    entry = dict(source=row["source_sha256"], status=row["status"], axioms=row["axioms"])
    if row["status"] != "pass":
        entry["reason"] = row["reason"]
    return entry


def validate(document):
    results = document["results"]
    kinds = tuple(sum(name.endswith("." + t) for name in results) for t in THEOREMS)
    require(document["generated"] == inputs.DERIVED and kinds == TOTALS and len(results) == sum(TOTALS),
            "Expected the 29 determinism and six selector claims")
    for name, row in results.items():
        checks = [row] + ([row["table"]] if "table" in row else [])
        require(all(c["status"] == "pass" and set(c["axioms"]) <= ALLOWED for c in checks),
                f"No audited proof of {name}")
        require(("table" in row) == any(p.startswith("h_byte_") for p in row["premises"]),
                f"Review the helper premises of {name}")


def reaudit(job):
    """Audit an object that an interrupted or overloaded run has already compiled."""
    folder, row, _ = job
    result = subprocess.run(["lean", "-j1", "-DElab.async=false", "Check.lean"], cwd=folder, text=True, timeout=AUDIT_SECONDS,
                            env=dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), os.environ["LEAN_PATH"]))),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(not result.returncode, f"Audit failed for {row['name']}\n{result.stdout[:300]}")
    require(not current.UNSOUND.search((folder / "build.log").read_text()), f"Unsound build of {row['name']}")
    row.pop("reason", None)
    row.update(status="pass", axioms=current.audited_axioms(result.stdout, row["name"]),
               object_sha256=current.object_digest(folder))
    print("AUDITED", row["name"], flush=True)
    return row


def replay(jobs, lean4, pins, args):
    """Build what has no object yet. Audits get a longer limit than in the first batch,
    since importing Mathlib can take minutes on a host short of memory."""
    compiled = [job for job in jobs if (job[0] / "Current.olean").is_file()]
    rows = [reaudit(job) for job in compiled]
    todo = [job for job in jobs if job not in compiled]
    built = {row["name"]: row for row in
             batch(todo, lean4, pins, args.workers, lambda: None, reserve=args.reserve_gib)} if todo else {}
    for job in todo:
        row = built[job[1]["name"]]
        late = row["status"] == "timeout" and row["reason"].startswith("audit exceeded")
        rows.append(reaudit((job[0], row, job[2])) if late else row)
    return sorted(rows, key=lambda row: row["name"])


def start(args):
    """Authenticate the sources and build the support library for one run."""
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.37.0," in version, "Run in the pinned Lake environment")
    args.output.mkdir(parents=True, exist_ok=True)
    root = args.resume.resolve() if args.resume else Path(tempfile.mkdtemp(dir=args.output.resolve(), prefix="run-"))
    print("Replay directory", root, flush=True)
    lean4, archive, base, generated = inputs.inputs(root, args.stage)
    build = root / "support"
    graph = library.prepare(lean4, build, audit_only=bool(args.resume))
    with (root / "library.log").open("w") as log, redirect_stdout(log):
        if not args.resume:
            library.compile_library(build, graph, args.workers)
        library.audit(build, graph)
    lemmas = compile_lemmas(build)
    os.environ["LEAN_PATH"] = library.environment(build)["LEAN_PATH"]
    return root, lean4, archive, base, generated, lemmas


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=3)
    p.add_argument("--timeout", type=int, default=1800, help="seconds per Lean build")
    p.add_argument("--output", type=Path, default=inputs.WORK / "second-dets")
    p.add_argument("--stage", type=Path, help="reuse checked derived/ containing base/ and ZirenDet/")
    p.add_argument("--resume", type=Path, help="continue this run directory and audit its objects again")
    p.add_argument("--reserve-gib", type=int, default=0, help="defer new jobs below this MemAvailable")
    p.add_argument("--only", nargs="+", help="module names to replay, without comparing the receipt")
    p.add_argument("--run-file", type=Path, help="publish the run path after every claim passes")
    p.add_argument("--record", action="store_true", help="write a new receipt for review")
    args = p.parse_args()
    require(args.workers > 0 and args.timeout > 0 and args.reserve_gib >= 0, "Use positive limits")
    require(not (args.only and args.record), "A partial run cannot be recorded")
    require(capacity(args.workers, None, args.reserve_gib) > 0, "Insufficient memory")
    if not (args.record or args.only):
        validate(json.loads(RECEIPT.read_text()))
    root, lean4, archive, base, generated, lemmas = start(args)
    jobs = prepare(base, generated, root / "direct", args.timeout)
    pins = inputs.scanner(lean4, archive, base)
    expected = correspondence(pins, base, generated, jobs)
    if args.only:
        jobs = [j for j in jobs if j[0].name in args.only or j[1]["module"] in args.only]
        require(jobs, "No such module")
    rows = replay(jobs, lean4, pins, args)
    (root / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
    passed = sum(row["status"] == "pass" for row in rows)
    print(f"Audited {passed}/{len(rows)} Lean inputs")
    if passed != len(rows):
        return 1
    if args.only:
        return 0
    document = report(rows, expected, lemmas)
    validate(document)
    text = json.dumps(document, sort_keys=True, indent=2) + "\n"
    (root / "second.json").write_text(text)
    if args.record:
        current.replace_text(RECEIPT, text)
    else:
        require(RECEIPT.read_text() == text, "Second batch receipt changed")
    if args.run_file:
        current.publish(args.run_file, root)
    print(f"PASS {TOTALS[0]} determinism and {TOTALS[1]} selector claims on {len(CLAIMS)} chips")
    return 0


if __name__ == "__main__":
    sys.exit(main())
