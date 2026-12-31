"""Discharge the byte premises of the first batch with the extracted table.

Of the 102 claims in current.json, 32 assume that a byte helper is a function.
For 30 of them this check defines each helper as membership in the Byte table,
replays the generated proof over that definition and applies the proof in
ByteTables.lean that the table is a function. It adds no claim and leaves current.json alone.
"""
import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import current
import current_inputs as inputs
import current_split
from current import digest, modules, require
import library
import second
import split_interface

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "tables.json"
COUNT = 32
# These need more than 16 GB as one Lean process and also in the usual 40 KB parts.
LARGE = {"MemoryUnaligned_is_lwl", "MemoryUnaligned_is_lwr"}
# The last theorem of each split needs more than 16 GB. These are no part of the
# receipt and run only when named by --only, on a host with more memory.
OPEN = {"KeccakSpongeControl", "ShaCompress_is_compression"}


def claims():
    """The first-batch claims with a helper premise, as recorded in its receipt."""
    rows = json.loads(current.reference(HERE / "current.json"))["results"]
    found = {name: row for name, row in rows.items() if row["helpers"]}
    require(len(found) == COUNT and all(set(row["helpers"]) <= second.TABLES.keys() for row in found.values()),
            "Review the helper premises of the first batch")
    return found


def prepare(pins, generated, dest, timeout, expected):
    jobs = []
    for name, row in expected.items():
        _, _, chip, key, _ = name.split(".")
        path = generated / f"{chip}.lean"
        text = path.read_text()
        data = modules(text)
        body = current.strict(data[key])
        used = second.helpers_of(body)
        require(used == row["helpers"], f"Unexpected helpers of {name}")
        program = second.table_source(chip, text, key, body, data, used)
        folder, meta, _ = job = second.job(dest / chip / key, chip, key, "deterministic", program, body, timeout)
        # The receipt of the first batch fixes the relation and the ports. The
        # theorem header is the generated one, so only the helper definitions differ.
        actual = inputs.signatures(pins, folder / "Current.lean", chip)[key]
        same = ("air", "ports", "inputs", "outputs", "helpers")
        require({k: actual[k] for k in same} == {k: row[k] for k in same},
                f"Replay changes the relation or ports of {name}")
        require(statement(pins, folder / "Current.lean", key) == statement(pins, path, key),
                f"Replay changes the statement of {name}")
        jobs.append(job)
        (folder / "Table.lean").write_text(
            f"import Current\n\nnamespace ZirenDet.Chips.{chip}.{key}\nopen ZirenDet\n"
            f"{second.corollary(used)}\nend ZirenDet.Chips.{chip}.{key}\n")
        (folder / "TableCheck.lean").write_text(f"import Table\n#print axioms {name}_table\n")
        meta["table_sha256"] = digest((folder / "Table.lean").read_text())
    return jobs


def statement(pins, path, key):
    [module] = [m for m in pins.scan_file(path)[1] if m.namespace == key]
    return module.theorems["deterministic"]


def discharge(folder, row):
    """Prove the claim without helper premises and audit it in a fresh process."""
    name = row["name"] + "_table"
    root = folder / "split" if row.get("split") else folder
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), str(root), os.environ["LEAN_PATH"])))
    require(digest((folder / "Table.lean").read_text()) == row["table_sha256"], f"Changed input for {name}")
    for args in (["-o", "Table.olean", "Table.lean"], ["TableCheck.lean"]):
        proc = subprocess.run(["lean", "-j1", *args], cwd=folder, env=env, text=True, timeout=second.AUDIT_SECONDS,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(not proc.returncode and not current.UNSOUND.search(proc.stdout),
                f"Failed {name}\n{proc.stdout[:400]}")
    return current.audited_axioms(proc.stdout, name)


def finer(lean4, dest):
    """A copy of the pinned splitter that packs its parts four times smaller."""
    shutil.copytree(lean4 / "check", dest / "check", dirs_exist_ok=True)
    script = dest / "check/check.py"
    text = script.read_text()
    call = 'run("split.py", [file, root, prefix])'
    require(text.count(call) == 1, "Review the changed splitter")
    script.write_text(text.replace(call, 'run("split.py", [file, root, prefix, "10000"])'))
    return dest


def finished(pins, job):
    """Audit a split proof again if an earlier run completed it for the same input."""
    folder, row, timeout = job
    record, dest = folder / "result.json", folder / "split"
    saved = json.loads(record.read_text()) if record.is_file() else {}
    if saved.get("status") != "pass" or saved.get("source_sha256") != row["source_sha256"] or not saved.get("split"):
        shutil.rmtree(dest, ignore_errors=True)
        return None
    split_interface.verify(pins, folder / "Current.lean", dest / "Replay", row["name"])
    parts = len(current_split.plan(job))
    facade = digest((dest / "Current.lean").read_text())
    require((parts, row["parts_sha256"], facade) ==
            (saved["parts"], saved["parts_sha256"], saved["facade_sha256"]) and
            current.object_digest(dest) == saved["object_sha256"], f"Changed parts of {row['name']}")
    return dict(second.reaudit((dest, row, timeout)), split=True, parts=parts, facade_sha256=facade)


def report(rows, expected, lemmas, tables):
    require({row["name"] for row in rows} == tables.keys() and len(rows) == len(tables),
            "Missing or duplicated result")
    results = {}
    for row in rows:
        name = row["name"]
        entry = dict(helpers=expected[name]["helpers"], air=expected[name]["air"],
                     ports=expected[name]["ports"], source=row["source_sha256"],
                     table=row["table_sha256"], status=row["status"], axioms=tables[name])
        if row.get("split"):
            entry.update(parts=row["parts"], parts_sha256=row["parts_sha256"], facade=row["facade_sha256"])
        results[name] = entry
    return dict(generated=inputs.DERIVED, lemmas=lemmas, results=results)


def validate(document, expected):
    results = document["results"]
    covered = {name for name in expected if name.split(".")[3] not in OPEN}
    require(document["generated"] == inputs.DERIVED and results.keys() == covered and
            all(row["status"] == "pass" and set(row["axioms"]) <= current.ALLOWED and
                all(row[k] == expected[name][k] for k in ("helpers", "air", "ports"))
                for name, row in results.items()),
            f"Expected {COUNT - len(OPEN)} audited claims without helper premises")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=3)
    p.add_argument("--timeout", type=int, default=7200, help="seconds per Lean build")
    p.add_argument("--output", type=Path, default=inputs.WORK / "table-dets")
    p.add_argument("--stage", type=Path, help="reuse checked derived/ containing base/ and ZirenDet/")
    p.add_argument("--resume", type=Path, help="continue this run directory and audit its objects again")
    p.add_argument("--reserve-gib", type=int, default=0, help="defer new jobs below this MemAvailable")
    p.add_argument("--only", nargs="+", help="module names to replay, without comparing the receipt")
    p.add_argument("--record", action="store_true", help="write a new receipt for review")
    args = p.parse_args()
    require(args.workers > 0 and args.timeout > 0 and args.reserve_gib >= 0, "Use positive limits")
    require(not (args.only and args.record), "A partial run cannot be recorded")
    require(current_split.capacity(args.workers, None, args.reserve_gib) > 0, "Insufficient memory")
    expected = claims()
    if not (args.record or args.only):
        validate(json.loads(RECEIPT.read_text()), expected)
    root, lean4, archive, base, generated, lemmas = second.start(args)
    pins = inputs.scanner(lean4, archive, base)
    jobs = prepare(pins, generated, root / "direct", args.timeout, expected)
    jobs = [j for j in jobs if (j[1]["module"] in args.only if args.only else j[1]["module"] not in OPEN)]
    require(jobs, "No such module")
    begin = time.monotonic()
    current_split.SPLIT |= LARGE | OPEN
    done = {job[1]["name"]: row for job in jobs
            if job[1]["module"] in current_split.SPLIT and (row := finished(pins, job))}
    todo = [job for job in jobs if job[1]["name"] not in done]
    rows = [*done.values(), *second.replay([j for j in todo if j[1]["module"] not in LARGE], lean4, pins, args)]
    rows += second.replay([j for j in todo if j[1]["module"] in LARGE], finer(lean4, root / "finer"), pins, args)
    folders = {row["name"]: folder for folder, row, _ in jobs}
    tables = {row["name"]: discharge(folders[row["name"]], row) for row in rows if row["status"] == "pass"}
    (root / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"Discharged the helper premises of {len(tables)}/{len(rows)} claims "
          f"in {round(time.monotonic() - begin)} seconds")
    if len(tables) != len(rows):
        return 1
    if args.only:
        return 0
    document = report(rows, expected, lemmas, tables)
    validate(document, expected)
    text = json.dumps(document, sort_keys=True, indent=2) + "\n"
    (root / "tables.json").write_text(text)
    if args.record:
        current.replace_text(RECEIPT, text)
    else:
        require(RECEIPT.read_text() == text, "Table receipt changed")
    split = sum(module in current_split.SPLIT for module in (row["module"] for row in rows))
    print(f"PASS {len(rows)} claims without helper premises, {split} of them split into modules. "
          f"Left out {', '.join(sorted(OPEN))}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
