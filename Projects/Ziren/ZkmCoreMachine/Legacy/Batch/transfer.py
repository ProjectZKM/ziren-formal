"""Audit historical selector proofs against the current generated top relations."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1]))
from archive import SHA, unpack
from sources import PINS, ROOT, WORK, require
from vm import imports

# The 85-second pilot did not settle these historical proofs.
SLOW = {"Branch", "Jump", "ShiftRight", "ShiftRightImm"}
REPROVE = SLOW | {"Bitwise", "BitwiseImm", "StoreNarrow", "StoreWord"}
ALLOWED = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
FIELD = re.compile(r"^  /-- `(\w+)_(\d+)` -/\n  v(\d+) : F$", re.MULTILINE)
REF = re.compile(r"\bw\.v(\d+)\b")


def digest(text):
    return sha256(text.encode()).hexdigest()


def select(index):
    groups = [[], []]
    for name, old in sorted(index["archive"].items()):
        new = index["current"].get(name)
        if not new:
            continue
        changed = {k for k, v in old["hashes"].items() if v != new["hashes"][k]}
        if changed - {"statement"} == {"AIR", "ports"}:
            groups[int("statement" in changed)].append(name)
    require(list(map(len, groups)) == [47, 8], "Unexpected migration cohorts")
    chips = [name for group in groups for name in group if index["archive"][name]["selectors"]]
    require(set(chips) == {c for c, v in index["archive"].items() if v["selectors"]},
            "An archived selector lies outside the migration cohorts")
    require(len(chips) == 23 and all(index["archive"][name]["selectors"] ==
            index["current"][name]["selectors"] == 1 for name in chips), "Unexpected selectors")
    return chips


def interface(path, pins):
    """Read the actual top module with the scanner from the pinned Rust tree."""
    chip, modules, axioms, _ = pins.scan_file(path)
    require(chip == path.stem and not axioms, f"Unexpected source or axioms in {path}")
    top, = [m for m in modules if m.namespace == "top"]
    require(top.helper is None, f"Unexpected helper in {path}")
    return pins.summarize(top)


def compare_interfaces(chip, old, new):
    """Port identities are normalized by the scanner. Proofs use the raw current fields."""
    for key in ("theorems", "inputs", "outputs", "assumed", "aliases", "interface"):
        require(old[key] == new[key], f"Changed selector {key} in {chip}")
    require(not new["inputs"] and not new["assumed"] and new["outputs"], chip)
    require(set(new["theorems"]) == {"postconditions"}, chip)
    claim = new["theorems"]["postconditions"]
    require(claim["binders"] == ["(w : W)", "(hw : constraints w)"] and
            not claim["hypotheses"], f"Unexpected assumptions in {chip}")
    changed = {k for k, v in old["hashes"].items() if new["hashes"][k] != v}
    require(changed == (set() if chip == "ShaCompress" else {"constraints", "witness"}),
            f"Review selector AIR in {chip}")
    print(f"{chip} selector inputs 0 outputs {len(new['outputs'])} assumed 0 "
          f"witness {old['witness']['fields']} -> {new['witness']['fields']} "
          f"constraints {old['constraints']['conjuncts']} -> {new['constraints']['conjuncts']}",
          flush=True)


def parts(path):
    text = path.read_text()
    for mark in (f"namespace ZirenDet.Chips.{path.stem}\n", "namespace top\n",
                 "theorem postconditions ", "\nend top"):
        require(text.count(mark) == 1, f"Expected one {mark.strip()} in {path}")
    preamble = text[:text.index("open ZirenDet\n") + len("open ZirenDet\n")]
    start = text.index("namespace top\n")
    at = text.index("theorem postconditions ", start)
    end = text.index("\nend top", at)
    require(f"namespace ZirenDet.Chips.{path.stem}\n" in preamble and len(preamble) <= start,
            f"Unexpected selector namespace in {path}")
    require(text[at:end].splitlines()[0] == "theorem postconditions (w : W) (hw : constraints w) :",
            f"Unexpected theorem assumptions in {path}")
    require(re.findall(r"^def assumed .*", text[start:at], re.M) ==
            ["def assumed (_w : W) : List F := []"], f"Unexpected assumed ports in {path}")
    source = dict(file_sha256=sha256(path.read_bytes()).hexdigest(),
                  top_line=text.count("\n", 0, start) + 1, theorem_line=text.count("\n", 0, at) + 1)
    return preamble, text[start:at], text[at:end], text[end:], source


def map_columns(old, new, theorem):
    """Use generated field labels, with no positional matches or guessed names."""
    def labels(declarations):
        found = FIELD.findall(declarations)
        require(found and all(n == slot for _, n, slot in found) and
                len({slot for _, _, slot in found}) == len(found), "Inconsistent column documentation")
        return {slot: label for label, _, slot in found}

    src, dst = labels(old), labels(new)
    mapping = {}
    for slot in sorted(set(REF.findall(theorem)), key=int):
        name = src[slot]
        require(list(src.values()).count(name) == list(dst.values()).count(name) == 1,
                f"Ambiguous selector field {name}")
        target, = [k for k, v in dst.items() if v == name]
        mapping[slot] = target
    return REF.sub(lambda m: "w.v" + mapping[m[1]], theorem), mapping


def projections(declarations):
    """Index leaves of the generator's right-associated conjunction blocks."""
    groups = {}
    for key, body in re.findall(r"^def (constraints(?:_\d+)?) \(w : W\) : Prop :=\n"
                                r"((?:  [^\n]+\n)+)", declarations, re.M):
        lines = body.splitlines()
        require(all(s.endswith(" ∧") for s in lines[:-1]), "Changed conjunction layout")
        groups[key] = [s.removesuffix(" ∧").strip() for s in lines]

    def visit(key, path):
        entries = groups[key]
        for i, atom in enumerate(entries):
            sub = path + "R" * i + ("L" if i + 1 < len(entries) else "")
            if key == "constraints":
                yield from visit(atom.removesuffix(" w"), sub)
            else:
                yield sub, atom

    return dict(visit("constraints", ""))


def relocate(old, new, theorem):
    """Move an And projection only when the same leaf has a unique new position."""
    before, after = projections(old), projections(new)
    chunks = []
    end = 0
    moves = {}
    for match in re.finditer(r"(?:And\.(?:left|right) \()+hw", theorem):
        sides = re.findall(r"And\.(left|right)", match[0])
        old_path = "".join(s[0].upper() for s in reversed(sides))
        pos = match.end() + len(sides)
        require(theorem[match.end():pos] == ")" * len(sides), "Unbalanced projection")
        atom = before[old_path]
        if after.get(old_path) == atom:
            continue
        new_path, = [path for path, value in after.items() if value == atom]
        projection = "hw"
        for step in new_path:
            op = {"L": "left", "R": "right"}[step]
            projection = f"And.{op} ({projection})"
        moves[old_path] = new_path
        chunks.extend((theorem[end:match.start()], projection))
        end = pos
    chunks.append(theorem[end:])
    return "".join(chunks), moves


def header(theorem):
    return theorem[:theorem.index(":= by")]


def assess(output, rc, theorem, aligned):
    matches = re.findall(rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$", output, re.M)
    none = re.findall(rf"^'{re.escape(theorem)}' does not depend on any axioms$", output, re.M)
    axioms = sorted({x.strip() for row in matches for x in row.split(",") if x.strip()})
    if rc is None:
        status = "timeout"
    elif rc and "has too many fields" in output:
        status = "compiler_limit"
    elif rc:
        status = "lean_error"
    elif len(matches) + len(none) != 1:
        status = "audit_missing"
    elif "sorryAx" in axioms:
        status = "sorryAx"
    elif set(axioms) - ALLOWED:
        status = "unexpected_axiom"
    elif not aligned:
        status = "statement_changed"
    else:
        status = "accepted"
    return dict(status=status, statement_matches=aligned, exit_code=rc, axioms=axioms)


def invoke(directory, env, label, name, aligned, timeout, *, build=False):
    path = directory / f"{label}.lean"
    args = ["lean", "-o", path.with_suffix(".olean").name] if build else ["lean"]
    try:
        result = subprocess.run([*args, path.name], env=env, cwd=directory, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        output, code = result.stdout, result.returncode
    except subprocess.TimeoutExpired as e:
        output, code = (e.stdout or b"").decode(errors="replace"), None
    row = assess(output, code, name, aligned)
    log = directory / f"{label}.log"
    log.write_text(output + f"\nAudit {row['status']}, return code {code}\n")
    row["log"] = f"{directory.name}/{log.name}"
    row["source_sha256"] = digest(path.read_text())
    print(f"{name} {label} {row['status']}", flush=True)
    return row


def retry_compiler(directory, env, name, text, timeout):
    # Large constructors exceed the executable IR limit. Stop emitting code in
    # just this process. The proof, interface and Lean kernel remain unchanged.
    slot = text.index("set_option maxRecDepth")
    code = text[:slot] + "run_cmd Lean.compileDeclsRef.set (fun _ _ => pure ())\n\n" + text[slot:]
    (directory / "Probe.lean").write_text(code)
    row = invoke(directory, env, "Probe", name, True, timeout, build=True)
    if row["status"] == "accepted":
        # Fresh process, normal compiler, no run_cmd. Import this exact .olean.
        isolated = dict(env, LEAN_PATH=os.pathsep.join((str(directory), env["LEAN_PATH"])))
        (directory / "Audit.lean").write_text(f"import Probe\n#print axioms {name}\n")
        check = invoke(directory, isolated, "Audit", name, True, timeout)
        row["reimport"] = check
        if check["status"] != "accepted" or row["axioms"] != check["axioms"]:
            row["status"] = "reimport_failed"
    return row


def attempt(directory, env, label, name, text, aligned, timeout):
    code = text + f"\n#print axioms {name}\n"
    if not aligned:
        # Never send a different proposition to Lean as the current claim.
        return dict(status="statement_changed", statement_matches=False,
                    source_sha256=digest(code))
    (directory / f"{label}.lean").write_text(code)
    first = invoke(directory, env, label, name, aligned, timeout)
    if first["status"] == "compiler_limit":
        retry = retry_compiler(directory, env, name, code, timeout)
        retry["compiler"] = first
        return retry
    return first


def transfer(chip, archive, current, output, env, timeout, retry):
    directory = output / chip
    directory.mkdir(parents=True, exist_ok=True)
    name = f"ZirenDet.Chips.{chip}.top.postconditions"
    _, old, legacy, _, archived = parts(archive / f"{chip}.lean")
    preamble, declarations, target, suffix, pinned = parts(current / f"{chip}.lean")
    require(preamble.count("import ZirenDet.Proof.GadgetProofs") == 1, name)
    preamble = preamble.replace("import ZirenDet.Proof.GadgetProofs",
                                "import ZirenDet.Proof.OneHot" if chip == "ShaCompress" else "")
    require("theorem " not in declarations and "theorem " not in suffix, name)

    def run(label, candidate):
        aligned = header(candidate) == header(target)
        code = preamble + declarations + candidate + suffix
        if chip in SLOW and aligned and label != "regenerated" and not retry:
            return dict(status="deferred", statement_matches=True,
                        source_sha256=digest(code + f"\n#print axioms {name}\n"))
        return attempt(directory, env, label, name, code, aligned, timeout)

    direct = run("direct", legacy)
    row = dict(name=name, archived_source=archived, current_source=pinned,
               archived_theorem=digest(legacy), current_declarations=digest(declarations),
               current_statement=digest(header(target)), direct=direct)
    if not direct["statement_matches"]:
        remapped, mapping = map_columns(old, declarations, legacy)
        require(header(remapped) == header(target), f"Column map fails to recover {name}")
        row["columns"] = mapping
        row["remapped"] = run("remapped", remapped)
    elif direct["status"] == "lean_error" and "And.left" in legacy:
        adjusted, moves = relocate(old, declarations, legacy)
        if moves:
            row["projections"] = moves
            row["relocated"] = run("relocated", adjusted)
    row["accepted"] = next((kind for kind in ("direct", "remapped", "relocated")
                            if kind in row and row[kind]["status"] == "accepted"), None)
    if chip in REPROVE:
        # Preserve each historical failure. Replay the current generated theorem
        # independently on exactly the same declarations and statement.
        row["regenerated"] = run("regenerated", target)
    (directory / "result.json").write_text(json.dumps(row, indent=2) + "\n")
    return row


def batch(index, archive, current, output, env, workers, timeout, retry):
    chips = select(index)
    # Schedule prior timeouts first to avoid a long serial tail.
    chips.sort(key=lambda c: c not in SLOW)
    child = dict(env, LEAN_NUM_THREADS="1")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {chip: pool.submit(transfer, chip, archive, current, output, child, timeout, retry)
                   for chip in chips}
        return {chip: task.result() for chip, task in futures.items()}


def prepare(stage):
    """Use the same hashes, extractor and dependencies as the two legacy checks."""
    from check import base, machine
    from inventory import HERE as legacy_dir, fingerprint, inventory
    from Reuse.check import prelude

    snapshot = unpack(stage)
    repo = machine(stage)
    base(repo, stage)
    lean = stage / "base"
    current = lean / "ZirenDet/Chips"
    index = inventory(repo, snapshot, current)
    pins = {rev: {name: fingerprint(row) for name, row in chips.items()}
            for rev, chips in index.items()}
    require(pins == json.loads((legacy_dir / "pins.json").read_text()),
            "Review the legacy inventory first")

    # inventory() loaded this scanner from repo/crates/fv/lean4/check.
    import pin_statements as scanner
    for chip in select(index):
        old = interface(snapshot / f"generated/{chip}.lean", scanner)
        new = interface(current / f"{chip}.lean", scanner)
        compare_interfaces(chip, old, new)

    upstream = repo / "crates/fv/lean4/ZirenDet"
    env = prelude(lean, upstream)
    helper = Path("ZirenDet/Proof/OneHot.lean")
    (lean / helper).write_bytes((upstream / "Proof/OneHot.lean").read_bytes())
    imports(lean / helper, ["ZirenDet.Basic"], [
        "Mathlib.Algebra.BigOperators.Ring.Finset", "Mathlib.Algebra.BigOperators.Fin",
        "Mathlib.Data.Fin.VecNotation", "Mathlib.Tactic.FinCases", "ZirenDet.Basic",
    ])
    subprocess.run(["lean", "-o", helper.with_suffix(".olean"), helper],
                   env=env, cwd=lean, check=True)
    return index, snapshot / "generated", current, env


def summarize(rows):
    proofs = Counter("regenerated" if chip in REPROVE else row["accepted"] or "unverified"
                     for chip, row in rows.items())
    return dict(archive_sha256=SHA, current_rev=PINS["ProjectZKM/Ziren"]["rev"],
                totals=dict(proofs), selectors=rows)


def validate(index, report, retry):
    rows = report["selectors"]
    require(set(rows) == set(select(index)), "Incomplete selector audit")
    require(report == summarize(rows), "Unexpected source or selector counts")
    for chip, row in rows.items():
        validate_row(chip, row, retry)


def validate_row(chip, row, retry):
    name = f"ZirenDet.Chips.{chip}.top.postconditions"
    require(row["name"] == name, f"Unexpected selector for {chip}")
    method = "remapped" if "remapped" in row else "direct"
    if chip in SLOW and not retry:
        require(row["accepted"] is None, name)
        require(row[method]["status"] == "deferred", name)
    elif chip in REPROVE and row["accepted"] is None:
        require(row[method]["status"] == "sorryAx" and "sorryAx" in row[method]["axioms"],
                f"Review historical failure for {name}")
    accepted = [row["accepted"]] if row["accepted"] else []
    if chip in REPROVE:
        accepted.append("regenerated")
    require(accepted, f"No proof of {name}")
    for key in accepted:
        entry = row[key]
        checks = [entry]
        if "compiler" in entry:
            require(entry["compiler"]["status"] == "compiler_limit" and
                    entry["reimport"]["axioms"] == entry["axioms"], f"Review reimport of {name}")
            checks.append(entry["reimport"])
        for audit in checks:
            require(audit["statement_matches"] and audit["status"] == "accepted" and
                    audit["exit_code"] == 0 and set(audit["axioms"]) <= ALLOWED,
                    f"No audited proof of {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 13), default=3)
    parser.add_argument("--timeout", type=int, default=900, help="seconds per Lean invocation")
    parser.add_argument("--out", type=Path, default=WORK / "legacy-transfer")
    parser.add_argument("--retry", action="store_true", help="also retry the four slow archived proofs")
    parser.add_argument("--record", action="store_true", help="record a reviewed batch for comparison")
    args = parser.parse_args()
    require(args.timeout > 0, "A positive timeout is required")
    require(not args.record or args.retry, "Record both selector reports with --retry")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        index, old, new, env = prepare(Path(tmp))
        rows = batch(index, old, new, args.out.resolve(), env, args.workers, args.timeout, args.retry)
    report = summarize(rows)
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (args.out / "transfer.json").write_text(text)
    validate(index, report, args.retry)
    if args.retry:
        # Keep a separate receipt for the four expensive attempts. The normal
        # check always proves the same 23 current statements.
        retries = {}
        for chip in sorted(SLOW):
            row = rows[chip]
            method = "remapped" if "remapped" in row else "direct"
            prior = row[method]
            retries[chip] = dict(name=row["name"], method=method, audit=prior)
            row[method] = dict(status="deferred", statement_matches=True,
                               source_sha256=prior["source_sha256"])
            row["accepted"] = None
        compare("retry.json", retries, args.record)
    compare("transfer.json", report, args.record)
    print(f"PASS {len(rows)} current selector declarations and axiom audits", report["totals"])


def compare(filename, data, record):
    path = HERE / filename
    if record:
        path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    else:
        require(data == json.loads(path.read_text()), f"Review changed selector evidence in {filename}")


if __name__ == "__main__":
    main()
