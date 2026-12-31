"""Replay complete historical and pinned modules. Audit each proof and compare interfaces."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1]))
from archive import SHA, unpack
from sources import PINS, SOURCES, WORK, download, require
from vm import audit, detach, imports, zirendet

CHIPS = ("AddSubImm", "BitwiseImm", "ShiftLeftImm")
RESULTS = HERE / "results.json"
DIRECT = "AddSubImm.top.postconditions"
REJECT = "BitwiseImm.top.postconditions"
MODULE = re.compile(r"^namespace (\w+)\n(.*?)^end \1$", re.MULTILINE | re.DOTALL)
THEOREM = re.compile(r"^theorem (\w+).*?(?=\n\n)", re.MULTILINE | re.DOTALL)


def regenerate(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    repo = detach(stage / f"Ziren-{rev}")
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "legacy/target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    args = [a for name in CHIPS for a in ("--chip", name)]
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--config",
                    "profile.dev.package.zkm-picus.opt-level=3", "--", *args,
                    "--derive", "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True)
    return zirendet() / "ZirenDet"


def prelude(stage, upstream):
    modules = ("Spec/Field", "Tactic/Lib", "Basic", "Tactic/Safe", "Tactic/Replay",
               "Proof/CanonicalWord")
    for mod in modules:
        dest = stage / "ZirenDet" / f"{mod}.lean"
        if mod != "Basic":
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(upstream / f"{mod}.lean", dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination", "Mathlib.Tactic.FieldSimp",
    ])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    for mod in modules:
        subprocess.run(["lean", "-o", f"ZirenDet/{mod}.olean", f"ZirenDet/{mod}.lean"],
                       cwd=stage, env=env, check=True)
    return env


def inspect_module(path, pins):
    """Use the vendored Ziren statement scanner. Audit every numbered step as well."""
    chip, modules, axioms, _ = pins.scan_file(path)
    require(chip == path.stem and not axioms, f"Unexpected chip or axioms in {path}")
    entries, names = {}, set()
    for mod in modules:
        require(mod.namespace not in entries, f"Duplicate namespace in {path}")
        entries[mod.namespace] = mod
        require(set(mod.other) <= {"stN"}, f"Review extra theorems in {path}")
        steps = [f"st{i}" for i in range(mod.other["stN"])]
        names.update(f"ZirenDet.Chips.{chip}.{mod.namespace}.{n}" for n in [*steps, *mod.theorems])
    require(names and len(names) == len(re.findall("^theorem ", path.read_text(), re.M)),
            f"Incomplete theorem inventory in {chip}")
    counts = {k: sum(n.endswith("." + k) for n in names)
              for k in ("deterministic", "postconditions")}
    return names, entries, {
        "sha256": sha256(path.read_bytes()).hexdigest(),
        "theorems": len(names), "steps": len(names) - sum(counts.values()), **counts,
    }


def compare(chip, old, new, pins):
    require(old.keys() == new.keys(), f"Module set changed in {chip}")
    rows = {}
    for module, a in old.items():
        b = new[module]
        if a.helper:
            require(a.helper == b.helper, f"Changed helper in {chip}.{module}")
            continue
        require(a.theorems == b.theorems, f"Statement changed in {chip}.{module}")
        (name, header), = a.theorems.items()
        before, after = pins.summarize(a), pins.summarize(b)
        changes = sorted(k for k, v in before["hashes"].items() if after["hashes"][k] != v)
        removed = [] if module == "top" else ["program.opcode"]
        expected = ["constraints", "witness"] if module == "top" else ["constraints", "inputs", "witness"]
        require(changes == expected and not before["assumed"] and not after["assumed"],
                f"Review AIR or assumption changes in {chip}.{module}")
        x, y = a.origins["input_origins"], b.origins["input_origins"]
        require([p for p in x if p not in y] == removed and [p for p in x if p not in removed] == y,
                f"Review input mapping in {chip}.{module}")
        rows[f"{module}.{name}"] = {
            "statement_sha256": sha256(header.encode()).hexdigest(),
            "archive_inputs": len(before["inputs"]), "current_inputs": len(after["inputs"]),
            "removed": removed, "outputs": len(after["outputs"]), "changes": changes,
            "assumed": [], "helper_hypotheses": re.findall(r"\((h_byte_\w+) :", header),
        }
    return rows


def replay(stage, env, label, text, expected, historical=False, negative=False):
    path = stage / "ReplayCheck.lean"
    path.write_text(text)
    original = (["ZirenDet.Basic", "ZirenDet.Replay", "ZirenDet.GadgetProofs"] if historical else
                ["ZirenDet.Basic", "ZirenDet.Tactic.Replay", "ZirenDet.Proof.GadgetProofs"])
    imports(path, original, ["ZirenDet.Basic", "ZirenDet.Tactic.Replay", "ZirenDet.Proof.CanonicalWord"])
    with path.open("a") as stream:
        stream.write("\n" + "".join(f"#print axioms {n}\n" for n in sorted(expected)))
    output = StringIO()
    try:
        with redirect_stdout(output):
            audit(stage, env, path.name, expected, negative=negative)
    except (SystemExit, subprocess.CalledProcessError):
        print(output.getvalue(), end="")
        raise
    result = "rejected sorryAx" if negative else f"{len(expected)} audited"
    print(f"PASS {label} {result}", flush=True)


def transfer(old, new):
    """Apply the complete historical selector theorem to the current selector declarations."""
    top, = [b for b in MODULE.finditer(new) if b[1] == "top"]
    legacy, = [m[0] for m in THEOREM.finditer(old) if m[1] == "postconditions"]
    target, = THEOREM.finditer(top[0])
    require(target[1] == "postconditions", "Unexpected selector theorem")
    # Keep the generated outer namespace and omit unrelated opcode modules.
    preamble = new[:MODULE.search(new).start()]
    prefix = top[0][:target.start()]
    suffix = top[0][target.end():] + new[top.end():]
    return preamble + prefix + legacy + suffix


def check(stage):
    snapshot = unpack(stage)
    upstream = regenerate(stage)
    sys.path.insert(0, str(upstream.parent / "check"))
    import pin_statements as pins
    env = prelude(stage, upstream)
    chips = {}
    for chip in CHIPS:
        archive_path = snapshot / f"generated/{chip}.lean"
        pinned_path = stage / f"ZirenDet/Chips/{chip}.lean"
        historical, before, archive = inspect_module(archive_path, pins)
        pinned, after, current = inspect_module(pinned_path, pins)
        comparison = compare(chip, before, after, pins)
        old, new = archive_path.read_text(), pinned_path.read_text()
        replay(stage, env, f"{chip} archive", old, historical, historical=True)
        replay(stage, env, f"{chip} current", new, pinned)
        reused, rejected = [], []
        if "top" in before:
            selector = f"{chip}.top.postconditions"
            require(selector in {DIRECT, REJECT}, f"Review {selector}")
            replay(stage, env, f"{selector} transfer", transfer(old, new),
                   {"ZirenDet.Chips." + selector}, negative=selector == REJECT)
            (reused if selector == DIRECT else rejected).append(selector)
        chips[chip] = dict(archive=archive, current=current, reused=reused, rejected=rejected,
                           interfaces=comparison)
    return {
        "archive_rev": (snapshot / "BASE_COMMIT.txt").read_text().strip(),
        "archive_sha256": SHA, "current_rev": PINS["ProjectZKM/Ziren"]["rev"], "chips": chips,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true", help="write results after successful audits")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        evidence = check(Path(directory))
    report = json.dumps(evidence, indent=2, sort_keys=True) + "\n"
    if args.record:
        RESULTS.write_text(report)
    else:
        require(RESULTS.read_text() == report, "Review the changed legacy proof inventory")
    for source in ("archive", "current"):
        print(f"{source} {sum(row[source]['theorems'] for row in evidence['chips'].values())} audited")


if __name__ == "__main__":
    main()
