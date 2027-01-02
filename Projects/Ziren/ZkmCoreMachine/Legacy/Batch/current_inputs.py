"""Bind each isolated replay to its original generated AIR, ports and theorem."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from archive import WORK, rebuild_reference, require, unpack
from check import REFERENCE, machine, regenerate
from inventory import fingerprint, summarize
from vm import zirendet

# SHA-256 of the sorted filename -> file SHA-256 mapping for all 72 files.
# A stage supplied for reuse cannot override the scripts or the fixed scanner.
DERIVED = "acc23e76ebcf34a8b40b92191562b2d94a112dd9596a8d972c4e7f0f90cf9867"


def verify_sources(directory):
    files = {p.name: sha256(p.read_bytes()).hexdigest() for p in directory.glob("*.lean")}
    require(len(files) == 72 and fingerprint(files) == DERIVED, "Unexpected Picus proof scripts")
    return files


def inputs(root, stage):
    repo = machine(root)
    archive = unpack(root)
    if not stage:
        tools = rebuild_reference(archive)
        require(sha256((tools / "divrem_reference.txt").read_bytes()).hexdigest() == REFERENCE,
                "Unexpected division reference")
        target = WORK / "legacy/target"
        env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_PROFILE_DEV_DEBUG="0")
        subprocess.run(["cargo", "build", "--locked", "-p", "zkm-picus", "--config",
                        "profile.dev.package.zkm-picus.opt-level=3"], cwd=repo, env=env, check=True)
        regenerate(root, tools, target / "debug/zkm-picus")
        stage = root / "derived"
    generated = stage / "ZirenDet/Chips"
    verify_sources(generated)
    return zirendet(), archive / "generated", stage / "base/ZirenDet/Chips", generated


def scanner(library, archive, base):
    sys.path.insert(0, str(library / "check"))
    import pin_statements as pins
    require(Path(pins.__file__).resolve() == (library / "check/pin_statements.py").resolve(),
            "Unexpected Picus statement scanner")
    expected = json.loads((HERE.parent / "pins.json").read_text())
    for version, directory in [("archive", archive), ("current", base)]:
        observed = summarize(directory, pins)
        require({k: fingerprint(v) for k, v in observed.items()} == expected[version],
                f"Changed {version} AIR or interfaces")
    return pins


def signatures(pins, path, chip):
    actual, mods, axioms, _ = pins.scan_file(path)
    require(actual == chip and not axioms, f"Invalid declarations in {path}")
    require(len({m.namespace for m in mods}) == len(mods), f"Duplicate namespaces in {path}")
    helpers = {m.namespace: m.helper for m in mods if m.helper}
    result = {}
    for m in mods:
        if "deterministic" not in m.theorems:
            continue
        statement = m.theorems["deterministic"]
        binders, conclusion = pins.split_binders(statement)
        require(conclusion == "outputs w = outputs w'" and m.ports["outputs"],
                f"Review conclusion for {m.namespace}")
        require(m.ports["assumed"] == [], f"Review assumed values in {m.namespace}")
        # Retain numerical column identities and the order of the physical
        # ports, including duplicates. The complete helper premise is hashed.
        result[m.namespace] = {
            "air": fingerprint([m.fields, m.constraint_lines, m.defs["constraints"]]),
            "ports": fingerprint([m.origins, m.ports, m.defs]),
            "statement": fingerprint([statement, helpers]),
            "inputs": len(m.ports["inputs"]),
            "outputs": len(m.ports["outputs"]),
            "helpers": [b.split()[0][3:] for b in binders if b.startswith("(h_")],
        }
    return result


def correspondence(pins, archive, base, generated, programs):
    verify_sources(generated)
    report = {}
    for chip in sorted({f.stem for f in archive.glob("*.lean")} & {p.stem for p in base.glob("*.lean")}):
        file = chip + ".lean"
        historical = signatures(pins, archive / file, chip)
        if not historical:
            continue
        before = signatures(pins, base / file, chip)
        if historical.keys() != before.keys():
            continue
        derived = signatures(pins, generated / file, chip)
        require(derived == before, f"Unexpected generated statement in {chip}")
        for key, expected in before.items():
            candidate = programs / chip / key / "Current.lean"
            require(signatures(pins, candidate, chip) == {key: expected},
                    f"Replay changes the current declaration in {chip}.{key}")
            report[f"ZirenDet.Chips.{chip}.{key}.deterministic"] = expected
    require(len(report) == 102 and len({k.split(".")[2] for k in report}) == 55,
            "Unexpected determinism inventory")
    return report
