"""Compare the historical and pinned VM relations, optionally regenerating proof scripts."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from archive import NAME, SHA, WORK, rebuild_reference, unpack
from inventory import GROUPS, HERE, fingerprint, inventory, summarize, totals
from sources import PINS, SOURCES, download, require
from vm import detach, zirendet

INPUT = "ProjectZKM/Ziren"
REFERENCE = "8293a856bf65d7e3caf87739c7f6003e1d7fb0a73ee751413d4300b2a3b23d28"
FAMILY = (
    ("AddSub", "AddSub row proofs"),
    ("AddSubImm", "Both revisions audited. Selector reused"),
    ("BitwiseImm", "Both audited. Selector reproved. Byte helpers assumed"),
    ("ShiftLeftImm", "Both revisions audited separately"),
    ("Jump", "CPU transition proofs"),
    ("MemoryBump MemoryGlobalInit MemoryGlobalFinalize MemoryLocal LoadWord StoreWord", "Memory row proofs"),
    ("Byte Range Bitwise", "Lookup projection proofs"),
    ("KeccakSponge", "Second batch. Layer relation assumed"),
    ("ShaCompressControl", "Second batch. Initial state assumed"),
    ("U256Bitwise", "Second batch. Byte table replaces the helpers"),
    ("MemoryImage MemoryProgram ShaExtendControl U256AddSub U256Compare U256Copy U256RevCopy "
     "U256Set U256Shl U256Shr U256Swap", "Second batch"),
)


def machine(stage):
    pin = PINS[INPUT]
    rev = pin["rev"]
    path = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{INPUT}/tar.gz/{rev}", path, pin["archive_sha256"])
    with tarfile.open(path) as tar:
        tar.extractall(stage, filter="data")
    return detach(stage / f"Ziren-{rev}")


def base(repo, stage):
    target = WORK / "legacy/target"
    empty = stage / "empty"
    empty.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_PROFILE_DEV_DEBUG="0",
               PICUS_SNIPPET_DIR=str(empty), RAYON_NUM_THREADS="2")
    subprocess.run(["cargo", "build", "--locked", "-p", "zkm-picus", "--config",
                    "profile.dev.package.zkm-picus.opt-level=3"], cwd=repo, env=env, check=True)
    binary = target / "debug/zkm-picus"
    for args in (["--all"], ["--chip", "CloClz", "--shrcarry-summary", "precise"]):
        subprocess.run([binary, *args, "--format", "lean", "--lean-out-dir", stage / "base"],
                       cwd=repo, env=env, check=True)
    return binary


def regenerate(stage, tools, binary):
    # The current snippets guide explicitly retires the snapshot's Keccak recipe.
    recipes = tools / "recipes.tsv"
    lines = recipes.read_text().splitlines(keepends=True)
    obsolete = [line for line in lines if line.split() ==
                ["KeccakSponge", "KeccakSponge", "KeccakSponge", "gen_keccak.py"]]
    require(len(obsolete) == 1, "Review changed legacy recipes")
    recipes.write_text("".join(line for line in lines if line not in obsolete))
    out = stage / "derived"
    env = dict(os.environ, SNIPPET_TOOLS=str(tools), PICUS=str(binary),
               RAYON_NUM_THREADS="2", PICUS_BUDGET_S="1800")
    # The vendored script reads the snippets next to it. Picus gets every path explicitly.
    subprocess.run(["bash", zirendet() / "check/regen_all.sh", out],
                   cwd=stage, env=env, check=True)
    return out / "ZirenDet/Chips"


def table(report):
    old, new = report["archive"], report["current"]
    rows = [
        "# Legacy proof inventory", "",
        "Each count gives determinism declarations, selector declarations and opaque helpers, in that order.",
        "The comparison uses the archived files and fresh base relations before proof replay.",
        "The last column records independent checks or the work remaining. A declaration count gives no proof credit.", "",
        "| Chip | Archive | Current | Changed projections | Evidence or next check |",
        "|---|---|---|---|---|",
    ]

    def counts(x):
        return f'{x["deterministic"]} / {x["selectors"]} / {x["opaque"]}' if x else "—"

    for name in sorted(old.keys() | new.keys()):
        a, b = old.get(name), new.get(name)
        change = "removed" if not b else "new"
        if a and b:
            change = ", ".join(k for k in GROUPS if b["hashes"][k] != a["hashes"][k]) or "none"
        status = "Review current proofs" if a else "No archived proof"
        if not b:
            status = "Absent from the current machine"
        elif not b["deterministic"] and not b["selectors"]:
            status = "Opaque relation" if b["opaque"] else "Inspect relation"
        for names, result in FAMILY:
            if name in names.split():
                status = result
        rows.append(f"| {name} | {counts(a)} | {counts(b)} | {change} | {status} |")
    return "\n".join(rows) + "\n"


def compare(path, text, write):
    if write:
        path.write_text(text)
    else:
        require(path.read_text() == text, f"Review inventory change at {path}")


def run(stage, write, full):
    repo = machine(stage)
    snapshot = unpack(stage)
    tools = rebuild_reference(snapshot)
    require(sha256((tools / "divrem_reference.txt").read_bytes()).hexdigest() == REFERENCE,
            "Unexpected division reference")
    binary = base(repo, stage)
    report = inventory(snapshot, stage / "base/ZirenDet/Chips")
    require(totals(report["archive"])[:3] == (62, 104, 23), "Review historical baseline")
    require(totals(report["current"])[:3] == (72, 131, 29), "Review current baseline")
    compare(HERE / "INVENTORY.md", table(report), write)
    receipts = {rev: {name: fingerprint(values) for name, values in chips.items()}
                for rev, chips in report.items()}
    compare(HERE / "pins.json", json.dumps(receipts, indent=2, sort_keys=True) + "\n", write)
    print(f"PASS {NAME} ({SHA[:12]}) and {PINS[INPUT]['rev'][:12]} declaration inventory")
    if full:
        import pin_statements as pins
        generated = summarize(regenerate(stage, tools, binary), pins)
        require(generated.keys() == report["current"].keys(), "Missing derived chip")
        changes = [c for c in generated if generated[c] != report["current"][c]]
        print("Derived projection changes:", sorted(changes))
        print("Generated declarations:", totals(generated))
        require(generated == report["current"], "Review derived AIR and interfaces")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update the inventory for review")
    parser.add_argument("--full", action="store_true", help="Run all archived snippet recipes in use")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        run(Path(tmp), args.write, args.full)
