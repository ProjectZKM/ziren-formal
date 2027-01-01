"""Check Ziren Byte and Range table extraction and local interaction claims."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from sources import PINS, ROOT, SOURCES, WORK, download, require

MODULES = ["Domain", "Extraction", "Proofs", "Bytes", "Interactions", "Checked"]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def extract(tmp, write):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(tmp, filter="data")
    source = subprocess.check_output(
        ["cargo", "run", "--locked", "--quiet", "--", tmp / f"Ziren-{rev}"],
        cwd=HERE, text=True, env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "lookup")))
    path = HERE / "Extraction.lean"
    if write:
        path.write_text(source)
    require(path.read_text() == source, "Unexpected lookup projection. Review with --write.")
    print(f"PASS Byte, Range and bus extraction at {rev}", flush=True)


def audit(tmp):
    build = tmp / "build"
    folder = build / HERE.relative_to(ROOT)
    folder.mkdir(parents=True)
    # Checked imports the balance theorems that lake built. The staged root hides lake's
    # copy of this directory, so their objects are staged next to the proofs.
    balance = HERE.parent.relative_to(ROOT) / "Balance"
    built = ROOT / ".lake/build/lib/lean" / balance
    require((built / "Proofs.olean").is_file(), "Run lake build before the lookup check")
    shutil.copytree(built, build / balance)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), os.environ["LEAN_PATH"]]))
    expected = set()
    for name in MODULES:
        path = HERE / f"{name}.lean"
        subprocess.run(["lean", "-R", ".", "-o", folder / f"{name}.olean", path],
                       cwd=ROOT, env=env, check=True)
        expected.update(re.findall(r"^theorem (\w+)\b", path.read_text(), re.M))
    result = subprocess.check_output(["lean", "-R", ".", HERE / "Audit.lean"],
                                     cwd=ROOT, env=env, text=True)
    print(result, end="")
    entries = re.findall(r"^'Ziren\.Lookup\.(\w+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", result, re.M)
    require(expected and expected == {name for name, _ in entries}, "Incomplete lookup audit")
    for name, axioms in entries:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        require(not extra, f"Unexpected axioms in {name} {extra}")
    print(f"PASS {len(entries)} lookup theorems and axiom audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the projection")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        extract(Path(tmp), args.write)
        audit(Path(tmp))
