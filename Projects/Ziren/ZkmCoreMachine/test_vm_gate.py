"""Ensure the default check propagates a VM input validation failure."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from sources import PINS, ROOT, WORK

MACHINE = HERE.relative_to(ROOT)
ENTRY = MACHINE / "AddSub/check.py"
WORK.mkdir(exist_ok=True)
with TemporaryDirectory(dir=WORK) as temp:
    stage = Path(temp)
    for file in ("Makefile", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "sources.json", "scripts/sources.py", MACHINE / "vm.py", ENTRY):
        (stage / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / file, stage / file)
    (stage / ".lake").mkdir()
    (stage / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
    cache = stage / ".work/sources"
    cache.mkdir(parents=True)
    name = PINS["ProjectZKM/Ziren"]["rev"] + ".tgz"
    (cache / name).write_bytes(b"invalid VM input for the negative check")
    result = subprocess.run(["make", "-j1", "check"], cwd=stage, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (result.returncode == 0 or str(ENTRY) not in result.stdout or
            f"Digest mismatch for {cache / name}" not in result.stdout or
            "check-vm" not in result.stdout or "scripts/native.py" in result.stdout):
        raise SystemExit("Unexpected default check result\n" + result.stdout)
    print("PASS make check stopped at the VM archive check")
