"""The pinned Ziren source for the generators of `Composition/Ziren/Ark/Generated`."""
from contextlib import contextmanager
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(TOOLS), str(TOOLS.parent / "Projects/Ziren/ZkmRecursionCircuit/extractor")]
from probe import unpack_ziren
from sources import CIRCUIT, PINS, ROOT, WORK, require

PIN = PINS[CIRCUIT.repo]["rev"]


@contextmanager
def ziren(name):
    """Unpack the digest-checked source archive of the pin into a fresh `.work/ark-<name>-*`."""
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK, prefix=f"ark-{name}-") as tmp:
        yield unpack_ziren(Path(tmp))


def run_example(repo, directory, package, driver):
    """Run `driver` as an example of a crate of the unpacked source, without `ZIREN_*` overrides.

    The target directory is inside the unpacked tree, so no build of another pin is reused.
    """
    examples = repo / directory / "examples"
    examples.mkdir(exist_ok=True)
    shutil.copyfile(driver, examples / driver.name)
    env = {k: v for k, v in os.environ.items() if not k.startswith("ZIREN_")}
    env.update(CARGO_TARGET_DIR=str(repo / "target"), CARGO_PROFILE_DEV_DEBUG="0")
    return subprocess.check_output(
        ["cargo", "run", "--locked", "-q", "-p", package, "--example", driver.stem],
        cwd=repo, env=env, text=True)
