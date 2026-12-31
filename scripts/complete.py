"""Extract assert_complete by running the actual Ziren recursion builder."""
from hashlib import sha256
import os
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path
import tomllib

from sources import CIRCUIT, COMPLETE_MODULE, P3, PINS, ROOT, SOURCES, WORK, download, require


def extract_complete(tmp):
    pin = PINS[CIRCUIT.repo]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{CIRCUIT.repo}/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(tmp, filter="data")
    repo = tmp / f"Ziren-{rev}"
    for rel in ("Cargo.lock", f"{CIRCUIT.directory}/src/machine/complete.rs"):
        require(sha256((repo / rel).read_bytes()).hexdigest() == pin["sha256"][rel],
                f"Ziren archive and source pin disagree for {rel}")
    manifest = tomllib.loads((repo / CIRCUIT.directory / "Cargo.toml").read_text())
    require(manifest["package"]["name"] == CIRCUIT.package, "Wrong recursion circuit crate")

    # Add a binary only in the disposable tree. The original function and its
    # imports use the pinned compiler's own dependency graph and public values.
    driver = repo / "crates/recursion/compiler/src/bin/formal-complete"
    driver.mkdir(parents=True)
    shutil.copyfile(ROOT / "scripts/recursion/assert_complete.rs", driver / "main.rs")
    shutil.copyfile(ROOT / "tests/assert_complete.rs", driver / "checks.rs")
    args = ["cargo", "run", "--locked", "-p", "zkm-recursion-compiler",
            "--no-default-features", "--bin", "formal-complete"]
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "dsl-target"), CARGO_PROFILE_DEV_DEBUG="0")
    log = WORK / "assert-complete.log"
    print(f"Extracting {CIRCUIT.package} with InnerConfig (log {log.relative_to(ROOT)})", flush=True)
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=repo, env=env, stdout=subprocess.PIPE,
                                stderr=stream, text=True)
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS assert_complete"):
            print(line, flush=True)
    return result.stdout


if __name__ == "__main__":
    toolchain = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = toolchain["rust_toolchain"]
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        model = extract_complete(Path(directory))
    require(model == (ROOT / COMPLETE_MODULE).read_text(), f"Stale extraction {COMPLETE_MODULE}")
    print(f"PASS reproduced {COMPLETE_MODULE}")
