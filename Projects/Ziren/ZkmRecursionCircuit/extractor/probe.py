"""Build the two recursion probes in a disposable, verified source archive."""
from hashlib import sha256
import os
import shutil
import subprocess
import tarfile
import tomllib

from sources import CIRCUIT, PINS, ROOT, SOURCES, WORK, download, require

RUST = ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust"


def unpack_ziren(tmp):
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
    return repo


def install_complete(repo):
    driver = repo / "crates/recursion/compiler/src/bin/formal-complete"
    driver.mkdir(parents=True)
    shutil.copyfile(RUST / "assert_complete.rs", driver / "main.rs")
    shutil.copyfile(RUST / "builder_ir.rs", driver / "builder_ir.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/tests/assert_complete.rs", driver / "checks.rs")


def install_fold(machine, *, record, capture=False, isolated=False):
    folder = machine / "formal_callers"
    folder.mkdir(exist_ok=True)
    for name in ["builder_ir.rs", "sponge.rs"]:
        shutil.copyfile(RUST / name, folder / name)
    # The loop calls this private function. The driver compiles the loop in another module.
    source = machine / "compress_jagged.rs"
    text, private = source.read_text(), "\nfn assert_digests_kept_without_execution<"
    if private in text:
        source.write_text(text.replace(private, private.replace("fn", "pub(crate) fn")))
    args = ["cargo", "run", "--quiet", "--locked", "--manifest-path",
            str(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/ir/Cargo.toml"), "--", str(machine), str(RUST / "fold.rs")]
    if record:
        args.append("--callers" if isolated else "--record")
    subprocess.run(args, check=True, capture_output=capture, text=True,
                   env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "ir-tools")))


def isolated_fold(repo):
    src = repo / CIRCUIT.directory / "src"
    machine = src / "machine"
    install_fold(machine, record=False)
    shutil.copyfile(RUST / "ir_probe.rs", machine / "formal_callers.rs")
    with (machine / "mod.rs").open("a") as f:
        f.write("\npub mod formal_callers;\n")
    (src / "bin").mkdir(exist_ok=True)
    (src / "bin/formal-fold.rs").write_text(
        "fn main() { zkm_recursion_circuit::machine::formal_callers::run(); }\n")


def run(repo, package, name, *, work=WORK, rejection=None, observed=None):
    args = ["cargo", "run", "--locked", "-p", package, "--no-default-features", "--bin", name]
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / "dsl-target"), CARGO_PROFILE_DEV_DEBUG="0")
    suffix = "-mutated" if rejection else ""
    log = work / f"{name}{suffix}.log"
    print(f"Extracting {CIRCUIT.package} with InnerConfig (log {log.relative_to(ROOT)})", flush=True)
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=repo, env=env, stdout=subprocess.PIPE,
                                stderr=stream, text=True)
    if rejection is not None:
        require(result.returncode != 0 and rejection in log.read_text(),
                f"Expected {rejection!r} in {log}")
        return
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS "):
            if observed is not None:
                observed.append(line)
            print(line, flush=True)
    return result.stdout
