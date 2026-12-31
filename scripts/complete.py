"""Extract completion checks and their callers by running the actual Ziren recursion builder."""
from hashlib import sha256
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path
import tomllib

from fold import render_fold
from sources import (CALLER_MODULE, CIRCUIT, COMPLETE_MODULE, FOLD_MODULE, KEY_MODULE,
                     P3, PINS, ROOT, SHRINK_MODULE, SOURCES, WORK, download, require)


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
    assertions = run(repo, "zkm-recursion-compiler", "formal-complete")
    instrument_callers(repo / CIRCUIT.directory / "src")
    callers = run(repo, CIRCUIT.package, "formal-callers")
    callers, shrink = callers.split("-- SHRINK MODULE\n")
    shrink, fold = shrink.split("-- FOLD MODULE\n")
    fold, keys = fold.split("-- KEY MODULE\n")
    return {COMPLETE_MODULE: assertions, CALLER_MODULE: callers, SHRINK_MODULE: shrink,
            FOLD_MODULE: render_fold(fold), KEY_MODULE: render_keys(repo, keys)}


def render_keys(repo, branches):
    src = repo / CIRCUIT.directory / "src"
    require("proof.path.iter().zip(proof.index.iter().rev())" in
            (src / "merkle_tree.rs").read_text(), "Unexpected path order")
    require("vk_merkle_proofs.into_iter().zip(values).zip(digests)" in
            (src / "machine/vkey_proof.rs").read_text(), "Unexpected batch order")
    model = (ROOT / "scripts/recursion/KeyPaths.lean.in").read_text()
    chip = repo / "crates/recursion/core/src/chips/select.rs"
    lines = chip.read_text().splitlines()
    inputs = {"in1": "node i", "in2": "sibling i"}
    for slot, marker in enumerate(["@LEFT@", "@RIGHT@"], 1):
        offset = 235 + (slot - 1) * 4
        require(lines[offset].strip() == f"local.vals.out{slot},", "Unexpected Select output")
        expr = lines[offset + 1].strip().replace("local.vals.", "").replace("AB::Expr::ONE", "1")
        match = re.fullmatch(r"bit \* (in[12]) \+ \(1 - bit\) \* (in[12]),", expr)
        require(match, "Unexpected Select constraints")
        model = model.replace(marker, f"bit * {inputs[match[1]]} + (1 - bit) * {inputs[match[2]]}")
    return model.replace("@KEYS@", branches.rstrip())


def host_guards(prover):
    """Translate only the rejecting completion comparison of each root verifier."""
    guards = []
    for name, file, line in [
        ("compressedVerifier", "verify.rs", 274),
        ("shrinkVerifier", "verify.rs", 314),
        ("compactVerifier", "shrink/compact.rs", 300),
        ("zkVerifier", "compress/zk.rs", 309),
    ]:
        lines = (prover / file).read_text().splitlines()
        if file == "verify.rs":
            comparison = "if public_values.is_complete != KoalaBear::ONE {"
            reject = line
        else:
            comparison = "|| pv.is_complete != KoalaBear::ONE"
            reject = line + 3
            require(lines[line - 4].strip().startswith("if !is_root_public_values_valid(")
                    and lines[reject - 1].strip() == "{", f"Unexpected binding check in {file}")
        require(lines[line - 1].strip() == comparison and
                lines[reject].strip().startswith("return Err(MachineVerificationError::InvalidPublicValues("),
                f"Unexpected root rejection at {file}:{line}")
        guards.append(f'    println!("  | .{name} => ¬ (p {{}} ≠ 1)", COL.is_complete);')
    return "\n".join(guards)


def instrument_callers(src):
    machine = src / "machine"
    template = (ROOT / "scripts/recursion/callers.rs").read_text()
    for name, file, first, last in [
        ("compose", "compress_jagged.rs", 669, 694),
        ("normalize", "core_jagged.rs", 544, 554),
        ("shrink", "wrap.rs", 521, 524),
    ]:
        lines = (machine / file).read_text().splitlines()
        marker = f"    // @{name}"
        require(template.count(marker) == 1, f"Missing {marker}")
        template = template.replace(marker, "\n".join(lines[first - 1:last]))
    shrink = (ROOT / "scripts/recursion/shrink.rs").read_text()
    body = (machine / "wrap.rs").read_text().splitlines()[520:576]
    (machine / "formal_callers").mkdir()
    (machine / "formal_callers/shrink.rs").write_text(
        shrink.replace("    // @tail", "\n".join(body)))
    fold = (ROOT / "scripts/recursion/fold.rs").read_text()
    lines = (machine / "compress_jagged.rs").read_text().splitlines()
    require(lines[393].strip() in fold, "Unexpected Compose loop header")
    for name, first, last in [("init", 136, 161), ("loop", 395, 654), ("snapshot", 657, 672)]:
        fold = fold.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    (machine / "formal_callers/fold.rs").write_text(fold)
    shutil.copyfile(ROOT / "scripts/recursion/keys.rs", machine / "formal_callers/keys.rs")
    host = host_guards(src.parents[2] / "prover/src")
    (machine / "formal_callers.rs").write_text(template.replace("    // @host", host))
    with (machine / "mod.rs").open("a") as stream:
        stream.write("\npub mod formal_callers;\n")
    path = machine / "complete.rs"
    code = path.read_text()
    require(code.endswith("\n}\n"), "Unrecognized assert_complete body")
    capture = ("    super::formal_callers::record(*public_values, is_complete, "
               "builder.get_mut_operations().vec.len());\n")
    path.write_text(code[:-2] + capture + "}\n")
    (src / "bin").mkdir(exist_ok=True)
    (src / "bin/formal-callers.rs").write_text(
        "fn main() { zkm_recursion_circuit::machine::formal_callers::run(); }\n")


def run(repo, package, name):
    args = ["cargo", "run", "--locked", "-p", package, "--no-default-features", "--bin", name]
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "dsl-target"), CARGO_PROFILE_DEV_DEBUG="0")
    log = WORK / f"{name}.log"
    print(f"Extracting {CIRCUIT.package} with InnerConfig (log {log.relative_to(ROOT)})", flush=True)
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=repo, env=env, stdout=subprocess.PIPE,
                                stderr=stream, text=True)
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS "):
            print(line, flush=True)
    return result.stdout


if __name__ == "__main__":
    toolchain = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = toolchain["rust_toolchain"]
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        models = extract_complete(Path(directory))
    for path, model in models.items():
        require(model == (ROOT / path).read_text(), f"Stale extraction {path}")
        print(f"PASS reproduced {path}")
