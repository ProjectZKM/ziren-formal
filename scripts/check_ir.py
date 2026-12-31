"""End-to-end controls for the two Builder IR extraction paths."""
from functools import partial
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

from builder_ir import lower, render_complete
from fold import render_fold
from probe import install_complete, install_fold, isolated_fold, run as run_probe, unpack_ziren
from sources import CIRCUIT, COMPLETE_MODULE, FOLD_MODULE, P3, ROOT, WORK, require


# The full probe and this isolated one build the same crate with different drivers.
run = partial(run_probe, work=WORK / "ir")


def mutate(source, mutation):
    cmd = ["cargo", "run", "--quiet", "--locked", "--manifest-path",
           str(ROOT / "scripts/ir/Cargo.toml"), "--bin", "mutate", "--", mutation]
    return subprocess.run(cmd, input=source, text=True, stdout=subprocess.PIPE, check=True,
                          env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "ir-tools"))).stdout


def trace_fold(repo, children=None):
    if children is None:
        output = run(repo, CIRCUIT.package, "formal-fold")
    else:
        binary = WORK / "ir/dsl-target/debug/formal-fold"
        output = subprocess.check_output([binary, str(children)], cwd=repo, text=True)
    header, marker, trace = output.partition("-- FOLD MODULE\n")
    require(marker and not header, "Missing isolated fold trace")
    return trace


def check(trace, name, path, render):
    (WORK / "ir" / f"{name}.trace").write_text(trace)
    require(render(trace) == (ROOT / path).read_text(), f"Stale extraction {path}")
    print(f"PASS regenerated {path} from .work/ir/{name}.trace", flush=True)


def check_invalid():
    for bad in ("set 2 add 1 #1", "set 2 imm #2130706433", "eq 1 #0",
                "in 1 flag\nin 1 flag", "unknown 5", "set 2 imm #1\nend 2"):
        try:
            lower(bad + "\nend 1")
        except (SystemExit, ValueError):
            continue
        raise SystemExit(f"Accepted malformed trace {bad!r}")
    print("PASS malformed register streams rejected")


def controls(repo, baseline):
    binary = WORK / "ir/dsl-target/debug/formal-fold"
    empty = subprocess.run([binary, "0"], cwd=repo, text=True, capture_output=True)
    require(empty.returncode == 101 and "panicked" in empty.stderr and not empty.stdout,
            "Expected the generator to reject empty input")
    print("PASS empty input rejected by the original initializer")
    first, later, _ = lower(baseline)
    for n in (1, 2, 5):
        require(lower(trace_fold(repo, n)) == [first] + [later] * (n - 1),
                f"Transitions differ on {n} children")
    print("PASS first and repeated transitions agree for 1, 2, 3 and 5 children")
    machine = repo / CIRCUIT.directory / "src/machine"
    path = machine / "compress_jagged.rs"
    source = path.read_text()
    path.write_text(mutate(source, "sum"))
    install_fold(machine, record=False)
    changed = trace_fold(repo)
    for old, new in zip(lower(baseline), lower(changed), strict=True):
        require(old.checks == new.checks and old.count == new.count, "Unexpected check change")
        diff = [i for i, (x, y) in enumerate(zip(old.outputs, new.outputs, strict=True)) if x != y]
        require(diff == list(range(231, 236)), f"Wrong affected output lanes {diff}")
        for i in diff:
            x, y = old.outputs[i].args[0], new.outputs[i].args[0]
            require((x.op, y.op) == ("add", "sub") and x.args == y.args, "Lost sum mutation")
    require(render_fold(changed) != render_fold(baseline), "Unchanged Lean after sum mutation")
    print("PASS changing addition to subtraction changes all five sum lanes in every step")
    path.write_text(mutate(source, "position"))
    # A change to the iteration partition must fail in the slicer itself.
    try:
        install_fold(machine, record=False, capture=True)
    except subprocess.CalledProcessError as error:
        require("unsupported dependence on child position" in error.stderr, error.stderr)
    else:
        raise SystemExit("Unexpected child index accepted")
    print("PASS unsupported child position rejected")
    path.write_text(source)
    complete = machine / "complete.rs"
    complete.write_text(mutate(complete.read_text(), "complete"))
    run(repo, "zkm-recursion-compiler", "formal-complete", rejection="valid completion rejected")
    print("PASS reversing the completion comparison rejected by the native witness")


def main():
    check_invalid()
    tc = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = tc["rust_toolchain"]
    (WORK / "ir").mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install_complete(repo)
        complete = run(repo, "zkm-recursion-compiler", "formal-complete")
        check(complete, "complete", COMPLETE_MODULE, render_complete)
        isolated_fold(repo)
        fold = trace_fold(repo)
        check(fold, "compose", FOLD_MODULE, render_fold)
        controls(repo, fold)


if __name__ == "__main__":
    main()
