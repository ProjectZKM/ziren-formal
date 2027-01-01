"""Regenerate the recursion chips from the pinned Rust and compare them byte for byte."""
import argparse
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent / "extractor"))
from render import MODULE, probe, render
from probe import unpack_ziren
from sources import CIRCUIT, P3, ROOT, WORK, require


def toolchain():
    pins = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = pins["rust_toolchain"]


def check_layers(repo):
    """The shard verifier enters the Keccak layers only for a chip that the probe rejects."""
    code = (repo / CIRCUIT.directory / "src/shard.rs").read_text()
    branch = "let keccak = shard_chips.iter().position(|chip| is_layered_chip(&chip.name())).map("
    require(code.count(branch) == 1, "Unexpected condition for the Keccak layers")
    print("PASS the Keccak layers are entered only for a layered chip", flush=True)


def check_degrees(repo):
    """The prover builds Compress and Shrink with degree 3 and Wrap with degree 9, the extracted variants."""
    code = (repo / "crates/prover/src/lib.rs").read_text()
    for name, degree in (("Compress", 3), ("Shrink", 3), ("Wrap", 9)):
        constant = f"{name.upper()}_DEGREE"
        require(len(re.findall(rf"\bconst {constant}\b", code)) == 1
                and f"const {constant}: usize = {degree};" in code, f"Unexpected degree of {name}")
        require(code.count(f"pub type {name}Air<F> = RecursionAir<F, {constant}>;") == 1
                and len(re.findall(rf"\btype {name}Air\b", code)) == 1, f"Unexpected type of the {name} machine")
    for name in ("compress", "shrink", "wrap"):
        require(f"{name.capitalize()}Air::{name}_machine(" in code, f"The prover does not build the {name} machine")
    print("PASS the prover builds Compress and Shrink with degree 3 and Wrap with degree 9", flush=True)


def check_kinds(repo, outputs):
    """The model has one operation for each kind the pinned compiler accepts, and the sample uses every one."""
    model = (ROOT / MODULE / "Model/Compiler.lean").read_text()
    start = model.index("inductive Ir where")
    kinds = set(re.findall(r"\| (\w+)", model[start:model.index("\n\n", start)]))
    compiler = (repo / "crates/recursion/compiler/src/circuit/compiler.rs").read_text()
    accepted = set(re.findall(r"DslIr::(\w+)", compiler)) - {"Parallel"}
    require(kinds == accepted, f"The model and the compiler differ in {sorted(kinds ^ accepted)}")
    sample = outputs[MODULE / "Generated/Compiled.lean"]
    sample = sample[sample.index("def coverageIr"):sample.index("def coverageOps")]
    used = set(re.findall(r"^  \.(\w+)", sample, re.M))
    require(used == kinds, f"The coverage program lacks {sorted(kinds - used)}")
    print(f"PASS the model and the coverage program have the {len(kinds)} kinds the compiler accepts", flush=True)


def main(write):
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        check_layers(repo)
        check_degrees(repo)
        outputs = render(probe(repo))
        check_kinds(repo, outputs)
    for path, text in outputs.items():
        if write:
            (ROOT / path).write_text(text)
        require((ROOT / path).read_text() == text, f"Stale extraction {path}. Review it with --write.")
        print(f"PASS reproduced {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated modules")
    main(parser.parse_args().write)
