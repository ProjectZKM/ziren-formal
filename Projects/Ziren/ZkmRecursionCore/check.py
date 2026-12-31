"""Regenerate the recursion chips from the pinned Rust and compare them byte for byte."""
import argparse
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent / "extractor"))
from render import probe, render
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


def main(write):
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        check_layers(repo)
        outputs = render(probe(repo))
    for path, text in outputs.items():
        if write:
            (ROOT / path).write_text(text)
        require((ROOT / path).read_text() == text, f"Stale extraction {path}. Review it with --write.")
        print(f"PASS reproduced {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated modules")
    main(parser.parse_args().write)
