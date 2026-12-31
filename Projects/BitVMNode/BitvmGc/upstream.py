"""Run independent Rust and finite TLA+ checks on the same pinned source."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from source import WORK, download, unpack_bitvm

TLC_REV = "v1.8.0"
TLC_SHA256 = "649f217632db06cd5ae2f6e4fc82a0ea0872e6471f7b6b59fe19a3e02db5abdf"


def native(repo):
    toolchain = tomllib.loads((repo / "rust-toolchain.toml").read_text())["toolchain"]
    # tla_shipped_values embeds CARGO_MANIFEST_DIR at compile time. A cached
    # test binary can point into a previous, already removed checkout.
    env = dict(os.environ, CARGO_TARGET_DIR=str(repo.parent / "bitvm-native"),
               RUSTUP_TOOLCHAIN=toolchain["channel"])
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    # The upstream fixture test supports an explicit regeneration mode.
    env.pop("UPDATE_TLA_VALUES", None)
    cargo = ["cargo", "test", "--locked", "-p", "bitvm-gc"]
    for tests in (["--test", "transaction_graph_invariants", "--test", "tla_shipped_values"],
                  ["--lib", "timelocks::tests"]):
        subprocess.run(cargo + tests, cwd=repo, env=env, check=True)


def tla(repo, stage):
    jar = WORK / "tools" / f"tla2tools-{TLC_REV}.jar"
    download(f"https://github.com/tlaplus/tlaplus/releases/download/{TLC_REV}/tla2tools.jar",
             jar, TLC_SHA256)
    # Match the upstream TLC invocation and isolate state files from the checkout.
    model_dir = repo / "audit/tla"
    shutil.copyfile(model_dir / "ShippedTimelockValues.tla", stage / "ShippedTimelockValues.tla")
    for model in ("TransactionGraph", "BridgeSafety"):
        for suffix in (".tla", ".cfg"):
            shutil.copyfile(model_dir / (model + suffix), stage / (model + suffix))
        subprocess.run(["java", "-Xmx4G", "-XX:+UseParallelGC", f"-Djava.io.tmpdir={stage}",
                        "-jar", jar, "-workers", "2", "-metadir", f"states/{model}",
                        "-config", model + ".cfg", model + ".tla"], cwd=stage, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["rust", "tla"])
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        repo = unpack_bitvm(stage)
        if args.suite == "rust":
            native(repo)
        else:
            tla(repo, stage)


if __name__ == "__main__":
    main()
