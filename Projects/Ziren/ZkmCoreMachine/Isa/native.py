"""Decode the ISA vector words with the pinned executor and compare with the committed dump."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, SOURCES, WORK, download, require
from vm import detach

REPOSITORY = "ProjectZKM/Ziren"
VECTORS = "crates/core/executor/tests/spec_vectors"
FIELDS = ("opcode", "opcode_name", "op_a", "op_b", "op_c", "imm_b", "imm_c")


def unpack(stage):
    pin = PINS[REPOSITORY]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{REPOSITORY}/tar.gz/{rev}", archive,
             pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    return detach(stage / f"Ziren-{rev}")


def entry(fields):
    """One line of the driver in the form of the executor test's dump."""
    require(len(fields) == len(FIELDS) and fields[0] != "error",
            f"The pinned executor rejects a vector word {fields}")
    value = dict(zip(FIELDS, fields))
    for name in ("opcode", "op_a", "op_b", "op_c"):
        value[name] = int(value[name])
    for name in ("imm_b", "imm_c"):
        require(value[name] in ("true", "false"), f"Unexpected flag {fields}")
        value[name] = value[name] == "true"
    return value


def decode(stage, repo, words):
    """Run `Instruction::decode_from` of the pinned executor on every word."""
    driver = repo / "crates/fv/picus/examples/isa_decode.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/decode.rs", driver)
    listing = stage / "words.txt"
    listing.write_text("".join(f"{word}\n" for word in words))
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"), CARGO_PROFILE_DEV_DEBUG="0")
    output = subprocess.check_output(
        ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus", "--example", "isa_decode",
         "--", listing], cwd=repo, env=env, text=True)
    lines = [line.split(" ") for line in output.splitlines()]
    require([line[0] for line in lines] == words, "The driver skipped a word")
    return {line[0]: entry(line[1:]) for line in lines}


def check(stage):
    repo = unpack(stage)
    vectors = json.loads((repo / VECTORS / "vectors.json").read_text())["vectors"]
    committed = json.loads((repo / VECTORS / "decoded.json").read_text())
    words = sorted({f"{int(word, 16):08x}" for row in vectors for word in row["words"]})
    decoded = decode(stage, repo, words)
    require(decoded == committed,
            "The committed decoder dump differs from the pinned executor's decoding")
    print(f"PASS the committed dump equals the pinned executor's decoding of {len(decoded)} "
          "instruction words")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory))
