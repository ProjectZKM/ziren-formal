"""The pinned executor sources of the decoder and the Rust slice given to Hax."""
from hashlib import sha256
from pathlib import Path
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from sources import PINS, ROOT, SOURCES, WORK, download, require  # noqa: E402,F401

REPOSITORY = "ProjectZKM/Ziren"
EXECUTOR = "crates/core/executor/src"
MACHINE = "crates/core/machine/src"
PCS = "crates/pcs/src"
# Line ranges of the pinned files, their first line and the digest of the lines.
SLICE = [
    ("opcode", EXECUTOR + "/opcode.rs", 25, 90, "#[repr(u8)]",
     "eb281c15106b40691d2e1318acfb1ba142fe3a66d1ca82876b085ab47d5cbb6c"),
    ("instruction", EXECUTOR + "/instruction.rs", 12, 27, "pub struct Instruction {",
     "bfccee20c69a6ee5ad67d89aab7cf7d0aee10cc547cbca4afb6b79367fda3722"),
    ("new", EXECUTOR + "/instruction.rs", 64, 85, "    pub const fn new(",
     "0dde346a5c9719ca2535bd929a237b067373e2e9186758700107c98354d8a047"),
    ("decode_from", EXECUTOR + "/instruction.rs", 312, 515,
     "    pub fn decode_from(insn: u32) -> anyhow::Result<Self> {",
     "f3ab6f7212f913dac3e38deda5774304b5a219282c39c2beeaf988cec11a41ac"),
    ("sign_extend", EXECUTOR + "/utils.rs", 38, 47,
     "pub fn sign_extend<const N: usize>(value: u32) -> u32 {",
     "74ebb5646c1fc8077462ff9c6c97c3ec01234f895cfc03c6d7aacc35afb37210"),
]
# The cast of `Opcode::as_field` and the comparison of `InstructionCols::populate`.
USES = [
    (EXECUTOR + "/opcode.rs", 160, "        F::from_u32(self as u32)",),
    (EXECUTOR + "/register.rs", 7, "    ZERO = 0,"),
]
# Rust lines that `Table.lean` transcribes by hand. A change needs a new review of that file.
MODELS = [
    ("InstructionCols::populate", MACHINE + "/instruction.rs", 36, 45,
     "    pub fn populate(&mut self, instruction: &Instruction) {",
     "bacb2cdd78bac0255d1b12997ab4fef2e9d2239b92d1f92fa70a1183d2fbf942"),
    ("generate_preprocessed_trace", MACHINE + "/program/mod.rs", 63, 88,
     "    fn generate_preprocessed_trace(",
     "16931a90aa9f97066c1279950ad1f509d4a65cb362933b184e929f3889778d1b"),
    ("Word::from", PCS + "/word.rs", 75, 79,
     "impl<F: PrimeCharacteristicRing> From<u32> for Word<F> {",
     "31bf35f62d6e5f3798aaeaa17eda71ba475ab6710df98a5db78c8a0b14d464f3"),
    ("Program::from", EXECUTOR + "/program.rs", 246, 255,
     "        let instructions: Vec<_> = words",
     "d2b4316807ff33570282e15bd5ef4b3b4ca05c9e1545a19b425e78056a77e56a"),
]
# The stored Hax output. `upstream.py` regenerates it. This registry detects an edit without Hax.
GENERATED = {
    "Generated.lean": "fd007c0b5d8ed29c394e72405ec8fffb4af119a230faefa5c25f55972eb92c1d",
    "Generated/Types.lean": "b854f5d3e5e3e64a4ca86b834fe1e9b1cd2d946cf12754dad377aceca2a7ccbf",
    "Generated/Funs.lean": "f62a2ba5f51ed8f7b6087e8e39d19e303160538b45759e6ba1817665464ecb55",
    "Generated/FunsExternal.lean":
        "6bf37e8bd0b01e42afbf834238f0ab9e518a0791439a1f2d5a5fbd276bcdd145",
    "Generated/Assumptions/FunsExternal.lean":
        "820bc469e0791a41035879a86254076cf11e3b8fd41fd930ae4e01c634f55345",
}
# Glue of the slice. Everything else is the pinned text. `anyhow::Result` and the two logging
# macros are replaced by local items of the same names, so that the function body is unchanged.
HEAD = """#![no_std]
#![allow(unused_macros, unused_imports, unused_variables)]
mod anyhow {
    pub type Result<T> = core::result::Result<T, ()>;
}
mod log {
    macro_rules! trace {
        ($($t:tt)*) => {};
    }
    macro_rules! debug {
        ($($t:tt)*) => {};
    }
    pub(crate) use debug;
    pub(crate) use trace;
}
"""
# `Opcode::as_field` is `F::from_u32(self as u32)`. The slice keeps the cast.
TAIL = """pub fn opcode_number(opcode: Opcode) -> u32 {
    opcode as u32
}
"""
MANIFEST = """[package]
name = "zkm-decode"
version = "0.1.0"
edition = "2021"
"""


def unpack(stage, prefixes=(EXECUTOR, MACHINE, PCS)):
    """Extract the three source directories of the pinned archive."""
    pin = PINS[REPOSITORY]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{REPOSITORY}/tar.gz/{rev}", archive,
             pin["archive_sha256"])
    roots = tuple(f"Ziren-{rev}/{prefix}/" for prefix in prefixes)
    with tarfile.open(archive) as tar:
        tar.extractall(stage, members=[m for m in tar if m.name.startswith(roots)],
                       filter="data")
    return stage / f"Ziren-{rev}"


def lines(repo, file, first, last):
    data = (repo / file).read_text().splitlines()
    return "\n".join(data[first - 1:last]) + "\n"


def pinned_lines(repo, registry):
    """The registered line ranges, each with its first line and its digest."""
    found = {}
    for name, file, first, last, starts, digest in registry:
        text = lines(repo, file, first, last)
        actual = sha256(text.encode()).hexdigest()
        require(text.startswith(starts), f"Unexpected first line of {name} at {file}:{first}")
        require(actual == digest, f"Review the new {name} at {file}:{first}, SHA256 {actual}")
        found[name] = text
    return found


def parts(repo):
    """The pinned line ranges of the slice."""
    for file, line, text in USES:
        require(lines(repo, file, line, line) == text + "\n", f"Unexpected {file}:{line}")
    return pinned_lines(repo, SLICE)


def check_models(repo):
    return len(pinned_lines(repo, MODELS))


def check_generated(root=HERE):
    for name, digest in GENERATED.items():
        actual = sha256((root / name).read_bytes()).hexdigest()
        require(actual == digest, f"Review the new {name}, SHA256 {actual}")
    return len(GENERATED)


def slice_source(repo):
    """The crate given to Hax: the pinned lines in one module, with the glue above."""
    p = parts(repo)
    require(p["opcode"].rstrip().endswith("}") and p["decode_from"].rstrip().endswith("}"),
            "The slice cuts an item")
    return "".join([HEAD, p["opcode"], p["instruction"], "impl Instruction {\n", p["new"], "\n",
                    p["decode_from"], "}\n", p["sign_extend"], TAIL])


def write_slice(repo, target):
    (target / "src").mkdir(parents=True, exist_ok=True)
    (target / "Cargo.toml").write_text(MANIFEST)
    (target / "src/lib.rs").write_text(slice_source(repo))
    return target


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    out = Path(sys.argv[1])
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        write_slice(unpack(Path(directory)), out)
    print(f"Wrote the decoder slice to {out}")
