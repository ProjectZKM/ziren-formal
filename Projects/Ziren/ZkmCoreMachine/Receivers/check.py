"""Regenerate the interactions of the rows that receive a system call and audit their theorems."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from interactions import CHIPS, render
from sources import ROOT, WORK, require
from vm import audit


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def syscall_check():
    """The check of the SYSCALL row. Its renderer has the same module name as the one here."""
    own = sys.modules.pop("interactions")
    module = load("syscall_check", HERE.parent / "Syscall/check.py")
    sys.modules["interactions"] = own
    return module


syscall = syscall_check()
MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
# The chip of the SYSCALL row and the three chips here, with one generated proof each.
EXTRACTED = (syscall.CHIP, *CHIPS)
EXECUTOR = "crates/core/executor/src"
LINUX = f"{EXECUTOR}/syscalls/precompiles/sys_linux"
# Rust sources that Model.lean transcribes. A change needs a new review.
MODEL = {
    (f"{LINUX}/mod.rs", r"\A.*\Z"):
        "2acb3823493fb8e7c19425ba8d2f559a6f5161c4a56fcc9418c0aca95d7b12b0",
    (f"{LINUX}/sysbrk.rs", r"\A.*?(?=^#\[cfg\(test\)\])"):
        "3274918c84524e40d54ec48132268b18c0bdf383b4eb310ceb8720b9e905e221",
    (f"{LINUX}/sysclone.rs", r"\A.*\Z"):
        "0f5eaeb6fdd3e2264960822c433de4c944da8ab1a86d021f0bf0ec2de05de6a0",
    (f"{LINUX}/sysexitgroup.rs", r"\A.*\Z"):
        "6a2f4df1a5fac0f74dead2cc9a720a0bd2b6b311106f7db7aa571b2dd83cf75d",
    (f"{LINUX}/sysfcntl.rs", r"\A.*\Z"):
        "ca185af3629ec53df4e29fa8a5338882672a5f087d204a096f510eb837bab8db",
    (f"{LINUX}/sysmmap.rs", r"\A.*?(?=^#\[cfg\(test\)\])"):
        "5d742807ff7b91807c6565a9c20cc1f9a0bb2ca0aaec68d017a6b1fc9bb65382",
    (f"{LINUX}/sysnop.rs", r"\A.*\Z"):
        "d026505e75c6115551b7cc5ee94e042d720146e9606d139e9432e5b493c0fd57",
    (f"{LINUX}/sysread.rs", r"\A.*\Z"):
        "99d9bc3645abc6d53d418342442b2e27608c6102595b6668522cd64784cf5b1b",
    (f"{LINUX}/syswrite.rs", r"\A.*\Z"):
        "4519440e9e35f7b1560df3d195614eff349a16e31a6f4e6d88e3f1b0058a9f76",
    # The handler of each Linux call.
    (f"{EXECUTOR}/syscalls/mod.rs",
     r"^    syscall_map\.insert\(SyscallCode::SYS_BRK,.*?(?=^\n?    syscall_map\n)"):
        "96c24c1e8722612695cac417b51a5a2e48b22dbc226214ccb32b11483306de69",
    # The ceiling of the heap and the constants of its definition.
    (f"{EXECUTOR}/program.rs", r"^pub const MAX_MEMORY: .*?^pub const INPUT_FLOOR: [^\n]*\n"):
        "c2dc03bd1e119cc9b2ad3eca96300d2ab07ebd8b2946431d1917585415147dce",
    # The three standard file descriptors.
    ("crates/primitives/src/consts.rs",
     r"^    pub const FD_STDIN: .*?^    pub const FD_STDERR: [^\n]*\n"):
        "81af731e1c993a6af17bf94b7796558ba4be3650c0c9d4b04ed58960ee06c7bb",
    # The register numbers.
    (f"{EXECUTOR}/register.rs", r"^pub enum Register \{.*?^}\n"):
        "586fad1f2de93dff05ebae6cce19b4e5f2f88487d23040568d789079a4f52569",
}
MODULES = ["Extraction", "Model", "Tables", "Linux", "Bus", "Compose", "Checked", "Examples"]
GENERATED = "Extraction"
# The balance premises from the lookup checks. They import the balance theorems of the library.
BALANCE = MACHINE / "Balance"
REUSED = [MACHINE / "Lookup/Checked"]
REQUIRED = [
    "core_row", "table_row", "decoded", "mmap_row", "brk_row", "clone_row", "exit_row",
    "fcntl_row", "read_row", "write_row", "nop_row", "linux_row", "one_format", "flagged",
    "delivered", "distinct_rows", "linux_call", "table_call", "distinct_moments",
    "distinct_calls", "padded_checked", "local_checked", "local_kinds", "global_checked",
    "shards_sound", "shards_balance", "mmap_example"]


def model(repo):
    """Compare the digests of the transcribed sources, those of the SYSCALL model included."""
    syscall.model(repo)
    changed = []
    for (path, pattern), digest in MODEL.items():
        found = re.findall(pattern, (repo / path).read_text(), re.M | re.S)
        require(len(found) == 1, f"Ambiguous model source {pattern} in {path}")
        actual = sha256(found[0].encode()).hexdigest()
        if actual != digest:
            changed.append(f"{path} {pattern[:40]!r} SHA256 {actual}")
    require(not changed, "Review the model sources\n" + "\n".join(changed))


def generate(stage, repo):
    """Extract the four chips and run the driver."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    driver = repo / "crates/fv/picus/examples/receivers.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    chips = [arg for chip in EXTRACTED for arg in ("--chip", chip)]
    subprocess.run([*run, "--", *chips, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    inventory = json.loads((HERE.parent / "Forms/inventory.json").read_text())
    texts = {}
    for chip in EXTRACTED:
        texts[chip] = (stage / f"ZirenDet/Chips/{chip}.lean").read_text()
        actual = sha256(texts[chip].encode()).hexdigest()
        require(actual == inventory[chip]["sha256"],
                f"Review the new {chip} output, SHA256 {actual}")
    output = subprocess.check_output([*run, "--example", "receivers"], cwd=repo, env=env, text=True)
    return texts, output


def claims():
    """Every public theorem of the component is audited."""
    names = [n for module in MODULES if module != GENERATED for n in
             re.findall(r"^theorem ([\w.]+)", (HERE / f"{module}.lean").read_text(), re.M)]
    require(len(names) == len(set(names)), "Repeated theorem name")
    missing = [name for name in REQUIRED if name not in names]
    require(not missing, f"Missing theorem {missing}")
    return {f"ZirenDet.Receivers.{name}" for name in names}


def stage_sources(stage, texts):
    """Stage the relations, the vendored specification, the SYSCALL proofs and the proofs here."""
    env = syscall.stage_sources(stage, texts[syscall.CHIP])
    for chip in CHIPS:
        (stage / f"ZirenDet/Chips/{chip}.lean").write_text(syscall.relation(texts[chip]))
    for module in [*REUSED, *(PROOFS / name for name in [*MODULES, "Audit"])]:
        target = stage / f"{module}.lean"
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f"{module}.lean", target)
    # The staged root hides the objects that lake built, as in the lookup check.
    built = ROOT / ".lake/build/lib/lean" / BALANCE
    require((built / "Proofs.olean").is_file(), "Run lake build before this check")
    shutil.copytree(built, stage / BALANCE)
    return env


def build(stage, write):
    """Regenerate the interactions, stage every module and compile the proofs."""
    repo = syscall.alu.unpack(stage)
    model(repo)
    texts, output = generate(stage, repo)
    text = render(output, texts)
    path = HERE / f"{GENERATED}.lean"
    if write:
        path.write_text(text)
    require(text == path.read_text(), f"Unexpected {GENERATED}. Review it with --write.")
    expected = claims()
    print("PASS AIR digests, model sources, row interactions and other receivers", flush=True)
    env = stage_sources(stage, texts)
    modules = syscall.closure(stage, [PROOFS / name for name in MODULES])
    syscall.alu.compile(stage, env, modules)
    return env, expected


def check(stage, write):
    env, expected = build(stage, write)
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS the rows that receive a system call, {len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated module")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args.write)
