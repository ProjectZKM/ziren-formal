"""Extract the Take1 sequences, audit their theorems and reject changed sources."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from negative import reject
from source import ROOT, WORK, unpack_bitvm

HERE = Path(__file__).resolve().parent
MODEL = HERE / "Extraction.lean"
GRAPH = HERE.parent / "Graph/Cargo.toml"
TX = "crates/goat/src/transactions/take1.rs"
CONNECTOR = "crates/goat/src/connectors/connector_a.rs"
BASE = "crates/goat/src/connectors/base.rs"
LOCK = "c.connector_a.val"
# Changed Rust source, and the changed Lean definition that must break `delays`.
CHANGES = [
    (TX, "let input_1_leaf = 0;", "let input_1_leaf = 1;", LOCK, "4294967295"),
    (TX, "transaction::Version(2)", "transaction::Version(1)", "Nat := 2", "Nat := 1"),
    (CONNECTOR, "timelock_config.connector_a,", "timelock_config.connector_d,",
     LOCK, "c.connector_d.val"),
]
# Changes outside the projected vocabulary. The extractor must stop on each.
UNSUPPORTED = [
    (CONNECTOR, "generate_timelock_tx_in(input, self.take1_blocks_timelock)",
     "generate_default_tx_in(input)"),
    (CONNECTOR, "generate_timelock_taproot_script(",
     "generate_timelock_script("),
    (BASE, "sequence: Sequence::MAX", "sequence: Sequence::ZERO"),
    (BASE, "{\n    let mut tx_in = generate_default_tx_in(input);\n    tx_in.sequence = Sequence(num_blocks);\n    tx_in\n}\n\n/*",
     "{\n    let mut tx_in = generate_default_tx_in(input);\n    tx_in.sequence = Sequence(num_blocks | 1 << 31);\n    tx_in\n}\n\n/*"),
]


def extract(repo):
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "bitvm-graph-target"))
    return subprocess.run(["cargo", "run", "--quiet", "--locked", "--manifest-path", GRAPH,
                           "--", repo, "take1-sequence"], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def changed(repo, file, before, after):
    path = repo / file
    source = path.read_text()
    if source.count(before) != 1:
        raise SystemExit(f"Ambiguous source mutation in {file}")
    path.write_text(source.replace(before, after))
    result = extract(repo)
    path.write_text(source)
    return result


def mutations(repo):
    model = MODEL.read_text()
    for file, before, after, old, new in CHANGES:
        result = changed(repo, file, before, after)
        if result.returncode or result.stdout != model.replace(old, new):
            raise SystemExit(f"Extraction does not follow {after} in {file}\n{result.stderr}")
        reject("Take1", "Extraction", old, new, "Proofs", "delays")
    for file, before, after in UNSUPPORTED:
        result = changed(repo, file, before, after)
        if result.returncode == 0 or "sequence.rs" not in result.stderr:
            raise SystemExit(f"Expected the extractor to reject {after} in {file}\n{result.stderr}")
    print(f"PASS extraction rejects {len(UNSUPPORTED)} unsupported source changes")
    # The lower bound on connector A is what makes one action window sufficient.
    reject("Timelocks", "Generated",
           '(ensure_at_least "connector_a" (config.connector_a.val) action_window)', "True",
           "Policy", "accepted")


def audit():
    subprocess.run(["lake", "build", "+Projects.BitVMNode.BitvmGc.Take1.Proofs"], cwd=ROOT, check=True)
    output = subprocess.check_output(["lean", HERE / "Audit.lean"], cwd=ROOT, text=True)
    print(output, end="")
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    expected = re.findall(r"^theorem (\w+)\b", (HERE / "Proofs.lean").read_text(), re.M)
    entries = re.findall(r"^'BitVM\.Take1\.(\w+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", output, re.M)
    if not expected or sorted(expected) != sorted(n for n, _ in entries):
        raise SystemExit("Take1 theorem audit does not match Proofs.lean")
    for name, axioms in entries:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"PASS {len(entries)} Take1 maturity theorems and axiom audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update the extracted Lean module")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_bitvm(Path(directory))
        result = extract(repo)
        if result.returncode:
            raise SystemExit(result.stderr)
        if args.write:
            MODEL.write_text(result.stdout)
        if result.stdout != MODEL.read_text():
            raise SystemExit("Stale Take1 extraction. Re-run with --write and review the diff.")
        print("PASS Take1 sequence extraction", flush=True)
        audit()
        mutations(repo)
