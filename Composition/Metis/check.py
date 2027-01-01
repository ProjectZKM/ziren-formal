"""Verify the pinned layouts, replay both accepted-range vectors and audit every theorem."""
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from Projects.ZirenMetis.Bridge.layout import generate  # noqa: E402
from Projects.ZirenMetis.Bridge.pins import (  # noqa: E402
    AGG, GUEST, GUEST_VECTOR, L1, PROTOCOL_VECTOR, SCHEMA, VERIFIER, pinned,
)
from tools.sources import require  # noqa: E402

PROJECT = ROOT / "Projects/ZirenMetis/Bridge"


def vector(text):
    """Check fields shared between acceptRange calldata and its journal, without a hash oracle."""
    v = json.loads(text)

    def value(key):
        return bytes.fromhex(v[key].removeprefix("0x"))

    def words(data):
        require(len(data) % 32 == 0, "Partial ABI word")
        return [data[i:i+32] for i in range(0, len(data), 32)]

    call = value("calldata")
    args = words(call[4:])
    journal = words(value("publicValues"))
    require(call[:4].hex() == "11b5d767" and len(journal) == 28, "Wrong selector or journal size")
    require(args[0] == journal[2], "Mismatched proof configuration")
    # These two upstream fixtures each contain one batch. Do not generalize
    # their offsets to all claims or infer any on-chain acceptance from them.
    def number(word):
        return int.from_bytes(word, "big")

    require([number(args[i]) for i in (1, 2, 3, 17)] == [96, 608, 448, 1]
            and args[18] == value("batchID"), "Different claim or batch encoding")
    require(journal[4:7] == list(map(value, ("batchCommitment", "replayCommitment",
                                             "rangePublicationCommitment"))), "Commitment mismatch")
    require(args[5:7] == [journal[5], journal[7]] and args[7:17] == journal[18:28],
            "Claim replay, history or post-state differs")
    start, end, start_time, end_time = [number(args[4][i:i+8]) for i in range(0, 32, 8)]
    require(args[4] == value("range") and number(journal[8]) + 1 == start
            and number(journal[18]) == end and start_time <= end_time, "Range mismatch")
    for i in (8, 18):
        require(all(number(journal[i+j]) < 2**64 for j in (0, 3, 9))
                and number(journal[i+6]) in (0, 1), "Invalid scalar word")


def controls(sources):
    # Exercise the projection independently of archive hash checks.
    mutations = [
        (SCHEMA, "uint64 count;", "uint32 count;"),
        (SCHEMA, "bytes32 identity;\n    bytes32 root;", "bytes32 root;\n    bytes32 identity;"),
        (AGG, "vkey_commitment(&input.da_vkey)", "vkey_commitment(&input.range_vkey)"),
        (AGG, "out.extend(self.programs.abi_encode())", "out.extend(self.values.abi_encode())"),
        (GUEST + "src/main.rs", "commit_slice(&public.encode())", "commit_slice(&public.values.encode())"),
        (L1, "AcceptedRecord(batches, proofConfigHash, post)", "AcceptedRecord(batches, proofConfigHash, parent)"),
        (L1, "claim.range, bitmaps", "claim.range, oldBitmaps"),
        (L1, "abi.encode(values)", "abi.encode(post)"),
        (L1, "acceptedRecords[endHeight] = record", "acceptedRecords[startHeight] = record"),
        (VERIFIER, "PROOF_CONFIG_HASH_OFFSET + 32", "PROOF_CONFIG_HASH_OFFSET + 31"),
        (VERIFIER, "28 * 32", "27 * 32"),
        (VERIFIER, "2 * 32", "3 * 32"),
        (VERIFIER, "rangeVkeyCommitment, daVkeyCommitment,", "daVkeyCommitment, rangeVkeyCommitment,"),
        (VERIFIER, "aggregationVkey, committed, proof", "aggregationVkey, publicValues, proof"),
    ]
    for path, old, new in mutations:
        original = sources[path]
        require(original.count(old) == 1, f"Ambiguous control {old}")
        try:
            generate(sources | {path: original.replace(old, new)})
        except ValueError:
            continue
        raise SystemExit(f"Undetected layout change in {path} at {old}")
    print(f"PASS {len(mutations)} independent extraction controls")


def audit():
    files = [PROJECT / "ABI.lean", PROJECT / "Layout.lean", PROJECT / "Model.lean",
             HERE / "Settlement.lean", ROOT / "Claims/MetisBridge.lean"]
    names = []
    for path in files:
        source = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", source),
                f"Unverified construct in {path}")
        prefix = "Formal." if path == files[-1] else "Metis.Bridge."
        names.extend(prefix + n for n in re.findall(r"^(?:@\[simp\] )?theorem (\w+)", source, re.M))
    require(len(names) == len(set(names)) == 21, "Review the Metis proof inventory")
    script = "import Claims.MetisBridge\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"], input=script,
                                     text=True, cwd=ROOT)
    print(report, end="")
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      report, re.M)
    require([name for name, _ in rows] == names, "Incomplete axiom report")
    for name, used in rows:
        extra = {a.strip() for a in used.split(",") if a.strip()} - {"propext", "Classical.choice", "Quot.sound"}
        require(not extra, f"Unexpected axioms for {name}: {extra}")
    print(f"PASS {len(rows)} Metis theorems including five public claims")


if __name__ == "__main__":
    sources = pinned()
    require(generate(sources) == (PROJECT / "Layout.lean").read_text(), "Regenerate the Metis layout")
    print("PASS locked guest, prover, protocol and main snapshots, 28 + 4 ABI words")
    for path in (GUEST_VECTOR, PROTOCOL_VECTOR):
        vector(sources[path])
    print("PASS both upstream accepted-range calldata and public-value vectors")
    controls(sources)
    audit()
