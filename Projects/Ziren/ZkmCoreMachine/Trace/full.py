"""Replay all ShaCompress.top words in Lean and audit the projection regressions."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import compare

HERE = Path(__file__).resolve().parent
CORE = HERE.parent
ROOT = CORE.parents[2]
sys.path.insert(0, str(CORE))
from vm import audit

STEM = "ShaCompress.top"
THEOREMS = ("member_iff", "byteCheck_iff", "memoryCheck_iff", "accept_iff",
            "preserves_projection", "rejects", "last_word_iff", "gate_boundaries")
MAINS = "c050e48006e8f865078766f855dfa03cb7ebfdbfb40687e764ebff891b6dcbfd"
# Ordered (zero-based row, first failed send, original mutation tag).
REGRESSIONS = "0d1ba6b7478baeba02b1a8848e11572dcb43cf9ae4154ae41d01a1d8e0722b9e"
BYTE = "send:Byte:local:5"
MEMORY = "send:Memory:local:7"
SHAPE = ([BYTE] * 6 + [MEMORY] + [BYTE] * 110 + ["send:PrecompileChain:local:38"] * 2
         + ["receive:Memory:local:7", "receive:PrecompileChain:local:38"])


def require(condition, why):
    if not condition:
        raise ValueError(f"{STEM}: {why}")


def build(tmp):
    """Recompile the entire local dependency graph, including the generated AIR."""
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [tmp, *paths]))}
    for name in ("Poseidon2/Spec", "Hash/Generated/ShaCompress", "Lookup/Domain",
                 "Lookup/Extraction", "Lookup/Proofs", "Trace/Full"):
        source = (CORE / f"{name}.lean").relative_to(ROOT)
        output = tmp / source.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-o", output, source], env=env, cwd=ROOT, check=True)
    return env


def words(text, size):
    values = list(map(int, text.split()))
    require(len(values) == size and all(0 <= v < compare.P for v in values),
            f"expected {size} canonical field elements")
    return values


def constraints(text):
    sparse = compare.sparse(text)
    require(len(sparse) == len(text.split()) and all(0 <= k < 445 and 0 < v < compare.P
                                                    for k, v in sparse.items()), "bad sparse AIR")
    return [sparse.get(i, 0) for i in range(445)]


def reference(native, table):
    """Use raw Rust eval messages and independently enumerated receiver tuples."""
    tag, sparse, raw = native.split("|")
    air = constraints(sparse)
    messages, bits, failed = [], [], []
    require(raw.endswith(";"), "incomplete native messages")
    for i, (shape, text) in enumerate(zip(SHAPE, raw[:-1].split(";"), strict=True)):
        msg = words(text, 1 + int(shape.split(":")[-1]))
        messages.extend(msg)
        if shape == BYTE:
            bits.append(int(not msg[0] or tuple(msg[1:]) in table))
            if not bits[-1]:
                failed.append(i)
        elif shape == MEMORY and any(x * msg[0] % compare.P >= 256 for x in msg[4:]):
            failed.append(i)
    return tag.strip(), air + messages + bits + [int(not any(air) and not failed)], failed


def check_output(tag, expected, result):
    label, text = result.split(" | ")
    require(label == tag, f"wrong row order at {tag}")
    actual = words(text, 1391)
    for i, (given, want) in enumerate(zip(actual, expected, strict=True)):
        if given != want:
            raise ValueError(f"{STEM}: {tag} word {i}: Lean {given}, native {want}")


def controls(tag, expected):
    """A discrepancy cannot disappear by replacing the full verdict with the projection."""
    require(expected[-1] == 0 and not any(expected[:445]), "bad control row")
    for i in (0, 445, 1274, 1390):  # AIR, multiplicity, Byte, final verdict
        changed = expected.copy()
        changed[i] ^= 1
        try:
            check_output(tag, expected, tag + " | " + " ".join(map(str, changed)))
        except ValueError as exc:
            if f"word {i}:" not in str(exc):
                raise
        else:
            raise ValueError(f"accepted altered output at {i}")


def verify(stage, generated, pinned):
    rows = stage / "rows"
    info = json.loads((stage / "columns/ShaCompress.json").read_text())
    [top] = [m for m in info["modules"] if m["lean"] == "top"]
    columns = top["vars"]
    require(info["main"] == 0 and info["main_width"] == 249 and top["lookups_ignored"]
            and top["air"] == list(range(445)) and top["outputs"] == 3
            and len(columns) == 217 and columns == sorted(set(columns))
            and set(columns) <= set(range(249)), "unexpected projection")
    table = compare.byte_table(rows / "byte_table")
    require(len(table) == 592127, "incomplete receiver table")

    def lines(ext):
        return (rows / f"{STEM}.{ext}").read_text().splitlines()

    rust, lean = lines("rust"), lines("lean")
    require(rust.pop(0) == "445 0 | " + " ".join(SHAPE), "native lookup layout")
    require(lean.pop(0) == "217 " + "e" * 445, "projected Lean layout")
    _, kept, mutated = compare.Report((rows / "summary").read_text()).covered[STEM]
    require(kept > 0 and len(rust) == kept + mutated, "row count differs from summary")
    stats, gaps, labels = Counter(), [], []
    records = zip(lines("main"), lines("rows"), rust, lean, generated.read_text().splitlines(),
                  strict=True)
    for i, (raw, witness, native, projection, result) in enumerate(records):
        tag, payload = raw.split(" | ")
        main = words(payload, 249)
        source, expected, failed = reference(native, table)
        require(source == tag and words(witness, 217) == [main[k] for k in columns],
                f"main/projection input mismatch at {i}")
        check_output(tag, expected, result)
        old, sparse, inputs, outputs = projection.split("|")
        algebraic = not any(expected[:445])
        require(constraints(sparse) == expected[:445] and old.strip() == str(int(algebraic))
                and not inputs.strip() and words(outputs, 3) == main[245:248],
                f"projected Lean mismatch at {i}")
        kind = tag.split()[0]
        require(kind in ("real", "zero", "mutated") and (kind == "mutated") == (i >= kept),
                f"unexpected row kind at {i}")
        require(kind != "real" or expected[-1], f"real row rejected at {i}")
        stats[kind] += 1
        stats["accepted"] += expected[-1]
        if algebraic and failed:
            if not gaps:
                controls(tag, expected)
            labels.append(f"{i} {failed[0]} {tag}\n")
            gaps.append((i, failed[0], main))
    require(stats["real"], "no real rows")
    if pinned:
        require(sha256((rows / f"{STEM}.main").read_bytes()).hexdigest() == MAINS
                and stats == Counter(real=96, zero=1, mutated=256, accepted=151)
                and len(gaps) == 35 and sha256("".join(labels).encode()).hexdigest() == REGRESSIONS,
                "fixed 353-row regression corpus changed")
    print(f"PASS {STEM} {len(rust)} rows, {len(rust)*1391} words, {stats['accepted']} accepted, "
          f"{len(gaps)} projection-only, {4 if gaps else 0} negative controls", flush=True)
    return gaps


def certify(tmp, env, gaps):
    # The witness index only accelerates search. The kernel recomputes the actual
    # send and all 445 algebraic checks from the 249 canonical input values.
    code = ["import Projects.Ziren.ZkmCoreMachine.Trace.Full", "open Ziren.Trace.Full",
            "set_option maxRecDepth 4096", "set_option maxHeartbeats 1000000"]
    names = ["Ziren.Trace.Full." + t for t in THEOREMS]
    for i, send, main in gaps:
        code.append(f"def row{i} := row #[{','.join(map(str, main))}]")
        code.append(f"theorem rejected{i} : row{i}.algebraic = true ∧ row{i}.accept = false := "
                    f"⟨by decide +kernel, rejects _ {send} (by decide +kernel)⟩")
        names.append(f"rejected{i}")
    code.extend("#print axioms " + name for name in names)
    path = tmp / "FullAudit.lean"
    path.write_text("\n".join(code) + "\n")
    audit(tmp, env, path, set(names))


def audit_batches(tmp, env, gaps, workers, certify_batch):
    """Keep each proof and its original audit. Only support objects are shared."""
    if workers not in (1, 2):
        raise ValueError("expected one or two proof workers")
    # At most 35 concrete rows per Lean process, even for nonstandard corpora.
    # Still audit shared theorems when there are no projection gaps.
    width = max(1, min(35, (len(gaps) + workers - 1) // workers))
    starts = range(0, max(1, len(gaps)), width)

    def check_batch(start):
        with tempfile.TemporaryDirectory(dir=tmp) as unit:
            certify_batch(Path(unit), env, gaps[start:start + width])

    if workers == 1:
        for start in starts:
            check_batch(start)
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for _ in pool.map(check_batch, starts):
                pass


def check(stage, tmp, env, pinned, workers=1):
    rows = stage / "rows"
    output = tmp / f"{STEM}.full"
    subprocess.run(["lean", "--run", HERE / "FullRun.lean", rows / f"{STEM}.main", output],
                   cwd=ROOT, env=env, check=True)
    gaps = verify(stage, output, pinned)
    audit_batches(tmp, env, gaps, workers, certify)
    output.replace(rows / output.name)
    print(f"PASS {len(THEOREMS)} shared proofs and {len(gaps)} concrete proofs, "
          f"axioms audited, wrote {rows / output.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True, help="native.py --stage directory")
    parser.add_argument("--any-corpus", action="store_true", help="allow non-default trace seeds/counts")
    args = parser.parse_args()
    stage = args.stage.resolve()
    rows = stage / "rows"
    with tempfile.TemporaryDirectory(prefix="full-", dir=rows) as directory:
        tmp = Path(directory)
        check(stage, tmp, build(tmp), not args.any_corpus)


if __name__ == "__main__":
    main()
