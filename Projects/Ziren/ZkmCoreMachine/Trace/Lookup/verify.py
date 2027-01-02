"""Replay committed local Byte interactions, including Range rows and controls."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
RUST = HERE.parent / "rust"
PROGRAMS = {"alu", "branches", "jumps", "memory", "muldiv", "sha_extend", "sha_compress"}
P = 2130706433
TABLE_PIN = "f86e88d7e30776a3184e8090ee119db86d15ec0a5851e02d9c18fe7979b2796b"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_groups(source, summary):
    heights = {}
    shards = {}
    for line in summary.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[0] == "program" and parts[1] in PROGRAMS:
            require(parts[2] == "shards" and parts[1] not in shards, "missing or duplicate program")
            shards[parts[1]] = int(parts[3])
        if len(parts) == 5 and parts[0] == "trace" and parts[1] in PROGRAMS:
            key = parts[1], int(parts[2]), parts[3]
            require(key not in heights, "duplicate chip in summary")
            heights[key] = int(parts[4])
    require(set(shards) == PROGRAMS, "incomplete program set")
    for name, count in shards.items():
        require(count > 0, "missing shard")
        for n in range(count):
            require(heights.get((name, n, "Byte")) == 65536 and
                    heights.get((name, n, "Range")) == 2048, "missing lookup chip")
    sent, received, totals, owners = Counter(), {}, Counter(), {}
    finished, seen = set(), set()
    requests = 0
    for index, line in enumerate(source.splitlines(), 1):
        kind, program, shard, chip, *words = line.split()
        key = program, int(shard), chip
        require(key in heights and key not in finished, f"unexpected chip on line {index}")
        if kind == "chip":
            height, count = map(int, words)
            require(height == heights[key] and count == totals[key], f"missing items for {key}")
            finished.add(key)
            continue
        require(kind == "item" and len(words) == 10, f"malformed item {index}")
        row, slot, send, scope, weight, *message = map(int, words)
        require(0 <= row < heights[key] and 0 <= slot and send in (0, 1) and scope == 0 and
                0 < weight < P and all(0 <= x < P for x in message), f"invalid item {index}")
        identity = key, send, row, slot
        require(identity not in seen, f"duplicate item {index}")
        seen.add(identity)
        totals[key] += 1
        group = program, int(shard), tuple(message)
        if send:
            require(chip not in {"Byte", "Range"}, f"unexpected sender {index}")
            requests += 1
            sent[group] += weight
            require(sent[group] < P, f"count outside integer budget {group}")
            owners.setdefault(group, index)
        else:
            require(group not in received, f"multiple active table cells for {group}")
            require((chip == "Byte" and slot == message[0] < 10) or
                    (chip == "Range" and slot == 0 and message[0] == 10), f"wrong opcode {index}")
            received[group] = int(chip == "Range"), row, weight, index
    require(finished == heights.keys(), "missing chip trailer")
    require(sent.keys() == received.keys() and sent, "missing send or table entry")
    groups = []
    for key in sorted(sent):
        table, row, weight, line = received[key]
        program, shard, message = key
        groups.append(((program, shard, owners[key], line), (*message, table, row, sent[key], weight)))
    return groups, dict(programs=len(shards), shards=sum(shards.values()), requests=requests,
                        totalSent=sum(sent.values()), totalReceived=sum(x[2] for x in received.values()),
                        opcodes=sorted({k[2][0] for k in sent}))


class Table:
    """Use the native preprocessed table directly, with no arithmetic opcode model."""

    def __init__(self, path):
        require(digest(path) == TABLE_PIN, "preprocessed table changed")
        self.lines = path.read_bytes().splitlines()
        require(len(self.lines) == 65536 * 10 + 2048, "incomplete table")
        self.messages = set(self.lines)

    def test(self, row):
        op, a, hi, b, c, table, slot, sent, received = row
        raw = " ".join(map(str, (op, a, hi, b, c))).encode()
        member = raw in self.messages
        if table == 0 and op < 10 and slot < 65536:
            located = self.lines[10 * slot + op] == raw
        elif table == 1 and op == 10 and slot < 2048:
            located = self.lines[655360 + slot] == raw
        else:
            located = False
        balance = 0 < sent == received < P
        return tuple(map(int, (member, located, balance, located and balance)))


def cases(groups):
    rows = [("executor", i, row) for i, (_, row) in enumerate(groups)]
    # One control set per program, shard and opcode. Real draws stay separate.
    chosen = set()
    for i, ((program, shard, *_), row) in enumerate(groups):
        key = (program, shard, row[0])
        if key in chosen:
            continue
        chosen.add(key)
        op, a, hi, b, c, table, slot, sent, received = row
        require(sent + 1 < P, "count control cannot be represented")
        rows.append(("count", i, (*row[:7], sent + 1, received)))
        rows.append(("tuple", i, (op, a, 256, *row[3:])))
        rows.append(("location", i, (*row[:5], 1 - table, slot, sent, received)))
        rows.append(("unknown", i, (*row[:7], sent + 1, received + 1)))
        if op == 7:
            # Every low byte at the same MSB row produces this exact message.
            rows.append(("equivalent", i, (*row[:6], slot ^ 1, sent, received)))
    # No SLL send occurs in the pinned executor sample. Include a named table fixture.
    rows.append(("table_fixture", None, (3, 0, 0, 128, 1, 0, 32769, 1, 1)))
    return rows


def save(path, rows):
    with path.open("w") as out:
        for row in rows:
            out.write(" ".join(map(str, row)) + "\n")


def prepare(stage, directory):
    src = stage / "rows"
    bus = src / "lookup_bus"
    shutil.copyfile(bus, directory / "lookup_bus")
    groups, report = read_groups((directory / "lookup_bus").read_text(), (src / "summary").read_text())
    work = cases(groups)
    table = Table(src / "byte_table")
    answers = []
    for kind, i, row in work:
        value = table.test(row)
        valid = kind not in {"tuple", "count", "location"}
        require(bool(value[-1]) == valid, f"unexpected reference result {kind} {i} {row}: {value}")
        answers.append(value)
    save(directory / "lookup.rows", (row for _, _, row in work))
    save(directory / "lookup.expected", answers)
    counts = Counter(kind for kind, _, _ in work)
    with (directory / "sources.jsonl").open("w") as out:
        for kind, i, _ in work:
            source = groups[i][0] if i is not None else None
            print(json.dumps(dict(kind=kind, original=i, source=source)), file=out)
    report.update(byteGroups=sum(row[5] == 0 for _, row in groups),
                  rangeGroups=sum(row[5] == 1 for _, row in groups),
                  rangeRequests=sum(row[7] for _, row in groups if row[5]),
                  classes=counts, harmful=sum(counts[k] for k in ("tuple", "count", "location")),
                  rows=len(work), input=digest(directory / "lookup.rows"),
                  sources={name: digest(src / name) for name in ("summary", "lookup_bus", "byte_table")})
    return report


def compare(expected, actual, label):
    observed = actual.read_bytes()
    require(observed == expected.read_bytes(), f"{label} disagrees with native table reference")


def lean(directory):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), os.getenv("LEAN_PATH", "")]))
    source = HERE / "Replay.lean"
    args = ["lean", "-DwarningAsError=true"]
    # The pinned VM modules are intentionally outside the default Lake globs.
    for name in ("Domain", "Extraction", "Proofs"):
        module = Path("Projects/Ziren/ZkmCoreMachine/Lookup") / name
        out = directory / module.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*args, "-o", out, module.with_suffix(".lean")], cwd=ROOT, env=env, check=True)
    subprocess.run([*args, "-o", directory / "Replay.olean", source], cwd=ROOT, env=env, check=True)
    names = ["Ziren.Trace.Lookup.occurs_sound", "Ziren.Trace.Lookup.accepted"]
    code = "import Replay\n" + "".join(f"#print axioms {name}\n" for name in names)
    text = subprocess.check_output([*args, "--stdin"], cwd=ROOT, env=env, input=code, text=True)
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      text, re.M)
    # Lean v4.37.0 defines `WellFounded.fixF` with `Classical.choice` (leanprover/lean4#14892). The
    # table in the statement of `InTable` uses `BitVec.and`, whose definition depends on it.
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    require([k for k, _ in rows] == names and
            all(set(filter(None, deps.split(", "))) <= allowed for _, deps in rows),
            f"unexpected Lean audit {text}")
    subprocess.run([*args, "--run", source, directory / "lookup.rows", directory / "lean.rows"],
                   cwd=ROOT, env=env, check=True)
    compare(directory / "lookup.expected", directory / "lean.rows", "Lean")
    return dict(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", type=Path)
    parser.add_argument("output", type=Path, help="new directory")
    parser.add_argument("--binary", type=Path, default=RUST / "target/release/zf-trace")
    parser.add_argument("--devices", nargs="+", choices=("cpu", "cuda", "auto", "both"),
                        default=["cpu", "auto"])
    parser.add_argument("--profile", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    directory = args.output.resolve()
    directory.mkdir(parents=True)
    report = prepare(args.stage, directory)
    report["lean"] = lean(directory)
    report["devices"] = {}
    for mode in args.devices:
        command = [args.binary.resolve(), "lookup", "--device", mode]
        if mode == "auto" and args.profile is not None:
            command.extend(["--profile", args.profile.resolve()])
        output = subprocess.check_output([*command, directory, str(args.workers)], text=True)
        result = json.loads(output)
        require(result["mode"] == mode and result["rows"] == report["rows"], "wrong execution")
        require(result["selected"] == mode or
                (mode == "auto" and result["selected"] in {"cpu", "cuda"}), "wrong device")
        compare(directory / "lookup.expected", directory / f"{mode}.rows", mode)
        report["devices"][mode] = result
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
