"""Classify accepted mutations relative to a frozen executor capture."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from Lookup.verify import P, prepare, require


def ledger(line, layout):
    """Keep both the active multiset by direction and the signed field balance."""
    _, constraints, messages = line.split("|")
    require(not constraints.strip(), "accepted case has a nonzero residual")
    active, net = Counter(), Counter()
    for spec, raw in zip(layout, messages.strip().removesuffix(";").split(";"), strict=True):
        sign, kind, scope, length = spec.split(":")
        count, *payload = map(int, raw.split())
        require(sign in {"send", "receive"} and scope in {"local", "global"}
                and len(payload) == int(length)
                and all(0 <= n < P for n in (count, *payload)), "invalid interaction")
        if count:
            key = (kind, scope, *payload)
            active[sign, *key] += count
            net[key] += count if sign == "send" else -count
    return active, net


def classify(before, after, layout, same_ports):
    original, left = ledger(before, layout)
    mutated, right = ledger(after, layout)
    for key in sorted(left.keys() | right.keys()):
        delta = (right[key] - left[key]) % P
        if delta:
            return "bus_delta", dict(key=key, delta=delta)
    if original == mutated and same_ports:
        return "same_observations", {}
    return "unresolved", {}


def module_cases(folder, stem, draws):
    require(Path(stem).name == stem and stem.count(".") == 1, "bad module")
    header, *raw = (folder / (stem + ".rust")).read_text().splitlines()
    layout = header.split("|")[1].split()
    _, *ports = (folder / (stem + ".lean")).read_text().splitlines()
    sources = {}
    mutants = []
    for index, line in enumerate(raw):
        tag = line.partition("|")[0].strip()
        if tag.startswith("zero "):
            continue
        if tag.startswith("real "):
            require(tag[5:] not in sources, "duplicate source")
            sources[tag[5:]] = index
        else:
            require(tag.startswith("mutated "), "unexpected row tag")
            mutants.append(index)
    require(len(ports) == len(raw) and len(mutants) == len(draws) > 0, "incomplete module")
    for ordinal, (case, index) in enumerate(zip(draws, mutants, strict=True)):
        src = case["source"]
        identity = f"mutated {src} main {case['column']} {case['old']} {case['new']}"
        require(case["seed"] == 20261231 and case["ordinal"] == ordinal
                and raw[index].partition("|")[0].strip() == identity, "case binding")
        require(case["base_verdict"] == 1 and case["reference"] in (0, 1), "invalid verdict")
        for key in ("cpu", "gpu"):
            require(case[key] == dict(verdict=case["reference"], first_difference=None),
                    f"{key} differs from the reference")
        changed = case["reference_change"]["first_difference"] is not None
        expected = "harmful" if not case["reference"] else "unknown" if changed else "equivalent"
        require(case["class"] == expected, "incorrect prior class")
        if expected == "unknown":
            base = sources[src]
            label, detail = classify(raw[base], raw[index], layout, ports[base] == ports[index])
            yield dict(stem=stem, ordinal=ordinal, source=src, label=label, **detail)


def audit(root):
    stage = root / "stage"
    rows = stage / "rows"
    chips = {"Jump": "machine", "MemoryBump": "machine", "ShaCompress": "sha", "ShaExtend": "sha"}
    inventory = {f.stem for f in rows.glob("*.rust") if f.stem.partition(".")[0] in chips}
    require({s.partition(".")[0] for s in inventory} == chips.keys(), "missing chip")
    results, counts = [], Counter()
    for name, category in chips.items():
        folder = root / category / "worker-all-both"
        cases = json.loads((folder / f"{name}.cases.json").read_text())
        counts.update(c["class"] for c in cases)
        for stem in sorted({c["stem"] for c in cases}):
            require(stem.startswith(name + ".") and stem in inventory, "module binding")
            inventory.remove(stem)
            results.extend(module_cases(rows, stem, [c for c in cases if c["stem"] == stem]))
    require(not inventory and len(results) == counts["unknown"], "incomplete row evidence")
    with TemporaryDirectory() as directory:
        fresh = Path(directory)
        prepare(stage, fresh)
        for file in ("sources.jsonl", "lookup.rows", "lookup.expected"):
            require((fresh / file).read_bytes() == (root / "audit" / file).read_bytes(),
                    "lookup input mismatch")
        truth = (fresh / "lookup.expected").read_bytes()
        for backend in ("cpu", "cuda", "auto", "both", "lean"):
            require(truth == (root / "audit" / f"{backend}.rows").read_bytes(), backend)
        refs = (fresh / "sources.jsonl").read_text().splitlines()
        data = (fresh / "lookup.rows").read_text().splitlines()
        for i, tag in enumerate(map(json.loads, refs)):
            kind = tag["kind"]
            if kind in ("executor", "table_fixture"):
                continue
            counts[{"tuple": "harmful", "location": "harmful", "count": "harmful"}.get(kind, kind)] += 1
            if kind == "unknown":
                base = list(map(int, data[tag["original"]].split()))
                trial = list(map(int, data[i].split()))
                require(trial == base[:7] + [base[7]+1, base[8]+1], "paired count control")
                results.append(dict(stem="Lookup", ordinal=i, source=tag["source"],
                                    label="capture_delta", counts=base[7:], mutated=trial[7:]))
    require(counts["unknown"] == len(results), "unaccounted control")
    return dict(prior=counts, scope=Counter(i["label"] for i in results), controls=results,
                source=sha256((rows / "lookup_bus").read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    summary = audit(args.results)
    print(summary["prior"], summary["scope"])
    with args.output.open("x") as f:
        print(json.dumps(summary, indent=2), file=f)
