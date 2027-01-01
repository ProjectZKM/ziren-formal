"""Compare the Rust capture ledger with a separately prepared Python audit."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify import prepare, require


def compare(directory, reference):
    for name in ("lookup_bus", "lookup.rows", "sources.jsonl"):
        require((directory / name).read_bytes() == (reference / name).read_bytes(), name)
    rows = [list(map(int, row.split())) for row in (reference / "lookup.rows").read_text().splitlines()]
    expected = []
    tags = list(map(json.loads, (reference / "sources.jsonl").read_text().splitlines()))
    for ordinal, (tag, row) in enumerate(zip(tags, rows, strict=True)):
        if tag["kind"] != "unknown":
            continue
        original = tag["original"]
        base = rows[original]
        require(tags[original]["kind"] == "executor" and tags[original]["source"] == tag["source"],
                "unbound source")
        require(base[:7] == row[:7] and base[7] == base[8] and row[7] == row[8] == base[7] + 1,
                "wrong paired delta")
        expected.append(list(map(str, [ordinal, original, *tag["source"], base[0], *base[7:], 1])))
    with (directory / "capture.tsv").open() as handle:
        header, *actual = csv.reader(handle, delimiter="\t")
    require(header == "ordinal original program shard send_line receive_line op sent received delta_each".split(),
            "capture ledger format")
    require(actual == expected and expected, "capture ledger differs")
    return len(expected)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", type=Path)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        reference, rust = Path(tmp) / "python", Path(tmp) / "rust"
        reference.mkdir()
        report = prepare(args.stage, reference)
        subprocess.run([args.binary, "lookup", "prepare", args.stage, rust], check=True)
        count = compare(rust, reference)
        # Rebind one control to the wrong line without touching either local count.
        path = rust / "capture.tsv"
        lines = path.read_text().splitlines()
        fields = lines[1].split("\t")
        fields[4] = "0"
        lines[1] = "\t".join(fields)
        path.write_text("\n".join(lines) + "\n")
        try:
            compare(rust, reference)
        except ValueError as err:
            require(str(err) == "capture ledger differs", "unexpected rejection")
        else:
            raise AssertionError("accepted a substituted sender")
        print(f"PASS {report['rows']} rows, {count} capture deltas, substituted sender rejected")


if __name__ == "__main__":
    main()
