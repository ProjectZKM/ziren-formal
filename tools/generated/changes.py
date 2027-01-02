"""Review the generated inventory and maintain exact GitHub Linguist attributes."""
import argparse
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory

import manifest

ROOT = Path(__file__).resolve().parents[2]
CHECKER = "tools/generated/manifest.py"
ATTR = "linguist-generated"
HEADER = "# Exact paths from tools/generated/manifest.py. Run tools/generated/changes.py --write.\n"


def git(root, *args, data=None):
    return subprocess.check_output(["git", "-C", root, *args], input=data)


def inventory(root):
    rows = {}
    for row in manifest.build(root)["files"]:
        path = row["path"]
        if (path in rows or not re.fullmatch(r"(?:Projects|Composition)/(?:[\w-]+/)+[\w-]+\.(lean|json)", path)
                or not ("/Generated/" in path or path.endswith("/Generated.lean"))):
            raise ValueError(f"invalid or duplicate output {path!r}")
        rows[path] = row
    if not rows:
        raise ValueError("empty generated inventory")
    return rows


def folded(rows):
    return sorted(path for path, row in rows.items()
                  if row["automatic"] is True and row.get("tracked", True) is True
                  and row["kind"] in {"generated", "snapshot", "sample"}
                  and "/Assumptions/" not in path)


def attributes(rows):
    return HEADER + "".join(f"/{path} {ATTR}=true\n" for path in folded(rows))


def check(root, rows, write=False):
    target = root/".gitattributes"
    actual = target.read_text() if target.exists() else ""
    expected = attributes(rows)
    if write and actual != expected:
        if actual and (not actual.startswith(HEADER) or any(
                not re.fullmatch(r"/(?:Projects|Composition)/[\w./-]+ linguist-generated=true", line)
                for line in actual.splitlines()[1:])):
            raise ValueError("retain and review existing .gitattributes before updating")
        target.write_text(expected)
    elif actual != expected:
        raise ValueError("stale .gitattributes, review tools/generated/changes.py --write")
    if (root/".git").exists():
        paths = git(root, "ls-files", "-z")
        fields = git(root, "check-attr", "-z", "--stdin", ATTR, data=paths).split(b"\0")
        marked = {p.decode() for p, v in zip(fields[::3], fields[2::3]) if v in (b"true", b"set")}
        diff = marked.symmetric_difference(folded(rows))
        if diff:
            raise ValueError(f"unexpected Git attribute coverage {sorted(diff)}")
    return len(folded(rows))


def snapshot(root, ref):
    commit = git(root, "rev-parse", "--verify", "--end-of-options", ref+"^{commit}").decode().strip()
    paths = set(git(root, "ls-tree", "-r", "--name-only", "-z", commit).split(b"\0"))
    if CHECKER.encode() not in paths:
        return commit, {}
    # Compute the records of that revision with this code. Never run old scripts.
    with TemporaryDirectory() as temp, tarfile.open(
            fileobj=BytesIO(git(root, "archive", "--format=tar", commit))) as files:
        files.extractall(temp, filter="data")
        rows = inventory(Path(temp))
    # The inventory retains a recovery pin even when an optional output is absent.
    # Only files committed at this revision have a digest in the diff.
    for path, row in rows.items():
        if path.encode() not in paths:
            rows[path] = dict(row, sha256=None)
    return commit, rows


def summary(root, base, head):
    before, old = snapshot(root, base)
    after, new = snapshot(root, head)
    if not new:
        raise ValueError("target has no generated inventory")
    changed = set(git(root, "diff", "--no-renames", "--name-only", "-z", before, after, "--")
                  .decode().split("\0")[:-1])
    results = []
    for name in sorted(set(old) | set(new)):
        a, b = old.get(name, {}), new.get(name, {})
        inputs = sorted(changed.intersection(set(a.get("inputs", {})) | set(b.get("inputs", {}))))
        if name not in changed and a == b and not inputs:
            continue
        row = b or a
        results.append(dict(path=name, producer=row["producer"], kind=row["kind"],
                            before=a.get("sha256"), after=b.get("sha256"), changed_inputs=inputs,
                            output_changed=name in changed,
                            consumers=row["consumers"], claims=row["claims"]))
    return dict(base=before, head=after, changes=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--base", help="compare the inventories and files at two Git revisions")
    mode.add_argument("--write", action="store_true")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        if args.base:
            data = summary(ROOT, args.base, args.head)
            if args.json:
                print(json.dumps(data, sort_keys=True, indent=2))
            else:
                print(data["base"], data["head"], len(data["changes"]), "affected outputs")
                for row in data["changes"]:
                    digests = [(row[key] or "-")[:12] for key in ("before", "after")]
                    print(row["producer"], row["path"], *digests, "file changed", row["output_changed"],
                          "claims", len(row["claims"]), "inputs", *row["changed_inputs"])
        else:
            rows = inventory(ROOT)
            count = check(ROOT, rows, args.write)
            print("PASS", count, "exact generated paths of", len(rows), "inventory entries")
    except (ValueError, OSError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
