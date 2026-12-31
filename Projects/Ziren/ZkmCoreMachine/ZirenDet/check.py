"""Check the vendored ZirenDet sources against their manifest and against upstream Ziren."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, SOURCES, download, require
from vm import UPSTREAM, ZIRENDET, record, tree, zirendet

REPOSITORY = "ProjectZKM/Ziren"
LICENSES = ("LICENSE-APACHE", "LICENSE-MIT")
MANIFEST = ZIRENDET / "MANIFEST.json"


def archived():
    """Files of the digest-pinned Ziren archive that the vendored copy mirrors."""
    pin = PINS[REPOSITORY]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{REPOSITORY}/tar.gz/{rev}", archive,
             pin["archive_sha256"])
    prefix = f"Ziren-{rev}/"
    files = {}
    with tarfile.open(archive) as tar:
        for member in tar:
            name = member.name.removeprefix(prefix)
            if member.isfile() and (name in LICENSES or name.startswith(UPSTREAM + "/")):
                data = tar.extractfile(member).read()
                files[name] = record(data, member.mode & 0o100), data
    return rev, files


def revision(clone, rev):
    """The same files at any revision of a local clone. Only reads Git objects."""
    def git(*args):
        return subprocess.check_output(["git", "-C", clone, *args])

    commit = git("rev-parse", f"{rev}^{{commit}}").decode().strip()
    files = {}
    for row in git("ls-tree", "-r", "-z", commit, "--", UPSTREAM, *LICENSES).decode().split("\0"):
        if row:
            entry, name = row.split("\t")
            mode = entry.split()[0]
            data = git("show", f"{commit}:{name}")
            files[name] = record(data, mode == "100755"), data
    return commit, files


def compare(recorded, origin, rev, files):
    """Fail on any difference in content or file mode while upstream keeps the directory."""
    upstream = {name: row for name, (row, _) in files.items()
                if name.startswith(UPSTREAM + "/")}
    vendored = recorded
    if not upstream:
        return (f"PASS Ziren {rev[:12]} has no {UPSTREAM}. The {len(vendored)} vendored files "
                f"from {origin[:12]} are now the only copy, checked against their manifest")
    removed = sorted(vendored.keys() - upstream.keys())
    added = sorted(upstream.keys() - vendored.keys())
    changed = sorted(k for k in vendored.keys() & upstream.keys() if vendored[k] != upstream[k])
    require(not (removed or added or changed),
            f"Vendored ZirenDet drifted from Ziren {rev[:12]}\n"
            f"changed upstream {changed}\nnew upstream {added}\nremoved upstream {removed}")
    return f"PASS {len(vendored)} vendored files equal {UPSTREAM} at Ziren {rev[:12]}"


def write(rev, files):
    """Replace the vendored copy with the pinned upstream files and record their digests."""
    require(any(name.startswith(UPSTREAM + "/") for name in files),
            f"Ziren {rev[:12]} has no {UPSTREAM} to vendor")
    shutil.rmtree(ZIRENDET / "lean4", ignore_errors=True)
    for name, (row, data) in files.items():
        path = ZIRENDET / name if name in LICENSES else \
            ZIRENDET / "lean4" / Path(name).relative_to(UPSTREAM)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o755 if row["mode"] == "100755" else 0o644)
    manifest = {
        "repository": REPOSITORY, "rev": rev, "root": UPSTREAM, "license": "MIT OR Apache-2.0",
        "files": {name: row for name, (row, _) in sorted(files.items())
                  if name not in LICENSES},
        "licenses": {name: files[name][0] for name in LICENSES},
    }
    MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="refresh the vendored copy and manifest from the pinned archive")
    parser.add_argument("--clone", type=Path, help="compare with a local Ziren clone instead")
    parser.add_argument("--rev", default="origin/main", help="revision of --clone")
    args = parser.parse_args()
    rev, files = revision(args.clone, args.rev) if args.clone else archived()
    if args.write:
        write(rev, files)
    zirendet()
    manifest = json.loads(MANIFEST.read_text())
    require(len(tree(ZIRENDET / "lean4")) == len(manifest["files"]), "Incomplete manifest")
    print(f"PASS manifest of {len(manifest['files'])} files and {len(manifest['licenses'])} licenses")
    print(compare(manifest["files"], manifest["rev"], rev, files))


if __name__ == "__main__":
    main()
