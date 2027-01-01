"""Exercise the verified codec on original files and supplied solver assignments."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from audit import audit
from render import HERE, ROOT, read, require


def validate(items):
    with TemporaryDirectory() as d:
        paths = []
        rows = []
        for i, (path, assignments) in enumerate(items):
            dest = Path(d)/f"{i}.smt2"
            rows.append("\t".join([str(path), str(dest), *(" ".join(map(str, a)) for a in assignments)]))
            paths.append((path, dest))
        manifest = Path(d)/"queries.tsv"
        manifest.write_text("\n".join(rows)+"\n")
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE/"Codec.lean", manifest],
                       check=True, cwd=ROOT, timeout=120)
        for src, printed in paths:
            require(read(src.read_text()) == read(printed.read_text()), f"syntax mismatch {src}")


def main():
    names = []
    for file, count in [("SmtCodec", 16), ("SmtEval", 3)]:
        body = (ROOT/"Lib"/(file+".lean")).read_text()
        found = re.findall(r"^theorem (\w+)", body, re.M)
        require(len(set(found)) == len(found) == count, f"review {file} inventory {found}")
        names.extend(f"Lib.SmtCodec.{n}" for n in found)
    code = (HERE/"CodecTests.lean").read_text() + "\n".join(f"#print axioms {n}" for n in names)
    r = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=code, cwd=ROOT,
                       text=True, stdout=subprocess.PIPE, timeout=120)
    print(r.stdout, end="")
    r.check_returncode()
    audit(r.stdout, names)
    print(f"PASS {len(names)} codec and interpretation theorems")


if __name__ == "__main__":
    main()
