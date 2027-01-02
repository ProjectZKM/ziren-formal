"""Check the ArkLib text that Composition/Ziren/ACFY24.lean mirrors.

The bridge mirrors ArkLib as text and does not import its soundness theorems. This check pins
the source text of the ArkLib definitions and theorem statements the mirror follows, and scans
the import closure of the ACFY24 instance for unchecked proofs. It reads an ArkLib checkout at
$ARKLIB (default .work/arklib) and dependency checkouts under $ARKLIB_DEPS (default .work/deps).
Without a checkout it reports SKIP and exits 0, so the default check needs no network.
"""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "eb55e25"
FILE = "ArkLib/ProofSystem/Whir/Instances/ACFY24.lean"
# Declarations, from their header line to the next blank line.
PINS = {
    "inductive ACFY24Params": "dd6b689b84b80046f3256ee7458d5f8c88d1057e11a7acb90411524a4657e3b5",
    "inductive ACFY24Cert": "b078f69dc31c4d715724cdac54a8fba8d340593b4ad15bb398ede5e19b88b7cd",
    "def Secure": "4c77fa9c900886b6f371487a94bfbc2c29234eaf2beebd19e68e7ca0429937b1",
    "theorem acfy24_rbrKnowledgeSoundness ": "cf25b3f50d0d1ebd023b3dfb5c15ba9890c885a34adea48b5d1bdf85bcc4c8ef",
    "theorem acfy24_fiatShamir_knowledgeSoundness ": "9eeb6f92177d1d3cbeabfc5a4afbbb6f4feedfb3d71f4c9196422f9f57143a1f",
}
MIRROR = ["ACFY24Params", "ACFY24Cert.Secure"]
BANNED = re.compile(r"(?<![\w.`])(sorry|admit|axiom|native_decide|implemented_by|extern|opaque)(?![\w])")


def block(text, header):
    start = text.index(header)
    end = text.find("\n\n", start)
    return text[start:end if end >= 0 else None]


def closure(roots, start):
    seen, stack, missing = {}, [start], set()
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        path = next((r / (mod.replace(".", "/") + ".lean") for r in roots
                     if (r / (mod.replace(".", "/") + ".lean")).is_file()), None)
        if path is None:
            missing.add(mod.split(".")[0])
            continue
        seen[mod] = path
        for line in path.read_text().splitlines():
            m = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)\s*$", line)
            if m:
                stack.append(m.group(1))
    return seen, missing


def main():
    ark = Path(os.environ.get("ARKLIB", ROOT / ".work/arklib"))
    deps = Path(os.environ.get("ARKLIB_DEPS", ROOT / ".work/deps"))
    if not (ark / FILE).is_file():
        print(f"SKIP no ArkLib checkout at {ark}")
        return
    head = subprocess.check_output(["git", "-C", str(ark), "rev-parse", "--short=7", "HEAD"],
                                   text=True).strip()
    if head != COMMIT:
        sys.exit(f"ArkLib at {head}, expected {COMMIT}")
    text = (ark / FILE).read_text()
    bad = [h for h, pin in PINS.items() if sha256(block(text, h).encode()).hexdigest() != pin]
    if bad:
        sys.exit(f"Changed ArkLib declarations {bad}")
    mirror = (ROOT / "Composition/Ziren/ACFY24.lean").read_text()
    if any(name not in mirror for name in MIRROR):
        sys.exit("The mirror does not name the ArkLib declarations it follows")
    roots = [ark] + sorted(p for p in deps.iterdir() if p.is_dir()) if deps.is_dir() else [ark]
    seen, missing = closure(roots, "ArkLib.ProofSystem.Whir.Instances.ACFY24")
    hits = []
    for mod, path in seen.items():
        src = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        src = re.sub(r"--[^\n]*", "", src)
        hits += [(mod, w) for w in BANNED.findall(src)]
    if hits:
        sys.exit(f"Unchecked proofs in the ACFY24 closure {hits[:10]}")
    print(f"PASS ArkLib {COMMIT}: {len(PINS)} pinned declarations, {len(seen)} modules without "
          f"banned keywords; not scanned: {sorted(missing)}")


if __name__ == "__main__":
    main()
