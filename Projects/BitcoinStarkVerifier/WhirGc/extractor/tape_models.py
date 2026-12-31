"""Separate the reviewed models of the Bitcoin tape from the modules recorded from Rust."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import bitcoin
import builder
import gates
import inventory
import library
from sources import WHIR, fetch, require
import translate

COMPONENT = Path("Projects", WHIR.project, WHIR.module)
REVIEWED, GENERATED = inventory.registry(COMPONENT, "tape")
# None of the recorders uses Hax or Lean.
RECORDERS = {
    "bitcoin": lambda tmp: {bitcoin.MODULE: bitcoin.extract_tape(tmp)},
    "builder": lambda tmp: {builder.MODULE: builder.extract_rules(tmp)},
    "gates": lambda tmp: {gates.MODULE: gates.extract_gates(tmp)},
    "library": library.extract_library,
    "translate": lambda tmp: {translate.MODULE: translate.extract_cases(tmp)},
}


def fragment(source):
    """Text of a range such as `tower.rs:27-31` in the pinned sources."""
    name, span = source.split(":")
    first, last = map(int, span.split("-"))
    if (WHIR.source / "src" / name).is_file():
        return WHIR.lines(name, first, last)
    lines = gates.builder(name)
    require(1 <= first <= last <= len(lines), f"Missing source range {source}")
    return "\n".join(lines[first - 1:last]) + "\n"


def source_digest(review):
    return sha256("".join(fragment(s) for s in review["source"]).encode()).hexdigest()


def check_sources():
    """A changed source range calls for a new review, even if a pin was updated."""
    fetch(WHIR.repo)
    for module, review in REVIEWED.items():
        require(source_digest(review) == review["source_sha256"],
                f"The Rust source of {module} changed. Review the model before updating the digest.")


def extract_recordings(tmp):
    """The recorded modules, each from the recorder that the registry names."""
    outputs = {}
    for name, extract in RECORDERS.items():
        fresh = extract(tmp)
        registered = {path for path, recorder in GENERATED.items() if recorder == name}
        require(fresh.keys() == registered, f"The {name} recorder does not match the registry")
        outputs.update(fresh)
    require(set(GENERATED.values()) == {*RECORDERS, "hax"}, "Unknown recorder in the registry")
    return outputs


def check_inventory(outputs):
    """The registry lists exactly the modules that the generators produce."""
    layer = COMPONENT / "Generated"
    produced = {path for path in outputs if layer in path.parents}
    require(produced == GENERATED.keys(), f"Unexpected generated tape modules {produced ^ GENERATED.keys()}")


def check_evidence(tmp, checks):
    """Run the registered check of every reviewed model against the Rust source."""
    named = {check.__name__: check for check in checks}
    require({review["check"] for review in REVIEWED.values()} == named.keys(), "Incomplete model checks")
    for name, check in named.items():
        check(tmp)
        for module, review in REVIEWED.items():
            if review["check"] == name:
                print(f"PASS {module.stem} model digest, source ranges and {name}", flush=True)
