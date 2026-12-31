"""Separate reviewed recursion models from reproducible Lean outputs."""
from hashlib import sha256
import tomllib

from probe import RUST
from sources import COMPLETE_MODULE, ROOT, require


def registry():
    manifest = tomllib.loads((RUST.parents[1] / "modules.toml").read_text())
    require(manifest.keys() == {"reviewed", "generated"}, "Unexpected recursion inventory")

    def modules(kind):
        layer = "Generated" if kind == "generated" else "Model"
        return {COMPLETE_MODULE.parent.parent / layer / f"{name}.lean": entry
                for name, entry in manifest[kind].items()}

    reviewed, generated = modules("reviewed"), modules("generated")
    require(reviewed.keys().isdisjoint(generated), "A reviewed model cannot be a generator target")
    return reviewed, generated


REVIEWED, GENERATED = registry()


def check_models(root=ROOT):
    """Check independent review digests. Model bytes never enter generator output."""
    for module, review in REVIEWED.items():
        path = root / module
        require(path.is_file(), f"Missing reviewed model {module}")
        require(sha256(path.read_bytes()).hexdigest() == review["sha256"],
                f"Reviewed model changed at {module}. Review its correspondence before updating the digest.")


def check_inventory(outputs, root=ROOT, templates=RUST):
    require(outputs.keys() == GENERATED.keys(), "Unexpected generated recursion modules")
    stored = {p.relative_to(root) for layer in ("Generated", "Model")
              for p in (root / COMPLETE_MODULE.parent.parent / layer).rglob("*.lean")}
    obsolete = stored - GENERATED.keys() - REVIEWED.keys()
    require(not obsolete, f"Unregistered recursion modules {obsolete}")
    expected = {p.name + ".in" for p, markers in GENERATED.items() if markers}
    require({p.name for p in templates.glob("*.lean.in")} == expected,
            "Unexpected recursion template inventory")


def interpolate(module, values, templates=RUST):
    """Each dynamic site must consume exactly one value from its extractor."""
    markers = GENERATED[module]
    require(markers and len(markers) == len(values) and set(markers) == values.keys(),
            f"Unexpected interpolation sites for {module}")
    result = (templates / (module.name + ".in")).read_text()
    for marker in markers:
        require(result.count(marker) == 1 and values[marker].strip(),
                f"Missing or duplicate interpolation site {marker} in {module}")
        result = result.replace(marker, values[marker])
    require(all(marker not in result for marker in markers), f"Unresolved interpolation in {module}")
    return result
