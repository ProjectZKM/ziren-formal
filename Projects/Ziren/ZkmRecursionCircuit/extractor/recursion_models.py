"""Separate reviewed recursion models from reproducible Lean outputs."""
import inventory
from probe import RUST
from sources import COMPLETE_MODULE, ROOT, require

REVIEWED, GENERATED = inventory.registry(COMPLETE_MODULE.parent.parent, "recursion")


def check_models(root=ROOT):
    inventory.check_models(REVIEWED, root)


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
