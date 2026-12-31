"""Registries that separate reviewed Lean models from reproducible Lean outputs."""
from hashlib import sha256
import tomllib

from sources import ROOT, require


def registry(component, name):
    """Reviewed and generated modules listed in the component's modules.toml."""
    manifest = tomllib.loads((ROOT / component / "modules.toml").read_text())
    require(manifest.keys() == {"reviewed", "generated"}, f"Unexpected {name} inventory")

    def modules(kind):
        layer = "Generated" if kind == "generated" else "Model"
        return {component / layer / f"{module}.lean": entry for module, entry in manifest[kind].items()}

    reviewed, generated = modules("reviewed"), modules("generated")
    require(reviewed.keys().isdisjoint(generated), "A reviewed model cannot be a generator target")
    return reviewed, generated


def check_models(reviewed, root=ROOT):
    """Check independent review digests. Model bytes never enter generator output."""
    for module, review in reviewed.items():
        path = root / module
        require(path.is_file(), f"Missing reviewed model {module}")
        require(sha256(path.read_bytes()).hexdigest() == review["sha256"],
                f"Reviewed model changed at {module}. Review its correspondence before updating the digest.")
