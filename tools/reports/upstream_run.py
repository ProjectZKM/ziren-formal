"""Bind upstream changes to the exact source pins of the trusted formal checkout."""
import ast
from hashlib import sha256
from io import BytesIO
import tarfile

from . import contract as c, impact, paths, properties

GOAT = "GOATNetwork/bitvm-L2-contracts"
METIS = "metisl2/metis"
SDK = "hyperliquid-dex/hyperliquid-python-sdk"
PROJECTS = {GOAT:"goat", METIS:"metis", SDK:"hyperliquid"}


def origin(checkout, repo):
    url = impact._git(checkout, "config", "--get", "remote.origin.url").decode().strip()
    allowed = [prefix+repo+s for prefix in ("https://github.com/", "git@github.com:", "ssh://git@github.com/")
               for s in ("", ".git")]
    c.require(url in allowed, "check the upstream origin")


def bound_files(root, checkout, source, catalog):
    """Read committed blobs. No scripts or checkout filters from upstream are run."""
    repo = source["repository"]
    target = source["commit"]
    c.require(repo in PROJECTS and source["pins"] == [target], "target is not the registered revision")
    origin(checkout, repo)
    c.require(source["base"] and impact._resolve(checkout, source["base"]) == source["base"]
              and impact._resolve(checkout, target) == target, "comparison endpoints required")
    registered = {location.split("#")[0] for prop in catalog.values()
                  for location in prop["locations"].get(repo, [])}
    c.require(registered, "no upstream paths registered")
    blobs = {}
    for name in sorted(registered):
        body = impact._git(checkout, "cat-file", "blob", target+":"+name)
        c.require(body, "empty upstream source")
        blobs[name] = sha256(body).hexdigest()
    result = dict(paths=blobs, tree=impact._git(checkout, "rev-parse", target+"^{tree}").decode().strip())
    if repo == SDK:
        module = ast.parse(impact._git(checkout, "cat-file", "blob", target+":hyperliquid/info.py"))
        names = {node.name for cls in module.body if isinstance(cls, ast.ClassDef) and cls.name == "Info"
                 for node in cls.body if isinstance(node, ast.FunctionDef)}
        required = {"meta", "user_state", "funding_history", "user_funding_history"}
        c.require(required <= names, "SDK entry point missing")
        return dict(result, kind="sdk-interface", methods=sorted(required))

    if repo == GOAT:
        pin = c.read(root/"sources.json")[repo]
        c.require(pin["rev"] == target, "inconsistent contract pin")
        digest = pin["archive_sha256"]
        folder = root/".work/solidity/downloads"
    else:
        tree = ast.parse((root/"Projects/Metis/ERC20/stage.py").read_bytes())
        (pin,) = [ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
                  and any(isinstance(v, ast.Name) and v.id == "MAIN" for v in n.targets)]
        c.require(pin[:2] == (repo, target), "inconsistent settlement pin")
        digest = pin[2]
        folder = root/".work/sources"
    archive = (folder/(target+".tgz")).read_bytes()
    c.require(sha256(archive).hexdigest() == digest, "pinned archive digest mismatch")
    found = {}
    with tarfile.open(fileobj=BytesIO(archive), mode="r:gz") as tar:
        for member in tar:
            name = member.name.partition("/")[2]
            if name in registered:
                c.require(member.isfile() and name not in found, "ambiguous archive input")
                found[name] = sha256(tar.extractfile(member).read()).hexdigest()
    c.require(found == blobs, "registered paths differ from the pinned archive")
    return dict(result, kind="registered-archive-files", archive_sha256=digest)


def project_plan(commit, source, catalog):
    """The upstream comparison and the formal cache revision have different identities."""
    repo = source["repository"]
    project = PROJECTS.get(repo)
    owners = {k for k,p in catalog.items() if repo in p["sources"]}
    family = {k for k,p in catalog.items() if p["project"] == project}
    scope = source.get("source_scope", {})
    covered = set(scope.get("affected", ()))
    known = {p["id"]:p["reasons"] for p in source["properties"]}
    selected = covered | known.keys()
    if not (project and owners and owners <= family and selected <= family
            and scope.get("project") == project and source["pins"] == [source["commit"]]
            and source["base"] and all(catalog[k]["sources"][repo] == source["commit"] for k in owners)):
        raise ValueError("unresolved upstream identity or registration")
    fallback = scope.get("status") != "complete" or bool(scope.get("unresolved"))
    if fallback:
        selected = family
    rows = []
    for key in sorted(selected):
        reason = "entire registered project due to incomplete source coverage" if fallback else "source dependency"
        rows.append(dict(id=key, reasons=[reason, *known.get(key, [])]))
    return dict(base=commit, commit=commit, repository=paths.LOCAL,
                properties=rows, status="affected" if rows else "unaffected",
                source=dict(project=project, repository=repo, base=source["base"], target=source["commit"],
                            impact=source["status"], scope=scope.get("status", "unknown"),
                            fallback=fallback, recheck=sorted(selected),
                            gaps=source["unknown"], reasons=scope.get("reasons", []),
                            inputs=scope.get("inputs", []), excluded=scope.get("excluded", []),
                            unresolved=scope.get("unresolved", [])))


def prepare(root, checkout, revision, base, repository, commit):
    from .zf import source_impact
    c.require(checkout and revision and repository in PROJECTS, "specify a supported repository, checkout and commit")
    raw = impact.analyze(root, revision, repository=repository, checkout=checkout, base=base)
    c.require(raw["pins"] == [raw["commit"]], "target must be the exact registered pin")
    catalog = properties.load(root)
    source = source_impact(root, checkout, raw)
    info = project_plan(commit, source, catalog)
    info["source"]["binding"] = bound_files(root, checkout, source, catalog)
    return info
