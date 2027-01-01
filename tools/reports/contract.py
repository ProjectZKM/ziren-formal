"""Portable v1 project and evidence format. Only the Python standard library is required."""
import json
import re

VERSION = 1
ID = r"[a-z][a-z0-9-]*"
REPO = r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+"
SHA = r"[0-9a-f]{40}"
STATES = {"available", "passed", "failed", "unverified", "not_applicable", "stale"}


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key {key}")
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique,
                      parse_constant=lambda value: require(False, f"Invalid number {value}"))


def fields(obj, names):
    require(isinstance(obj, dict) and set(obj) == set(names.split()), f"Expected fields {names}")


def string(value, pattern=r".+"):
    require(isinstance(value, str) and re.fullmatch(pattern, value), f"Invalid string {value!r}")


def version(obj):
    v = obj["schema_version"]
    require(type(v) is int and v == VERSION, f"Unsupported schema version {v}")


def ids(values):
    require(isinstance(values, list), "Expected a list of identifiers")
    for name in values:
        string(name, ID)
    require(len(set(values)) == len(values), "Duplicate identifier")


def component(record):
    fields(record, "id label path sources")
    string(record["id"], ID)
    string(record["label"])
    string(record["path"], r"[\w.-]+(/[\w.-]+)*")
    require(not {".", ".."}.intersection(record["path"].split("/")), "Invalid component path")
    sources = record["sources"]
    require(isinstance(sources, dict) and sources, "Component requires source revisions")
    for repo, revision in sources.items():
        string(repo, REPO)
        string(revision, SHA)


def manifest(project):
    fields(project, "schema_version id label scope limits command components uses capabilities")
    version(project)
    string(project["id"], ID)
    for key in ("label", "scope", "limits", "command"):
        string(project[key])
    ids(project["uses"])
    ids(project["capabilities"])
    require(not {"overview", "evidence", "sources", "diff", "runs"}.intersection(project["capabilities"]),
            "Capability conflicts with a reserved view")
    require(isinstance(project["components"], list), "Expected components")
    require(project["components"] or project["uses"], "Empty project")
    for record in project["components"]:
        component(record)


def index(projects):
    """Resolve references without depending on discovery order or a global source version."""
    catalog, components = {}, {}
    for project in projects:
        manifest(project)
        name = project["id"]
        require(name not in catalog, f"Duplicate project {name}")
        catalog[name] = project
        for item in project["components"]:
            key = item["id"]
            require(key not in components, f"Duplicate component {key}")
            components[key] = item
    require(catalog, "Empty project registry")
    for project in catalog.values():
        own = {item["id"] for item in project["components"]}
        for key in project["uses"]:
            require(key in components and key not in own, f"Invalid shared component {key}")
    return catalog, components


def pins(project, components):
    keys = [item["id"] for item in project["components"]] + project["uses"]
    return {key: components[key]["sources"] for key in keys}


def discover(directory, sources):
    """Each manifest may resolve 'pinned' from sources.json or carry its own commit."""
    projects = []
    for path in sorted(directory.glob("*.json")):
        project = read(path)
        for item in project["components"]:
            for repo, value in item["sources"].items():
                if value == "pinned":
                    require(repo in sources, f"Unknown source {repo}")
                    item["sources"][repo] = sources[repo]["rev"]
        projects.append(project)
    return index(projects)


def evidence(status, origin, message, data=None):
    return dict(status=status, origin=origin, message=message, data=data)


def validate(report):
    fields(report, "schema_version project revision sources evidence")
    version(report)
    string(report["project"], ID)
    string(report["revision"], SHA)
    require(isinstance(report["sources"], dict) and report["sources"], "Missing source identity")
    for key, repos in report["sources"].items():
        component(dict(id=key, label=key, path=key, sources=repos))
    require(isinstance(report["evidence"], dict), "Expected capability evidence")
    for key, item in report["evidence"].items():
        string(key, ID)
        fields(item, "status origin message data")
        string(item["origin"])
        string(item["message"])
        state, data = item["status"], item["data"]
        require(state in STATES, f"Unknown status {state}")
        if state in {"available", "passed", "failed"}:
            require(isinstance(data, dict) and data, f"Missing evidence for {key}")
        else:
            require(data is None, f"Unexpected payload for {state}")
    json.dumps(report, allow_nan=False)


def resolve(project, components, revision, report=None):
    """Expose only current evidence. Preserve stale identities for diagnosis."""
    string(revision, SHA)
    expected = pins(project, components)
    caps = project["capabilities"]
    results = {key: evidence("unverified", "registry", "No report supplied.") for key in caps}
    if report is not None:
        validate(report)
        require(report["project"] == project["id"], "Report belongs to another project")
        require(report["evidence"].keys() <= set(caps), "Undeclared capability")
        if report["sources"] != expected or report["revision"] != revision:
            for key, item in report["evidence"].items():
                results[key] = evidence("stale", item["origin"], "Source or verification revision changed.")
        else:
            results.update(report["evidence"])
    return dict(project=project, revision=revision, sources=expected, evidence=results,
                reported_revision=report["revision"] if report else None,
                reported_sources=report["sources"] if report else None)


def bundle(data):
    """Validate a self-contained snapshot without consulting Git or any project."""
    fields(data, "schema_version revision repository projects components")
    version(data)
    string(data["revision"], SHA)
    string(data["repository"], REPO)
    require(isinstance(data["projects"], dict), "Missing projects")
    projects, components = index(row["project"] for row in data["projects"].values())
    require(components == data["components"], "Component index disagrees with manifests")
    for key, row in data["projects"].items():
        fields(row, "project revision sources evidence reported_revision reported_sources")
        project = row["project"]
        require(project["id"] == key, "Incorrect project ID")
        require(row["revision"] == data["revision"], "Inconsistent snapshot revision")
        require(row["sources"] == pins(project, components), "Component revisions differ")
        require(set(project["capabilities"]) == row["evidence"].keys(), "Missing capability status")
        validate(dict(schema_version=VERSION, project=key, revision=row["revision"],
                      sources=row["sources"], evidence=row["evidence"]))
        if row["reported_revision"] is None:
            require(row["reported_sources"] is None and
                    all(v["status"] == "unverified" for v in row["evidence"].values()),
                    "Unexpected results without report identity")
        else:
            validate(dict(schema_version=VERSION, project=key, revision=row["reported_revision"],
                          sources=row["reported_sources"], evidence={}))
            if row["reported_revision"] != row["revision"] or row["reported_sources"] != row["sources"]:
                require(all(v["status"] in {"unverified", "stale"} for v in row["evidence"].values()),
                        "Out-of-date evidence must not be displayed")
    return data
