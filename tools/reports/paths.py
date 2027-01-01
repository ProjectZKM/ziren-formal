"""Reverse lookups over declared source and model locations. No checkout is needed."""
import re

LOCAL = "ProjectZKM/ziren-formal"
SOURCE = re.compile(r"([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)(?:@([0-9a-f]{40}))?")
LOCATION = re.compile(r"([\w.-]+(?:/[\w.-]+)*)(?:#L([1-9][0-9]*)(?:-L([1-9][0-9]*))?)?")


def _location(text):
    """Return a repository-relative file and its optional inclusive line interval."""
    match = LOCATION.fullmatch(text)
    if not match or {".", ".."}.intersection(match[1].split("/")):
        raise ValueError(f"Invalid file location {text!r}")
    if not match[2]:
        return match[1], None
    start, end = int(match[2]), int(match[3] or match[2])
    if end < start:
        raise ValueError(f"Reversed line range {text!r}")
    return match[1], (start, end)


def _selector(kind, value):
    if kind not in ("source", "model") or not isinstance(value, str):
        raise ValueError("Expected a source or model path")
    repo = revision = None
    if ":" in value:
        prefix, value = value.split(":", 1)
        match = SOURCE.fullmatch(prefix)
        if kind != "source" or not match or {".", ".."}.intersection(match[1].split("/")):
            raise ValueError(f"Invalid repository selector {prefix!r}")
        repo, revision = match.groups()
    file, span = _location(value.removeprefix("./"))
    return repo, revision, file, span


def _locations(prop, kind):
    if kind == "source":
        for repo, locations in prop["locations"].items():
            for path in locations:
                yield repo, prop["sources"][repo], path, None
    else:
        for path in prop["model"]:
            yield LOCAL, None, path, prop["hashes"][path]


def trace(catalog, kind, value):
    """Find each matching property and location, including shared files.

    Source paths can select a particular owner/repository and optional commit
    with owner/repo@sha:path. A file-wide registration covers every line for
    dependency tracking. Line overlap is inclusive when both spans are known.
    Local model identity uses its content digest, independent of upstream pins.
    """
    owner, commit, file, query = _selector(kind, value)
    matches = []
    for uid, prop in sorted(catalog.items()):
        for repo, revision, path, digest in _locations(prop, kind):
            if (owner and owner != repo) or (commit and commit != revision):
                continue
            name, registered = _location(path)
            if name != file:
                continue
            if query and registered:
                if query[1] < registered[0] or registered[1] < query[0]:
                    continue
                reason = "Overlapping registered lines"
            elif query:
                reason = "File-wide registration, line coverage unknown"
            else:
                reason = "Registered file"
            matches.append(dict(property=uid, project=prop["project"], kind=kind, path=path,
                                file=file, repository=repo, revision=revision, sha256=digest,
                                reason=reason))
    return matches
