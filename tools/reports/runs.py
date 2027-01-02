"""Explicit read-only acceptance snapshots. Never execute commands found in logs."""
import datetime
import json
from pathlib import Path
import subprocess

from . import contract as c, run_reader
from .evidence import AXIOMS


def load(path, projects):
    config = c.read(path)
    c.fields(config, "schema_version directory tasks")
    c.version(config)
    c.string(config["directory"], r"/[A-Za-z0-9_./-]+")
    c.require(".." not in Path(config["directory"]).parts, "Invalid log directory")
    ids, keys = set(), set()
    c.require(isinstance(config["tasks"], list) and 1 <= len(config["tasks"]) <= 50, "Expected tasks")
    for t in config["tasks"]:
        c.fields(t, "id project revision start command" + (" plan_sha256" if "plan_sha256" in t else ""))
        c.string(t["id"], c.ID)
        c.string(t["revision"], c.SHA)
        c.string(t["command"], r"[ -~]{1,1000}")
        key = (t["revision"], t["start"], t["command"])
        c.require(key not in keys, "Ambiguous attempt")
        keys.add(key)
        c.string(t["start"], r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ")
        run_reader.instant(t["start"])
        if "plan_sha256" in t:
            c.string(t["plan_sha256"], r"[0-9a-f]{64}")
        c.require(t["project"] is None or t["project"] in projects, "Unknown task project")
        c.require(t["id"] not in ids, "Duplicate task prefix")
        ids.add(t["id"])
    return config


def remote(host, config):
    c.string(host, r"[A-Za-z0-9][A-Za-z0-9_.-]*")
    # The validated JSON travels on stdin. The shell sees only this fixed command.
    script = "import sys\nsys.argv.append(" + repr(json.dumps(config)) + ")\n"
    script += Path(run_reader.__file__).read_text()
    result = subprocess.run(
        ["ssh", "-T", "-oBatchMode=yes", "-oConnectTimeout=10", "-oStrictHostKeyChecking=yes",
         "-oClearAllForwardings=yes", "-oForwardAgent=no", host, "python3 -I -S -"],
        input=script, text=True, timeout=25, check=True, capture_output=True)
    return json.loads(result.stdout)


def read(config, host):
    origin = "remote" if host else "snapshot"
    try:
        records = remote(host, config) if host else run_reader.collect(config)
        if not isinstance(records, list) or len(records) != len(config["tasks"]):
            raise ValueError("Incomplete response")
    except (subprocess.SubprocessError, OSError, json.JSONDecodeError):
        records = [dict(status="stale", reason="connection unavailable") for _ in config["tasks"]]
    out = []
    for task, item in zip(config["tasks"], records):
        row = dict(item, **task, origin=origin)
        if host and row["status"] == "unfinished":
            age = datetime.datetime.now(datetime.timezone.utc) - run_reader.instant(task["start"])
            row["elapsed_seconds"] = int(age.total_seconds())
        out.append(row)
    return out


def attach(root, config_path, host, selected, bundle):
    """Attach only matching audits on a clean checkout at the tested version."""
    projects, _ = c.discover(root/"registry", c.read(root/"sources.json"))
    config = load(config_path, projects)
    config["tasks"] = [t for t in config["tasks"] if not selected or t["project"] in (None, selected)]
    rows = read(config, host) if config["tasks"] else []
    candidate = None
    try:
        def git(*args):
            return subprocess.check_output(["git", "--no-optional-locks", "-C", str(root), *args],
                                           stderr=subprocess.DEVNULL, text=True).strip()
        if not git("status", "--porcelain", "--untracked-files=normal"):
            candidate = git("rev-parse", "HEAD")
    except (OSError, subprocess.SubprocessError):
        pass
    for group in bundle["properties"]:
        p = group["property"]
        if not p.get("scope"):
            continue
        applicable = [r for r in rows if r["project"] in (p["project"], None)
                      and r.get("command") == p["command"]]
        if not applicable:
            continue
        matching = [r for r in applicable if r["revision"] == candidate]
        if not matching:
            group["status"] = "stale"
            continue
        latest = max(matching, key=lambda r: r["start"])
        if latest["status"] != "passed":
            group["status"] = {"unfinished": "pending", "failed": "failed", "stale": "stale"}.get(
                latest["status"], "unverified")
            continue
        audits = {}
        for name, text in latest.get("audits", []):
            axioms = list(filter(None, text.split(", ")))
            if name in audits and axioms != audits[name]:
                raise ValueError("Conflicting axiom audit")
            audits[name] = axioms
        if all(name in audits and set(audits[name]) <= AXIOMS for name in p["claims"]):
            group.update(status="passed", claims={n: audits[n] for n in p["claims"]},
                         receipt=dict(task=latest["id"], start=latest["start"], revision=candidate,
                                      log_sha256=latest["log_sha256"]))
        else:
            group["status"] = "unverified"
    for r in rows:
        r.pop("command", None)
        audits = r.pop("audits", [])
        r["audited_names"] = len({name for name, _ in audits})
    return rows
