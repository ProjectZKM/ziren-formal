"""Read acceptance files only. This module also runs on a remote host with Python -I -S."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys


def instant(text):
    return datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def inspect(directory, task):
    name = task["id"]
    times = {}

    def read(ext):
        path = directory / (name + "." + ext)
        try:
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        except FileNotFoundError:
            return None
        with os.fdopen(fd, "rb") as stream:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_size > 32 * 1024**2:
                raise ValueError("Invalid log file")
            times[ext] = info.st_mtime
            return stream.read(info.st_size).decode("utf8", "replace")

    result = dict(status="missing", completed=0, planned=None, stage=None, exit_code=None)
    start = read("start")
    if not start:
        return result
    when, revision, _, command = start.strip().splitlines()
    if when != task["start"] or revision != task["revision"]:
        return dict(result, status="stale", reason="start or candidate mismatch")
    if command != task["command"]:
        return dict(result, status="stale", reason="command mismatch")
    begin = instant(when)
    stopped = read("intentional-stop")
    code, end, timing = read("rc"), read("end"), read("time")
    plan = (read("plan") or "").splitlines()
    log = read("log")
    if log is None or read("start") != start:
        return dict(result, status="unknown", reason="incomplete or replaced log")
    if any(mtime < begin.timestamp() for ext, mtime in times.items() if ext != "plan"):
        return dict(result, status="stale", reason="files from an earlier attempt")
    expected = task.get("plan_sha256")
    if (plan and not expected) or expected and hashlib.sha256(
            ("\n".join(plan) + "\n").encode()).hexdigest() != expected:
        return dict(result, status="stale", reason="missing or changed plan")
    updated = datetime.fromtimestamp(max(times.values()), timezone.utc)
    result.update(updated=updated.isoformat())
    steps = plan or [command]
    index = 0
    if plan:
        for line in log.splitlines():
            if index < len(plan) and line == plan[index]:
                index += 1
    elif log:
        index = 1
    result.update(completed=max(0, index-1), planned=len(steps),
                  stage=steps[index-1] if index else None)
    finish = None
    if stopped is not None:
        lines = stopped.splitlines()
        if len(lines) < 4 or lines[2:4] != [when, revision]:
            return dict(result, status="stale", reason="stop marker mismatch")
        finish = instant(lines[1])
        result["status"] = "interrupted"
    elif code is None and end is None:
        result["status"] = "unfinished"
    elif not (code and end and timing):
        result["status"] = "unknown"
    else:
        finish = instant(end.strip())
        rc = int(code.strip())
        verdict = re.findall(r"^\s*Exit status: (\d+)$", timing, re.M)
        if verdict != [str(rc)]:
            return dict(result, status="unknown", reason="exit receipt mismatch")
        result["exit_code"] = rc
        if rc:
            result["status"] = "failed"
        elif index != len(steps):
            result.update(status="unknown", reason="incomplete execution plan")
        else:
            result.update(status="passed", completed=index, stage=None)
    if finish and finish < begin:
        raise ValueError("Reversed time interval")
    result["elapsed_seconds"] = int(((finish or updated) - begin).total_seconds())
    if result["status"] == "passed" and not plan:
        result["audits"] = re.findall(
            r"^'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M)
        result["log_sha256"] = hashlib.sha256(log.encode()).hexdigest()
    return result


def collect(config):
    folder = Path(config["directory"])
    rows = []
    for task in config["tasks"]:
        try:
            rows.append(inspect(folder, task))
        except (OSError, ValueError, OverflowError):
            rows.append(dict(status="unknown", reason="invalid run records"))
    return rows


if __name__ == "__main__":
    print(json.dumps(collect(json.loads(sys.argv[1]))))
