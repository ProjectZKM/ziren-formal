"""Read-only GitHub channel inventory. Network access always requires --online."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

import contract

POLICIES = ("SECURITY.md", ".github/SECURITY.md", "docs/SECURITY.md")


def repositories(bundle, project=None):
    if project is None:
        return {bundle["repository"]} | {repo for c in bundle["components"].values() for repo in c["sources"]}
    if project not in bundle["projects"]:
        raise ValueError(f"Unknown project {project}")
    return {repo for sources in bundle["projects"][project]["sources"].values() for repo in sources}


def get(repo, endpoint, query):
    # Route components are closed constants. Never read policy contents into the output.
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+", repo) or repo.split("/")[1] in (".", ".."):
        return None
    try:
        result = subprocess.run(["gh", "api", "--hostname", "github.com", "--method", "GET",
                                 f"repos/{repo}/{endpoint}", "--jq", query],
                                capture_output=True, text=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return result.stdout.strip() if result.returncode == 0 else None


def inspect(repo, online=False):
    if not online:
        return repo, "Unknown", "Unknown"
    flag = get(repo, "private-vulnerability-reporting",
               'if (.enabled | type) == "boolean" then (.enabled | tostring) else "unknown" end')
    status = {"true": "Enabled", "false": "Disabled"}.get(flag, "Unknown")
    for path in POLICIES:
        if get(repo, f"contents/{path}", ".type") == "file":
            return repo, status, f"https://github.com/{repo}/blob/HEAD/{path}"
    return repo, status, "Unknown"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=Path(".work/report.json"))
    parser.add_argument("--project")
    parser.add_argument("--repo", action="append", help="Limit checks to a repository in the selected scope")
    parser.add_argument("--online", action="store_true", help="Query GitHub metadata using GET via gh")
    args = parser.parse_args()
    bundle = contract.bundle(contract.read(args.report))
    scope = repositories(bundle, args.project)
    targets = set(args.repo) if args.repo else scope
    if not targets <= scope:
        parser.error("Select only repositories present in this report scope")
    print("Repository\tPrivate vulnerability reporting\tSecurity policy file")
    with ThreadPoolExecutor(max_workers=4) as pool:
        for row in pool.map(lambda r: inspect(r, args.online), sorted(targets)):
            print(*row, sep="\t")


if __name__ == "__main__":
    main()
