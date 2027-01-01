"""Generate or replay CPC refutations for the pinned normal solver obligations."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from bootstrap import HERE, LOCK, build, require
from checker import verify
from controls import reject_mutations

ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools/solvers'))
from run import tasks


def obligations():
    queries = {}
    for project, cases, _ in tasks(SimpleNamespace(bridges=True, rules_root=ROOT)):
        for case in cases:
            if case['expected'] == 'unsat':
                key = f"{project}/{case['id']}"
                require(key not in queries, 'duplicate obligation')
                queries[key] = case['body'].encode('utf-8')
    fingerprints = {k: sha256(v).hexdigest() for k, v in queries.items()}
    require(fingerprints == LOCK['query_sha256'], 'changed or missing solver inputs, review lock.json')
    return queries


def generate(directory, query):
    data = subprocess.run([sys.executable, HERE / 'produce.py'], input=query,
                          stdout=subprocess.PIPE, timeout=30, check=True).stdout
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'query.smt2').write_bytes(query)
    (directory / 'proof.cpc').write_bytes(data)


def accept(tools, directory, replay):
    results, proofs = {}, {}
    queries = obligations()
    for name, query in queries.items():
        path = directory / name
        if not replay:
            generate(path, query)
        source = (path / 'query.smt2').read_bytes()
        proofs[name] = (path / 'proof.cpc').read_bytes()
        result = verify(tools, query, source, proofs[name])
        results[name] = result
        print(f"{name} correct, {result['assertions']} assertions, {result['definitions']} definitions, "
              f"{result['steps']} checked steps", flush=True)
    rejected = reject_mutations(tools, queries, proofs)
    print(f'PASS {len(results)} external refutations, {len(rejected)} rejected controls')
    return {'lock': LOCK, 'results': results, 'rejected': rejected}


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--work', type=Path, default=ROOT / '.work/certificates')
    args.add_argument('--offline', action='store_true', help='require both archives in WORK/archives')
    args.add_argument('--replay', action='store_true', help='verify existing evidence without running cvc5')
    options = args.parse_args()
    # Invalid CPC input can abort Ethos during the rejection controls.
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    report = work / 'report.json'
    report.write_text('{"status":"pending"}\n')
    with TemporaryDirectory(dir=work) as tmp:
        tools = build(work / 'archives', Path(tmp), options.offline)
        results = accept(tools, work / 'evidence', options.replay)
    report.write_text(json.dumps(dict(status='correct', **results), indent=2) + '\n')


if __name__ == '__main__':
    main()
