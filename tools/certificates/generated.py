"""Prove the UNSAT queries already emitted by the semantic comparison targets."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import resource
from tempfile import TemporaryDirectory

from accept import ROOT, generate
from bootstrap import LOCK, build, require
from checker import verify
from generated_controls import controls
from singletons import link


def discover(inputs, require_all):
    paths = {f'{name}/equivalence': inputs / 'transition-semantics' / name / 'equivalence/query.smt2'
             for name in ('Goat', 'Metis')}
    missing = []
    for name in ('Funding', 'Margin', 'Liquidation'):
        base = inputs / f'{name.lower()}-semantics'
        if name != 'Funding' and not require_all and not base.exists():
            missing.append(name)
            continue
        for mode in ('symbolic', 'samples'):
            paths[f'{name}/{mode}'] = base / 'solver' / mode / 'query.smt2'
    absent = [str(path) for path in paths.values() if not path.is_file()]
    require(not absent, f'Missing generated query files: {absent}')
    return paths, missing


def accept(tools, inputs, paths, directory, replay):
    results, originals, adapted = {}, {}, {}
    for key, path in paths.items():
        source = path.read_bytes()
        bundle = directory / key
        if not replay:
            generate(bundle, source)
        query = (bundle / 'query.smt2').read_bytes()
        require(query == source, f'{key} evidence differs from generated query')
        proof = (bundle / 'proof.cpc').read_bytes()
        prepared, extra = link(query, proof)
        row = verify(tools, source, query, prepared)
        row['input'] = path.relative_to(inputs).as_posix()
        row['linked_sha256'] = row['proof_sha256']
        row['proof_sha256'] = sha256(proof).hexdigest()
        row['link_steps'] = extra
        results[key] = row
        originals[key], adapted[key] = query, prepared
        print(f"{key} correct, {row['steps']} steps including {extra} linking steps", flush=True)
    rejected = controls(tools, originals, adapted, results)
    for key, path in paths.items():
        require(path.read_bytes() == originals[key], f'{key} changed during verification')
    print(f'PASS {len(results)} generated refutations, {len(rejected)} rejected controls')
    return {'results': results, 'rejected': rejected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, default=ROOT / '.work')
    parser.add_argument('--archives', type=Path, default=ROOT / '.work/certificates/archives')
    parser.add_argument('--out', type=Path, default=ROOT / '.work/generated-certificates')
    parser.add_argument('--offline', action='store_true', help='use previously downloaded source archives')
    parser.add_argument('--replay', action='store_true', help='reuse raw CPC evidence without running cvc5')
    parser.add_argument('--require-all', action='store_true', help='require both bridges and all three BTC rules')
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    args.out.mkdir(parents=True, exist_ok=True)
    report = args.out / 'report.json'
    report.write_text('{"status":"pending"}\n')
    paths, missing = discover(args.inputs, args.require_all)
    if missing:
        print('Absent optional query sets:', ', '.join(missing), flush=True)
    with TemporaryDirectory(dir=args.out) as tmp:
        tools = build(args.archives, Path(tmp).resolve(), args.offline)
        data = accept(tools, args.inputs, paths, args.out / 'evidence', args.replay)
    require(discover(args.inputs, args.require_all) == (paths, missing), 'changed query inventory')
    data.update(status='correct', absent=missing, require_all=args.require_all,
                lock={k: LOCK[k] for k in ('ethos', 'cvc5')})
    report.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    main()
