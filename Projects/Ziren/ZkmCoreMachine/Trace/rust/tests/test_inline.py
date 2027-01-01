"""Exercise the single-pass audit with the ordinary replay binary only."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('stage', type=Path)
    p.add_argument('binary', type=Path)
    p.add_argument('--device', default='cpu', choices=['cpu', 'auto', 'cuda', 'both'])
    args = p.parse_args()
    env = dict(os.environ, ZF_TRACE_PHASE_TIMINGS='1')
    with TemporaryDirectory() as tmp:
        paths = [Path(tmp) / k for k in ['machine', 'sha']]
        for path, extras in zip(paths, [['--machine'], []], strict=True):
            run = subprocess.run([args.binary, *extras, '--device', args.device, args.stage, path,
                                  '1', '20261231', '0', '1'], capture_output=True, check=True,
                                 text=True, env=env)
            metrics = [json.loads(line) for line in run.stdout.splitlines()]
            chips = sorted(r['chip'] for r in metrics if 'harmful' in r)
            timings = sorted(line.split()[1] for line in run.stderr.splitlines()
                             if line.startswith('context_ns '))
            check(len(set(chips)) == len(chips) == 2 and chips == timings, 'missing or repeated audit')
            for row in metrics:
                if 'harmful' in row:
                    check(row['ok'] and row['cpu_mismatches'] == 0, 'row difference')
                    if args.device in ('cuda', 'both'):
                        check(row['gpu_checked'] and row['gpu_mismatches'] == 0, 'missing GPU result')
        command = [sys.executable, HERE / 'verify_triage.py', args.stage, '--audit', *paths]
        subprocess.run(command, check=True)
        # Removing a single changed draw must fail even with the complete row verdicts.
        f = paths[0] / 'Jump.impacts.tsv'
        _, *valid = f.read_text().splitlines()
        f.write_text(''.join(line + '\n' for line in valid))
        bad = subprocess.run(command, text=True, capture_output=True)
        check(bad.returncode != 0 and 'ValueError: impact comparison failed' in bad.stderr,
              'missing draw was not rejected by the comparison')
        print('PASS one context report per chip, omitted draw rejected')


if __name__ == '__main__':
    main()
