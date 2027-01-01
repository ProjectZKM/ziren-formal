"""Compile the declared modules and check the exact set of theorem dependencies."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
from sampling import HERE, require

ROOT = HERE.parents[3]
PREFIX = 'Composition.Hyperliquid.Settlement.Review.'


def audit(modules, declarations, examples):
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        lean = ['lean', '-DwarningAsError=true']
        for name in modules:
            path = Path(*name.split('.'))
            out = Path(tmp, path).with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([*lean, '-o', out, path.with_suffix('.lean')], cwd=ROOT, env=env, check=True)
        script = Path(tmp, 'Audit.lean')
        script.write_text('\n'.join([f'import {modules[-1]}', 'set_option maxRecDepth 8192',
                                      'set_option maxHeartbeats 4000000', *examples,
                                      *('#print axioms ' + n for n in declarations)]) + '\n')
        run = subprocess.run([*lean, script], cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True)
        print(run.stdout[:3000], end='')
        run.check_returncode()
        rows = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                          run.stdout, re.M)
        require([k for k, _ in rows] == declarations and all(
            set(a.split(', ')) <= {'', 'propext', 'Quot.sound', 'Classical.choice'} for _, a in rows),
            'unexpected axiom inventory')
