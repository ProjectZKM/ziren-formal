"""Compare every accepted changed draw with the original Python bus calculation."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from triage import classify, require


def reference(rows, stem):
    header, *lines = (rows / (stem + '.rust')).read_text().splitlines()
    layout = header.split('|')[1].split()
    _, *ports = (rows / (stem + '.lean')).read_text().splitlines()
    require(len(lines) == len(ports), 'missing Lean row')
    bases, mutants = {}, []
    for index, line in enumerate(lines):
        tag = line.split('|')[0].strip()
        if tag.startswith('real '):
            require(tag[5:] not in bases, 'duplicate base')
            bases[tag[5:]] = index
        elif tag.startswith('mutated '):
            mutants.append(index)
        else:
            require(tag == 'zero 0 0', 'unexpected tag')
    for ordinal, i in enumerate(mutants):
        tag = lines[i].partition("|")[0]
        source = tag.strip()[8:].split(' main ')[0]
        base = bases[source]
        yield ordinal, i, source, base, layout, lines, ports


def check(rows, text):
    pending, actual, reports = {}, {}, {}
    for line in text.splitlines():
        if line.startswith('['):
            for case in json.loads(line):
                key = case['stem'], case['ordinal']
                require(key not in reports and case['seed'] == 20261231, 'invalid draw')
                reports[key] = case
        else:
            stem, ordinal, source, obj = line.split('\t')
            key = stem, int(ordinal), source
            require(key not in actual, 'duplicate impact')
            actual[key] = json.loads(obj)
    names = {'ShaExtend', 'ShaCompress', 'Jump', 'MemoryBump'}
    stems = {p.stem for p in rows.glob('*.rust') if p.stem.split('.')[0] in names}
    require({s.split('.')[0] for s in stems} == names, 'missing chip')
    for stem in sorted(stems):
        for ordinal, i, source, base, layout, lines, ports in reference(rows, stem):
            item = reports.pop((stem, ordinal))
            require(item['source'] == source and item['reference'] == item['cpu']['verdict']
                    and item['cpu']['first_difference'] is None, 'case mismatch')
            if item['gpu'] is not None:
                require(item['gpu'] == item['cpu'], 'GPU disagreement')
            if item['class'] == 'unknown':
                label, detail = classify(lines[base], lines[i], layout, ports[base] == ports[i])
                if "key" in detail:
                    detail["key"] = list(detail["key"])
                pending[stem, ordinal, source] = dict(label=label, **detail)
    require(not reports and pending and actual == pending, 'impact comparison failed')
    return Counter(x['label'] for x in actual.values())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('binary', type=Path, nargs='?')
    mode.add_argument('--audit', type=Path, nargs=2, metavar=('MACHINE', 'SHA'))
    args = parser.parse_args()
    if args.audit:
        machine, sha = args.audit
        records = []
        for chip, directory in [('Jump', machine), ('MemoryBump', machine),
                                ('ShaExtend', sha), ('ShaCompress', sha)]:
            cases = (directory / f"{chip}.cases.json").read_text()
            require(all(c['stem'].startswith(chip + '.') for c in json.loads(cases)),
                    'wrong chip in audit')
            lines = (directory / f"{chip}.impacts.tsv").read_text().splitlines()
            require(all(line.startswith(chip + '.') for line in lines), 'wrong chip in impact')
            records.extend([cases, *lines])
        output = '\n'.join(records)
    else:
        output = subprocess.check_output([args.binary.resolve(), args.stage], text=True)
    print(check(args.stage / 'rows', output))
    corrupted = output.replace('"label":"bus_delta"', '"label":"unresolved"', 1)
    require(corrupted != output, 'no positive control')
    try:
        check(args.stage / 'rows', corrupted)
    except ValueError as err:
        require(str(err) == 'impact comparison failed', str(err))
    else:
        raise ValueError('accepted changed impact')
