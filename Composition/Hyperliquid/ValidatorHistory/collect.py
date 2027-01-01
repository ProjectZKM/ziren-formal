"""Opt-in bounded public HyperCore observation collector. Keep no unrelated transactions."""
from datetime import datetime, timezone
import json
from pathlib import Path
import argparse
import time
import gzip
import urllib.request
import urllib.error

HERE = Path(__file__).resolve().parent
EXPLORER = 'https://rpc.hyperliquid.xyz/explorer'
INFO = 'https://api.hyperliquid.xyz/info'
ORACLE = 'validatorL1UpdateReferenceOracle'


def targets():
    hours = json.loads((HERE.parent / 'mainnet.json').read_text())['hours']
    return [(h['block'], h['time'], h['blockHash']) for h in hours]


def extract(data, height):
    b = data['blockDetails']
    if b['height'] != height or b['numTxs'] != len(b['txs']):
        raise ValueError(f'truncated or wrong block {height}')
    updates = []
    for idx, t in enumerate(b['txs']):
        a = t['action']
        if a['type'] != ORACLE:
            continue
        if t['block'] != height or t['time'] != b['blockTime'] or t['error'] is not None:
            raise ValueError(f'failed or misplaced report in {height}')
        prices = [v for k, v in a['oraclePxs'] if k == 'BTC']
        if len(prices) != 1:
            raise ValueError(f'missing or ambiguous BTC quote in {height}')
        updates.append([idx, t['hash'], t['user'], prices[0]])
    return [height, b['blockTime'], b['hash'], b['numTxs'], updates]


def fetch(url, **body):
    request = urllib.request.Request(url, json.dumps(body).encode(),
                                     {'Content-Type': 'application/json', 'Accept-Encoding': 'gzip'})
    for _ in range(4):
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                raw = response.read()
                if response.headers.get('Content-Encoding') == 'gzip':
                    raw = gzip.decompress(raw)
                return json.loads(raw)
        except urllib.error.HTTPError as e:
            if e.code != 429 and e.code < 500:
                raise
            delay = max(65, int(e.headers.get('Retry-After', 0)))
        except (TimeoutError, urllib.error.URLError):
            delay = 10
        print('waiting', delay, 's', flush=True)
        time.sleep(delay)
    raise RuntimeError(f'retries exhausted for {body}')


def serialize(sample):
    """One line per active validator or block, including blocks with no reports."""
    active = ",\n    ".join(map(json.dumps, sample["active"]))
    blocks = [",\n      ".join(map(json.dumps, window)) for window in sample["windows"]]
    windows = "],\n    [\n      ".join(blocks)
    return ('{\n  "asOf": ' + json.dumps(sample["asOf"]) +
            ',\n  "active": [\n    ' + active +
            '\n  ],\n  "windows": [\n    [\n      ' + windows + ']\n  ]\n}\n')


def collect(directory, span=3000):
    directory.mkdir(parents=True, exist_ok=True)
    roster = directory / 'roster.json'
    if not roster.exists():
        values = fetch(INFO, type='validatorSummaries')
        now = datetime.now(timezone.utc).isoformat(timespec='seconds')
        active = sorted([v['validator'], v['stake']] for v in values if v['isActive'])
        roster.write_text(json.dumps({'asOf': now, 'active': active}))
        time.sleep(3)
    sample = json.loads(roster.read_text())
    blocks = {}
    start = 0
    anchor = targets()
    for offset in range(160):
        for height, ms, _ in anchor:
            if height in blocks and blocks[height][0][1] < ms - span:
                continue
            h = height - offset
            path = directory / f'{h}.json'
            if not path.exists():
                time.sleep(max(0, start + 2.8 - time.monotonic()))
                start = time.monotonic()
                block = extract(fetch(EXPLORER, type='blockDetails', height=h), h)
                path.write_text(json.dumps(block))
            blocks.setdefault(height, []).insert(0, json.loads(path.read_text()))
        print(offset, [len(window) for window in blocks.values()], flush=True)
        if all(blocks[h][0][1] < ms - span for h, ms, _ in anchor):
            break
    else:
        raise ValueError('insufficient coverage within 160 blocks')
    sample['windows'] = list(blocks.values())
    (directory / 'sample.json').write_text(serialize(sample))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='local checkpoint and output directory')
    parser.add_argument('--lookback-ms', type=int, choices=(3000, 8000), default=3000)
    opts = parser.parse_args()
    collect(opts.directory, opts.lookback_ms)
