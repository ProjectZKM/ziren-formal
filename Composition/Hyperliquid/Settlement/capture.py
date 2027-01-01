"""Read-only comparison of the recorded projection with the public Hyperliquid endpoints."""
import argparse
import gzip
import json
from pathlib import Path
import time
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
INFO = 'https://api.hyperliquid.xyz/info'
EXPLORER = 'https://rpc.hyperliquid.xyz/explorer'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def select(obj, *keys):
    return {key: obj[key] for key in keys}


def block(data, height, hashes):
    b = data['blockDetails']
    require(b['height'] == height and len(b['txs']) == b['numTxs'], 'missing or truncated block')
    result = dict(height=height, time=b['blockTime'], hash=b['hash'], count=b['numTxs'],
                  quotes=[], globalActions=[], orders=[])
    for i, tx in enumerate(b['txs']):
        action = tx['action']
        if tx['error'] is not None:
            continue
        require(tx['block'] == height and tx['time'] == b['blockTime'], 'displaced transaction')
        if tx['hash'] in hashes:
            result['orders'].append([i, tx['hash']])
        if action['type'] == 'SetGlobalAction':
            result['globalActions'].append([i, tx['hash'], action['pxs'][0]])
        if action['type'] == 'validatorL1UpdateReferenceOracle':
            prices = [v for k, v in action['oraclePxs'] if k == 'BTC']
            if prices:
                require(len(prices) == 1, 'ambiguous BTC price')
                result['quotes'].append([i, tx['hash'], tx['user'], prices[0]])
    return result


def fill(x, owner):
    require(x['coin'] == 'BTC' and x['feeToken'] == 'USDC', 'unexpected market or fee token')
    result = select(x, 'time', 'hash', 'tid', 'oid', 'side', 'px', 'sz', 'startPosition', 'dir',
                    'fee', 'closedPnl')
    if x.get('liquidation'):
        require(x['liquidation']['liquidatedUser'] == owner, 'different liquidation account')
        result['liquidation'] = select(x['liquidation'], 'markPx', 'method')
    return result


def project(txs, account, counterparty, ledger, funding, rates, windows, blocks):
    buy, market, transfer = txs
    owner = buy['user']
    entry, = buy['action']['orders']
    event = transfer['action']
    require(buy['action']['type'] == 'order' and entry['a'] == 0 and entry['b'] and not entry['r']
            and market['action']['type'] == 'SetGlobalAction' and event['type'] == 'liquidate'
            and event['user'] == owner and event['request'] == {'Isolated': {'asset': 0}},
            'unexpected transaction type, asset, margin mode or owner')
    actions = []
    for tx in txs:
        b = blocks[tx['block']]
        require(tx['error'] is None and b['time'] == tx['time'] and len(b['orders']) == 1
                and b['orders'][0][1] == tx['hash'], 'missing execution in block')
        actions.append(dict(type=tx['action']['type'], **select(b, 'height', 'time', 'hash', 'count'),
                            index=b['orders'][0][0], tx=tx['hash']))
    actions[0]['order'] = select(entry, 's', 'p')
    actions[1]['pxs'] = market['action']['pxs'][0]
    actions[2]['request'] = event['request']
    lo, hi = buy['time'], transfer['time']
    legs = [fill(f, owner) for f in account if f['coin'] == 'BTC' and lo <= f['time'] <= hi]
    peer, = [fill(f, owner) for f in counterparty if f['coin'] == 'BTC' and f['hash'] == transfer['hash']]
    update, = [r for r in ledger if r['delta']['type'] == 'liquidation' and lo <= r['time'] <= hi]
    payments = [x for x in funding if x['delta']['coin'] == 'BTC' and lo < x['time'] < hi]
    hourly = [x for x in rates if x['coin'] == 'BTC' and lo < x['time'] < hi]
    periods = []
    for window, obs, rate in zip(windows, payments, hourly, strict=True):
        require(obs['delta']['type'] == 'funding' and obs['time'] == rate['time'], 'funding time mismatch')
        periods.append(dict(time=rate['time'], rate=rate['fundingRate'],
                            observed=select(obs['delta'], 'szi', 'fundingRate', 'usdc'),
                            blocks=[select(blocks[h], 'height', 'time', 'hash', 'count', 'quotes',
                                           'globalActions') for h in window]))
    return dict(network='HyperCore mainnet', market='BTC', actions=actions, fills=legs,
                counterparty=peer, ledger=update, funding=periods)


def read(kind, **params):
    url = EXPLORER if kind in ('blockDetails', 'txDetails') else INFO
    time.sleep(1.2)
    req = Request(url, json.dumps(dict(type=kind, **params)).encode(),
                  {'Content-Type': 'application/json', 'Accept-Encoding': 'gzip'})
    with urlopen(req, timeout=40) as response:
        body = response.read()
        if response.headers.get('Content-Encoding') == 'gzip':
            body = gzip.decompress(body)
        return json.loads(body)


def refresh(record):
    hashes = [a['tx'] for a in record['actions']]
    txs = [read('txDetails', hash=h)['tx'] for h in hashes]
    require([t['hash'] for t in txs] == hashes, 'transaction identity mismatch')
    windows = [[b['height'] for b in x['blocks']] for x in record['funding']]
    heights = [t['block'] for t in txs] + [h for w in windows for h in w]
    blocks = {h: block(read('blockDetails', height=h), h, hashes) for h in heights}
    duration = dict(startTime=txs[0]['time'], endTime=txs[-1]['time']+1)
    args = dict(user=txs[0]['user'], **duration)
    peer = read('userFillsByTime', user=txs[-1]['action']['defaultLiquidator'],
                startTime=txs[-1]['time'], endTime=duration['endTime'])
    return project(txs, read('userFillsByTime', **args), peer,
                   read('userNonFundingLedgerUpdates', **args), read('userFunding', **args),
                   read('fundingHistory', coin='BTC', **duration), windows, blocks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--online', action='store_true', required=True, help='read the public APIs')
    parser.parse_args()
    evidence = json.loads((HERE/'mainnet.json').read_text())
    require(refresh(evidence) == evidence, 'public data changed or history unavailable')
    print('PASS public HyperCore transaction, fill, ledger, rate and price report projections')
