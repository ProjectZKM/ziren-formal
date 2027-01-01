"""Optional read-only capture. Compare a fresh archive replay to the pinned records."""
import json
from pathlib import Path
import sys
from time import sleep
from urllib.error import HTTPError
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from capture import DISPATCHER, IMPL, L1, L2, LINK, L2_LINK, L2_USDT, RPC, SLOTS, TXS, digest, fields, require

CREDITS = [
    (23466212, "0x72c1fd348ed4657922f825ded503309a40fdd94f2eacd9712d98242aec5957d6"),
    (25055160, "0x427550a695df771a30684574f6031b77b9d56d5cb8f3435a3588fe5a4374fba0"),
]
USDT = "0xdac17f958d2ee523a2206206994597c13d831ec7"
RECIPIENT = "0xcd14b6f7b4a223422560a3f910d63aa84c343fd0"
WINDOWS = [(1, 26751422, 26757060, USDT), (1088, 23716896, 23721372, L2_USDT)]
PREVIOUS = {1: 26756545, 1088: 23720972}
MESSENGER = "0x081d1101855bd523ba69a9794e0217f0db6323ff"
PAID_ACCOUNT = "0x4c1cc9533ba0ef12056e9a9c153c54f2766c4aea"
PAID_PAIR = [
    (1088, 23579224, "0x72b6273238d69e25b89fe4e52652b669d5eed4e19984c289b31b73010c9c3f74"),
    (1, 26746335, "0x11632303593ed442c33bb5250ada23b36521a0f34d1bb432903edcf2dc9f12e2"),
]
TRANSFER = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"
EVENT = "address topics data blockNumber blockHash logIndex transactionIndex transactionHash removed"


def rpc(chain, method, *params):
    body = json.dumps(dict(jsonrpc="2.0", method=method, params=params, id=1)).encode()
    request = Request(RPC[chain], body, {"Content-Type": "application/json"})
    for delay in (15, 60, None):
        try:
            with urlopen(request, timeout=35) as response:
                data = json.load(response)
            require("error" not in data and data.get("result") is not None,
                    f"{method} failed on {chain} {data.get('error')}")
            return data["result"]
        except HTTPError as error:
            if error.code != 429 or delay is None:
                raise
            sleep(delay)


def word(address):
    return address[2:].zfill(64)


def uint(read, chain, tag, target, data):
    raw = read(chain, "eth_call", dict(to=target, data=data), tag)
    require(raw.startswith("0x") and len(raw) == 66, "expected a single ABI word")
    return int(raw, 16)


def endpoint(read, chain, height, token, owner):
    tag = hex(height)
    bridge = L1 if chain == 1 else L2
    header = read(chain, "eth_getBlockByNumber", tag, False)
    require(header["number"] == tag, "wrong block height")

    def code(address):
        return digest(read(chain, "eth_getCode", address, tag))

    row = dict(**fields(header, "number hash parentHash timestamp"),
               impl=read(chain, "eth_getStorageAt", bridge, SLOTS["impl"], tag),
               bridgeCode=code(bridge), tokenCode=code(token),
               balance=uint(read, chain, tag, token, "0x70a08231" + word(owner)))
    if chain == 1:
        row["implementationCode"] = code(IMPL)
        if token == LINK:
            row["deposits"] = uint(read, chain, tag, L1, "0xf4a13814" + word(LINK) + word(hex(1088)) + word(L2_LINK))
    else:
        row["dispatcher"] = read(chain, "eth_getCode", DISPATCHER, tag)
    return row


def logs(read, chain, start, stop, address, topics=None):
    query = dict(address=address, fromBlock=hex(start), toBlock=hex(stop))
    if topics is not None:
        query["topics"] = topics
    result = read(chain, "eth_getLogs", query)
    require(type(result) is list, "missing log response")
    return [fields(item, EVENT) for item in result]


def credit(read, height, identity):
    tx = read(1, "eth_getTransactionByHash", identity)
    receipt = read(1, "eth_getTransactionReceipt", identity)
    anchor = "blockHash blockNumber transactionIndex from to"
    require(fields(tx, anchor) == fields(receipt, anchor), "receipt transaction mismatch")
    require(tx["hash"] == receipt["transactionHash"] == identity, "receipt identity")
    target = "0x" + word(L1)

    def relevant(item):
        topics = item["topics"]
        return (item["address"] == LINK and topics[:1] == [TRANSFER] and target in topics[1:])

    # Keep both incoming and outgoing movements. The two independent reads must agree.
    movements = [fields(item, EVENT) for item in receipt["logs"] if relevant(item)]
    block = logs(read, 1, height, height, LINK, [TRANSFER])
    require(movements == [item for item in block if relevant(item)], "receipt / block movements")
    return dict(chain=1, tx=fields(tx, anchor + " hash"), status=receipt["status"],
                created=receipt["contractAddress"], receiptLogs=len(receipt["logs"]),
                movements=movements, bridgeLogs=logs(read, 1, height, height, L1),
                before=endpoint(read, 1, height - 1, LINK, L1), after=endpoint(read, 1, height, LINK, L1))


def window(read, chain, first, last, token):
    # The provider limits log queries to 50 blocks inclusive. A missing page fails capture.
    pages = []
    topics = [TRANSFER, None, "0x" + word(RECIPIENT)]
    for start in range(first, last + 1, 50):
        stop = min(last, start + 49)
        hits = logs(read, chain, start, stop, token, topics)
        pages.append([start, stop, hits])
    _, _, h, identity = TXS[0 if chain == 1 else 2]
    control = logs(read, chain, h, h, LINK if chain == 1 else L2_USDT,
                   [TRANSFER, None, "0x" + word(L1 if chain == 1 else "0x0")])
    require(any(x["transactionHash"] == identity for x in control), "control event missing")
    return dict(chain=chain, address=token, topics=topics, pages=pages, control=control,
                start=endpoint(read, chain, first, token, RECIPIENT),
                end=endpoint(read, chain, last, token, RECIPIENT))


def settlement(read, chain, height, identity):
    token = USDT if chain == 1 else L2_USDT
    tx = read(chain, "eth_getTransactionByHash", identity)
    receipt = read(chain, "eth_getTransactionReceipt", identity)
    anchor = "blockHash blockNumber transactionIndex from to"
    require(fields(tx, anchor) == fields(receipt, anchor) and
            tx["hash"] == receipt["transactionHash"] == identity, "payment receipt")
    parties = {"0x" + word(PAID_ACCOUNT)}
    if chain == 1:
        parties.add("0x" + word(L1))
    block = logs(read, chain, height, height, token, [TRANSFER])
    relevant = [item for item in block if parties.intersection(item["topics"][1:])]

    def accounts(h):
        state = endpoint(read, chain, h, token, PAID_ACCOUNT)

        def call(address, data):
            return uint(read, chain, hex(h), address, data)

        if chain == 1:
            state["escrow"] = call(USDT, "0x70a08231" + word(L1))
            state["deposits"] = call(L1, "0xf4a13814" + word(USDT) + word(hex(1088)) + word(L2_USDT))
        else:
            state["supply"] = call(L2_USDT, "0x18160ddd")
        return state

    return dict(chain=chain, token=token, account=PAID_ACCOUNT, tx=fields(tx, anchor + " hash input value"),
                status=receipt["status"], logs=[fields(item, EVENT) for item in receipt["logs"]],
                movements=relevant, before=accounts(height - 1), after=accounts(height))


def collect_pair(read=rpc):
    for chain in RPC:
        require(int(read(chain, "eth_chainId"), 16) == chain, "chain mismatch")
    return [settlement(read, *case) for case in PAID_PAIR]


def extended(read, chain, first, last, token):
    split = PREVIOUS[chain]
    old = window(read, chain, first, split, token)
    new = window(read, chain, split + 1, last, token)
    return dict(old, join=[old["end"], new["start"]], end=new["end"], pages=old["pages"] + new["pages"])


def messenger(read):
    _, first, last, _ = WINDOWS[0]
    height = PAID_PAIR[1][1]
    pages = []
    for start in range(first, last + 1, 50):
        stop = min(last, start + 49)
        pages.append([start, stop, logs(read, 1, start, stop, MESSENGER)])
    return dict(address=MESSENGER, control=logs(read, 1, height, height, MESSENGER), pages=pages)


def collect(read=rpc):
    for chain in RPC:
        require(int(read(chain, "eth_chainId"), 16) == chain, "chain mismatch")
    return dict(providers={str(c): url for c, url in RPC.items()}, credits=[credit(read, *case) for case in CREDITS],
                searches=[extended(read, *case) for case in WINDOWS], messenger=messenger(read))


if __name__ == "__main__":
    require(collect_pair() == json.loads((HERE / "payment.json").read_text()),
            "withdrawal pair differs from the pinned evidence")
    data = collect()
    require(data == json.loads((HERE / "history.json").read_text()),
            "archive result differs from the pinned evidence")
    print("PASS archive replay of LINK movements, USDT payment and search windows")
