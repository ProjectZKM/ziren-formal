"""Translate the local single-graph profile into normalized independent observations."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = json.loads((HERE / "fixture.json").read_text())
UNIT = 10**10
ACTIONS = (0, 1, 2, 3, 4, 4, 5, 5, 4, 6, 6)
NAMES = ("deposited", "minted", "fees", "escrowed", "refunded", "burned", "released", "rewards",
         "custody", "issuanceDue", "outstanding", "paymentDue", "locked", "retainedFees")


def require(value, msg):
    if not value:
        raise ValueError(msg)


def decode(raw):
    """Read the unsigned version-two fixture format. Reject all larger compact sizes."""
    stream = BytesIO(raw)

    def take(n):
        field = stream.read(n)
        require(len(field) == n, "Truncated transaction")
        return field

    def count():
        n = take(1)[0]
        require(n < 253, "Unsupported compact size")
        return n

    require(take(4) == b"\x02\0\0\0", "Unexpected transaction version")
    inputs = []
    for _ in range(count()):
        inputs.append((take(32), int.from_bytes(take(4), "little")))
        require(count() == 0, "Unsupported nonempty input script")
        take(4)
    outputs = [(int.from_bytes(take(8), "little"), take(count())) for _ in range(count())]
    require(take(4) == bytes(4) and stream.read() == b"", "Expected zero locktime and no trailing bytes")
    return sha256(sha256(raw).digest()).digest(), inputs, outputs


def sat(amount):
    require(amount % UNIT == 0, "Fractional satoshi")
    return amount // UNIT


def number(data):
    return int.from_bytes(data, "big")


def bitcoin(path, header):
    """Bind the public graph commitments, the peg-in output and the operator script."""
    cfg = FIXTURE
    graph, take2 = json.loads((HERE.parent / "vectors.json").read_text())[0]
    take1 = json.loads((HERE.parent / "Happy/vectors.json").read_text())[0]
    parents = json.loads((HERE.parent / "Disprove/vectors.json").read_text())[0]
    source, _, deposit = decode(bytes.fromhex(parents["pegin"]))
    kickoff, _, connectors = decode(bytes.fromhex(parents["kickoff"]))
    txid, spent, outputs = decode(bytes(take1 if path == 1 else take2))
    require(source == bytes(graph["pegin_txid"]) and kickoff == bytes(graph["kickoff_txid"])
            and txid == bytes(graph[f"take{path}_txid"]), "Transaction ID mismatch")
    amount, custody = deposit[0]
    instance = int(cfg["instance"], 16)
    gid = int(cfg["graph"], 16)
    user = int(cfg["depositor"], 16)
    op = int(cfg["operator"], 16)
    require(custody.hex() == cfg["custodyScript"] and amount == cfg["principal"], "Custody output")
    require(deposit[1] == (0, bytes.fromhex("6a2c3437353435363336" + cfg["instance"] + cfg["depositor"])),
            "Unexpected peg-in metadata")
    require(header == [instance << 128, gid << 128, number(source), amount, user, op,
                       number(bytes(graph["take1_txid"])), number(bytes(graph["take2_txid"])),
                       18, 10**18, 10**18], "Unexpected proxy profile")
    if path == 1:
        expected = [(source, 0)] + [(kickoff, i) for i in range(4)]
        other = sum(v for v, _ in connectors[:4])
    else:
        expected = [(source, 0), (bytes(graph["prover_assert_txid"]), len(graph["verifier_assert_txids"])),
                    (bytes(graph["watchtower_challenge_init_txid"]), 2*len(graph["watchtower_challenge_timeout_txids"])+1),
                    (kickoff, 3)]
        # The public vectors omit the D and F parent transactions. These two
        # values are assumptions from the fixture's connector amounts.
        other = sum(cfg["take2ConnectorSats"].values()) + connectors[3][0]
    require(spent == expected, "Unexpected Bitcoin input identity")
    (value, script), (anchor, tag) = outputs
    require(tag.hex() == "51024e73", "Unexpected anchor script")
    # Encode a script injectively as a positive natural, preserving leading zeros.
    terms = dict(instanceId=instance, graph=gid, pegin=number(source), principal=amount, depositor=user,
                 operator=op, script=int("01" + cfg["operatorScript"], 16), take=number(txid))
    proof = dict(txid=number(txid), inputTx=number(spent[0][0]), index=spent[0][1],
                 destination=number(b"\x01" + script), value=value, otherInputs=other,
                 miner=cfg["relayFee"], anchor=anchor)
    return terms, proof


def normalized(path, header, rows):
    """Read actual token movements. Failed transactions must restore every measured field."""
    terms, proof = bitcoin(path, header)
    iid, graph, source, principal, user, op = header[:6]
    require(tuple(r[0] for r in rows) == ACTIONS + (7 + path, 7 + path), "Unbound call sequence")
    previous = [0, 0, 0, 0, 0, 0, header[-2], header[-1], *([10**18] * 3), 0, 0, 0, 0]
    moves, indices = [], []
    attempt = 0

    def append(kind, recipient, amount, fee=0):
        moves.append(dict(kind=kind, instanceId=iid >> 128, graph=graph >> 128, attempt=attempt,
                          beneficiary=recipient, amount=amount, charge=fee))

    for i, row in enumerate(rows):
        action, ok = row[:2]
        require(row[8:11] == previous[8:11], f"Collateral changed at {i}")
        if not ok:
            require(row[2:] == previous[2:], f"Reverted state changed at {i}")
        else:
            du, dg, do, ds = [sat(x-y) for x, y in zip(row[4:8], previous[4:8], strict=True)]
            require(du + dg + do == ds, f"Unexplained token change at {i}")
            if action == 2:
                require(do == 0 and ds == principal, "Mint backing")
                append("deposit", source, principal)
                append("issue", user, du, dg)
            elif action in (4, 5, 6, 8, 9):
                require(row[11:] == [iid, source, op, principal * UNIT] and du == 0, "Withdrawal binding")
                if action == 4:
                    attempt += 1
                    require(ds == 0, "Supply changed during lock")
                    append("lock", op, -do)
                elif action == 5:
                    require(ds == 0, "Supply changed during refund")
                    append("refund", op, do)
                elif action == 6:
                    require(do == 0, "Operator movement on burn")
                    append("burn", 0, -ds)
                else:
                    require(ds == 0, "Supply changed during reward")
                    append("release", proof["destination"], principal)
                    append("payReward", op, do)
            else:
                require((du, dg, do, ds) == (0, 0, 0, 0), "Unexpected movement during setup")
        previous = row
        indices.append(len(moves))
    return dict(terms=terms, evidence=True, output=proof, moves=moves), indices
