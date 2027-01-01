"""Extract only flat/static sol! and Solidity layouts and their adapter tail."""
from dataclasses import dataclass
from pathlib import Path
import re

from .pins import AGG, GUEST, L1, PROTOCOL, SCHEMA, VERIFIER, pinned

HERE = Path(__file__).resolve().parent
# Strings and comments cannot contribute declarations, fields or separators.
TOKENS = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\w+|\S', re.S)
CLOSE = {"(": ")", "{": "}", "[": "]"}
PRIMITIVES = {"uint64": "Std.U64", "bool": "Bool", "bytes32": "Bytes"}
PUBLIC = "SettlementPublicValues"
PROGRAMS = "ProgramWords"
RECORD = "AcceptedRecord"
BASE = ("OutboxCheckpoint", "StateAnchor", PUBLIC)


@dataclass
class Group:
    opening: str
    body: list


def parse(text):
    """A token tree keeps inner commas in calls separate from outer arguments."""
    root = Group("", [])
    stack = [root]
    for token in TOKENS.findall(text):
        if token.startswith(("//", "/*")):
            continue
        if token in CLOSE:
            group = Group(token, [])
            stack[-1].body.append(group)
            stack.append(group)
        elif token in CLOSE.values():
            if len(stack) == 1 or CLOSE[stack.pop().opening] != token:
                raise ValueError("Unbalanced delimiters")
        else:
            stack[-1].body.append(token)
    if len(stack) != 1:
        raise ValueError("Unclosed delimiter")
    return root.body


def following(tree, opening, *head):
    groups = [g.body for i, g in enumerate(tree)
              if isinstance(g, Group) and g.opening == opening
              and tree[i - len(head):i] == list(head)]
    if len(groups) != 1:
        raise ValueError(f"Expected one {head} declaration or call, found {len(groups)}")
    return groups[0]


def split(tokens, delimiter):
    parts = [[]]
    for token in tokens:
        if token == delimiter:
            parts.append([])
        else:
            parts[-1].append(token)
    return parts


def schema(tree, structs):
    result = {}
    for name in structs:
        *fields, tail = split(following(tree, "{", "struct", name), ";")
        if tail or not fields or any(len(f) != 2 for f in fields):
            raise ValueError("Only named static fields are supported")
        if len({field for _, field in fields}) != len(fields):
            raise ValueError("Duplicate field")
        for ty, field in fields:
            if ty not in PRIMITIVES and ty not in result:
                raise ValueError(f"Unsupported type {ty} in {name}.{field}")
        result[name] = fields
    return result


def function(tree, keyword, name):
    [start] = [i for i in range(len(tree)) if tree[i:i+2] == [keyword, name]]
    return next(t.body for t in tree[start+2:] if isinstance(t, Group) and t.opening == "{")


def guest_path(tree, entry):
    encode = function(following(tree, "{", "impl", "Settlement"), "fn", "encode")
    start, extend, result = split(encode, ";")
    init = following(start, "(", "self", ".", "values", ".", "abi_encode")
    tail = following(extend, "(", "out", ".", "extend")
    suffix = following(tail, "(", "self", ".", "programs", ".", "abi_encode")
    if start[:4] != ["let", "mut", "out", "="] or init or suffix or result != ["out"]:
        raise ValueError("Unexpected Settlement.encode order")
    commit = following(function(entry, "fn", "main"), "(", "commit_slice")
    if commit != ["&", "public", ".", "encode", Group("(", [])]:
        raise ValueError("Guest must commit the encoded aggregation output")
    agg = function(tree, "fn", "aggregate")
    out = following(following(agg, "(", "Ok"), "{", "Settlement")
    programs = following(out, "{", "programs", ":", PROGRAMS)
    fields = {}
    for part in split(programs, ","):
        if part:
            name, colon, *value = part
            if colon != ":" or name in fields:
                raise ValueError("Invalid program initializer")
            fields[name] = value
    inputs = {name + "VkeyCommitment": ["vkey_commitment", Group("(", ["&", "input", ".", name + "_vkey"])]
              for name in ["range", "da", "signature"]}
    if fields != inputs | {"configHash": ["config_hash"]}:
        raise ValueError("Unexpected program key source")
    values = following(out, "{", "values", ":", PUBLIC)
    publication = following(values, "(", "rangePublicationCommitment", ":", "range_publication_commitment")
    if publication != ["claim_range", ",", "&", "bitmaps"]:
        raise ValueError("Unexpected publication inputs")


def adapter(tree):
    body = following(tree, "{", "contract", "MetisZirenVerifier")
    constants = {}
    for statement in split(body, ";"):
        if statement[:3] == ["uint256", "internal", "constant"]:
            name, eq, lhs, mul, rhs = statement[3:]
            if (eq, mul, rhs) != ("=", "*", "32"):
                raise ValueError("Expected word-aligned verifier constants")
            constants[name] = int(lhs)
    verify = function(body, "function", "verify")
    guard, assignment, proof, result, end = split(verify, ";")
    test = following(guard, "(", "if")
    offset = "PROOF_CONFIG_HASH_OFFSET"
    data = following(test, "(", "bytes32")
    if (following(data, "[", "publicValues") != [offset, ":", offset, "+", "32"]
            or test[:9] != ["publicValues", ".", "length", "!", "=", "PUBLIC_VALUES_BYTES", "|", "|", "bytes32"]
            or test[10:] != ["!", "=", "proofConfigHash"] or guard[2:] != ["return", "false"]
            or assignment[:4] != ["bytes", "memory", "committed", "="] or result != ["return", "true"] or end):
        raise ValueError("Adapter guard or return path changed")
    call = following(proof, "(", "verifier", ".", "verifyProof")
    if call != ["aggregationVkey", ",", "committed", ",", "proof"]:
        raise ValueError("Verifier invocation changed")
    args = split(following(assignment, "(", "bytes", ".", "concat"), ",")
    if len(args) != 2 or args[0] != ["publicValues"]:
        raise ValueError("Adapter prefix changed")
    words = following(args[1], "(", "abi", ".", "encode")
    return constants, [word for [word] in split(words, ",")]


def name(field):
    return "«instance»" if field == "instance" else field


def emit_encoder(label, fields, inputs=None):
    def flatten(struct, path):
        for ty, field in fields[struct]:
            member = path + "." + name(field)
            if ty == "bytes32":
                yield member
            elif ty in PRIMITIVES:
                yield {"bool": "boolWord ", "uint64": "uintWord "}[ty] + member
            else:
                yield from flatten(ty, member)

    lines = []
    for ty, suffix in label.items():
        body = inputs if inputs is not None else list(flatten(ty, "v"))
        lines.append(f"def {suffix} (v : {ty}) : List Bytes :=\n  [" + ",\n   ".join(body) + "]\n")
    return lines


def generate(sources):
    tree = parse(sources[AGG])
    guest_path(tree, parse(sources[GUEST + "src/main.rs"]))
    rust = schema(following(tree, "{", "sol", "!"), (*BASE, PROGRAMS))
    protocol = schema(following(parse(sources[PROTOCOL]), "{", "sol", "!"), (*BASE, RECORD))
    sol = schema(parse(sources[SCHEMA]), (*BASE, RECORD))
    if protocol != sol or any(rust[k] != sol[k] for k in BASE):
        raise ValueError("Guest, Metis protocol and L1 disagree on ABI field order or width")
    constants, tail = adapter(parse(sources[VERIFIER]))
    if rust[PROGRAMS] != [["bytes32", key] for key in tail]:
        raise ValueError("Guest and adapter disagree on the key/configuration suffix")
    if constants != {"PUBLIC_VALUES_BYTES": 28, "PROOF_CONFIG_HASH_OFFSET": 2}:
        raise ValueError("Verifier ABI sizes or offsets changed")

    # The input names represent already computed commitments and route lookups.
    # Only the construction and its order are projected here.
    l1 = following(parse(sources[L1]), "{", "contract", "L1Settlement", "is", "Ownable2StepUpgradeable")
    accept = function(l1, "function", "acceptRange")
    statements = split(accept, ";")
    [i] = [i for i, line in enumerate(statements) if line[:4] == [PUBLIC, "memory", "values", "="]]
    build, guard, record, store = statements[i:i+4]
    gate = following(guard, "(", "if")
    if (gate[:2] != ["!", "verifyProof"] or guard[2:4] != ["revert", "InvalidRange"]
            or following(gate, "(", "verifyProof") != parse("verifier, abi.encode(values), proof")
            or store != ["acceptedRecords", Group("[", ["endHeight"]), "=", "record"]):
        raise ValueError("L1 verification or storage path changed")
    args = following(build, "(", PUBLIC)
    expected = parse("network, settlementInstance, proofConfigHash, scheduleCommitments[version], "
                     "batches, claim.replayCommitment, rangePublicationCommitment(claim.range, bitmaps), "
                     "claim.historyCheckpointID, parent, post")
    if args != expected or following(record, "(", RECORD) != parse("batches, proofConfigHash, post"):
        raise ValueError("L1 settlement or Accepted record constructor changed")

    lines = ["-- Generated by Projects.ZirenMetis.Bridge.layout.\nimport Projects.ZirenMetis.Bridge.ABI\n"
             "\nopen Aeneas Aeneas.Std Spec\nnamespace Metis.Bridge\nnoncomputable section\n"]
    for ty, fields in (rust | sol).items():
        form = [f"@[ext] structure {ty} where"]
        form += [f"  {name(field)} : {PRIMITIVES.get(kind, kind)}" for kind, field in fields]
        lines.append("\n".join(form) + "\n")
    lines += emit_encoder({PUBLIC: "rustPublic", PROGRAMS: "rustPrograms"}, rust)
    lines += emit_encoder({PUBLIC: "l1Public", RECORD: "l1Record"}, sol)
    lines += emit_encoder({PROGRAMS: "adapterWords"}, {}, ["v." + f for f in tail])
    lines += [f"def publicBytes : Nat := {constants['PUBLIC_VALUES_BYTES']} * 32",
              f"def configOffset : Nat := {constants['PROOF_CONFIG_HASH_OFFSET']} * 32\n", "end", "end Metis.Bridge\n"]
    return "\n".join(lines)


if __name__ == "__main__":
    (HERE / "Layout.lean").write_text(generate(pinned()))
