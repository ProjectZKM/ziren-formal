"""Recover uniform lanes from structured Builder IR, checking the full expansion."""
from builder_ir import Node, lower, module
from sources import require

# RecursionPublicValues in storage order, excluding the separately computed digest.
FIELDS = [
    ("committed", 32), ("deferred", 8), ("startPC", 1), ("nextPC", 1),
    ("startShard", 1), ("nextShard", 1), ("startExec", 1), ("nextExec", 1),
    ("prevInit", 32), ("lastInit", 32), ("prevFinalize", 32), ("lastFinalize", 32),
    ("startDeferred", 8), ("endDeferred", 8), ("programKey", 8), ("vkRoot", 8),
    ("chainStart", 8), ("chainEnd", 8), ("challenge", 8), ("pow", 1),
    ("globalSum", 5), ("units", 1), ("complete", 1), ("execution", 1), ("exitCode", 1),
]
SLOTS = [(field, size, i) for field, size in FIELDS for i in range(size)]


def lane(label):
    if label == "flag":
        return label, 1, 0
    prefix, index = label[0], int(label[1:])
    if prefix in "kd":
        require(0 <= index < 8, "Invalid digest slot")
        return prefix, 8, index
    require(prefix in "ab" and 0 <= index < (248 if prefix == "b" else 240), "Invalid public slot")
    if index >= 240:
        return "source", 8, index - 240
    field, width, offset = SLOTS[index]
    return f"{prefix}.{field}", width, offset


def generalize(nodes, n, m):
    """Anti-unify a vector or Cartesian block. Every leaf must match its exact lane."""
    first = nodes[0]
    if isinstance(first, int):
        return first if all(x == first for x in nodes) else None
    if any(not isinstance(x, Node) or x.op != first.op for x in nodes):
        return None
    if first.op == "input":
        name, width, offset = lane(first.args[0])
        if width == 1:
            return Node("input", (name,)) if all(x == first for x in nodes) else None
        if offset != 0:
            return None
        for var, size, stride in [("i", n, m), ("j", m, 1)]:
            if size == width and all(lane(x.args[0]) == (name, width, (i//stride) % size)
                                     for i, x in enumerate(nodes)):
                return Node("input", (name + " " + var,))
        return None
    args = tuple(generalize(col, n, m) for col in zip(*(x.args for x in nodes), strict=True))
    return None if None in args else Node(first.op, args)


def families(nodes):
    widths = sorted({w for _, w in FIELDS if w > 1}, reverse=True)
    shapes = [(w, w) for w in widths] + [(w, 1) for w in widths] + [(1, 1)]
    i = 0
    while i < len(nodes):
        for n, m in shapes:
            if i + n*m > len(nodes):
                continue
            result = generalize(nodes[i:i+n*m], n, m)
            if result is not None:
                yield n, m, result
                i += n*m
                break
        else:
            raise ValueError(f"Unrecognized lane pattern at check {i}")


def render_step(block, first):
    checks = []
    for n, m, gate in families(block.checks):
        term = gate.lean()
        if gate.op != "range":
            term = f"(.compare {term})"
        item = "BuilderIR.check bits " + term
        if n > 1:
            indices = "i j" if m > 1 else "i"
            item = f"(∀ {indices} : Fin {n}, {item})"
        checks.append(item)
    require(checks and len(block.outputs) == len(SLOTS) == 240, "Invalid fold interface")
    writes = []
    start = 0
    for field, size in FIELDS:
        value = generalize(block.outputs[start:start+size], size, 1)
        require(value is not None, f"Irregular writes to {field}")
        start += size
        param = " i" if size > 1 else ""
        writes.append(f"{field}{param} := Expr.eval id {value.lean()}")
    step, args = ("first", "b") if first else ("step", "a b")
    return (f"def {step}Checks (k d source : Digest F) ({args} : Summary F) : Prop :=\n  " +
            " ∧\n  ".join(checks) + "\n\n" +
            f"def {step}Output (k : Digest F) (flag : F) ({args} : Summary F) : Summary F where\n  " +
            "\n  ".join(writes))


def render_fold(trace):
    first, later, repeat = lower(trace)
    require(later == repeat, "Nonuniform repeated transition")
    fields = []
    start = 0
    for field, size in FIELDS:
        if size == 1:
            fields.append(f"  {field} := p {start}")
        else:
            fields.append(f"  {field} i := p ⟨{start} + i.val, by omega⟩")
        start += size
    return module(["Projects.Ziren.ZkmRecursionCircuit.Fold"],
                  "def summary (p : Row F) : Summary F where\n" + "\n".join(fields) +
                  "\n\nvariable [Field F]\n\n" + render_step(first, True) + "\n\n" +
                  render_step(later, False) + "\n\n" +
                  "def composeFold := @runFold F summary firstChecks stepChecks firstOutput stepOutput")
