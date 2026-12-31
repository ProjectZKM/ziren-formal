"""Write a short proof of a generated U256 shift claim over the lemmas of ShiftRow.lean.

The statement and relation stay as generated. This script only selects the
conjuncts of `constraints` that the proof needs, and Lean checks each use.
"""
import json
import re

PREFIX = "ZirenDet.ShiftRow"
REF = re.compile(r"\bw\.(v\d+)\b")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def columns(body):
    """The slots of each named column group, in order."""
    groups = {}
    for label, slot, field in re.findall(r"^  /-- `(\w+)_(\d+)` -/\n  v(\d+) : F$", body, re.M):
        require(slot == field, "Unexpected column label")
        groups.setdefault(label, []).append(f"v{slot}")
    return groups


def conjuncts(body):
    blocks = re.findall(r"^def constraints_\d+ \(w : W\) : Prop :=\n((?:  .*\n)+)", body, re.M)
    return [[line.strip().removesuffix(" ∧") for line in block.splitlines()] for block in blocks]


def ports(body, name):
    text, = re.findall(rf"^def {name} \(w : W\) : List F :=\n  \[(.*)\]$", body, re.M)
    return REF.findall(text)


def vector(names, row="w"):
    return "![" + ", ".join(f"{row}.{n}" for n in names) + "]"


def prove(body):
    """Return a base module with the proof of its determinism claim replaced."""
    mark = "/-- Determinism: equal inputs"
    require(body.count(mark) == 1 and body.count("theorem deterministic\n") == 1, "Unexpected claim")
    declarations, header = body.split(mark)
    header = mark + header[:header.index(":= by\n")]
    require(not re.search(r"^(?:theorem|lemma|axiom|opaque) ", declarations, re.M),
            "Unexpected declaration before the claim")

    cols, blocks = columns(body), conjuncts(body)
    where = {}
    for b, block in enumerate(blocks):
        for i, atom in enumerate(block):
            where.setdefault(atom, f"c{b}_{i}")

    def find(pattern):
        hits = [(name, m) for atom, name in where.items() if (m := re.fullmatch(pattern, atom))]
        require(len(hits) == 1, f"Expected one conjunct for {pattern}, found {len(hits)}")
        return hits[0]

    def col(slot):
        return re.escape(f"w.{slot}")

    # The row reads the words of the amount and of the shifted value in turn.
    inputs, outputs = ports(body, "inputs"), ports(body, "outputs")
    origins, = re.findall(r"^def input_origins : List String := (\[.*\])$", body, re.M)
    source = dict(zip(json.loads(origins), inputs, strict=True))
    y, x = ([source[f"mem_read[{2 * i + first}].val[{k}]"] for i in range(8) for k in range(4)]
            for first in (0, 1))
    lo, hi, result = cols["lo"], cols["hi"], cols["result"]
    e, f = cols["byte_shift"], cols["bit_shift"]
    [small], [inv] = cols["is_small"], cols["high_sum_inv"]
    require(len(x) == len(lo) == len(hi) == len(e) == len(result) == 32 and len(f) == 8 and
            set(x) <= set(cols["x"]) and set(y) <= set(cols["y"]), "Unexpected shift layout")

    bit = lambda s: find(rf"\({col(s)} \* \({col(s)} - \(1 : F\)\)\) = 0")[0]
    small_inv, match = find(rf"\({col(small)} - \(\(1 : F\) - \((.*) \* {col(inv)}\)\)\) = 0")
    high = match[1]
    require(set(REF.findall(high)) == set(y[1:]) and high.count("w.v") == 31, "Unexpected high bytes")
    small_high = find(rf"\({re.escape(high)} \* {col(small)}\) = 0")[0]
    byte_sum = find(rf"\((\(+w\.v\d+(?: \+ w\.v\d+\))+) - {col(small)}\) = 0")[0]
    bit_sum = find(rf"\((\(+{col(f[0])}(?: \+ w\.v\d+\))+) - \(1 : F\)\) = 0")[0]
    amount, match = find(rf"\(\({col(y[0])} \* {col(small)}\) - w\.(v\d+)\) = 0")
    total = find(rf"\({col(match[1])} - .*\) = 0")[0]
    splits = [find(rf"\(\({col(a)} \* (.*)\) - \({col(b)} \+ \({col(c)} \* \(256 : F\)\)\)\) = 0")
              for a, b, c in zip(x, lo, hi)]
    scale = {m[1] for _, m in splits}
    require(len(scale) == 1, "The bytes use different scales")
    [scale] = scale
    ranges = [[find(rf"\(\({col(h)} \* {col(r)}\)\)\.val ≤ \d+")[0] for r in f] for h in hi]
    bytes_ = [find(rf"\({col(s)}\)\.val ≤ 255")[0] for s in lo]

    weight = REF.sub(lambda m: f"(f {f.index(m[1])})", scale)
    row = [f"/-- The shift columns of a row satisfy the shared description. -/",
           "theorem row (w : W) (hw : constraints w) :",
           f"    {PREFIX}.Row (fun f => {weight})",
           f"      {vector(x)}", f"      {vector(lo)}", f"      {vector(hi)}",
           f"      {vector(e)}", f"      {vector(f)}",
           f"      w.{y[0]} {high} w.{small} w.{inv} := by", *opened(blocks)]
    apply = lambda names, n: f"{PREFIX}.forall{n} " + " ".join(names)
    nested = " ".join(f"({apply([f'(le_trans {c} (by decide))' for c in r], 8)})" for r in ranges)
    row += ["  exact {", f"    small_bit := {bit(small)}", f"    small_inv := {small_inv}",
            f"    small_high := {small_high}", f"    byte_bit := {apply(map(bit, e), 32)}",
            f"    byte_sum := {byte_sum}", f"    bit_bit := {apply(map(bit, f), 8)}",
            f"    bit_sum := {bit_sum}", f"    amount := ⟨_, {amount}, {total}⟩",
            f"    split := {apply([name for name, _ in splits], 32)}",
            f"    hi_range := {PREFIX}.forall32 {nested}", f"    lo_range := {apply(bytes_, 32)} }}", ""]

    # Every other output is an input, or an expression in columns that are already equal.
    definitions = {m[1]: (name, m[2]) for atom, name in where.items()
                   if (m := re.fullmatch(r"\(w\.(v\d+) - (.*)\) = 0", atom))}
    extra = [cols[k][0] for k in ("fill", "fill_lo") if k in cols]
    order, seen = [], set(inputs) | set(e) | set(f) | set(lo) | set(hi) | {small} | set(extra)

    def visit(slot):
        if slot in seen:
            return
        seen.add(slot)
        require(slot in definitions, f"No definition of {slot}")
        for ref in REF.findall(definitions[slot][1]):
            visit(ref)
        order.append(slot)

    addresses = {expr: slot for slot, (_, expr) in definitions.items() if slot in inputs}
    same = {}
    for slot in outputs:
        if slot in inputs:
            continue
        expr = definitions[slot][1]
        if slot not in result and expr in addresses:
            same[slot] = addresses[expr]
        else:
            visit(slot)

    pair = lambda s: f"w.{s} = w'.{s}"
    proof = [header.rstrip() + " := by"]
    proof += [f"  have i{s[1:]} : {pair(s)} := congrArg (fun l => List.getD l {n} 0) hin"
              for n, s in enumerate(inputs) if inputs.index(s) == n]
    known = lambda names: ", ".join(f"i{s[1:]}" for s in names)
    proof += ["  have shift := (row w hw).unique (row w' hw')",
              f"    ({apply([f'i{s[1:]}' for s in x], 32)}) i{y[0][1:]}",
              f"    (by simp only [{known(y[1:])}])"]
    fill = "fill" in cols
    proof += opened(blocks) + opened(blocks, "a", "d", "hw'")
    prime = lambda names: names.replace("c", "d")
    if fill:
        [fv], [fl], [msb] = cols["fill"], cols["fill_lo"], cols["msb"]
        zero = where.get(f"w.{fv} = 0")
        if zero:
            proof.append(f"  have i{fv[1:]} : {pair(fv)} := {zero}.trans {prime(zero)}.symm")
        else:
            copy = find(rf"\({col(fv)} - {col(msb)}\) = 0")[0]
            sign, m = find(rf"\({col(x[31])} - \(\({col(msb)} \* \(128 : F\)\) \+ w\.(v\d+)\)\) = 0")
            low = find(rf"\({col(m[1])}\)\.val ≤ 127")[0]
            args = f"{bit(msb)} {low} {sign}"
            proof += [f"  have i{fv[1:]} : {pair(fv)} := (sub_eq_zero.mp {copy}).trans",
                      f"    (({PREFIX}.sign_unique {args} {prime(args)} i{x[31][1:]}).trans",
                      f"      (sub_eq_zero.mp {prime(copy)}).symm)"]
    proof += [f"  have i{small[1:]} : {pair(small)} := shift.1",
              "  have cases := shift.2", "  clear shift hin hassume"]
    step = lambda s, rules: [f"    have i{s[1:]} : {pair(s)} := by",
                             f"      rw [sub_eq_zero.mp {definitions[s][0]}, sub_eq_zero.mp {prime(definitions[s][0])}]",
                             f"      simp only [{rules}]"]
    finish = [f"    have i{s[1:]} : {pair(s)} := (sub_eq_zero.mp {definitions[s][0]}).trans"
              f" ((sub_eq_zero.mp {definitions[t][0]}).symm.trans (i{t[1:]}.trans"
              f" ((sub_eq_zero.mp {prime(definitions[t][0])}).trans (sub_eq_zero.mp {prime(definitions[s][0])}).symm)))"
              for s, t in same.items()]
    finish += ["    simp only [outputs, " + known(dict.fromkeys(outputs)) + "]"]
    extras = known([fv, small]) + ", " if fill else ""
    proof += ["  rcases cases with ⟨he, he'⟩ | ⟨he, hf, hl, hh⟩"]
    first = len(proof)
    proof += [f"    have e{s[1:]} : w.{s} = 0 := congrFun he {n}" for n, s in enumerate(e)]
    proof[first] = "  · " + proof[first].strip()
    proof += [f"    have e{s[1:]}' : w'.{s} = 0 := congrFun he' {n}" for n, s in enumerate(e)]
    zeros = ", ".join(f"e{s[1:]}, e{s[1:]}'" for s in e)
    done = []
    for s in order:
        proof += step(s, f"{zeros}, {extras}" + "".join(f"i{d[1:]}, " for d in done if d not in result) +
                      "zero_mul, add_zero, zero_add")
        done.append(s)
    proof += finish
    equal = [("he", e), ("hf", f), ("hl", lo), ("hh", hi)]
    lines = [f"    have i{s[1:]} : {pair(s)} := congrFun {h} {n}" for h, names in equal
             for n, s in enumerate(names)]
    proof += ["  · " + lines[0].strip()] + lines[1:]
    rules = known([s for _, names in equal for s in names])
    if fill:
        proof += step(fl, f"{known(f)}, i{fv[1:]}")
        extras += f"i{fl[1:]}, "
    done = []
    for s in order:
        proof += step(s, extras + "".join(f"i{d[1:]}, " for d in done if d not in result) + rules)
        done.append(s)
    proof += finish
    return declarations + "\n".join(row) + "\n" + "\n".join(proof) + "\n"


def opened(blocks, block="b", conjunct="c", hypothesis="hw"):
    """Name conjunct i of block b as `cb_i`."""
    def names(prefix, count):
        return "⟨" + ", ".join(f"{prefix}{i}" for i in range(count)) + "⟩"

    lines = [f"  obtain {names(block, len(blocks))} := {hypothesis}"]
    return lines + [f"  obtain {names(f'{conjunct}{b}_', len(atoms))} := {block}{b}"
                    for b, atoms in enumerate(blocks)]
