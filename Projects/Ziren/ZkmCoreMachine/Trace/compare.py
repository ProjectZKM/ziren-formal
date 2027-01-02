"""Compare the Lean evaluation of the extracted modules with the Rust `eval` on the same rows."""
from collections import Counter, defaultdict
import re

P = 0x7F000001
PROGRAM = ["program.pc", "program.opcode", "program.op_a", "program.op_b[0]", "program.op_b[1]",
           "program.op_b[2]", "program.op_b[3]", "program.op_c[0]", "program.op_c[1]",
           "program.op_c[2]", "program.op_c[3]", "program.op_a_0", "program.imm_b",
           "program.imm_c"]
# Chips whose memory messages are ports in every field, with the multiplicity as a port.
BOUNDARY = {"MemoryLocal"}


def byte_table(path):
    return {tuple(map(int, line.split())) for line in path.read_text().splitlines()}


def sparse(text):
    return {int(k): int(v) for k, v in (item.split(":") for item in text.split())}


def position(kind, send, scope, origin, boundary):
    """The field of a Rust message that an origin of the extractor names, and whether the name
    fits the bus and direction of the message. `None` is the multiplicity."""
    def indexed(prefix):
        match = re.fullmatch(re.escape(prefix) + r"\[(\d+)\]", origin)
        return int(match[1]) if match else None

    if scope == "global":
        for name, sent in (("global_send", True), ("global_image", True), ("global_recv", False)):
            if indexed(name) is not None:
                return indexed(name), sent == send
        return 0, False
    if kind == "Memory":
        tags = ("mem_final", "mem_initial") if boundary else ("mem_read", "mem_write")
        match = re.fullmatch(r"(\w+)\[(\d+)\](.*)", origin)
        if not match or match[1] != tags[0 if send else 1]:
            return 0, False
        rest = match[3]
        if boundary:
            if rest == ".multiplicity":
                return None, True
            field = re.fullmatch(r"\[(\d+)\]", rest)
            return (int(field[1]), True) if field else (0, False)
        if rest == ".addr":
            return 2, True
        field = re.fullmatch(r"\.val\[(\d+)\]", rest)
        return (3 + int(field[1]), True) if field else (0, False)
    if kind == "Program":
        if origin in PROGRAM:
            return PROGRAM.index(origin), send
        return indexed("program"), send
    if kind == "SyscallResult":
        for name, base in (("syscall_result.at", 0), ("syscall_result.result", 2),
                           ("syscall_result.arg", 4)):
            if indexed(name) is not None:
                return base + indexed(name), True
        return 0, False
    # The extractor has one name for both kinds of a call.
    name = "syscall" if kind == "SyscallHalves" else kind.lower()
    prefix = f"{name}_{'send' if send else 'recv'}"
    return indexed(prefix), indexed(prefix) is not None


class Report:
    def __init__(self, summary):
        self.failures = []
        self.stats = defaultdict(Counter)
        self.modules = {}
        self.programs = re.findall(r"^program (\S+) (.*)$", summary, re.M)
        self.traced = {name: (int(total), int(distinct)) for name, total, distinct in
                       re.findall(r"^chip (\S+) traced (\d+) distinct (\d+)$", summary, re.M)}
        self.committed = {name: int(n) for name, n in
                          re.findall(r"^committed (\S+) rows \d+ differing (\d+)$", summary, re.M)}
        self.covered = {name: (int(c), int(k), int(m)) for name, c, k, m in re.findall(
            r"^module (\S+) covered (\d+) kept (\d+) mutated (\d+)$", summary, re.M)}
        self.notes = Counter()
        self.chips = {}

    def fail(self, chip, module, tag, what):
        self.failures.append((chip, module, tag, what))

    def chip(self, info, modules):
        self.chips[info["lean"]] = (info, [m["lean"] for m in modules])

    def line(self, chip):
        total = Counter()
        for (c, _), stats in self.stats.items():
            if c == chip:
                total.update(stats)
        failures = sum(1 for f in self.failures if f[0] == chip)
        return (f"{'FAIL' if failures else 'PASS'} {chip}: {total['real']} real rows, "
                f"{total['mutated']} perturbed ({total['rejected']} rejected by both, "
                f"{total['accepted']} accepted by both), {total['values']} constraint values, "
                f"{total['ports']} port values, {failures} disagreements")

    def finish(self, seconds, partial):
        total = Counter()
        for stats in self.stats.values():
            total.update(stats)
        failed = [name for name, status in self.programs if not status.startswith("shards")]
        unreached = sorted(
            f"{chip}.{m['lean']}" for chip, (info, _) in self.chips.items()
            for m in info["modules"]
            if not m["opaque"] and not self.stats[(chip, m["lean"])]["real"])
        opaque = sorted(c for c, (info, _) in self.chips.items()
                        if all(m["opaque"] for m in info["modules"]))
        modules = sum(1 for stats in self.stats.values() if stats["real"])
        print(f"programs: {len(self.programs) - len(failed)} traced, {len(failed)} rejected by "
              f"the executor ({' '.join(failed)})")
        print(f"modules with no real row: {' '.join(unreached) or 'none'}")
        print(f"chips extracted as an opaque relation, not evaluated: {' '.join(opaque) or 'none'}")
        print(f"rows of the committed lookup columns that differ from the messages of eval: "
              f"{sum(self.committed.values())}")
        print(f"byte lookups whose Lean conjuncts differ from table membership on a row that "
              f"an assert_zero rejects: {total['conditional multiplicity']} with a "
              f"multiplicity that is not a bit, {total['conditional other']} others, on "
              f"{total['conditional rows']} rows")
        print(f"all-zero rows: {total['zero']}, accepted by both sides: {total['zero accepted']}")
        for note, count in sorted(self.notes.items()):
            print(f"note: {note}: {count}")
        chips = len({c for (c, _), stats in self.stats.items() if stats["real"]})
        print(f"total: {modules} modules of {chips} chips, "
              f"{total['real']} real rows, {total['mutated']} perturbed rows "
              f"({total['rejected']} rejected and {total['accepted']} accepted by both sides), "
              f"{total['values']} constraint values, {total['bytes']} byte lookups, "
              f"{total['ports']} port values, {seconds:.0f} s")
        if self.failures:
            kinds = Counter((chip, module, what.split(":")[0])
                            for chip, module, _, what in self.failures)
            for (chip, module, what), count in sorted(kinds.items()):
                print(f"DISAGREEMENT {chip}.{module} {what}: {count} rows")
            for chip, module, tag, what in self.failures[:40]:
                print(f"  {chip}.{module} [{tag}] {what}")
            raise SystemExit(f"{len(self.failures)} disagreements between Lean and Rust")
        if not partial:
            from native import EXPECTED
            observed = (modules, chips, unreached, opaque)
            if observed != EXPECTED:
                raise SystemExit(f"Review the coverage {observed}")
        print("PASS the extracted constraints and ports agree with the Rust eval on every "
              "tested row. This is a test of the listed rows, not a proof.")


def module(report, info, m, table, witness_path, rust_path, lean_path):
    chip, name = info["lean"], m["lean"]
    stats = report.stats[(chip, name)]
    boundary = info["chip"] in BOUNDARY
    rust_lines = rust_path.read_text().splitlines()
    lean_lines = lean_path.read_text().splitlines()
    witnesses = witness_path.read_text().splitlines()
    header, shape = rust_lines[0].split(" | ") if " | " in rust_lines[0] else (rust_lines[0].rstrip(" |"), "")
    asserts, flags = map(int, header.split()[:2])
    if flags:
        report.notes[f"{chip} reads a row-position flag"] += 1
    shape = [tuple(item.split(":")) for item in shape.split()]
    sends = sum(1 for item in shape if item[0] == "send")
    width, kinds = (lean_lines[0].split() + [""])[:2]
    total = m["constraints"] + m["calls"]
    static = []

    def require(condition, what):
        if not condition:
            static.append(what)
    require(len(kinds) == total, "conjunct count")
    require(int(width) == len(m["vars"]), "witness width")
    require(len(m["air"]) == asserts, f"eval asserts {asserts} constraints, the extractor lists {len(m['air'])}")
    require(len(rust_lines) - 1 == len(lean_lines) - 1 == len(witnesses), "row count")
    kept = [slot for slot in m["air"] if slot is not None]
    require(kept == list(range(len(kept))) and m["bindings"][0] == len(kept), "AIR conjunct order")
    index = {v: i for i, v in enumerate(m["vars"])}
    names = {v: int(k) for k, v in info["names"].items()}
    # A chosen input is named by its field alone; a column is named `field_column`.
    chosen = {}
    for column, label in sorted((int(k), v) for k, v in info["names"].items()):
        if label.endswith(f"_{column}"):
            chosen.setdefault(label[:-len(str(column)) - 1], column)

    # Static agreement of each lookup with the message of the same position in `eval`.
    lookups = []
    hidden = set()
    reads = Counter()
    explained = {True: set(), False: set()}
    first = {True: {}, False: {}}
    listed = {True: m["input_origins"], False: m["output_origins"]}
    for l in m["lookups"]:
        at = l["index"] if l["send"] else sends + l["index"]
        if at >= len(shape):
            require(False, "lookup index")
            continue
        direction, kind, scope, arity = shape[at]
        require(direction == ("send" if l["send"] else "receive") and kind == l["kind"]
                and (scope == "global") == l["global"], f"lookup {at} bus or direction")
        ports = []
        if l["ports"] and scope != "global" and kind == "Memory":
            key = "send" if l["send"] else "receive"
            number = re.match(r"\w+\[(\d+)\]", l["ports"][0]["origin"])
            require(number and int(number[1]) == reads[key], f"lookup {at} memory access number")
            reads[key] += 1
        for p in l["ports"]:
            field, fits = position(kind, l["send"], scope, p["origin"], boundary)
            require(fits and (field is None or field < int(arity)),
                    f"origin {p['origin']} on a {kind} {direction}")
            if p["slot"] is not None:
                explained[p["input"]].add(p["slot"])
                if p["slot"] not in first[p["input"]]:
                    first[p["input"]][p["slot"]] = p["origin"]
            ports.append((field if fits else 0, p))
        if l["ports"]:
            named = {field for field, _ in ports}
            for field in range(int(arity)):
                if field not in named:
                    hidden.add(f"field {field} of a {scope} {kind} {direction} is not a port")
        lookups.append((at, kind, scope, l, ports))
    for what in hidden:
        report.notes[what + " (modules)"] += 1
    for side in (True, False):
        for slot, origin in first[side].items():
            require(slot < len(listed[side]) and listed[side][slot] == origin,
                    f"origin of {'input' if side else 'output'} {slot}")
    # Ports that no lookup supplies: preprocessed columns, public values and annotated columns.
    direct = {True: {}, False: {}}
    for side in (True, False):
        for slot, origin in enumerate(listed[side]):
            if slot in explained[side]:
                continue
            match = re.fullmatch(r"(preprocessed|public_values)\[(\d+)\]", origin)
            if match:
                base = info["preprocessed"] if match[1] == "preprocessed" else info["public"]
                direct[side][slot] = base + int(match[2])
            elif origin.startswith("column.") and origin[7:] in names:
                direct[side][slot] = names[origin[7:]]
            elif origin.startswith("column.") and origin[7:] in chosen:
                direct[side][slot] = chosen[origin[7:]]
            elif origin.startswith("hint["):
                report.notes["ports named by a hint annotation, which eval does not send"] += 1
            else:
                require(False, f"port {origin} has no source")
    for what in static:
        report.fail(chip, name, "static", what)
    if static:
        return
    stats["lookups"] += len(lookups)

    for rust, lean, witness in zip(rust_lines[1:], lean_lines[1:], witnesses):
        tag, values, messages = rust.split(" |")
        tag = tag.strip()
        real = tag.startswith("real")
        zero = tag.startswith("zero")
        rust_values = sparse(values)
        messages = [list(map(int, item.split())) for item in messages.split(";")[:-1]]
        verdict, lean_values, inputs, outputs = lean.split(" |")
        lean_values = sparse(lean_values)
        ports = {True: list(map(int, inputs.split())), False: list(map(int, outputs.split()))}
        row = list(map(int, witness.split()))
        problems = []

        # Every assert_zero of eval against the conjunct the extractor derived from it.
        for i, slot in enumerate(m["air"]):
            expected = rust_values.get(i, 0)
            if slot is None:
                if expected:
                    problems.append(f"dropped constraint: eval constraint {i} is {expected}, "
                                    "the extractor folded it to zero")
            elif lean_values.get(slot, 0) != expected:
                problems.append(f"constraint value: eval constraint {i} is {expected}, "
                                f"Lean conjunct {slot} is {lean_values.get(slot, 0)}")
        stats["values"] += len(m["air"])
        for slot in range(*m["bindings"]):
            if lean_values.get(slot, 0):
                problems.append(f"unsolved binding: conjunct {slot}")
        accepted = not rust_values
        conditional = Counter()

        if not m["lookups_ignored"]:
            for at, kind, scope, l, lookup_ports in lookups:
                multiplicity, fields = messages[at][0], messages[at][1:]
                if l["multiplicity"] is not None and multiplicity != l["multiplicity"]:
                    problems.append(f"multiplicity: message {at} has {multiplicity}, "
                                    f"the extractor fixed {l['multiplicity']}")
                conjuncts = list(range(*l["constraints"])) + \
                    [m["constraints"] + k for k in range(*l["calls"])]
                if kind == "Byte" and scope == "local":
                    if not l["send"]:
                        continue
                    member = multiplicity == 0 or tuple(fields) in table
                    holds = not any(lean_values.get(c, 0) for c in conjuncts)
                    stats["bytes"] += 1
                    if member != holds and rust_values:
                        # The extractor states a lookup under the other constraints of the
                        # row: a multiplicity that is a bit, width flags that are one-hot.
                        # On a row that an assert_zero rejects only the verdict is compared.
                        conditional["multiplicity" if multiplicity > 1 else "other"] += 1
                        if multiplicity <= 1:
                            report.notes[f"such lookups with a bit multiplicity and opcode "
                                         f"{fields[0]} ({chip})"] += 1
                    elif member != holds:
                        problems.append(f"byte lookup: message {at} {fields} x{multiplicity} is "
                                        f"{'in' if member else 'not in'} the table, its Lean "
                                        f"conjuncts {'hold' if holds else 'fail'}")
                    accepted = accepted and member
                    continue
                bounded = True
                for field, p in lookup_ports:
                    value = multiplicity if field is None else fields[field]
                    if p["constant"] is not None:
                        if value != p["constant"] and multiplicity:
                            problems.append(f"port constant: {p['origin']} is {value}, "
                                            f"the extractor fixed {p['constant']}")
                        continue
                    sent = value if field is None else value * multiplicity % P
                    stats["ports"] += 1
                    if ports[p["input"]][p["slot"]] != sent:
                        problems.append(
                            f"port value: {p['origin']} is {sent} in eval, "
                            f"{'input' if p['input'] else 'output'} {p['slot']} is "
                            f"{ports[p['input']][p['slot']]} in Lean")
                    # The extractor assumes byte limbs on memory reads and half words on the
                    # arguments of a syscall result.
                    local = scope == "local"
                    if local and kind == "Memory" and l["send"] and not boundary and field >= 3:
                        bounded = bounded and sent <= 255
                    if local and kind == "SyscallResult" and field >= 4:
                        bounded = bounded and sent <= 65535
                holds = True
                for c in conjuncts:
                    if kinds[c] == "e":
                        if lean_values.get(c, 0):
                            problems.append(f"unsolved binding: conjunct {c}")
                    elif lean_values.get(c, 0):
                        holds = False
                if holds != bounded:
                    problems.append(f"interface bound: message {at} "
                                    f"{'meets' if bounded else 'breaks'} the assumed bounds, "
                                    f"its Lean conjuncts {'hold' if holds else 'fail'}")
                accepted = accepted and bounded
            for side in (True, False):
                for slot, var in direct[side].items():
                    stats["ports"] += 1
                    if ports[side][slot] != row[index[var]]:
                        problems.append(f"port value: {listed[side][slot]} is not column {var}")

        stats["conditional multiplicity"] += conditional["multiplicity"]
        stats["conditional other"] += conditional["other"]
        stats["conditional rows"] += bool(conditional)
        lean_accepts = verdict.strip() == "1"
        if lean_accepts != (not lean_values):
            problems.append("verdict: decide disagrees with the conjunct values")
        if lean_accepts != accepted:
            problems.append(f"verdict: Lean {'accepts' if lean_accepts else 'rejects'}, "
                            f"Rust {'accepts' if accepted else 'rejects'}")
        if real and not accepted:
            problems.append("real row: rejected by the Rust eval")
        if real and not lean_accepts:
            problems.append("real row: rejected by the Lean constraints")
        stats["real" if real else "zero" if zero else "mutated"] += 1
        if zero:
            stats["zero accepted"] += accepted
        elif not real:
            stats["accepted" if accepted else "rejected"] += 1
        for what in problems[:6]:
            report.fail(chip, name, tag, what)
