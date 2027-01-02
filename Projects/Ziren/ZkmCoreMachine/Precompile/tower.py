"""Write the proof modules of the field tower rows on their messages.

The base field chips have one relation for each operation. The extractor writes those of the
addition and the multiplication, and src/subtraction.rs extracts the third with the same library.
The extension chips have one relation each. Every module lists the field operations of the Rust
`eval` in the order of its gadget columns, with the certificates and the checks of curves.py. The
script is not trusted: an operation that the relation does not match has no certificate, and Lean
checks the modules."""
from curves import BLS12381, BN254, Chip
from rowcert import Relation, require

# The Rust name of the field in the base chip and in the extension chips, the bytes of an
# element, the modulus and `P::WITNESS_OFFSET`.
FIELDS = {
    "Bn254": ("Bn254", 32, BN254, 1 << 14),
    "Bls12381": ("Bls12831", 48, BLS12381, 1 << 15),
}
OPERATIONS = ["add", "sub", "mul"]
SUBTRACTION = [f"{field}FpOpAssign" for field in FIELDS]
CHIPS = [*SUBTRACTION, *(f"{name}Fp2{kind}Assign" for name, *_ in FIELDS.values()
                         for kind in ("AddSub", "Mul"))]
READ, WRITE = 9, 13  # the columns of a memory read and of a memory write
MODULI = {"Bn254": "bn254P", "Bls12381": "bls12381P"}


def layout(chip, first, elements, gadgets):
    """Name the operands. `first` is the first memory column, after the two pointers."""
    words = chip.size // 4
    for i in range(elements):
        suffix = str(i) if elements > 1 else ""
        here = range(i * words, (i + 1) * words)
        there = range((elements + i) * words, (elements + i + 1) * words)
        chip.words(f"y{suffix}", "in_mem_read", here)
        chip.words(f"x{suffix}", "in_mem_read", there)
        chip.words(f"out{suffix}", "out_mem_write", there)
    chip.layout(first + elements * words * (READ + WRITE), gadgets)
    span = elements * chip.size
    chip.pointer("x_ptr", first - 8, first - 6, span)
    chip.pointer("y_ptr", first - 7, first - 3, span)


def claim(chip, name, field, part, elements, value, proof, given=""):
    """One written element as a function of the elements read, on the messages."""
    words = chip.size // 4
    num = lambda at, ms: f"num {words} {at * words} ({chip.module}_{ms} w)"
    reads = {f"y{i}": num(i, "reads") for i in range(elements)} | \
        {f"x{i}": num(elements + i, "reads") for i in range(elements)}
    return [f"theorem {name} (w : W) (hw : constraints w){given} :",
            f"    {num(elements + part, 'writes')} =",
            f"      ({value.format(**reads)}) %",
            f"        ({MODULI[field]} : ℤ) := by",
            f"  have key := {proof}",
            f"  rw [written{part} w hw] at key", "  exact key", ""]


def base(texts, field, operation):
    """A base field row. The unmarked subtraction flag is a column of the other two relations."""
    _, size, modulus, offset = FIELDS[field]
    name = f"{field}FpOpAssign"
    chip = Chip(texts[operation], name, f"{field}Fp{operation.capitalize()}", size, modulus, offset,
                2 * size - 2, f"{name}_is_{operation}",
                f"{name}Sub" if operation == "sub" else name)
    layout(chip, 14, 1, [("r", "op"), ("range", "lt")])
    given, sat = "", "sat w hw"
    if operation != "sub":
        chip.value("other", 4, 0)
        given, sat = " (h0 : w.row 4 = ((0 : ℕ) : F))", "(sat w hw).fixed h0"
        chip.fixed({4: 0})
    prods, sums, result = {"add": ([], ["x", "y"], "r"), "sub": ([], ["r", "y"], "x"),
                           "mul": ([("x", "y")], [], "r")}[operation]
    chip.operation("step", "r", prods, sums, result, given=given, sat=sat)
    chip.relation, chip.rows = Relation(chip.text, chip.module), "rows"
    chip.less("range0", "range", "r")
    chip.copies("written0", "r", "out")
    step = "(step w hw)" if operation == "sub" else "(step w hw (other w hw))"
    sign = {"add": "+", "sub": "-", "mul": "*"}[operation]
    facts = f"{step} (modulus_val _) (val_nonneg _ _)\n    (range0 w hw)"
    tail = claim(chip, "result0", field, 0, 1, f"{{x0}} {sign}\n        {{y0}}",
                 f"{operation}_result {facts}")
    if operation == "sub":
        words = size // 4
        reads = f"({chip.module}_reads w)"
        tail += ["theorem operands0 (w : W) (hw : constraints w) :",
                 f"    num {words} {words} {reads} <",
                 f"      num {words} 0 {reads} + ({MODULI[field]} : ℤ) := by",
                 f"  have key := sub_operands {facts}", "  exact key", ""]
    return chip, tail


def add_sub(text, field):
    """An extension addition or subtraction row. Column 3 is one for an addition."""
    name, size, modulus, offset = FIELDS[field]
    chip = Chip(text, f"{name}Fp2AddSubAssign", f"{field}Fp2AddSub", size, modulus, offset,
                2 * size - 2)
    layout(chip, 12, 2, [("r0", "op"), ("r1", "op"), ("range0", "lt"), ("range1", "lt")])
    chip.bit("flag_bit", 3)
    for i in range(2):
        chip.less(f"range{i}", f"range{i}", f"r{i}")
        chip.copies(f"written{i}", f"r{i}", f"out{i}")
    tail = []
    for operation, value in (("add", 1), ("sub", 0)):
        given = f" (h0 : w.row 3 = (({value} : ℕ) : F))"
        chip.fixed({3: value})
        for i in range(2):
            sums, result = ([f"x{i}", f"y{i}"], f"r{i}") if value else ([f"r{i}", f"y{i}"], f"x{i}")
            chip.operation(f"{operation}{i}", f"r{i}", [], sums, result, given=given,
                           sat="(sat w hw).fixed h0")
            facts = f"({operation}{i} w hw h0) (modulus_val _) (val_nonneg _ _)\n" \
                    f"    (range{i} w hw)"
            sign = "+" if value else "-"
            tail += claim(chip, f"{operation}_result{i}", field, i, 2,
                          f"{{x{i}}} {sign}\n        {{y{i}}}", f"Rows.{operation}_result {facts}",
                          given)
            if not value:
                words = size // 4
                reads = f"({chip.module}_reads w)"
                tail += [f"theorem operands{i} (w : W) (hw : constraints w){given} :",
                         f"    num {words} {(2 + i) * words} {reads} <",
                         f"      num {words} {i * words} {reads} + ({MODULI[field]} : ℤ) := by",
                         f"  have key := sub_operands {facts}", "  exact key", ""]
        chip.relation, chip.rows = Relation(text, chip.module), "rows"
    return chip, tail


def product(text, field):
    """An extension product row: four products, their difference and their sum."""
    name, size, modulus, offset = FIELDS[field]
    chip = Chip(text, f"{name}Fp2MulAssign", f"{field}Fp2Mul", size, modulus, offset, 2 * size - 2)
    products = [(0, 0), (1, 1), (0, 1), (1, 0)]
    layout(chip, 11, 2, [*((f"m{i}{j}", "op") for i, j in products), ("r0", "op"), ("r1", "op"),
                         ("range0", "lt"), ("range1", "lt")])
    for i, j in products:
        chip.operation(f"step{i}{j}", f"m{i}{j}", [(f"x{i}", f"y{j}")], [], f"m{i}{j}")
    chip.operation("difference", "r0", [], ["r0", "m11"], "m00")
    chip.operation("total", "r1", [], ["m01", "m10"], "r1")
    tail = []
    for i, step, (a, b), lemma, value in (
            (0, "difference", ("00", "11"), "products_sub",
             "{x0} * {y0} -\n        {x1} * {y1}"),
            (1, "total", ("01", "10"), "products_add",
             "{x0} * {y1} +\n        {x1} * {y0}")):
        chip.less(f"range{i}", f"range{i}", f"r{i}")
        chip.copies(f"written{i}", f"r{i}", f"out{i}")
        tail += claim(chip, f"result{i}", field, i, 2, value,
                      f"{lemma} (step{a} w hw) (step{b} w hw) ({step} w hw)\n"
                      f"    (modulus_val _) (val_nonneg _ _) (range{i} w hw)")
    return chip, tail


def modules(sources, subtraction):
    """The row module of every relation by its name."""
    path = "Projects.Ziren.ZkmCoreMachine.Precompile"
    out = {}
    for field, (name, *_) in FIELDS.items():
        chip = f"{field}FpOpAssign"
        texts = {"add": sources[chip], "mul": sources[chip], "sub": subtraction[chip]}
        built = {f"Fp{operation.capitalize()}": base(texts, field, operation)
                 for operation in OPERATIONS}
        built["Fp2AddSub"] = add_sub(sources[f"{name}Fp2AddSubAssign"], field)
        built["Fp2Mul"] = product(sources[f"{name}Fp2MulAssign"], field)
        for kind, (row, tail) in built.items():
            out[f"{field}{kind}Row"] = row.render("TowerMessages", tail, [f"{path}.TowerRow"])
    require(len(out) == 10, "Unexpected row modules")
    return out
