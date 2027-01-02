"""Write the proof modules of the 256-bit product and curve rows.

Each chip has a layout, the order of its gadget columns in the Rust struct, and a program, the
order of the field operations in its `eval`. The script turns both into the operations and
comparisons that the checker of RowCheck.lean decides, finds the certificates with rowcert.py
and applies the formulas of CurveRow.lean. It is not trusted: a layout or a program that the
extracted relation does not match has no certificate, and Lean checks the modules."""
import re

from rowcert import (Poly, Relation, cert, certificates, certs, col, comparison, digits, equal,
                     operand, require)

SECP256K1 = 2 ** 256 - 2 ** 32 - 977
SECP256R1 = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
BN254 = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
BLS12381 = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffff"
               "b9feffffffffaaab", 16)
ED25519 = 2 ** 255 - 19
HEADER = """-- Generated from the pinned Ziren AIR by Precompile/check.py.
import ZirenDet.Chips.{source}
import Projects.Ziren.ZkmCoreMachine.Precompile.RowData
import Projects.Ziren.ZkmCoreMachine.Precompile.{messages}
{imports}
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.style.longLine false

row_data ZirenDet.Chips.{chip}.{module}

namespace ZirenDet.Bridge.Precompile.{label}
open ZirenDet ZirenDet.Chips.{chip}.{module} Rows

"""


class Chip:
    """The columns, operands and checks of one row, collected as Lean declarations. The relation
    is the one of `module` in the Lean file `source`, both named after the chip by default."""

    def __init__(self, text, chip, label, size, modulus, offset, witness, module=None,
                 source=None):
        self.text, self.chip, self.label = text, chip, label
        self.module, self.source = module or chip, source or chip
        self.size, self.offset, self.witness = size, offset, witness
        self.relation = Relation(text, self.module)
        self.rows = "rows"
        self.modulus = modulus
        self.operands, self.body, self.gadgets = {}, [], {}
        self.masks = self.relation.marks(255), self.relation.marks(65535)
        if modulus:
            self.operand("modulus", digits(modulus, size))

    def layout(self, base, fields):
        """Assign columns to the gadgets in the order of the Rust struct."""
        n = self.size

        def take(count):
            nonlocal base
            base += count
            return list(range(base - count, base))

        for name, kind in fields:
            gadget = {}
            if kind in ("op", "sqrt"):
                gadget.update(result=take(n), carry=take(n), witness=take(self.witness))
                self.operand(name, gadget["result"])
            if kind in ("lt", "sqrt"):
                gadget.update(flags=take(n), compared=take(2))
            if kind in ("sqrt", "flag"):
                gadget.update(bit=take(1)[0])
            self.gadgets[name] = gadget

    def operand(self, name, value):
        self.operands[name] = value

    def constant(self, name, number, size=None):
        self.operand(name, digits(number, size or self.size))

    def words(self, name, prefix, numbers):
        self.operand(name, self.relation.words(prefix, numbers))

    def fixed(self, values):
        """Continue on the relation with columns replaced by constants."""
        self.relation = Relation(self.text, self.module, values)
        self.rows = "rows"
        for column, value in values.items():
            self.rows = f"(fixed {column} {value} {self.rows})"

    def operation(self, theorem, gadget, prods, sums, result, modulus="modulus", given="",
                  sat="sat w hw"):
        """One field operation: the sum of the products and the summands is the result."""
        columns = self.gadgets[gadget]
        value = self.operands.__getitem__
        found = certificates(self.relation, {
            "prods": [(value(a), value(b)) for a, b in prods], "sums": [value(s) for s in sums],
            "res": value(result), "carry": columns["carry"], "modulus": value(modulus),
            "wit": columns["witness"]}, self.offset, f"{self.label}.{theorem}")
        pairs = ", ".join(f"({a}, {b})" for a, b in prods)
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w){given} :",
            f"    (Op.mk [{pairs}] [{', '.join(sums)}] {result} {columns['carry']} "
            f"{modulus}).claim w.row :=",
            f"  Op.sound ({sat}) (bytes w hw) (halves w hw) (wit := {columns['witness']})",
            f"    (offset := {self.offset}) (c := {certs(found)}) (by decide +kernel)", ""]

    def less(self, theorem, gadget, left, right="modulus", given="", sat="sat w hw"):
        flags = self.gadgets[gadget]["flags"]
        found = comparison(self.relation, flags, self.operands[left], self.operands[right],
                           f"{self.label}.{theorem}")
        places = f"({found['place'][0]}, {found['place'][1]})"
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w){given} :",
            f"    {left}.val w.row < {right}.val w.row :=",
            f"  LtOp.sound (o := ⟨{flags}, {left}, {right}⟩) ({sat}) (bytes w hw)",
            f"    (c := ⟨{certs(found['bits'])}, {cert(found['one'])}, {certs(found['chain'])},",
            f"      {places}, {cert(found['left'])}, {cert(found['right'])}⟩) (by decide +kernel)",
            ""]

    def copies(self, theorem, left, right, given="", sat="sat w hw"):
        """Two lists of columns are equal, so the operands have the same value."""
        a, b = self.operands[left], self.operands[right]
        found = equal(self.relation, a, b, f"{self.label}.{theorem}")
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w){given} :",
            f"    {left}.val w.row = {right}.val w.row :=",
            f"  congrArg limbs (same_sound ({sat}) {a} {b} {certs(found)} (by decide +kernel))",
            ""]

    def pointer(self, theorem, column, word, span):
        """The range of a pointer whose three check columns begin at `word`."""
        relation, hi, carry = self.relation, word + 1, word + 2
        lines = {line: place for place, line in relation.lines.items()}
        place = lambda text: "({}, {})".format(*lines[text])
        w, h, c = (f"w.v{n}" for n in (word, hi, carry))
        bit = relation.derive(col(carry) * (col(carry) - 1))
        sum_ = relation.derive(col(column) - col(word) * 4 - col(hi) * 65536)
        require(bit is not None and sum_ is not None, f"No pointer checks for {theorem}")
        last = f"(((({w} * (4 : F)) + ({span - 4} : F)) - ({c} * (65536 : F)))).val ≤ 65535"
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w) : PtrTo {span} (w.row {column}) :=",
            f"  ptr_sound (word := {word}) (hi := {hi}) (carry := {carry}) (sat w hw)",
            f"    (c := ⟨{place(f'({w}).val ≤ 65535')},",
            f"      {place(last)},",
            f"      {place(f'((((32511 : F) - {h}) - {c})).val ≤ 65535')},",
            f"      {place(f'(({h} - (1 : F))).val ≤ 65535')},",
            f"      {cert(bit)}, {cert(sum_)}⟩) (by decide +kernel)", ""]

    def bit(self, theorem, column):
        found = self.relation.derive(col(column) * (col(column) - 1))
        require(found is not None, f"Column {column} is not a bit")
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w) :",
            f"    w.row {column} = ((0 : ℕ) : F) ∨ w.row {column} = ((1 : ℕ) : F) :=",
            f"  bit_sound (sat w hw) (c := {cert(found)}) (by decide +kernel)", ""]

    def value(self, theorem, column, value, given="", sat="sat w hw"):
        """A column that the specialized relation fixes."""
        found = self.relation.derive(col(column) - value)
        require(found is not None, f"Column {column} is not {value} in {self.label}")
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w){given} :",
            f"    w.row {column} = (({value} : ℕ) : F) :=",
            f"  value_sound ({sat}) (c := {cert(found)}) (by decide +kernel)", ""]

    def total(self, theorem, operand, given="", sat="sat w hw"):
        """The sum of the limbs of an operand is zero."""
        columns = self.operands[operand]
        found = self.relation.derive(sum((col(n) for n in columns), Poly()))
        require(found is not None, f"The limbs of {operand} do not sum to zero")
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w){given} :",
            f"    ({columns}.map w.row).sum = 0 :=",
            f"  (sumE_ev _ _).symm.trans (derive_sound ({sat}) (c := {cert(found)}) "
            "(by decide +kernel))", ""]

    def parity(self, theorem, operand, bit):
        """The parity of the lowest limb, which the extractor writes as `limb = 2 half + bit`."""
        first, *rest = self.operands[operand]
        halves = [(int(found[1]), place) for place, line in self.relation.lines.items()
                  for found in [re.fullmatch(r"\(w\.v(\d+)\)\.val ≤ 127", line)] if found]
        require(len(halves) == 1, f"No half of the limb in {self.label}")
        half, place = halves[0]
        found = self.relation.derive(col(first) - 2 * col(half) - col(bit))
        flag = self.relation.derive(col(bit) * (col(bit) - 1))
        require(found is not None and flag is not None, f"No parity in {self.label}")
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w) :",
            f"    {operand}.val w.row % 2 = (((w.row {bit}).val : ℕ) : ℤ) :=",
            f"  parity_sound (sat w hw) (q := {half}) (place := ({place[0]}, {place[1]}))",
            f"    (c := {cert(found)}) (b := {cert(flag)}) (by decide +kernel) {rest}", ""]

    def register(self, theorem, column, limbs, flag):
        """A pointer column that is the value of a register word below the field modulus."""
        relation, (a, b, c, d) = self.relation, limbs
        found = [relation.derive(goal) for goal in (
            col(flag) * (col(flag) - 1), col(flag) * (col(d) - 127),
            col(flag) * (col(a) + col(b) + col(c)),
            col(column) - col(a) - col(b) * 256 - col(c) * 65536 - col(d) * 16777216)]
        require(None not in found, f"No register checks for {theorem}")
        place = {line: place for place, line in relation.lines.items()}[
            f"((w.v{d} * ((1 : F) - w.v{flag}))).val < 127"]
        self.body += [
            f"theorem {theorem} (w : W) (hw : constraints w) :",
            f"    limbs [w.row {a}, w.row {b}, w.row {c}, w.row {d}] = "
            f"(((w.row {column}).val : ℕ) : ℤ) :=",
            f"  register_sound (sat w hw) (bytes w hw) (flag := {flag})",
            f"    (place := ({place[0]}, {place[1]})) (bit := {cert(found[0])})",
            f"    (top := {cert(found[1])}) (low := {cert(found[2])}) (sum := {cert(found[3])})",
            "    (by decide +kernel)", ""]

    def render(self, messages, tail, imports=()):
        m8, m16 = self.masks
        count = len(re.findall(r"^def out_mem_write_\d+_val ", self.relation.body, re.M))
        written = [self.relation.port(f"out_mem_write_{i}_val") for i in range(count)]
        out = [HEADER.format(chip=self.chip, module=self.module, source=self.source,
                             label=self.label, messages=messages,
                             imports="".join(f"import {name}\n" for name in imports))]
        out += [f"def {name} : Opd := {operand(value)}" for name, value in self.operands.items()]
        if self.modulus:
            out += ["", f"theorem modulus_val (ρ : ℕ → F) : modulus.val ρ = (({self.modulus} : ℕ) "
                        ": ℤ) := val_num (by decide +kernel)"]
        out += ["",
                "theorem sat (w : W) (hw : constraints w) : Sat w.row rows := (rows_hold w hw).sat",
                "", f"theorem bytes_eq : marks 255 rows = {m8} := by decide +kernel", "",
                f"theorem halves_eq : marks 65535 rows = {m16} := by decide +kernel", "",
                f"theorem bytes (w : W) (hw : constraints w) : Marked w.row {m8} 255 :=",
                "  bytes_eq ▸ marked (sat w hw) 255", "",
                f"theorem halves (w : W) (hw : constraints w) : Marked w.row {m16} 65535 :=",
                "  halves_eq ▸ marked (sat w hw) 65535", "",
                "theorem written_bytes (w : W) (hw : constraints w) :",
                f"    ByteWords (wordsOf ({self.module}_writes w)) :=",
                f"  words_bytes (bytes w hw) {written} (by decide +kernel)", ""]
        return "\n".join([*out, *self.body, *tail,
                          f"end ZirenDet.Bridge.Precompile.{self.label}", ""])


def uint256_mulmod(text):
    """`Uint256MulMod`. Column 259 is the zero flag of the modulus and 260 its complement."""
    chip = Chip(text, "Uint256MulMod", "Uint256MulMod", 32, None, 1 << 14, 63)
    chip.words("x", "in_mem_read", range(8))
    chip.words("y", "in_mem_read", range(8, 16))
    chip.words("m", "in_mem_read", range(16, 24))
    chip.words("out", "out_mem_write", range(8))
    chip.operand("full", ("num", [0] * 32 + [1]))
    chip.layout(261, [("output", "op"), ("range", "lt")])
    chip.pointer("x_ptr", 2, 4, 32)
    chip.pointer("y_ptr", 3, 7, 64)
    chip.bit("zero_bit", 259)
    for value, modulus in ((0, "m"), (1, "full")):
        only = f" (h0 : w.row 259 = (({value} : ℕ) : F))"
        chip.fixed({259: value})
        chip.value(f"complement{value}", 260, 1 - value, only, "(sat w hw).fixed h0")
        if value:
            chip.total("modulus_sum", "m", only, "(sat w hw).fixed h0")
        given = f"{only} (h1 : w.row 260 = (({1 - value} : ℕ) : F))"
        sat = "((sat w hw).fixed h0).fixed h1"
        chip.fixed({259: value, 260: 1 - value})
        chip.operation(f"product{value}", "output", [("x", "y")], [], "output", modulus, given, sat)
        chip.copies(f"written{value}", "output", "out", given, sat)
        if not value:
            chip.less("range0", "range", "output", "m", given, sat)
    chip.relation, chip.rows = Relation(text, "Uint256MulMod"), "rows"
    return chip


def u256x2048_mul(text):
    """`U256XU2048Mul`. Eight products with carries, one for each 256-bit part of the factor."""
    chip = Chip(text, "U256XU2048Mul", "U256XU2048Mul", 32, None, 1 << 14, 63)
    chip.words("a", "in_mem_read", range(2, 10))
    chip.operand("full", ("num", [0] * 32 + [1]))
    for i in range(8):
        chip.words(f"b{i}", "in_mem_read", range(10 + 8 * i, 18 + 8 * i))
        chip.words(f"lo{i}", "out_mem_write", range(74 + 8 * i, 82 + 8 * i))
    chip.words("hi", "out_mem_write", range(138, 146))
    chip.layout(1622, [(f"r{i}", "op") for i in range(8)])
    for i in range(8):
        chip.operand(f"c{i}", chip.gadgets[f"r{i}"]["carry"])
    for name, column, word in (("a_ptr", 2, 26), ("b_ptr", 3, 29), ("lo_ptr", 4, 32),
                               ("hi_ptr", 5, 35)):
        chip.pointer(name, column, word, 32 if name in ("a_ptr", "hi_ptr") else 256)
    for name, column, port, flag in (("lo_register", 4, 0, 24), ("hi_register", 5, 1, 25)):
        chip.register(name, column, chip.relation.words("in_mem_read", [port]), flag)
    for i in range(8):
        chip.operation(f"step{i}", f"r{i}", [("a", f"b{i}")], [f"c{i - 1}"] if i else [], f"r{i}",
                       "full")
        chip.copies(f"written{i}", f"r{i}", f"lo{i}")
    chip.copies("written_hi", "c7", "hi")
    for name, operand, port, first in (("factor", "b", "reads", 10), ("low", "lo", "writes", 74)):
        parts = [f"{operand}{i}" for i in range(8)]
        value = " + 2 ^ 256 * (".join(f"{part}.val w.row" for part in parts) + ")" * 7
        chip.body += [
            f"theorem {name} (w : W) : num 64 {first} (U256XU2048Mul_{port} w) =",
            f"    {value} :=",
            "  wide_val " + " ".join(f"({chip.operands[part]}.map w.row)" for part in parts),
            "    rfl rfl rfl rfl rfl rfl rfl", ""]
    return chip


# The bytes of a coordinate, the modulus, `P::WITNESS_OFFSET` and the coefficients `a` and `b`.
CURVES = {
    "Secp256k1": (32, SECP256K1, 1 << 14, 0, 7),
    "Secp256r1": (32, SECP256R1, 1 << 14, SECP256R1 - 3,
                  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b),
    "Bn254": (32, BN254, 1 << 14, 0, 3),
    "Bls12381": (48, BLS12381, 1 << 15, 0, 4),
}
# The curves with a decompression chip.
COMPRESSED = ["Secp256k1", "Bls12381", "Secp256r1"]


def double(text, curve):
    n, p, offset, a, _ = CURVES[curve]
    name = f"{curve}DoubleAssign"
    chip = Chip(text, name, f"{curve}Double", n, p, offset, 2 * n - 2)
    words = n // 4
    chip.words("px", "in_mem_read", range(words))
    chip.words("py", "in_mem_read", range(words, 2 * words))
    chip.words("outx", "out_mem_write", range(words))
    chip.words("outy", "out_mem_write", range(words, 2 * words))
    for constant, number in (("one", 1), ("two", 2), ("three", 3), ("a", a)):
        chip.constant(constant, number)
    chip.layout(7 + 13 * 2 * words, [
        ("de", "op"), ("nu", "op"), ("sl", "op"), ("sq", "op"), ("tq", "op"), ("ss", "op"),
        ("xx", "op"), ("x3", "op"), ("dx", "op"), ("y3", "op"), ("st", "op"), ("rx", "lt"),
        ("ry", "lt"), ("iv", "op")])
    chip.pointer("p_ptr", 3, 4, 2 * n)
    steps = [("sq", [("px", "px")], [], "sq"), ("tq", [("sq", "three")], [], "tq"),
             ("nu", [], ["a", "tq"], "nu"), ("de", [("two", "py")], [], "de"),
             ("iv", [("iv", "de")], [], "one"), ("sl", [("sl", "de")], [], "nu"),
             ("ss", [("sl", "sl")], [], "ss"), ("xx", [], ["px", "px"], "xx"),
             ("x3", [], ["x3", "xx"], "ss"), ("dx", [], ["dx", "x3"], "px"),
             ("st", [("sl", "dx")], [], "st"), ("y3", [], ["y3", "py"], "st")]
    return finish(chip, curve, steps, "double_formula", {"x": "px", "y": "py"},
                  {"one": 1, "two": 2, "three": 3, "a": a}, (0, 0))


def add(text, curve):
    n, p, offset, *_ = CURVES[curve]
    name = f"{curve}AddAssign"
    chip = Chip(text, name, f"{curve}Add", n, p, offset, 2 * n - 2)
    words = n // 4
    for i, point in enumerate("qp"):
        for j, axis in enumerate("xy"):
            start = (2 * i + j) * words
            chip.words(point + axis, "in_mem_read", range(start, start + words))
    chip.words("outx", "out_mem_write", range(2 * words, 3 * words))
    chip.words("outy", "out_mem_write", range(3 * words, 4 * words))
    chip.constant("one", 1)
    chip.layout(11 + 22 * 2 * words, [
        ("de", "op"), ("nu", "op"), ("sl", "op"), ("ss", "op"), ("xx", "op"), ("x3", "op"),
        ("dx", "op"), ("y3", "op"), ("st", "op"), ("rx", "lt"), ("ry", "lt"), ("iv", "op")])
    chip.pointer("p_ptr", 3, 5, 2 * n)
    chip.pointer("q_ptr", 4, 8, 2 * n)
    steps = [("nu", [], ["nu", "py"], "qy"), ("de", [], ["de", "px"], "qx"),
             ("iv", [("iv", "de")], [], "one"), ("sl", [("sl", "de")], [], "nu"),
             ("ss", [("sl", "sl")], [], "ss"), ("xx", [], ["px", "qx"], "xx"),
             ("x3", [], ["x3", "xx"], "ss"), ("dx", [], ["dx", "x3"], "px"),
             ("st", [("sl", "dx")], [], "st"), ("y3", [], ["y3", "py"], "st")]
    return finish(chip, curve, steps, "add_formula",
                  {"x₁": "px", "y₁": "py", "x₂": "qx", "y₂": "qy"}, {"one": 1}, (2 * words, 0))


def rewrites(chip, steps, constants):
    """The operations of a row modulo `p`, with the constant operands evaluated."""
    p, lines = chip.modulus, []
    for name, number in constants.items():
        limbs = chip.operands[name][1]
        lines.append(f"have {name}_val := residue_num (ρ := w.row) (p := {p}) (ks := {limbs}) "
                     f"(k := {number}) (by decide +kernel)")
    for gadget, prods, sums, result in steps:
        rule = {(1, 0): "mul_row", (0, 2): "add_row", (1, 1): "mul_add_row",
                (2, 0): "inner_row"}[len(prods), len(sums)]
        lines.append(f"have h_{gadget} := {rule} ({gadget}_step w hw) (modulus_val _)")
        operands = {x for pair in prods for x in pair} | set(sums) | {result}
        for name in constants:
            if name in operands:
                lines.append(f"rw [show residue {p} w.row {name} = _ from {name}_val] "
                             f"at h_{gadget}")
    return lines


def finish(chip, curve, steps, formula, arguments, constants, starts):
    """Check every step and apply the curve formula to the residues. `arguments` names the
    operand of every integer of the formula. The points begin at the words `starts`."""
    n, p, _, a, b = CURVES[curve]
    words = n // 4
    for gadget, prods, sums, result in steps:
        chip.operation(f"{gadget}_step", gadget, prods, sums, result)
    for gadget, out, axis in (("rx", "x3", "outx"), ("ry", "y3", "outy")):
        chip.less(f"{out}_range", gadget, out)
        chip.copies(f"{out}_written", out, axis)
    lines = rewrites(chip, steps, constants)
    args = f"(a := {a}) (b := {b}) " + " ".join(
        f"({name} := {operand}.val w.row)" for name, operand in arguments.items())
    module = chip.chip
    reads, writes = f"({module}_reads w)", f"({module}_writes w)"
    px, qx = starts
    extra = "" if formula == "double_formula" else \
        f"((num {words} {px} {reads} : ℤ) : ZMod {p}) ≠\n      (num {words} {qx} {reads} : ℤ) ∧ "
    tail = [
        f"theorem points (w : W) (hw : constraints w) [Fact (Nat.Prime {p})] :",
        f"    {extra}AddsPoints (curve {p} {a} {b})",
        f"      (num {words} {px} {reads}) (num {words} {px + words} {reads})",
        f"      (num {words} {qx} {reads}) (num {words} {qx + words} {reads})",
        f"      (num {words} {px} {writes}) (num {words} {px + words} {writes}) := by",
        *(f"  {line}" for line in lines),
        f"  have key := {formula} {args}",
        "    (x₃ := x3.val w.row) (y₃ := y3.val w.row) " +
        " ".join(f"h_{gadget}" for gadget, *_ in steps),
        "    (val_nonneg _ _) ((x3_range w hw).trans_eq (modulus_val _))",
        "    (val_nonneg _ _) ((y3_range w hw).trans_eq (modulus_val _))",
        "  rw [x3_written w hw, y3_written w hw] at key",
        "  exact key", ""]
    return chip, tail


ED_D = 37095705934669439343138083508754565189542113879843219016388785533085940283555
SQRT_MINUS_ONE = pow(2, (ED25519 - 1) // 4, ED25519)


def ed_add(text):
    chip = Chip(text, "EdAddAssign", "EdAdd", 32, ED25519, 1 << 14, 62)
    p = ED25519
    for i, name in enumerate(("x2", "y2", "x1", "y1")):
        chip.words(name, "in_mem_read", range(8 * i, 8 * i + 8))
    chip.words("outx", "out_mem_write", range(16, 24))
    chip.words("outy", "out_mem_write", range(24, 32))
    chip.constant("d", ED_D)
    chip.layout(363, [("xn", "op"), ("yn", "op"), ("a", "op"), ("b", "op"), ("f", "op"),
                      ("e", "op"), ("x3", "op"), ("y3", "op"), ("rx", "lt"), ("ry", "lt")])
    chip.pointer("p_ptr", 3, 5, 64)
    chip.pointer("q_ptr", 4, 8, 64)
    steps = [("xn", [("x1", "y2"), ("x2", "y1")], [], "xn"),
             ("yn", [("y1", "y2"), ("x1", "x2")], [], "yn"), ("a", [("x1", "y1")], [], "a"),
             ("b", [("x2", "y2")], [], "b"), ("f", [("a", "b")], [], "f"),
             ("e", [("f", "d")], [], "e"), ("x3", [("e", "x3")], ["x3"], "xn"),
             ("y3", [("e", "y3")], ["yn"], "y3")]
    for gadget, prods, sums, result in steps:
        chip.operation(f"{gadget}_step", gadget, prods, sums, result)
    for gadget, out, axis in (("rx", "x3", "outx"), ("ry", "y3", "outy")):
        chip.less(f"{out}_range", gadget, out)
        chip.copies(f"{out}_written", out, axis)
    reads, writes = "(EdAddAssign_reads w)", "(EdAddAssign_writes w)"
    return chip, [
        f"theorem points (w : W) (hw : constraints w) [Fact (Nat.Prime {p})]",
        f"    (hd : ¬IsSquare (({ED_D} : ℕ) : ZMod {p})) {{i : ZMod {p}}} (hi : i * i = -1) :",
        f"    AddsEdwards {p} {ED_D}",
        f"      (num 8 16 {reads}) (num 8 24 {reads}) (num 8 0 {reads}) (num 8 8 {reads})",
        f"      (num 8 16 {writes}) (num 8 24 {writes}) := by",
        *(f"  {line}" for line in rewrites(chip, steps, {"d": ED_D})),
        "  have key := edwards_formula hd hi (x₁ := x1.val w.row) (y₁ := y1.val w.row)",
        "    (x₂ := x2.val w.row) (y₂ := y2.val w.row) (x₃ := x3.val w.row) (y₃ := y3.val w.row)",
        "    " + " ".join(f"h_{gadget}" for gadget, *_ in steps),
        "    (val_nonneg _ _) ((x3_range w hw).trans_eq (modulus_val _))",
        "    (val_nonneg _ _) ((y3_range w hw).trans_eq (modulus_val _))",
        "  rw [x3_written w hw, y3_written w hw] at key",
        "  exact key", ""]


def parity_root(chip, root, negative, out, sign, lsb, cases):
    """The theorem that the sign bit selects the written root by its parity."""
    p = chip.modulus
    lines = [
        f"theorem selected (w : W) (hw : constraints w) [Fact (Nat.Prime {p})] :",
        f"    EvenOdd {p} (w.row {sign}).val ({out}.val w.row) ∧",
        f"      (({out}.val w.row : ℤ) : ZMod {p}) * ({out}.val w.row : ℤ) =",
        f"        ({root}.val w.row : ℤ) * ({root}.val w.row : ℤ) := by",
        f"  have zero_val := residue_num (ρ := w.row) (p := {p}) (ks := [0]) (k := 0) "
        "(by decide +kernel)",
        "  have neg := add_row (negated_step w hw) (modulus_val _)",
        f"  rw [show residue {p} w.row zero = _ from zero_val, Nat.cast_zero] at neg",
        f"  have y1 := (root_range w hw).trans_eq (modulus_val _)",
        f"  have n1 := (negated_range w hw).trans_eq (modulus_val _)",
        f"  have par := root_parity w hw",
        "  have v0 : (((0 : ℕ) : F)).val = 0 := by decide",
        "  have v1 : (((1 : ℕ) : F)).val = 1 := by decide"]
    for s, l in cases:
        lines.append(f"  have case{s}{l} : w.row {sign} = (({s} : ℕ) : F) → "
                     f"w.row {lsb} = (({l} : ℕ) : F) → _ := fun h0 h1 =>")
        lines.append(f"    even_odd (p := {p}) (y := {root}.val w.row) (n := {negative}.val w.row)")
        lines.append(f"      (out := {out}.val w.row) (s := {s}) (l := {l}) (by decide) "
                     "(val_nonneg _ _) y1")
        lines.append(f"      (val_nonneg _ _) n1 neg (by rw [par, h1, v{l}]) (by decide)")
        chosen = root if s == l else negative
        lines.append(f"      (by rw [← written{s}{l} w hw h0 h1]; rfl)")
    lines.append("  rcases sign_bit w hw with h0 | h0")
    for s in (0, 1):
        own = [l for a, l in cases if a == s]
        if len(own) == 1:
            lines.append(f"  · have h1 := lsb_zero w hw")
            lines.append(f"    rw [show (w.row {sign}).val = {s} by rw [h0, v{s}]]")
            lines.append(f"    exact case{s}{own[0]} h0 h1")
        else:
            lines.append(f"  · rw [show (w.row {sign}).val = {s} by rw [h0, v{s}]]")
            lines.append("    rcases lsb_bit w hw with h1 | h1")
            lines += [f"    · exact case{s}{l} h0 h1" for l in own]
    return lines + [""]


def ed_decompress(text):
    chip = Chip(text, "EdDecompress", "EdDecompress", 32, ED25519, 1 << 14, 62)
    p = ED25519
    chip.words("y", "in_mem_read", range(8, 16))
    chip.words("out", "out_mem_write", range(8))
    chip.operand("one", ("num", [1]))
    chip.operand("zero", ("num", [0]))
    chip.constant("d", ED_D)
    chip.layout(184, [("negated_range", "lt"), ("y_range", "lt"), ("yy", "op"), ("u", "op"),
                      ("dyy", "op"), ("v", "op"), ("r", "op"), ("root", "sqrt"),
                      ("negated", "op")])
    lsb = chip.gadgets["root"]["bit"]
    chip.pointer("ptr", 3, 4, 64)
    chip.bit("sign_bit", 7)
    chip.value("lsb_zero", lsb, 0)
    steps = [("yy", [("y", "y")], [], "yy"), ("u", [], ["u", "one"], "yy"),
             ("dyy", [("d", "yy")], [], "dyy"), ("v", [], ["one", "dyy"], "v"),
             ("r", [("r", "v")], [], "u"), ("root", [("root", "root")], [], "r")]
    for gadget, prods, sums, result in [*steps, ("negated", [], ["negated", "root"], "zero")]:
        chip.operation(f"{gadget}_step", gadget, prods, sums, result)
    chip.less("y_range", "y_range", "y")
    chip.less("root_range", "root", "root")
    chip.less("negated_range", "negated_range", "negated")
    chip.parity("root_parity", "root", lsb)
    cases = [(0, 0), (1, 0)]
    written(chip, 7, lsb, cases)
    reads, writes = "(EdDecompress_reads w)", "(EdDecompress_writes w)"
    return chip, parity_root(chip, "root", "negated", "out", 7, lsb, cases) + [
        f"theorem point (w : W) (hw : constraints w) [Fact (Nat.Prime {p})] :",
        f"    num 8 8 {reads} < ({p} : ℕ) ∧",
        f"    EvenOdd {p} (w.row 7).val (num 8 0 {writes}) ∧",
        f"    -((num 8 0 {writes} : ℤ) : ZMod {p}) ^ 2 + (num 8 8 {reads} : ℤ) ^ 2 =",
        f"      1 + (({ED_D} : ℕ) : ZMod {p}) * (num 8 0 {writes} : ℤ) ^ 2 * "
        f"(num 8 8 {reads} : ℤ) ^ 2 := by",
        *(f"  {line}" for line in rewrites(chip, steps, {"one": 1, "d": ED_D})),
        "  obtain ⟨sign, square⟩ := selected w hw",
        "  exact ⟨(y_range w hw).trans_eq (modulus_val _), sign,",
        "    ed_decompress_formula (x := out.val w.row) (y := y.val w.row) h_yy h_u h_dyy h_v h_r",
        "      (square.trans h_root)⟩", ""]


def written(chip, sign, lsb, cases):
    """In each case of the sign and the parity the row writes the root or its negative."""
    original = chip.relation, chip.rows
    for s, l in cases:
        chip.relation, chip.rows = original
        chip.fixed({sign: s, lsb: l})
        chip.copies(f"written{s}{l}", "root" if s == l else "negated", "out",
                    f" (h0 : w.row {sign} = (({s} : ℕ) : F)) (h1 : w.row {lsb} = (({l} : ℕ) : F))",
                    "((sat w hw).fixed h0).fixed h1")
    chip.relation, chip.rows = original


def decompress(text, curve):
    n, p, offset, a, b = CURVES[curve]
    words = n // 4
    name = f"{curve}Decompress"
    chip = Chip(text, name, name, n, p, offset, 2 * n - 2)
    chip.words("x", "in_mem_read", range(words))
    chip.words("out", "out_mem_write", range(words, 2 * words))
    for constant, number in (("one", 1), ("a", a), ("b", b)):
        chip.constant(constant, number)
    chip.operand("zero", ("num", [0]))
    chip.layout(8 + 22 * words, [
        ("x_range", "lt"), ("negated_range", "lt"), ("x2", "op"), ("x3", "op"), ("l", "op"),
        ("r", "op"), ("root", "sqrt"), ("negated", "op"),
        *([("compared", "lt"), ("is_root", "flag"), ("root_less", "flag"),
           ("negated_less", "flag")] if curve == "Bls12381" else [])])
    lsb = chip.gadgets["root"]["bit"]
    chip.pointer("ptr", 3, 4, 2 * n)
    chip.bit("sign_bit", 7)
    steps = [("x2", [("x", "x")], [], "x2"), ("x3", [("x2", "x")], [], "x3"),
             ("l", [("a", "x"), ("b", "one")], [], "l"), ("r", [], ["x3", "l"], "r"),
             ("root", [("root", "root")], [], "r")]
    for gadget, prods, sums, result in [*steps, ("negated", [], ["negated", "root"], "zero")]:
        chip.operation(f"{gadget}_step", gadget, prods, sums, result)
    chip.less("x_range", "x_range", "x")
    chip.less("root_range", "root", "root")
    chip.less("negated_range", "negated_range", "negated")
    if curve == "Bls12381":
        rule, selected = "LowHigh", half_root(chip)
    else:
        chip.bit("lsb_bit", lsb)
        chip.parity("root_parity", "root", lsb)
        cases = [(0, 0), (0, 1), (1, 0), (1, 1)]
        written(chip, 7, lsb, cases)
        rule = "EvenOdd"
        selected = parity_root(chip, "root", "negated", "out", 7, lsb, cases)
    reads, writes = f"({name}_reads w)", f"({name}_writes w)"
    return chip, selected + [
        f"theorem point (w : W) (hw : constraints w) [Fact (Nat.Prime {p})] :",
        f"    num {words} 0 {reads} < ({p} : ℕ) ∧",
        f"    {rule} {p} (w.row 7).val (num {words} {words} {writes}) ∧",
        f"    (curve {p} {a} {b}).Equation ((num {words} 0 {reads} : ℤ) : ZMod {p})",
        f"      ((num {words} {words} {writes} : ℤ) : ZMod {p}) := by",
        *(f"  {line}" for line in rewrites(chip, steps, {"one": 1, "a": a, "b": b})),
        "  obtain ⟨sign, square⟩ := selected w hw",
        "  exact ⟨(x_range w hw).trans_eq (modulus_val _), sign,",
        "    decompress_formula (x := x.val w.row) (y := out.val w.row) h_x2 h_x3 h_l h_r",
        "      (square.trans h_root)⟩", ""]


def half_root(chip):
    """The lexicographic rule: the sign selects the larger or the smaller of the two roots."""
    p = chip.modulus
    flag, less, more = (chip.gadgets[g]["bit"] for g in ("is_root", "root_less", "negated_less"))
    chip.bit("less_bit", less)
    original = chip.relation, chip.rows
    lines = [
        f"theorem selected (w : W) (hw : constraints w) [Fact (Nat.Prime {p})] :",
        f"    LowHigh {p} (w.row 7).val (out.val w.row) ∧",
        f"      ((out.val w.row : ℤ) : ZMod {p}) * (out.val w.row : ℤ) =",
        "        (root.val w.row : ℤ) * (root.val w.row : ℤ) := by",
        f"  have zero_val := residue_num (ρ := w.row) (p := {p}) (ks := [0]) (k := 0) "
        "(by decide +kernel)",
        "  have neg := add_row (negated_step w hw) (modulus_val _)",
        f"  rw [show residue {p} w.row zero = _ from zero_val, Nat.cast_zero] at neg",
        "  have y1 := (root_range w hw).trans_eq (modulus_val _)",
        "  have n1 := (negated_range w hw).trans_eq (modulus_val _)",
        "  have v0 : (((0 : ℕ) : F)).val = 0 := by decide",
        "  have v1 : (((1 : ℕ) : F)).val = 1 := by decide"]
    for s in (0, 1):
        lines.append(f"  {'rcases sign_bit w hw with h0 | h0' if not s else ''}".rstrip())
        lines.append(f"  · rw [show (w.row 7).val = {s} by rw [h0, v{s}]]")
        lines.append("    rcases less_bit w hw with h1 | h1")
        for l in (0, 1):
            chosen = l if not s else 1 - l
            given = f" (h0 : w.row 7 = (({s} : ℕ) : F)) (h1 : w.row {less} = (({l} : ℕ) : F))"
            chip.relation, chip.rows = original
            chip.fixed({7: s, less: l})
            sat = "((sat w hw).fixed h0).fixed h1"
            chip.value(f"more{s}{l}", more, 1 - l, given, sat)
            chip.fixed({7: s, less: l, more: 1 - l})
            chip.rows = f"(fixed {more} {1 - l} (fixed {less} {l} (fixed 7 {s} rows)))"
            sat = f"({sat}).fixed (more{s}{l} w hw h0 h1)"
            chip.value(f"flag{s}{l}", flag, chosen, given, sat)
            pair = ("root", "negated") if l else ("negated", "root")
            chip.less(f"order{s}{l}", "compared", *pair, given, sat)
            chip.fixed({7: s, less: l, more: 1 - l, flag: chosen})
            chip.rows = f"(fixed {flag} {chosen} (fixed {more} {1 - l} (fixed {less} {l} " \
                        f"(fixed 7 {s} rows))))"
            sat = f"({sat}).fixed (flag{s}{l} w hw h0 h1)"
            chip.copies(f"written{s}{l}", "root" if chosen else "negated", "out", given, sat)
            side = "inl" if chosen else "inr"
            lines.append(f"    · exact low_high (p := {p}) (y := root.val w.row) "
                         f"(n := negated.val w.row) (s := {s})")
            lines.append("        (val_nonneg _ _) y1 (val_nonneg _ _) n1 neg")
            lines.append(f"        (Or.{side} ⟨(written{s}{l} w hw h0 h1).symm, "
                         f"order{s}{l} w hw h0 h1⟩)")
    chip.relation, chip.rows = original
    return [line for line in lines if line.strip()] + [""]


def modules(sources):
    """The row module of every chip by its name."""
    base = "Projects.Ziren.ZkmCoreMachine.Precompile"
    out = {}

    def write(name, built, messages):
        chip, tail = built if isinstance(built, tuple) else (built, [])
        out[name] = chip.render(messages, tail, [f"{base}.CurveRow", f"{base}.CurveFormula"])

    write("Uint256Row", uint256_mulmod(sources["Uint256MulMod"]), "UintMessages")
    write("Uint2048Row", u256x2048_mul(sources["U256XU2048Mul"]), "UintMessages")
    write("EdAddRow", ed_add(sources["EdAddAssign"]), "EdwardsMessages")
    write("EdDecompressRow", ed_decompress(sources["EdDecompress"]), "EdwardsMessages")
    for curve in CURVES:
        write(f"{curve}DoubleRow", double(sources[f"{curve}DoubleAssign"], curve),
              "WeierstrassMessages")
        write(f"{curve}AddRow", add(sources[f"{curve}AddAssign"], curve), "WeierstrassMessages")
    for curve in COMPRESSED:
        write(f"{curve}DecompressRow", decompress(sources[f"{curve}Decompress"], curve),
              "WeierstrassMessages")
    return out
