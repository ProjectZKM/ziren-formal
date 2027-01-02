"""Write the proof modules of the two 256-bit shift chips.

Each module holds the certificates that the checker of ShiftCheck.lean accepts: for every equation
of the Rust `eval` on the named columns, the extracted equations that add up to it. The script is
not trusted: a row that the equations do not match has no certificate, and Lean checks the
modules."""
import re

from curves import HEADER
from rowcert import Poly, Relation, cert, certs, col, require

# The chip, the operation, the theorem of ShiftCheck.lean and the number in the syscall message.
ROWS = {
    "U256ShlRow": ("U256Shl", "is_plain", "shl"),
    "U256ShrRow": ("U256Shr", "is_plain", "shr"),
    "U256SarRow": ("U256Shr", "is_sar", "sar"),
}
CHIPS = ["U256Shl", "U256Shr"]
# The columns of `U256ShiftCols`, as in ShiftCheck.lean.
X, Y, SMALL, INVERSE, BYTE, BIT, LOW, HIGH, RESULT, MSB, FILL, FILL_LOW = (
    10, 82, 154, 155, 156, 188, 196, 228, 260, 292, 293, 294)


def total(terms):
    return sum(terms, Poly())


def row(text, name):
    """The module of one operation."""
    chip, operation, label = ROWS[name]
    module = f"{chip}_{operation}"
    relation = Relation(text, module)
    places = {line: place for place, line in relation.lines.items()}
    x = [X + 9 * (k // 4) + k % 4 for k in range(32)]
    y = [Y + 9 * (k // 4) + k % 4 for k in range(32)]
    right = label != "shl"
    shift = [8 - r if right else r for r in range(8)]

    def find(what, goal, *starts):
        """The certificate of an equation, which holds the columns of one of `starts`."""
        for start in ((), *starts):
            found = relation.derive(goal, start)
            if found is not None:
                return found
        raise SystemExit(f"No certificate for {what} of {module}")

    bit = lambda n: col(n) * (col(n) - 1)
    high = total(col(n) for n in y[1:])
    flags = [col(BIT + r) for r in range(8)]

    def left_byte(m):
        return col(LOW) if m == 0 else col(LOW + m) + col(HIGH + m - 1)

    def right_byte(m):
        if m < 31:
            return col(HIGH + m) + col(LOW + m + 1)
        return col(HIGH + 31) + col(FILL_LOW) if m == 31 else col(FILL) * 255

    def result(k):
        if right:
            moved = total(col(BYTE + j) * right_byte(j + k) for j in range(32))
            return col(RESULT + k) - moved - (1 - col(SMALL)) * (col(FILL) * 255)
        return col(RESULT + k) - total(col(BYTE + j) * left_byte(k - j) for j in range(k + 1))

    ranges = []
    for k in range(32):
        for r in range(8):
            line = f"((w.v{HIGH + k} * w.v{BIT + r})).val ≤ {2 ** shift[r] - 1}"
            require(line in places, f"No range of carry {k} of {module}")
            ranges.append("({}, {})".format(*places[line]))
    fields = {
        "small": cert(find("the amount flag", col(SMALL) - (1 - high * col(INVERSE)), (SMALL,))),
        "high": cert(find("the high bytes", high * col(SMALL), (SMALL, y[1]))),
        "byteSum": cert(find("the byte flags", total(col(BYTE + j) for j in range(32)) - col(SMALL),
                             (BYTE, SMALL))),
        "bitSum": cert(find("the bit flags", total(flags) - 1, (BIT, BIT + 1))),
        "amount": cert(find("the amount", col(y[0]) * col(SMALL) -
                            total(col(BYTE + j) * (8 * j) for j in range(32)) -
                            total(f * r for r, f in enumerate(flags)) * col(SMALL), (y[0], SMALL))),
        "byteBits": certs([find("a byte flag", bit(BYTE + j)) for j in range(32)]),
        "bitBits": certs([find("a bit flag", bit(BIT + r)) for r in range(8)]),
        "splits": certs([find(f"the split of byte {k}",
                              col(x[k]) * total(f * 2 ** shift[r] for r, f in enumerate(flags)) -
                              col(LOW + k) - col(HIGH + k) * 256, (x[k], LOW + k))
                         for k in range(32)]),
        "results": certs([find(f"byte {k} of the result", result(k), (RESULT + k,))
                          for k in range(32)]),
        "ranges": "[" + ", ".join(ranges) + "]",
    }
    marks = relation.marks(255)
    out = [HEADER.format(chip=chip, module=module, source=chip, label=name.removesuffix("Row"),
                         messages="ShiftMessages",
                         imports="import Projects.Ziren.ZkmCoreMachine.Precompile.ShiftCheck\n"),
           "theorem sat (w : W) (hw : constraints w) : Sat w.row rows := (rows_hold w hw).sat", "",
           f"theorem bytes (w : W) (hw : constraints w) : Marked w.row {marks} 255 :=",
           f"  (show marks 255 rows = {marks} by decide +kernel) ▸ marked (sat w hw) 255", "",
           "/-- The extracted equations of every equation that the checker derives. -/",
           "def certificate : ShiftCert where", *(f"  {key} := {value}" for key, value in
                                                  fields.items()), ""]
    if not right:
        out += ["theorem ok : leftOk rows " + str(marks) + " certificate = true := by decide +kernel"]
        arguments = "ok"
    else:
        fill = cert(find("the fill byte", col(FILL_LOW) - col(FILL) *
                         total(f * (256 - 2 ** (8 - r)) for r, f in enumerate(flags)), (FILL_LOW,)))
        out += [f"theorem ok : rightOk rows {marks} certificate {fill} = true := by decide +kernel"]
        arguments = "ok"
        if label == "shr":
            zero = cert(find("the fill of a logical shift", col(FILL)))
            out += ["", "theorem fill (w : W) (hw : constraints w) : w.row 293 = 0 :=",
                    f"  derive_sound (sat w hw) (e := .v 293) (c := {zero}) (by decide +kernel)"]
            arguments = "ok (fill w hw)"
        else:
            lows = [(int(found[1]), place) for line, place in places.items()
                    for found in [re.fullmatch(r"\(w\.v(\d+)\)\.val ≤ 127", line)] if found]
            require(len(lows) == 1, f"No sign of {module}")
            n, place = lows[0]
            checks = [find("the sign bit", bit(MSB)),
                      find("the sign", col(x[31]) - col(MSB) * 128 - col(n)),
                      find("the fill", col(FILL) - col(MSB))]
            out += ["", f"theorem sign : signOk rows {n} ({place[0]}, {place[1]}) " +
                    " ".join(map(cert, checks)) + " = true := by", "  decide +kernel"]
            arguments = "ok sign"
    value = {"shl": "{x} <<< {y}", "shr": "{x} >>> {y}", "sar": "({x}).sshiftRight {y}"}[label]
    out += ["", "/-- The written slot on the columns of the row. -/",
            "theorem shifted (w : W) (hw : constraints w) : Encodes256 (slotOf w.row 260 4)",
            f"    ({value.format(x='slot (slotOf w.row 10 9)', y='(slot (slotOf w.row 82 9)).toNat')}) :=",
            f"  {label}_sound (sat w hw) (bytes w hw) {arguments}", "",
            f"end ZirenDet.Bridge.Precompile.{name.removesuffix('Row')}", ""]
    return "\n".join(out)


def modules(sources):
    """The row module of every operation by its name."""
    return {name: row(sources[ROWS[name][0]], name) for name in ROWS}
