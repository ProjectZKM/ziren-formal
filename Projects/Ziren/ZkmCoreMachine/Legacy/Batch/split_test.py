"""Mutation checks on the actual split KeccakSpongeControl declarations."""
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from split_interface import verify

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from archive import require
from vm import zirendet


def mutate(text, before, after):
    if before not in text:
        raise ValueError(f"Missing mutation site {before}")
    return text.replace(before, after, 1)


def check(root, pins):
    chip = "KeccakSpongeControl"
    name = f"ZirenDet.Chips.{chip}.{chip}.deterministic"
    folder = root / "direct" / chip / chip
    source = folder / "Current.lean"
    parts = folder / "split/Replay"
    verify(pins, source, parts, name)
    header = (parts / "P.lean").read_text()
    [proof] = [s for p in parts.glob("C*.lean")
               if re.search(r"^theorem deterministic$", s := p.read_text(), re.M)]
    with TemporaryDirectory(dir=root) as tmp:
        path = Path(tmp)

        def run(p, t, expected=None):
            (path / "P.lean").write_text(p)
            (path / "C1.lean").write_text(t)
            try:
                verify(pins, source, path, name)
            except ValueError as err:
                if expected is None or not str(err).startswith(expected):
                    raise
            else:
                if expected is not None:
                    raise AssertionError(f"Expected {expected}")

        run(header, proof)
        for old, new in [
            ("def constraints_0", "def constraints_999"),
            ("def outputs", "def changed"),
            ("def inputs", "def changed"),
            ("opaque rel", "opaque missing"),
            ("def output_origins", "def missing_origins"),
            ("structure W", "structure V"),
        ]:
            run(mutate(header, old, new), proof, "Split AIR, ports or helpers changed")
        statement = "Split declaration changed or ambiguous"
        for old, new in [
            ("(h_byte_xor :", "(h : False) (h_byte_xor :"),
            ("outputs w = outputs w'", "outputs w = outputs w"),
        ]:
            run(header, mutate(proof, old, new), statement)
        run(header, proof.replace(chip, "OtherChip"), statement)
        run(header, "axiom unrelated : False\n" + proof, "Unexpected axiom")
        run(header, proof + proof, statement)
        run(header, "", statement)
    print("PASS split interface and 12 rejected changes to AIR, ports, helpers and statements")


if __name__ == "__main__":
    run_dir = Path(sys.argv[1])
    scanner = zirendet() / "check"
    sys.path.insert(0, str(scanner))
    import pin_statements
    require(Path(pin_statements.__file__).resolve() == scanner / "pin_statements.py",
            "Unexpected Picus statement scanner")

    check(run_dir, pin_statements)
