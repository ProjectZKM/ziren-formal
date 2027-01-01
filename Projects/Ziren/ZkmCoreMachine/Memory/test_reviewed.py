"""Exercise the digest check of the reviewed Memory tuple lines on edited sources."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check import REVIEWED, reviewed
from hashlib import sha256


def tree(root, edit=None):
    """A source tree whose reviewed ranges hash to the digests of the returned table."""
    table = {}
    for index, (name, first, last) in enumerate(REVIEWED):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = path.read_text().splitlines() if path.exists() else []
        lines += [""] * (last - len(lines))
        body = [f"tuple {index} line {i}" for i in range(first, last + 1)]
        lines[first - 1:last] = body
        path.write_text("\n".join(lines) + "\n")
        table[(name, first, last)] = sha256("\n".join(body).encode()).hexdigest()
    if edit:
        edit(root)
    return table


def replace(root, name, number, text):
    path = root / name
    lines = path.read_text().splitlines()
    lines[number - 1] = text
    path.write_text("\n".join(lines) + "\n")


class Reviewed(unittest.TestCase):
    def test_equal(self):
        with TemporaryDirectory() as tmp:
            reviewed(Path(tmp), tree(Path(tmp)))

    def test_outside(self):
        name, first, last = next(iter(REVIEWED))
        with TemporaryDirectory() as tmp:
            table = tree(Path(tmp), lambda root: replace(root, name, first - 1, "edited"))
            reviewed(Path(tmp), table)

    def test_edited(self):
        for name, first, last in REVIEWED:
            for number in (first, last):
                with TemporaryDirectory() as tmp:
                    table = tree(Path(tmp),
                                 lambda root: replace(root, name, number, "once(clk)"))
                    with self.assertRaises(SystemExit):
                        reviewed(Path(tmp), table)

    def test_shifted(self):
        name, first, last = next(iter(REVIEWED))
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            table = tree(root)
            path = root / name
            path.write_text("inserted\n" + path.read_text())
            with self.assertRaises(SystemExit):
                reviewed(root, table)


if __name__ == "__main__":
    unittest.main()
