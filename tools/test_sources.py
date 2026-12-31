"""Exercise the shared archive cache without a network connection."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier
import unittest
from unittest.mock import patch

from sources import download


class DownloadTest(unittest.TestCase):
    def test_publish_verified_file(self):
        data = b"pinned archive"
        ready = Barrier(3, timeout=10)
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / "archive"
            original = Path.replace
            publications = []

            def receive(command, *, check):
                path = Path(command[command.index("-o") + 1])
                path.write_bytes(data[:3])
                self.assertFalse(target.exists())
                ready.wait()
                path.write_bytes(data)

            def publish(path, destination):
                self.assertEqual(path.read_bytes(), data)
                self.assertEqual(destination, target)
                publications.append(path)
                return original(path, destination)

            def fetch(_):
                download("fixture", target, sha256(data).hexdigest())
                self.assertEqual(target.read_bytes(), data)

            with patch("sources.subprocess.run", receive), patch.object(Path, "replace", publish):
                with ThreadPoolExecutor(3) as pool:
                    list(pool.map(fetch, range(3)))
            self.assertEqual(len(set(publications)), 3)
            self.assertEqual(list(Path(tmp).iterdir()), [target])

    def test_reject_incorrect_digest(self):
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / "archive"
            with patch("sources.subprocess.run") as run:
                run.side_effect = lambda cmd, **kw: Path(cmd[-2]).write_bytes(b"unverified")
                with self.assertRaisesRegex(SystemExit, "Digest mismatch"):
                    download("fixture", target, sha256(b"pinned").hexdigest())
            self.assertEqual(list(Path(tmp).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
