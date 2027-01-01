"""Exercise the real sample renderer with small synthetic inputs and an isolated pin."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import check, sample_cache as cache
else:
    import check
    import sample_cache as cache


class SampleCache(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.work = self.root/".work"
        self.output = self.root/cache.OUTPUT
        self.output.parent.mkdir(parents=True)
        for name in cache.REQUIRED:
            path = self.root/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((check.ROOT/name).read_bytes())
        self.p3 = self.root/"package"
        self.p3.mkdir()
        (self.p3/"toolchain.toml").write_text('[extractor]\nrust_toolchain = "test-pin"\n')
        self.enterContext(patch.dict(os.environ, RUSTUP_TOOLCHAIN="test-pin"))
        self.versions = self.enterContext(patch.object(cache.subprocess, "check_output", return_value="tool v1"))
        self.enterContext(redirect_stdout(StringIO()))
        self.rows = "".join(f"-- ROWS {name}\n"+("0x"+"00000000"*width+"\n")*count
                            for name,(count,width) in check.SAMPLE_SHAPE.items())
        self.generate = Mock(return_value=self.rows)
        self.expected = check.render_sample(self.rows).encode()
        revision = json.loads((self.root/"sources.json").read_bytes())["Plonky3/Plonky3-lean"]["rev"]
        self.extractor = dict(revision=revision, rust_toolchain="test-pin",
                              sha256=cache.digest((self.p3/"toolchain.toml").read_bytes()))
        self.enterContext(patch.object(cache, "EXTRACTOR", self.extractor))
        self.enterContext(patch.object(cache, "SAMPLE_PIN", cache.digest(self.expected)))

    def restore(self, refresh=False):
        return cache.ensure(self.root, self.work, self.p3, self.generate, check.render_sample, refresh=refresh)

    def test_cold_hit_and_repair(self):
        self.assertFalse(self.restore())
        self.assertEqual(self.output.read_bytes(), self.expected)
        os.utime(self.output, (1000, 1000))
        mtime = self.output.stat().st_mtime_ns
        self.assertTrue(self.restore())
        self.assertEqual(self.output.stat().st_mtime_ns, mtime)
        self.output.unlink()
        self.assertTrue(self.restore())
        self.output.write_bytes(b"damaged")
        self.assertTrue(self.restore())
        self.assertEqual(self.output.read_bytes(), self.expected)
        self.generate.assert_called_once()
        mtime = self.output.stat().st_mtime_ns
        self.assertFalse(self.restore(refresh=True))
        self.assertEqual(mtime, self.output.stat().st_mtime_ns)
        record, = self.work.glob("hash-sample/*/receipt.json")
        meta = json.loads(record.read_bytes())["metadata"]
        source = json.loads((self.root/"sources.json").read_bytes())["ProjectZKM/Ziren"]
        self.assertEqual(meta["source"]["revision"], source["rev"])
        self.assertEqual(meta["source"]["archive"], source["archive_sha256"])
        self.assertEqual(meta["toolchain"]["rust"], "test-pin")

    def test_incomplete_and_tampered_cache(self):
        self.restore()
        path, = self.work.glob("hash-sample/*/receipt.json")
        payload = path.parent/"rows.txt"
        path.unlink()
        self.assertFalse(self.restore())
        path.write_text("incomplete")
        self.assertFalse(self.restore())
        payload.write_text("incomplete")
        self.assertFalse(self.restore())
        # Even a self-consistent replacement of both cache files cannot change the Lean pin.
        raw = self.rows.replace("0x00000000", "0x00000001").encode()
        payload.write_bytes(raw)
        path.write_bytes(cache.receipt(path.parent.name, json.loads(path.read_bytes())["metadata"], raw))
        self.assertFalse(self.restore())
        self.assertEqual(payload.read_text(), self.rows)
        self.assertEqual(self.output.read_bytes(), self.expected)

    def test_malformed_rows_with_matching_receipts(self):
        self.restore()
        path, = self.work.glob("hash-sample/*/receipt.json")
        metadata = json.loads(path.read_bytes())["metadata"]
        payload = path.parent/"rows.txt"
        expected = self.rows.encode()
        for raw in (b"\xff", b"-- ROWS ShaExtend", expected.replace(b"0x0000", b"0x", 1),
                    expected.rsplit(b"-- ROWS ", 1)[0], expected+expected, b"x"*(1024**2+1)):
            with self.subTest(prefix=raw[:20], size=len(raw)):
                payload.write_bytes(raw)
                path.write_bytes(cache.receipt(path.parent.name, metadata, raw))
                self.assertFalse(self.restore())
                self.assertEqual(payload.read_bytes(), expected)
        for error in (IndexError, KeyError):
            with patch.object(check, "render_sample", side_effect=[error(), self.expected.decode()]):
                self.assertFalse(self.restore())

    def test_unpinned_toolchain_or_sources(self):
        self.restore()
        config = self.p3/"toolchain.toml"
        config.write_text(config.read_text()+"\n")
        with self.assertRaisesRegex(ValueError, "toolchains"):
            self.restore()
        self.extractor.update(revision="f"*40, sha256=cache.digest(config.read_bytes()))
        with self.assertRaisesRegex(ValueError, "toolchains"):
            self.restore()

    def test_a_changed_input_runs_rust_again(self):
        self.restore()
        for name in ("sources.json", cache.MACHINE+"/Hash/extractor/sample.rs",
                     cache.MACHINE+"/Hash/check.py", "lean-toolchain"):
            with self.subTest(name=name):
                path = self.root/name
                path.write_bytes(path.read_bytes()+b"\n")
                self.assertFalse(self.restore())
                self.assertTrue(self.restore())
        self.versions.return_value = "tool v2"
        self.assertFalse(self.restore())
        self.assertTrue(self.restore())

    def test_changed_rows_need_a_new_pin(self):
        self.generate.return_value = self.rows.replace("0x00000000", "0x00000002")
        with self.assertRaisesRegex(ValueError, "differs from the pin"):
            self.restore()
        self.assertFalse(self.output.exists())
        (self.root/cache.MACHINE/"Hash/extractor/sample.rs").unlink()
        with self.assertRaisesRegex(ValueError, "Missing or unsafe"):
            self.restore()
        self.generate.assert_called_once()

    def test_failed_refresh_preserves_good_cache(self):
        self.restore()
        self.generate.return_value = self.rows.replace("0x00000000", "0x00000002")
        with self.assertRaisesRegex(ValueError, "differs"):
            self.restore(refresh=True)
        self.assertTrue(self.restore())
        self.assertEqual(self.output.read_bytes(), self.expected)
        self.generate.side_effect = RuntimeError("compiler unavailable")
        with self.assertRaisesRegex(RuntimeError, "compiler"):
            self.restore(refresh=True)
        self.assertTrue(self.restore())

    def test_unexpected_links(self):
        self.restore()
        victim = self.root/"unrelated"
        victim.write_text("untouched")
        self.output.unlink()
        self.output.symlink_to(victim)
        with self.assertRaisesRegex(ValueError, "destination"):
            self.restore()
        lock = self.work/"hash-sample/lock"
        lock.unlink()
        lock.symlink_to(victim)
        with self.assertRaises(OSError):
            self.restore()
        self.assertEqual(victim.read_text(), "untouched")

    def test_simultaneous_restore_has_one_writer(self):
        with ThreadPoolExecutor(max_workers=3) as pool:
            hits = list(pool.map(lambda _: self.restore(), range(3)))
        self.assertCountEqual(hits, [False, True, True])
        self.generate.assert_called_once()
        self.assertEqual(self.output.read_bytes(), self.expected)

    def test_regular_check_never_skips_rust(self):
        with patch.multiple(check, ROOT=self.root, WORK=self.work, P3=self.p3), \
             patch.object(check, "extract", return_value=self.rows) as extract:
            check.main(restore_sample=True)
            extract.assert_called_once_with(chips=False)
            check.main(restore_sample=True)
            self.assertEqual(extract.call_count, 1)
            self.output.unlink()
            check.main()
            self.assertEqual(self.output.read_bytes(), self.expected)
            extract.assert_called_with(chips=True)
            self.output.write_text("unexpected edit")
            with self.assertRaisesRegex(ValueError, "Stale extraction"):
                check.main()
            self.assertEqual(extract.call_count, 3)


if __name__ == "__main__":
    unittest.main()
