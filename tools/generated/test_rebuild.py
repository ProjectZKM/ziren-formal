"""Offline controls for the isolated producer runner. No external toolchains required."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from rebuild import digest, packages, rebuild


class RebuildTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.output = "Projects/Metis/ERC20/Generated.lean"
        self.target = self.root/self.output
        self.target.parent.mkdir(parents=True)
        self.target.write_text("MODEL")
        self.src = self.root/"model.txt"
        self.src.write_text("model")
        self.driver = self.root/"Composition/Metis/ERC20/verify.py"
        self.driver.parent.mkdir(parents=True)
        self.script = f"""
from pathlib import Path
import sys
assert sys.argv[1:] == ["--write"]
src = Path('model.txt')
target = Path({self.output!r})
assert not target.exists()
target.write_text(src.read_text().upper())
"""
        self.driver.write_text(self.script)
        self.row = dict(producer="metis-erc20", path=self.output, automatic=True, sha256=digest(self.target),
                        inputs={"model.txt":digest(self.src)})
        self.manifest = dict(version=1, files=[self.row])

    def run_driver(self, **opts):
        return rebuild(self.root, self.manifest, **opts)

    def fails(self, key, item):
        result = self.run_driver()
        self.assertEqual(result["status"], "failed", result)
        self.assertIn(item, result[key], result)

    def test_clean_export_and_counts(self):
        out = self.root/".work/export"
        result = self.run_driver(out=out)
        self.assertEqual(result["status"], "passed", result)
        self.assertEqual(result["matched"], [self.output])
        self.assertEqual(result["automatic"], 1)
        self.assertEqual((out/self.output).read_text(), "MODEL")
        with self.assertRaises(FileExistsError):
            self.run_driver(out=out)
        with self.assertRaises(ValueError):
            self.run_driver(out=self.root/"Projects/export")

    def test_stored_missing_or_modified_never_repaired_in_place(self):
        self.target.unlink()
        self.fails("missing", self.output)
        self.assertFalse(self.target.exists())
        self.target.write_text("edited")
        self.fails("modified", self.output)
        self.assertEqual(self.target.read_text(), "edited")

    def test_omitted_sample_still_requires_reproduction(self):
        self.row["tracked"] = False
        self.target.unlink()
        self.assertEqual(self.run_driver()["status"], "passed")
        self.row["sha256"] = "0"*64
        self.fails("stale", self.output)

    def test_unexpected_stored_output(self):
        other = "Projects/Metis/ERC20/Generated/Extra.lean"
        (self.root/other).parent.mkdir()
        (self.root/other).touch()
        self.fails("extra", other)

    def test_unpinned_input_and_consistently_stale_snapshot(self):
        self.src.write_text("new")
        self.fails("changed_inputs", "model.txt")
        self.row["inputs"]["model.txt"] = digest(self.src)
        self.fails("stale", self.output)

    def test_mixed_models_remain_reviewed(self):
        self.row["automatic"] = False
        result = self.run_driver()
        self.assertEqual(result["status"], "passed")
        self.assertEqual((result["reviewed"], result["automatic"]), (1, 0))

    def test_producer_cannot_modify_handwritten_files(self):
        self.driver.write_text(self.script + "src.write_text('changed')\n")
        self.fails("protected", "model.txt")
        self.assertEqual(self.src.read_text(), "model")

    def test_reviewed_model_hashes_and_collisions(self):
        self.manifest["reviewed"] = [{"path":"model.txt", "sha256":"1"*64}]
        self.fails("protected", "model.txt")
        self.manifest["reviewed"][0]["path"] = self.output
        with self.assertRaisesRegex(ValueError, "overlaps"):
            self.run_driver()

    def test_omitted_and_extra_producer_outputs(self):
        self.driver.write_text(self.script + "target.unlink()\n")
        self.fails("missing_outputs", self.output)
        self.driver.write_text(self.script + "Path('undocumented.txt').touch()\n")
        self.fails("extra_outputs", "undocumented.txt")

    def test_failing_command_and_unsupported_producer(self):
        self.driver.write_text(self.script + "print('stdout context')\nraise SystemExit('stop')\n")
        result = self.run_driver()
        self.assertEqual(result["status"], "failed")
        self.assertIn("stop", result["errors"][0])
        self.assertIn("stdout context", result["errors"][0])
        self.row["producer"] = "future"
        self.fails("unsupported", "future")

    def test_shallow_package_cache_preserves_build_isolation(self):
        def git(*args):
            return subprocess.check_output(["git", "-C", self.root, *args], stderr=subprocess.PIPE,
                                           text=True).strip()

        source = self.root/"repo"
        source.mkdir()
        git("init", "-q", source)
        for body in ("first", "second"):
            (source/"toolchain.toml").write_text(body)
            git("-C", source, "add", "toolchain.toml")
            git("-C", source, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                "commit", "-q", "-m", "Fixture")
        shallow = self.root/"shallow"
        git("clone", "-q", "--depth=1", source.as_uri(), shallow)
        self.assertEqual(git("-C", shallow, "rev-parse", "--is-shallow-repository"), "true")
        pin = git("-C", shallow, "rev-parse", "HEAD")
        stage = self.root/"staged"
        stage.mkdir()
        (stage/"sources.json").write_text(json.dumps({"Plonky3/Plonky3-lean":{"rev":pin}}))
        lock = {"packages":[dict(name=name, rev=pin, url=source.as_uri()) for name in ("Plonky3Lean", "Dep")]}
        (stage/"lake-manifest.json").write_text(json.dumps(lock))
        path = Path(".lake/packages")
        (self.root/path).mkdir(parents=True)
        for dep in lock["packages"]:
            (self.root/path/dep["name"]).symlink_to(shallow, target_is_directory=True)
        cache = Path(".lake/build/cache.olean")
        (shallow/cache).parent.mkdir(parents=True)
        (shallow/cache).write_bytes(b"trusted dependency")
        packages(self.root, stage, build=True)
        self.assertEqual((stage/path/"Plonky3Lean/toolchain.toml").read_text(), "second")
        (stage/path/"Dep"/cache).write_bytes(b"locally rebuilt")
        self.assertEqual((shallow/cache).read_bytes(), b"trusted dependency")
        (shallow/"toolchain.toml").write_text("changed")
        with self.assertRaisesRegex(ValueError, "Git failed"):
            packages(self.root, stage, build=True)

    def test_reject_traversal_and_symlinks(self):
        self.row["path"] = "Projects/../Generated.lean"
        with self.assertRaises(ValueError):
            self.run_driver()
        self.row["path"] = self.output
        self.target.unlink()
        self.target.symlink_to(self.src)
        with self.assertRaises(ValueError):
            self.run_driver()


if __name__ == "__main__":
    unittest.main()
