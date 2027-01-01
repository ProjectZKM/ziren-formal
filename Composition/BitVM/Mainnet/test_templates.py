"""Offline checks on the reference templates and a historical query fixture."""
from hashlib import sha256
import json
from pathlib import Path
import unittest

from build import runtime

HERE = Path(__file__).resolve().parent


class Reference(unittest.TestCase):
    def test_local_inputs(self):
        data = (HERE / "templates.json").read_bytes()
        record = json.loads((HERE / "historical.json").read_bytes())
        self.assertEqual(record["templates"], sha256(data).hexdigest())
        source = json.loads(data)
        pins = json.loads((HERE.parents[2] / "sources.json").read_bytes())
        self.assertEqual(source["pin"], pins[source["repository"]])
        topics = sorted(t for c in source["contracts"].values() for t in c["topics"].values())
        self.assertEqual(len(set(topics)), 17)
        self.assertEqual(record["events"], {"topics": topics, "logs": []})

    def test_template_substitutions_are_local(self):
        record = dict(object="0x12345678", linkReferences={"a": {"b": [{"start": 1, "length": 1}]}},
                      immutableReferences={"42": [{"start": 2, "length": 1}]})
        original = runtime(record)
        self.assertEqual(runtime(dict(record, object="0x12abcd78")), original)
        self.assertNotEqual(runtime(dict(record, object="0x12abcd79")), original)
        with self.assertRaisesRegex(ValueError, "out-of-bounds"):
            runtime(dict(record, object="0x12"))


if __name__ == "__main__":
    unittest.main()
