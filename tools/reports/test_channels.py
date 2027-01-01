import subprocess
import unittest
from unittest.mock import patch

import channels


class Channels(unittest.TestCase):
    def test_selection(self):
        bundle = {"repository": "a/main", "components": {"component": {"sources": {"a/source": "a"*40}}},
                  "projects": {"example": {"sources": {"component": {"a/source": "a"*40}}}}}
        self.assertEqual(channels.repositories(bundle), {"a/main", "a/source"})
        self.assertEqual(channels.repositories(bundle, "example"), {"a/source"})
        with self.assertRaises(ValueError):
            channels.repositories(bundle, "unknown")

    @patch("channels.subprocess.run")
    def test_offline_and_invalid(self, run):
        self.assertEqual(channels.inspect("a/b")[1:], ("Unknown", "Unknown"))
        self.assertEqual(channels.inspect("a/..", True)[1:], ("Unknown", "Unknown"))
        run.assert_not_called()

    @patch("channels.subprocess.run")
    def test_get_only(self, run):
        def reply(code, body):
            return subprocess.CompletedProcess([], code, stdout=body, stderr="redacted")
        run.side_effect = [reply(0, "false"), reply(1, ""), reply(0, "file")]
        row = channels.inspect("owner/repo", True)
        self.assertEqual(row, ("owner/repo", "Disabled", "https://github.com/owner/repo/blob/HEAD/.github/SECURITY.md"))
        for call in run.call_args_list:
            argv = call.args[0]
            self.assertEqual(argv[0:6], ["gh", "api", "--hostname", "github.com", "--method", "GET"])
            self.assertIn(argv[6], {"repos/owner/repo/"+p for p in ("private-vulnerability-reporting",
                         "contents/SECURITY.md", "contents/.github/SECURITY.md")})
            self.assertNotIn("redacted", str(row))

    @patch("channels.get")
    def test_no_inference_from_missing_data(self, get):
        get.return_value = None
        self.assertEqual(channels.inspect("a/b", True)[1:], ("Unknown", "Unknown"))
        get.side_effect = ["true", None, None, None]
        self.assertEqual(channels.inspect("a/b", True)[1:], ("Enabled", "Unknown"))


if __name__ == "__main__":
    unittest.main()
