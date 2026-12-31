"""Regressions for exact historical text-format classification."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
import audit_retained_nonjson_text as audit

REPOSITORY = Path(__file__).resolve().parents[1]

class RetainedTextTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        for name in audit.BINDINGS:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPOSITORY / name, target)
            target.chmod(0o644)

    def test_four_original_texts_are_verified_without_json_or_execution_claim(self):
        formats = []
        for name in audit.BINDINGS:
            row = audit.inspect(name, root=self.root)
            self.assertEqual(row["status"], "verified-retained-nonjson-text")
            self.assertFalse(row["parsed_as_json"])
            self.assertFalse(row["content_executed"])
            self.assertFalse(row["compiler_acceptance_claimed"])
            formats.append(row["format"])
        self.assertEqual(sorted(formats), ["javascript", "markdown", "markdown", "markdown"])

    def test_missing_original_is_an_error(self):
        for name in audit.BINDINGS:
            with self.subTest(name=name):
                path = self.root / name
                raw = path.read_bytes()
                path.unlink()
                with self.assertRaises(OSError):
                    audit.inspect(name, root=self.root)
                path.write_bytes(raw)

    def test_same_length_changed_text_is_an_error(self):
        for name in audit.BINDINGS:
            with self.subTest(name=name):
                path = self.root / name
                raw = path.read_bytes()
                path.write_bytes(b"!" + raw[1:])
                with self.assertRaises(ValueError):
                    audit.inspect(name, root=self.root)
                path.write_bytes(raw)

    def test_symlink_to_exact_original_is_rejected(self):
        name = next(iter(audit.BINDINGS))
        path = self.root / name
        path.unlink()
        path.symlink_to(REPOSITORY / name)
        with self.assertRaises(ValueError):
            audit.inspect(name, root=self.root)

    def test_executable_member_is_rejected(self):
        name = next(iter(audit.BINDINGS))
        (self.root / name).chmod(0o755)
        with self.assertRaises(ValueError):
            audit.inspect(name, root=self.root)

    def test_other_bad_json_stays_with_the_ordinary_parser(self):
        for name in ("research/checkpoints/other/HANDOFF.json",
                     "research/checkpoints/other/bindingHelper.json",
                     "research/checkpoints/other/receipt.json"):
            self.assertIsNone(audit.inspect(name, root=self.root))
        with self.assertRaises(json.JSONDecodeError):
            json.loads("# arbitrary unreviewed Markdown")
        with self.assertRaises(json.JSONDecodeError):
            json.loads("function arbitrary() {}")

if __name__ == "__main__":
    unittest.main()
