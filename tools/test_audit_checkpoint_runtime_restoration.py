"""Regression tests for checking archived runtime copies against the retained payload."""
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from audit_checkpoints import retired_runtime_files


class RuntimeRestorationTests(unittest.TestCase):
    def test_maps_retired_files_and_checks_retained_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            canonical = "research/checkpoints/first-hit/runtime"
            former = "research/checkpoints/first-hit/earlier/runtime"
            raw = b"original receipt"
            name = "export_receipt.json"
            expected = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            path = root / canonical / name
            path.parent.mkdir(parents=True)
            path.write_bytes(raw)
            record = root / "docs/history/automata/first-hit-runtime/runtime-restoration.json"
            record.parent.mkdir(parents=True)
            record.write_text(json.dumps({
                "schema_version": 1, "archive_commit": "a" * 40,
                "canonical_directory": canonical, "directory_git_tree": "b" * 40,
                "files": {name: expected}, "former_directories": [former],
            }))
            old = root / former / name
            self.assertEqual(retired_runtime_files(root), {old: path})
            old.parent.mkdir(parents=True)
            old.write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "Retired runtime copy"):
                retired_runtime_files(root)
            old.unlink()
            path.write_bytes(b"changed receipt")
            with self.assertRaisesRegex(ValueError, "identity differs"):
                retired_runtime_files(root)
