"""Regression tests for external-runtime inventory namespace handling."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import audit_external_runtime_manifest as audit

REPOSITORY = Path(__file__).resolve().parents[1]

class RuntimeArchiveManifestTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        for name in audit.PINS:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(REPOSITORY / name, target)
            target.chmod(0o644)
        self.value = json.loads((self.root / audit.NAME).read_bytes())

    def inspect(self, value=None):
        rows = []
        result = audit.inspect(audit.NAME, self.value if value is None else value,
                               rows, root=self.root)
        return result, rows

    def test_original_archive_inventory_is_metadata_without_member_checkout(self):
        result, rows = self.inspect()
        self.assertEqual(result["status"], "parsed-delegated")
        self.assertEqual((result["member_count"], result["regular_file_count"],
                          result["symlink_count"]), (4617, 4605, 12))
        self.assertFalse((self.root / audit.PREFIX / "runtime/LICENSE").exists())
        self.assertFalse(result["runtime_bytes_verified"])
        self.assertFalse(result["runtime_acquired"])
        self.assertFalse(result["compiler_acceptance_claimed"])
        self.assertEqual({row["declared_path"] for row in rows}, set(audit.PINS))
        self.assertTrue(all(row["status"] == "verified" for row in rows))

    def test_missing_retained_control_still_fails(self):
        for name in audit.PINS:
            with self.subTest(name=name):
                path = self.root / name
                raw = path.read_bytes()
                path.unlink()
                result, rows = self.inspect()
                self.assertEqual(result["status"], "needs-schema-review")
                self.assertEqual(rows, [])
                path.write_bytes(raw)

    def test_changed_validator_bytes_still_fail(self):
        path = self.root / audit.PREFIX / "restore_runtime.py"
        path.write_bytes(path.read_bytes() + b"\n")
        result, rows = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test_supplied_inventory_must_match_the_retained_raw_body(self):
        value = copy.deepcopy(self.value)
        value["files"][0]["path"] = "different-member"
        result, rows = self.inspect(value)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test_symlink_alias_of_exact_control_is_rejected(self):
        name = audit.PREFIX + "runtime/OBSERVED_TOOL_ARTIFACT.json"
        path = self.root / name
        path.unlink()
        path.symlink_to(REPOSITORY / name)
        result, rows = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(rows, [])

    def test_unrelated_file_manifest_keeps_ordinary_resolution(self):
        rows = []
        result = audit.inspect("research/checkpoints/unrelated/MANIFEST.json",
                               {"files": [{"path": "missing.lean", "sha256": "0" * 64}]},
                               rows, root=self.root)
        self.assertIsNone(result)
        self.assertEqual(rows, [])

if __name__ == "__main__":
    unittest.main()
