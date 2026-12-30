"""Owned routing tests for the exact historical organization binding input."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import audit_historical_organization as audit


class HistoricalBindingRouteTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.snapshot = "a" * 40
        self.manifest = "research/history/MANIFEST.json"
        self.source_path = "lean/Original.lean"
        self.manifest_raw = b'{"historical":true}\n'
        self.source_raw = b"owned historical source\n"
        blob, sha, size = audit.identity(self.source_raw)
        self.expected = (blob, sha, size)
        self.document = {
            "schema": "p196-reviewed-historical-manifest-bindings-v1",
            "snapshot": self.snapshot,
            "bindings": [{"manifest": self.manifest, "declared_path": self.source_path,
                          "role": "file", "manifest_sha256": audit.identity(self.manifest_raw)[1],
                          "snapshot_path": self.source_path, "git_blob": blob,
                          "sha256": sha, "bytes": size}]}
        self.raw = (json.dumps(self.document, sort_keys=True) + "\n").encode()
        self.write(self.manifest, self.manifest_raw)
        self.patch = mock.patch.object(audit, "BINDINGS_PIN", audit.identity(self.raw))
        self.patch.start()
        self.addCleanup(self.patch.stop)

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def checker(self):
        instance = audit.HistoricalOrganizationAudit(self.root)
        source = instance.audit
        source.retained_ancestor = mock.Mock()
        source.source = mock.Mock(side_effect=lambda commit, name:
            self.manifest_raw if (commit, name) == (self.snapshot, self.manifest)
            else self.source_raw if (commit, name) == (self.snapshot, self.source_path)
            else (_ for _ in ()).throw(ValueError("unselected source")))
        return instance

    def row(self):
        return {"status": "missing", "manifest": self.manifest,
                "declared_path": self.source_path, "resolved_path": self.source_path, "role": "file"}

    def test_original_and_canonical_locations_keep_exact_historical_result(self):
        observed = []
        for name in (audit.BINDINGS, audit.CURRENT_BINDINGS):
            self.write(name, self.raw)
            instance, row = self.checker(), self.row()
            instance.inspect(row, self.expected[1], self.expected[2], self.expected[0])
            self.assertEqual(row["status"], "verified-historical-git")
            self.assertEqual(row["snapshot_commit"], self.snapshot)
            self.assertEqual(row["snapshot_git_blob_sha1"], self.expected[0])
            instance.audit.retained_ancestor.assert_called_once_with(self.snapshot)
            observed.append(row)
            (self.root / name).unlink()
        self.assertEqual(observed[0], observed[1])

    def test_missing_ambiguous_and_changed_binding_inputs_reject(self):
        with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
            self.checker().inspect(self.row(), self.expected[1], self.expected[2], self.expected[0])
        self.write(audit.BINDINGS, self.raw)
        self.write(audit.CURRENT_BINDINGS, self.raw)
        with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
            self.checker().inspect(self.row(), self.expected[1], self.expected[2], self.expected[0])
        (self.root / audit.BINDINGS).unlink()
        self.write(audit.CURRENT_BINDINGS, self.raw + b" ")
        with self.assertRaisesRegex(ValueError, "Exact historical binding input differs"):
            self.checker().inspect(self.row(), self.expected[1], self.expected[2], self.expected[0])

    def test_lookup_stays_lazy_and_unmatched_rows_get_no_credit(self):
        instance = self.checker()
        row = self.row()
        row["status"] = "verified"
        with mock.patch.object(instance.audit, "current_file", side_effect=AssertionError("unexpected read")):
            instance.inspect(row, self.expected[1], self.expected[2], self.expected[0])
        self.assertIsNone(instance.rows)
        self.write(audit.CURRENT_BINDINGS, self.raw)
        row = self.row()
        row["declared_path"] = "lean/Unselected.lean"
        instance.inspect(row, self.expected[1], self.expected[2], self.expected[0])
        self.assertEqual(row["status"], "missing")
        self.assertNotIn("historical_organization_binding", row)

    def test_original_manifest_source_and_expected_pins_remain_required(self):
        self.write(audit.CURRENT_BINDINGS, self.raw)
        cases = ("manifest", "source", "expected")
        for case in cases:
            with self.subTest(case=case):
                self.write(self.manifest, self.manifest_raw)
                instance, row = self.checker(), self.row()
                if case == "manifest":
                    self.write(self.manifest, self.manifest_raw + b" ")
                elif case == "source":
                    instance.audit.source.side_effect = lambda commit, name: (
                        self.manifest_raw if name == self.manifest else self.source_raw + b" ")
                expected = "0" * 64 if case == "expected" else self.expected[1]
                instance.inspect(row, expected, self.expected[2], self.expected[0])
                self.assertEqual(row["status"], "missing")
                self.assertIn("failed", row["detail"])
                self.assertNotIn("historical_organization_binding", row)


if __name__ == "__main__":
    unittest.main()
