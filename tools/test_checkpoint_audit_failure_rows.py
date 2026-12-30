"""Retain precise checkpoint failures when a strict historical fallback rejects.

These fixtures run Python audit logic only. No compiler, checker, archived
script, network request, or original research outcome is executed or promoted.
"""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import audit_checkpoints as checkpoints
import audit_historical_organization as history


class HistoricalFallbackFailureRowsTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-audit-failure-rows-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.manifest = "research/owned/MANIFEST.json"
        self.target = "payload.bin"
        self.relative = "research/owned/" + self.target
        self.expected = b"owned immutable payload\n"
        self.snapshot = "a" * 40
        self.write(self.relative, self.expected)
        for field, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit")):
            change = mock.patch.object(checkpoints, field, value)
            change.start()
            self.addCleanup(change.stop)

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def prepare_manifest(self, status="digest-mismatch", extra=False):
        digest = hashlib.sha256(self.expected).hexdigest()
        size = len(self.expected) + (1 if status == "size-mismatch" else 0)
        files = {self.target: {"sha256": digest, "bytes": size}}
        if extra:
            files["unchanged.bin"] = {"sha256": digest, "bytes": len(self.expected)}
            self.write("research/owned/unchanged.bin", self.expected)
        self.manifest_raw = (json.dumps({"files": files}, sort_keys=True) + "\n").encode()
        self.write(self.manifest, self.manifest_raw)
        target = self.root / self.relative
        if status == "missing":
            if target.exists():
                target.unlink()
        elif status == "digest-mismatch":
            self.write(self.relative, self.expected + b"changed\n")
        else:
            self.write(self.relative, self.expected)

    def report(self):
        inventory = [self.manifest, self.relative, "research/owned/unchanged.bin"]
        return checkpoints._run_snapshot(False, inventory=inventory,
            selected_manifests=[self.manifest], include_summary=False)

    def failed_row(self, result, status, message):
        row = next(r for r in result["records"] if r["declared_path"] == self.target)
        self.assertEqual(row["status"], status, result)
        self.assertIn(message, row["historical_organization_error"]["message"])
        self.assertGreater(result["failure_count"], 0)
        self.assertGreaterEqual(result["status_counts"][status], 1)
        for key in ("historical_organization_binding", "snapshot_commit", "snapshot_sha256"):
            self.assertNotIn(key, row)
        return row

    def test_missing_binding_preserves_each_original_failure_kind(self):
        for status in ("missing", "digest-mismatch", "size-mismatch"):
            with self.subTest(status=status):
                self.prepare_manifest(status)
                row = self.failed_row(self.report(), status, "missing or ambiguous")
                self.assertIn("Exact historical organization binding rejected", row["detail"])

    def test_ambiguous_or_changed_binding_preserves_failed_payload(self):
        self.prepare_manifest()
        self.write(history.BINDINGS, b"{}\n")
        self.write(history.CURRENT_BINDINGS, b"{}\n")
        self.failed_row(self.report(), "digest-mismatch", "missing or ambiguous")
        (self.root / history.BINDINGS).unlink()
        self.failed_row(self.report(), "digest-mismatch", "Exact historical binding input differs")

    def test_malformed_schema_duplicate_and_missing_keys_stay_failures(self):
        binding = {"manifest": self.manifest, "declared_path": self.target, "role": "file"}
        cases = (
            b"{",
            json.dumps({"schema": "unknown"}).encode(),
            json.dumps({"schema": "p196-reviewed-historical-manifest-bindings-v1",
                        "snapshot": self.snapshot, "bindings": [binding, binding]}).encode(),
            json.dumps({"schema": "p196-reviewed-historical-manifest-bindings-v1",
                        "snapshot": self.snapshot, "bindings": [{}]}).encode(),
        )
        self.prepare_manifest()
        for raw in cases:
            with self.subTest(raw=raw[:80]), mock.patch.object(history, "BINDINGS_PIN", history.identity(raw)):
                self.write(history.CURRENT_BINDINGS, raw)
                result = self.report()
                row = next(r for r in result["records"] if r["declared_path"] == self.target)
                self.assertEqual(row["status"], "digest-mismatch")
                self.assertIn(row["historical_organization_error"]["type"],
                              {"JSONDecodeError", "ValueError", "KeyError"})
                self.assertGreater(result["failure_count"], 0)
                self.assertNotIn("historical_organization_binding", row)

    def test_duplicate_binding_failure_does_not_publish_partial_cache(self):
        binding = {"manifest": self.manifest, "declared_path": self.target, "role": "file"}
        raw = json.dumps({"schema": "p196-reviewed-historical-manifest-bindings-v1",
                          "snapshot": self.snapshot, "bindings": [binding, binding]}).encode()
        self.write(history.CURRENT_BINDINGS, raw)
        instance = history.HistoricalOrganizationAudit(self.root)
        with mock.patch.object(history, "BINDINGS_PIN", history.identity(raw)):
            for _ in range(2):
                row = {"status": "missing", **binding, "resolved_path": self.relative}
                with self.assertRaisesRegex(ValueError, "Duplicate historic binding"):
                    instance.inspect(row, "0" * 64, 1, None)
                self.assertIsNone(instance.rows)
                self.assertEqual(row["status"], "missing")
                self.assertNotIn("historical_organization_binding", row)

    def test_one_failure_does_not_discard_a_later_valid_record(self):
        self.prepare_manifest(extra=True)
        result = self.report()
        self.failed_row(result, "digest-mismatch", "missing or ambiguous")
        self.assertEqual(len(result["records"]), 2)
        self.assertEqual(result["status_counts"], {"digest-mismatch": 1, "verified": 1})
        self.assertEqual(result["structured_data"]["errors"], [])

    def test_valid_current_record_does_not_load_historical_binding(self):
        self.prepare_manifest("verified")
        with mock.patch.object(history, "_bindings", side_effect=AssertionError("unexpected historical lookup")):
            result = self.report()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["status_counts"], {"verified": 1})

    def test_exact_historical_binding_still_requires_and_records_all_pins(self):
        self.prepare_manifest("missing")
        blob, sha, size = history.identity(self.expected)
        binding = {"manifest": self.manifest, "declared_path": self.target,
                   "role": "file", "manifest_sha256": history.identity(self.manifest_raw)[1],
                   "snapshot_path": self.relative, "git_blob": blob, "sha256": sha, "bytes": size}
        raw = json.dumps({"schema": "p196-reviewed-historical-manifest-bindings-v1",
                          "snapshot": self.snapshot, "bindings": [binding]}).encode()
        self.write(history.CURRENT_BINDINGS, raw)
        instance = history.HistoricalOrganizationAudit(self.root)
        instance.audit.retained_ancestor = mock.Mock()
        instance.audit.source = mock.Mock(side_effect=lambda commit, name:
            self.manifest_raw if (commit, name) == (self.snapshot, self.manifest)
            else self.expected if (commit, name) == (self.snapshot, self.relative)
            else (_ for _ in ()).throw(ValueError("unselected original")))
        with mock.patch.object(history, "BINDINGS_PIN", history.identity(raw)), \
                mock.patch.object(history, "HistoricalOrganizationAudit", return_value=instance):
            result = self.report()
        self.assertEqual(result["failure_count"], 0, result)
        row = result["records"][0]
        self.assertEqual(row["status"], "verified-historical-git")
        self.assertEqual((row["snapshot_git_blob_sha1"], row["snapshot_sha256"], row["snapshot_bytes"]),
                         (blob, sha, size))
        self.assertTrue(row["historical_organization_binding"])
        instance.audit.retained_ancestor.assert_called_once_with(self.snapshot)
        self.assertEqual(instance.audit.source.call_count, 2)

    def test_unexpected_programming_error_is_not_silently_reclassified(self):
        self.prepare_manifest()
        with mock.patch.object(history.HistoricalOrganizationAudit, "inspect",
                               side_effect=RuntimeError("owned unexpected defect")):
            with self.assertRaisesRegex(RuntimeError, "owned unexpected defect"):
                self.report()


if __name__ == "__main__":
    unittest.main()
