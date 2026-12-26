"""Keep one immutable ledger receipt separate from current preservation records."""

import copy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints


class HistoricalPreservationLedgerTests(unittest.TestCase):
    MANIFEST = "reports/research/AAECPrefixThreeReportIntake01/manifest.json"
    LEDGER = "docs/audit/preservation_changes.json"
    HISTORY = "docs/audit/history/preservation_changes_12feb351.json"
    SOURCE = "lean/P196/Fixture.lean"
    DATA = "calculation/ledger-fixture/data.json"
    README = "reports/research/AAECPrefixThreeReportIntake01/README.md"
    SCHEMA = "p196.prefix3_reports.no_ref_input.v1"

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-ledger-history-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.original_ledger = b'{"schema":1,"changes":[{"reason":"Original record."}]}\n'
        self.current_ledger = b'{"schema":1,"changes":[{"reason":"Reviewed current record."}]}\n'
        self.originals = {
            self.LEDGER: self.original_ledger,
            self.SOURCE: b"-- immutable source fixture\n",
            self.DATA: b'{"rows":[1,2]}\n',
            self.README: b"# Immutable report fixture\n",
        }
        for path, raw in self.originals.items():
            self.put(path, raw)
        self.put(self.LEDGER, self.current_ledger)
        self.put(self.HISTORY, self.original_ledger)
        ledger = self.identity(self.original_ledger)
        self.value = {
            "schema": self.SCHEMA,
            "files": {path: {"sha256": self.identity(raw)["sha256"], "bytes": len(raw)}
                      for path, raw in self.originals.items()},
            "publication_files": {
                path: {"sha256": self.identity(raw)["sha256"], "bytes": len(raw),
                       "git_blob": self.identity(raw)["git_blob_sha1"]}
                for path, raw in self.originals.items()},
            "preservation_ledger": {
                "path": self.LEDGER,
                "new_sha256": ledger["sha256"],
                "new_git_blob": ledger["git_blob_sha1"],
                "reason_suffix": "Retain the reviewed original preservation record.",
            },
        }
        self.binding = {
            "output_commit": "1" * 40,
            "retained_paths": {self.LEDGER: self.HISTORY},
            "preservation_ledger": {"path": self.LEDGER, **ledger},
        }
        self.bindings = {self.MANIFEST: self.binding}
        self.pin_manifest()
        for field, value in (("ROOT", self.root), ("DATA", self.root / "docs/audit"),
                             ("HISTORICAL_TRANSPORT_BINDINGS", self.bindings)):
            change = patch.object(audit_checkpoints, field, value)
            change.start()
            self.addCleanup(change.stop)

    @staticmethod
    def identity(raw):
        return {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
                "git_blob_sha1": hashlib.sha1(
                    b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

    def put(self, relative, raw):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def pin_manifest(self):
        raw = (json.dumps(self.value, sort_keys=True, indent=2) + "\n").encode()
        self.put(self.MANIFEST, raw)
        identity = self.identity(raw)
        self.binding.update(manifest_sha256=identity["sha256"],
                            manifest_git_blob_sha1=identity["git_blob_sha1"])

    def audit(self):
        return audit_checkpoints.run()

    def assert_schema_rejected(self):
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        report = next(row for row in result["manifests"] if row["path"] == self.MANIFEST)
        self.assertEqual(report["status"], "needs-schema-review", report)
        self.assertFalse(report["current_tree_identity_claimed"])
        self.assertFalse(report["compiler_acceptance_claimed"])
        self.assertFalse(result["records"], "Invalid aliases must fail before any file is accepted")

    def history_row(self, result):
        rows = [row for row in result["records"] if row["role"] == "historical-preservation-ledger"]
        self.assertEqual(len(rows), 1)
        return rows[0]

    def rebind_ledger_identity(self, field, value):
        self.binding["preservation_ledger"][field] = value
        if field in {"sha256", "bytes"}:
            self.value["files"][self.LEDGER][field] = value
            self.value["publication_files"][self.LEDGER][field] = value
        if field == "sha256":
            self.value["preservation_ledger"]["new_sha256"] = value
        elif field == "git_blob_sha1":
            self.value["publication_files"][self.LEDGER]["git_blob"] = value
            self.value["preservation_ledger"]["new_git_blob"] = value
        self.pin_manifest()

    def test_exact_history_and_all_current_packet_files_pass_without_git_history(self):
        head = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=self.root,
                              capture_output=True)
        self.assertNotEqual(head.returncode, 0)
        manifest_raw = (self.root / self.MANIFEST).read_bytes()
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["file_record_count"], len(self.originals) + 1)
        self.assertEqual(result["status_counts"], {
            "present": 1, "verified": 3, "verified-historical-map": 1})
        report = result["manifests"][0]
        self.assertEqual(report["status"], "inspected-historical")
        self.assertEqual(report["current_packet_rows_checked"], len(self.originals))
        self.assertFalse(report["current_tree_identity_claimed"])
        self.assertFalse(report["compiler_acceptance_claimed"])
        history = self.history_row(result)
        self.assertEqual(history["declared_path"], self.LEDGER)
        self.assertEqual(history["resolved_path"], self.HISTORY)
        self.assertEqual(history["status"], "verified-historical-map")
        for actual, expected in (("actual_sha256", "expected_sha256"),
                                 ("actual_git_blob_sha1", "expected_git_blob_sha1"),
                                 ("bytes", "expected_bytes")):
            self.assertEqual(history[actual], history[expected])
        self.assertEqual(history["actual_sha256"], self.identity(self.original_ledger)["sha256"])
        self.assertFalse(history["current_tree_identity_claimed"])
        self.assertFalse(history["compiler_acceptance_claimed"])
        current = next(row for row in result["records"] if row["role"] == "current-preservation-ledger")
        self.assertEqual(current["resolved_path"], self.LEDGER)
        self.assertEqual(current["status"], "present")
        self.assertEqual(current["bytes"], len(self.current_ledger))
        self.assertNotIn("expected_sha256", current)
        self.assertEqual((self.root / self.MANIFEST).read_bytes(), manifest_raw)
        self.assertEqual((self.root / self.LEDGER).read_bytes(), self.current_ledger)
        self.assertEqual((self.root / self.HISTORY).read_bytes(), self.original_ledger)

    def test_current_ledger_can_change_without_changing_the_historical_receipt(self):
        updated = b'{"schema":1,"changes":[{"reason":"Another reviewed maintenance change."}]}\n'
        self.put(self.LEDGER, updated)
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        history = self.history_row(result)
        self.assertEqual(history["actual_sha256"], self.identity(self.original_ledger)["sha256"])
        self.assertNotEqual(history["actual_sha256"], self.identity(updated)["sha256"])
        current = next(row for row in result["records"] if row["role"] == "current-preservation-ledger")
        self.assertEqual((current["status"], current["bytes"]), ("present", len(updated)))
        self.assertNotIn("expected_sha256", current)

    def test_current_ledger_is_still_required(self):
        (self.root / self.LEDGER).unlink()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        current = next(row for row in result["records"] if row["role"] == "current-preservation-ledger")
        self.assertEqual(current["status"], "missing")
        self.assertEqual(self.history_row(result)["status"], "verified-historical-map")

    def test_changed_or_missing_proof_data_and_report_bytes_are_rejected(self):
        for relative in (self.SOURCE, self.DATA, self.README):
            for missing in (False, True):
                with self.subTest(path=relative, missing=missing):
                    path = self.root / relative
                    try:
                        if missing:
                            path.unlink()
                        else:
                            path.write_bytes(self.originals[relative] + b" ")
                        result = self.audit()
                        self.assertGreater(result["failure_count"], 0)
                        row = next(row for row in result["records"] if row["declared_path"] == relative)
                        self.assertEqual(row["status"], "missing" if missing else "digest-mismatch")
                        self.assertNotIn("snapshot_commit", row)
                        self.assertEqual(self.history_row(result)["status"], "verified-historical-map")
                    finally:
                        path.write_bytes(self.originals[relative])

    def test_unknown_manifest_keeps_its_current_ledger_hash_contract(self):
        other = "reports/research/OtherIntake/manifest.json"
        self.put(other, (self.root / self.MANIFEST).read_bytes())
        (self.root / self.MANIFEST).unlink()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        ledger = next(row for row in result["records"] if row["declared_path"] == self.LEDGER)
        self.assertEqual(ledger["manifest"], other)
        self.assertEqual(ledger["status"], "digest-mismatch")
        self.assertFalse(any(row["role"] == "historical-preservation-ledger" for row in result["records"]))

    def test_changed_raw_manifest_and_either_pinned_identity_fail_closed(self):
        path = self.root / self.MANIFEST
        raw = path.read_bytes()
        path.write_bytes(raw + b" ")
        self.assert_schema_rejected()
        path.write_bytes(raw)
        for field, bad in (("manifest_sha256", "0" * 64), ("manifest_git_blob_sha1", "0" * 40)):
            with self.subTest(field=field):
                original = self.binding[field]
                self.binding[field] = bad
                try:
                    self.assert_schema_rejected()
                finally:
                    self.binding[field] = original

    def test_conflicting_ledger_aliases_fail_even_when_manifest_is_re_pinned(self):
        original = copy.deepcopy(self.value)
        changes = [
            (("files", self.LEDGER, "sha256"), "0" * 64),
            (("files", self.LEDGER, "bytes"), len(self.original_ledger) + 1),
            (("publication_files", self.LEDGER, "sha256"), "0" * 64),
            (("publication_files", self.LEDGER, "bytes"), len(self.original_ledger) + 1),
            (("publication_files", self.LEDGER, "git_blob"), "0" * 40),
            (("preservation_ledger", "path"), "docs/audit/another_ledger.json"),
            (("preservation_ledger", "new_sha256"), "0" * 64),
            (("preservation_ledger", "new_git_blob"), "0" * 40),
        ]
        for keys, bad in changes:
            with self.subTest(keys=keys):
                self.value = copy.deepcopy(original)
                target = self.value
                for key in keys[:-1]:
                    target = target[key]
                target[keys[-1]] = bad
                self.pin_manifest()
                self.assert_schema_rejected()

    def test_missing_ledger_aliases_fail_even_when_manifest_is_re_pinned(self):
        original = copy.deepcopy(self.value)
        missing = [
            ("files", self.LEDGER),
            ("files", self.LEDGER, "sha256"),
            ("files", self.LEDGER, "bytes"),
            ("publication_files", self.LEDGER),
            ("publication_files", self.LEDGER, "git_blob"),
            ("preservation_ledger",),
            ("preservation_ledger", "path"),
            ("preservation_ledger", "new_sha256"),
            ("preservation_ledger", "new_git_blob"),
        ]
        for keys in missing:
            with self.subTest(keys=keys):
                self.value = copy.deepcopy(original)
                target = self.value
                for key in keys[:-1]:
                    target = target[key]
                del target[keys[-1]]
                self.pin_manifest()
                self.assert_schema_rejected()

    def test_every_current_file_row_requires_a_valid_digest_and_integer_size(self):
        original = copy.deepcopy(self.value)
        digest = self.identity(self.originals[self.SOURCE])["sha256"]
        invalid = [None, {}, {"sha256": "0" * 63, "bytes": 1},
                   {"sha256": digest, "bytes": True}, {"sha256": digest, "bytes": -1},
                   {"sha256": digest, "bytes": "1"}]
        for row in invalid:
            with self.subTest(row=row):
                self.value = copy.deepcopy(original)
                self.value["files"][self.SOURCE] = row
                self.pin_manifest()
                self.assert_schema_rejected()

    def test_missing_constant_pins_or_another_retained_path_cannot_enable_fallback(self):
        original = copy.deepcopy(self.binding)
        for field in ("path", "sha256", "bytes", "git_blob_sha1"):
            with self.subTest(field=field):
                self.binding.clear()
                self.binding.update(copy.deepcopy(original))
                del self.binding["preservation_ledger"][field]
                self.assert_schema_rejected()
        for retained in ({}, {self.LEDGER: "docs/audit/history/another.json"},
                         {self.LEDGER: self.HISTORY, self.SOURCE: self.HISTORY}):
            with self.subTest(retained=retained):
                self.binding.clear()
                self.binding.update(copy.deepcopy(original))
                self.binding["retained_paths"] = retained
                self.assert_schema_rejected()

    def test_historical_sha_size_and_blob_are_checked_after_consistent_alias_rebinding(self):
        original_value = copy.deepcopy(self.value)
        original_binding = copy.deepcopy(self.binding)
        cases = (("sha256", "0" * 64, "digest-mismatch"),
                 ("git_blob_sha1", "0" * 40, "digest-mismatch"),
                 ("bytes", len(self.original_ledger) + 1, "size-mismatch"))
        for field, bad, status in cases:
            with self.subTest(field=field):
                self.value = copy.deepcopy(original_value)
                self.binding.clear()
                self.binding.update(copy.deepcopy(original_binding))
                self.rebind_ledger_identity(field, bad)
                result = self.audit()
                self.assertGreater(result["failure_count"], 0)
                history = self.history_row(result)
                self.assertEqual(history["status"], status)
                self.assertEqual(history["actual_sha256"], self.identity(self.original_ledger)["sha256"])
                self.assertEqual(history["actual_git_blob_sha1"], self.identity(self.original_ledger)["git_blob_sha1"])
                self.assertEqual(history["bytes"], len(self.original_ledger))

    def test_missing_or_changed_history_never_uses_matching_current_ledger_bytes(self):
        self.put(self.LEDGER, self.original_ledger)
        for missing in (True, False):
            with self.subTest(missing=missing):
                path = self.root / self.HISTORY
                try:
                    if missing:
                        path.unlink()
                    else:
                        path.write_bytes(self.original_ledger + b" ")
                    result = self.audit()
                    self.assertGreater(result["failure_count"], 0)
                    history = self.history_row(result)
                    self.assertEqual(history["status"], "missing" if missing else "digest-mismatch")
                    self.assertEqual(history["resolved_path"], self.HISTORY)
                finally:
                    path.write_bytes(self.original_ledger)

    def test_historical_copy_and_ancestor_symlinks_are_rejected_even_with_exact_bytes(self):
        for relative in (self.HISTORY, "docs/audit/history"):
            with self.subTest(path=relative):
                path = self.root / relative
                retained = path.with_name(path.name + ".retained")
                path.rename(retained)
                path.symlink_to(retained, target_is_directory=retained.is_dir())
                try:
                    result = self.audit()
                    self.assertGreater(result["failure_count"], 0)
                    self.assertEqual(self.history_row(result)["status"], "missing")
                finally:
                    path.unlink()
                    retained.rename(path)

    def test_direct_caller_cannot_omit_current_packet_checks(self):
        records = []
        report = audit_checkpoints.inspect_pinned_historical_transport(
            self.MANIFEST, self.value, records, check=None)
        self.assertEqual(report["status"], "needs-schema-review", report)
        self.assertFalse(records)
        self.assertFalse(report["current_tree_identity_claimed"])
        self.assertFalse(report["compiler_acceptance_claimed"])

    def test_exact_schema_and_manifest_path_are_required_even_with_re_pinned_bytes(self):
        self.value["schema"] = "another.packet.schema"
        self.pin_manifest()
        self.assert_schema_rejected()
        self.value["schema"] = self.SCHEMA
        self.pin_manifest()
        other = "reports/research/OtherIntake/manifest.json"
        self.put(other, (self.root / self.MANIFEST).read_bytes())
        self.bindings[other] = copy.deepcopy(self.binding)
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        report = next(row for row in result["manifests"] if row["path"] == other)
        self.assertEqual(report["status"], "needs-schema-review", report)
        self.assertFalse(any(row["manifest"] == other for row in result["records"]))


if __name__ == "__main__":
    unittest.main()
