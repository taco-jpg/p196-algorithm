"""Bound original export tests and migrated receipts to separate source contexts.

The unmodified helper and original tests are explicit test fixtures. Production
checkpoint validation never loads them. No fixture creates Lean acceptance.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_a85_export
import audit_checkpoints
from physical_migration import DEFAULT_MANIFEST, git_blob


def encode(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


class A85MigrationTests(unittest.TestCase):
    def setUp(self):
        original_view = tempfile.TemporaryDirectory(prefix="p196-original-export-tests-")
        self.addCleanup(original_view.cleanup)
        view = Path(original_view.name)
        fixtures = Path(__file__).resolve().parent / "fixtures"
        helper = (fixtures / "original_archive_restore_validator.py").read_bytes()
        source = (fixtures / "original_export_checks.py").read_bytes()
        self.assertEqual(digest(helper), audit_a85_export.BINDING["helper_sha256"])
        self.assertEqual(digest(source), "b7b5c8b2e945830ccf91256698eeee4bd41fc0b55ff5de65e38201868bc15cdf")
        target = view / audit_a85_export.BINDING["helper_path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(helper)
        original_test = view / "tools/test_a85_export.py"
        original_test.parent.mkdir()
        original_test.write_bytes(source)
        namespace = {"__name__": "_original_export_regression", "__file__": str(original_test)}
        exec(compile(source, str(original_test), "exec"), namespace)
        self.original_case = namespace["ExactA6ArchiveTests"]
        fixture = self.original_case()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.root, self.binding, self.manifest = fixture.root, fixture.binding, fixture.manifest
        self.old_source = fixture.stem + ".lean"
        self.new_source = "lean/P196/Certificates/MetadataFixture.lean"
        self.source = fixture.source
        self.protected = fixture.protected["tools/verify.py"]
        self.files = {path.relative_to(self.root).as_posix(): path.read_bytes()
                      for path in self.root.rglob("*") if path.is_file()}
        self.git("init", "--quiet")
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "original metadata fixture")
        self.document = {"schema_version": 1, "base_commit": self.git("rev-parse", "HEAD").decode().strip(),
                         "moves": [], "edits": []}
        self.new_manifest = "calculation/certificates/original-transport/provenance.json"
        self.move(self.binding["manifest_path"], self.new_manifest, policy="historical")
        self.move(self.binding["pins_path"], "calculation/certificates/original-transport/pins.json")
        self.move(self.binding["outer_path"], "calculation/certificates/original-transport/archive.zip")
        self.move(self.binding["helper_path"], "calculation/certificates/restore-original.py")
        self.move(self.old_source, self.new_source, self.source + b"-- renamed import context\n")
        self.edit("tools/verify.py", self.protected + b"changed current verifier\n")
        self.save()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, stderr=subprocess.DEVNULL)

    def put(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def move(self, old, new, changed=None, policy=None):
        original = self.files[old]
        current = original if changed is None else changed
        (self.root / old).unlink()
        self.put(new, current)
        row = {"old_path": old, "new_path": new, "old_blob": git_blob(original),
               "new_blob": git_blob(current), "old_mode": "100644", "new_mode": "100644",
               "reason": "Fixture physical subject migration."}
        if policy is not None:
            row["reference_policy"] = policy
        self.document["moves"].append(row)
        if current != original:
            self.document["edits"].append({"path": new, "old_blob": git_blob(original),
                "new_blob": git_blob(current), "reason": "Fixture import-only context change."})

    def edit(self, path, raw):
        before = (self.root / path).read_bytes()
        self.put(path, raw)
        self.document["edits"].append({"path": path, "old_blob": git_blob(before),
            "new_blob": git_blob(raw), "reason": "Fixture current protected-input change."})

    def save(self):
        self.put(DEFAULT_MANIFEST, encode(self.document))

    def audit(self):
        with patch.object(audit_checkpoints, "ROOT", self.root), \
             patch.object(audit_checkpoints, "DATA", self.root / "docs/audit"), \
             patch.object(audit_a85_export, "BINDING", self.binding):
            return audit_checkpoints.run()

    def test_original_scope_and_validator_bytes_remain_exact(self):
        production = audit_a85_export.BINDING
        self.assertEqual((production["selected_count"], production["source_count"], production["file_count"]),
                         (16, 140, 420))
        self.assertEqual(digest(Path(audit_a85_export.__file__).read_bytes()),
                         "7fcdee7da501b1c4ecaff34451827ec4dd60b6ac8b176f127717de3255b123f6")

    def test_all_original_export_regressions_execute_with_exact_source_bytes(self):
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(self.original_case)
        result = unittest.TestResult()
        suite.run(result)
        self.assertEqual(result.testsRun, 8)
        self.assertTrue(result.wasSuccessful(), result.errors + result.failures)

    def test_historical_validator_uses_original_source_and_protected_inputs_only(self):
        before = {path.relative_to(self.root).as_posix(): digest(path.read_bytes())
                  for path in self.root.rglob("*") if path.is_file()}
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual((result["historical_manifest_count"], result["current_manifest_count"]), (1, 0))
        row = result["manifests"][0]
        self.assertEqual(row["verification_scope"], "historical-baseline-only")
        self.assertEqual((row["original_selected_modules"], row["retained_dependency_modules"],
                          row["checked_archive_files"]), (1, 1, 3))
        for flag in ("compiler_acceptance_claimed", "canonical_acceptance_claimed",
                     "proofs_rerun_by_this_review", "ledger_entries_created_or_modified"):
            self.assertIs(row[flag], False)
        self.assertIn("pre-migration", row["note"])
        self.assertEqual(len(result["records"]), 3)
        for item in result["records"]:
            self.assertTrue(item["original_selected_by_report"])
            self.assertEqual(item["original_verification_status"], "fixture only")
            self.assertEqual(item["original_reported_kernel_key"], "fixture-key")
            self.assertEqual(item["verification_scope"], "historical-baseline-only")
            self.assertFalse(item["compiler_acceptance_claimed"])
        after = {path.relative_to(self.root).as_posix(): digest(path.read_bytes())
                 for path in self.root.rglob("*") if path.is_file()}
        self.assertEqual(before, after)
        self.assertFalse((self.root / "lean/.lake").exists())
        self.assertFalse((self.root / self.old_source).exists())

    def test_live_or_undeclared_receipt_cannot_borrow_original_context(self):
        row = self.document["moves"][0]
        for policy in ("live", None):
            with self.subTest(policy=policy):
                row.pop("reference_policy", None)
                if policy:
                    row["reference_policy"] = policy
                self.save()
                result = self.audit()
                self.assertGreater(result["failure_count"], 0, result)
                self.assertEqual(result["historical_manifest_count"], 0)
                self.assertEqual(result["current_manifest_count"], 1)
                self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")
                self.assertEqual(result["records"], [])

    def test_edited_receipt_cannot_downgrade_to_generic_files_map(self):
        original = self.files[self.binding["manifest_path"]]
        raw = encode(dict(self.manifest, files={}))
        row = self.document["moves"][0]
        row.update(reference_policy="live", new_blob=git_blob(raw))
        self.put(self.new_manifest, raw)
        self.document["edits"].append({"path": self.new_manifest, "old_blob": git_blob(original),
            "new_blob": git_blob(raw), "reason": "Negative edited manifest fixture."})
        self.save()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["manifests"][0]["schema"], "exact-original-A6-archive-and-current-source-identities")
        self.assertEqual(result["manifests"][0]["status"], "needs-schema-review")
        self.assertEqual(result["records"], [])

    def test_corrupt_current_archive_or_helper_fails_before_context_execution(self):
        for old in (self.binding["outer_path"], self.binding["helper_path"]):
            row = next(row for row in self.document["moves"] if row["old_path"] == old)
            path = self.root / row["new_path"]
            raw = path.read_bytes()
            with self.subTest(path=row["new_path"]):
                path.write_bytes(raw + b"corrupt\n")
                try:
                    with patch.object(audit_a85_export, "inspect_a85_export") as validator:
                        result = self.audit()
                    self.assertGreater(result["failure_count"], 0)
                    validator.assert_not_called()
                finally:
                    path.write_bytes(raw)


if __name__ == "__main__":
    unittest.main()
