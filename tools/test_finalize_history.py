"""Preserve earlier recovered source archives across later complete audits."""
import ast
import copy
import hashlib
from pathlib import Path
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parent / "maintenance" / "finalize_organization.py"
tree = ast.parse(SOURCE.read_text())
selected = [n for n in tree.body if isinstance(n, ast.FunctionDef)
            and n.name in {"require", "sha", "retain_recovered_archive", "record_intake_first_pass"}]
if len(selected) != 4:
    raise AssertionError("Historical preservation functions are missing")
namespace = {"hashlib": hashlib, "copy": copy}
exec(compile(ast.Module(body=selected, type_ignores=[]), str(SOURCE), "exec"), namespace)
retain = namespace["retain_recovered_archive"]
record_first_pass = namespace["record_intake_first_pass"]

class HistoricalRecoveryPreservationTests(unittest.TestCase):
    def test_first_and_identical_repeated_archive_have_one_identity(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            first = retain(root, b"first exact history")
            self.assertEqual(first.name, "organization_merge_historical_sources.tar.gz")
            self.assertEqual(retain(root, b"first exact history"), first)
            self.assertEqual(first.read_bytes(), b"first exact history")
            self.assertEqual(len(list(first.parent.iterdir())), 1)

    def test_later_history_preserves_original_and_both_audit_discovery_paths(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            original = retain(root, b"earlier exact history")
            later = retain(root, b"newly recovered source")
            self.assertNotEqual(original, later)
            self.assertEqual(original.read_bytes(), b"earlier exact history")
            self.assertEqual(later.read_bytes(), b"newly recovered source")
            self.assertEqual(later.name, "organization_merge_historical_sources_" +
                             hashlib.sha256(b"newly recovered source").hexdigest() + ".tar.gz")
            self.assertEqual(retain(root, b"newly recovered source"), later)
            self.assertEqual(set(original.parent.glob("organization_merge_historical_sources*.tar.gz")),
                             {original, later})

    def test_conflicting_named_archive_is_rejected_without_any_overwrite(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            original = retain(root, b"earlier exact history")
            candidate = original.parent / ("organization_merge_historical_sources_" +
                hashlib.sha256(b"newly recovered source").hexdigest() + ".tar.gz")
            candidate.write_bytes(b"conflicting retained bytes")
            with self.assertRaisesRegex(ValueError, "conflicting bytes"):
                retain(root, b"newly recovered source")
            self.assertEqual(original.read_bytes(), b"earlier exact history")
            self.assertEqual(candidate.read_bytes(), b"conflicting retained bytes")


class FirstPassIntakeStatusTests(unittest.TestCase):
    def audit(self):
        return {"status": "passed-independent-first-pass",
                "snapshot": "7" * 40,
                "record": "docs/audit/organization_merge_validation.json",
                "final_workflow_run_id": "51599080078"}

    def test_pending_status_and_prior_audit_preserved_without_final_success(self):
        intake = {"status": "proof-evidence-reconciled-final-organization-audit-pending",
                  "final_whole_repository_organization_audit": "pending-for-7b16",
                  "current_organization_audit": {"status": "pending-current-snapshot", "snapshot": "6" * 40},
                  "organization_audit_history": [{"status": "original-failed-attempt"}],
                  "organization_status_history": [{"status": "older-pending-snapshot"}],
                  "accepted_proof_receipt": {"sha256": "a" * 64}}
        original = copy.deepcopy(intake)
        audit = self.audit()
        record_first_pass(intake, audit)
        self.assertEqual(intake["status"], "first-independent-pass-recorded")
        self.assertEqual(intake["organization_status_history"],
                         original["organization_status_history"] + [{
                             "status": original["status"],
                             "final_whole_repository_organization_audit":
                                 original["final_whole_repository_organization_audit"]}])
        self.assertEqual(intake["organization_audit_history"],
                         original["organization_audit_history"] + [original["current_organization_audit"]])
        self.assertEqual(intake["accepted_proof_receipt"], original["accepted_proof_receipt"])
        self.assertEqual(intake["current_organization_audit"], audit)
        self.assertEqual(intake["final_whole_repository_organization_audit"],
                         "bound-to-enclosing-workflow-final-gates-and-publication-record")
        contract = intake["final_organization_acceptance"]
        self.assertFalse(contract["final_audit_claimed_at_write"])
        self.assertFalse(contract["publication_claimed_at_write"])
        self.assertEqual(contract["workflow_run_id"], audit["final_workflow_run_id"])
        self.assertEqual(contract["publication_record_member"], "publication.json")
        self.assertEqual(len(contract["acceptance_requires"]), 3)
        audit["status"] = "changed outside the recorded metadata"
        self.assertEqual(intake["current_organization_audit"]["status"], "passed-independent-first-pass")

    def test_legacy_intake_and_identical_retry_do_not_invent_or_duplicate_history(self):
        intake = {"schema": "p196-post-review-intake-v1", "status": "historical-pending",
                  "completed_proof_modules": 6784}
        record_first_pass(intake, self.audit())
        self.assertEqual(intake["organization_status_history"], [{"status": "historical-pending"}])
        self.assertNotIn("organization_audit_history", intake)
        self.assertEqual(intake["completed_proof_modules"], 6784)
        recorded = copy.deepcopy(intake)
        record_first_pass(intake, self.audit())
        self.assertEqual(intake, recorded)
        empty_legacy = {"schema": "p196-post-review-intake-v1"}
        record_first_pass(empty_legacy, self.audit())
        self.assertNotIn("organization_status_history", empty_legacy)
        self.assertNotIn("organization_audit_history", empty_legacy)
        self.assertEqual(empty_legacy["status"], "first-independent-pass-recorded")

    def test_unobserved_or_premature_final_success_is_rejected_before_mutation(self):
        for field, value in [("status", "pending"), ("status", "passed-final"),
                             ("final_audit_claimed", True), ("publication_claimed_at_write", True)]:
            with self.subTest(field=field, value=value):
                intake = {"status": "historical-pending", "accepted_proof_receipt": {"status": "passed"}}
                before = copy.deepcopy(intake)
                audit = self.audit()
                audit[field] = value
                with self.assertRaisesRegex(ValueError, "Only an observed first independent pass"):
                    record_first_pass(intake, audit)
                self.assertEqual(intake, before)

if __name__ == "__main__":
    unittest.main()
