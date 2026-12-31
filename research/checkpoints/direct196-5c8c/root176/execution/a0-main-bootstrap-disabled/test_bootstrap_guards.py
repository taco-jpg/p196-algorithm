#!/usr/bin/env python3
"""Synthetic pure bootstrap-boundary fixtures; never claims or activates a task."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("a0_bootstrap", ROOT / "BOOTSTRAP.py")
boot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(boot)

def fixture():
    task = {"taskId": "FIXTURE_NOT_A_SERVICE_TASK", "owner": "FIXTURE_NOT_AN_OWNER",
            "agentNumber": 1, "fence": 1, "status": "active", "resultEventId": None,
            "expiresAt": 2000}
    flags = {key: True for key in ("selected_target_scope_checked",
             "no_other_selected_target_launch_active", "no_observed_selected_target_acceptance",
             "current_core_source_consumption_checked", "frozen_native59_cohort_unchanged")}
    activation = {"task": copy.deepcopy(task),
                  "required_actor": {"owner": task["owner"], "agentNumber": task["agentNumber"]},
                  "deduplication": flags}
    review = {"status": "PASS_CURRENT_A0_OWNER_TASK_AND_CONSUMPTION",
              "source_git_blob": boot.SOURCE_GIT,
              "task": copy.deepcopy(task), "required_actor": copy.deepcopy(activation["required_actor"]),
              "deduplication": copy.deepcopy(flags), "claim_task_path": ["task"],
              "observed_unix_ms": 900, "evidence": [{"qualification": "UNIT_TEST_FIXTURE_ONLY"}]}
    receipt = {"task": copy.deepcopy(task)}
    return activation, review, receipt

class BootstrapBoundaryTests(unittest.TestCase):
    def test_synthetic_matching_public_record(self):
        boot.validate_owner_binding(*fixture(), 1000)

    def test_changed_actual_receipt_is_rejected(self):
        activation, review, receipt = fixture()
        receipt["task"]["fence"] = 2
        with self.assertRaisesRegex(RuntimeError, "receipt was changed"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_expired_task_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "unexpired"):
            boot.validate_owner_binding(*fixture(), 2000)

    def test_completed_task_is_rejected(self):
        activation, review, receipt = fixture()
        for value in (activation, review, receipt):
            value["task"]["status"] = "completed"
        with self.assertRaisesRegex(RuntimeError, "unexpired"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_missing_claim_path_is_rejected(self):
        activation, review, receipt = fixture()
        review["claim_task_path"] = ["missing"]
        with self.assertRaisesRegex(RuntimeError, "path is absent"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_private_session_field_is_rejected(self):
        activation, review, receipt = fixture()
        receipt["session"] = "UNIT_TEST_SENTINEL_NOT_A_CREDENTIAL"
        with self.assertRaisesRegex(RuntimeError, "Private credential"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_future_review_is_rejected(self):
        activation, review, receipt = fixture()
        review["observed_unix_ms"] = 1001
        with self.assertRaisesRegex(RuntimeError, "timestamp"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_unconfirmed_consumption_check_is_rejected(self):
        activation, review, receipt = fixture()
        for value in (activation, review):
            value["deduplication"]["current_core_source_consumption_checked"] = False
        with self.assertRaisesRegex(RuntimeError, "consumption"):
            boot.validate_owner_binding(activation, review, receipt, 1000)

    def test_duplicate_json_authority_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Duplicate JSON"):
            boot.unique_json(b'{"task":{},"task":{}}')

    def test_parent_path_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "Unsafe path"):
            boot.relative("../ACTUAL_TASK_RECEIPT.json")

if __name__ == "__main__":
    unittest.main(verbosity=2)
