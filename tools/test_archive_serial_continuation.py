"""Exercise receipt selection through the original canonical aggregate implementation."""
import contextlib
import io
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import archive_serial_continuation as continuation
import archive_continuation_plan as scheduling
import test_verify_archive as canonical_tests
import verify_archive


class ReceiptSelectionTests(unittest.TestCase):
    def setUp(self):
        self.fixture = canonical_tests.ArchivePreparationTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        self.fixture.add_package()
        self.base = Path(self.fixture.temp.name)
        self.history = self.base / "history"
        self.selected = self.base / "selected"
        self.report = self.base / "reports" / "aggregate.json"
        self.report.parent.mkdir()
        self.patched_packages = patch.object(scheduling, "PACKAGES", ("K7C001", "K7C002"))
        self.patched_packages.start()
        self.addCleanup(self.patched_packages.stop)

    def select(self):
        with contextlib.redirect_stdout(io.StringIO()):
            code = continuation.select_receipts(verify_archive, self.fixture.archive,
                self.history, self.selected, self.report)
        return code, json.loads(self.report.read_text()), json.loads(self.report.with_name("receipt-selection.json").read_text())

    def test_failed_original_does_not_mask_recovered_pass_and_history_is_unchanged(self):
        original = self.fixture.write_receipt("K7C001", self.history / "a-original",
            mutate_receipt=lambda r: r.update(status="failed", return_code=1))
        before = {p.name: p.read_bytes() for p in original.iterdir()}
        self.fixture.write_receipt("K7C001", self.history / "b-recovery")
        self.fixture.write_receipt("K7C002", self.history / "c-other")
        code, report, selection = self.select()
        self.assertEqual(code, 0)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(set(selection["selected_receipts"]), {"K7C001", "K7C002"})
        self.assertEqual(before, {p.name: p.read_bytes() for p in original.iterdir()})
        self.assertEqual(selection["retained_candidates"][0]["disposition"], "failed-or-incomplete-history-retained")

    def test_duplicate_valid_receipts_do_not_double_count_sources_or_endpoints(self):
        self.fixture.write_receipt("K7C001", self.history / "a")
        self.fixture.write_receipt("K7C001", self.history / "b")
        self.fixture.write_receipt("K7C002", self.history / "c")
        code, report, selection = self.select()
        self.assertEqual(code, 0)
        self.assertEqual(report["verified_archive_modules"], 2)
        self.assertEqual(report["verified_final_theorems"], 2)
        self.assertEqual(len(list(self.selected.rglob("receipt.json"))), 2)
        self.assertEqual(sum(r["disposition"] == "valid-duplicate-history-retained" for r in selection["retained_candidates"]), 1)

    def test_changed_log_is_rejected_by_original_gate(self):
        damaged = self.fixture.write_receipt("K7C001", self.history / "a")
        (damaged / "verification.log").write_text("ALL CHECKS PASSED\nmodified\n")
        self.fixture.write_receipt("K7C002", self.history / "b")
        code, report, selection = self.select()
        self.assertEqual(code, 1)
        self.assertEqual(report["verified_packages"], ["K7C002"])
        self.assertEqual(selection["retained_candidates"][0]["disposition"], "rejected-history-retained")

    def test_rejected_claimed_pass_does_not_mask_later_valid_receipt(self):
        bad=self.fixture.write_receipt("K7C001",self.history/"a",
            mutate_report=lambda r:r["phases"]["kernel_replay"].update(status="not-run"))
        before=(bad/"receipt.json").read_bytes()
        self.fixture.write_receipt("K7C001",self.history/"b")
        self.fixture.write_receipt("K7C002",self.history/"c")
        code,report,selection=self.select()
        self.assertEqual(code,0)
        self.assertEqual(report["verified_packages"],["K7C001","K7C002"])
        self.assertEqual(selection["retained_candidates"][0]["disposition"],"rejected-history-retained")
        self.assertEqual((bad/"receipt.json").read_bytes(),before)

    def test_missing_kernel_replay_is_not_promoted(self):
        self.fixture.write_receipt("K7C001", self.history / "a",
            mutate_report=lambda r: r["phases"]["kernel_replay"].update(status="not-run"))
        code, report, _ = self.select()
        self.assertEqual(code, 1)
        self.assertEqual(report["verified_packages"], [])

    def test_incomplete_union_keeps_original_aggregate_failure(self):
        self.fixture.write_receipt("K7C001", self.history / "a")
        code, report, selection = self.select()
        self.assertEqual(code, 1)
        self.assertEqual(report["status"], "failed")
        self.assertEqual(selection["canonical_aggregate_return_code"], 1)

    def test_attempt_requires_explicit_controller_dispatch_before_any_contract_or_build(self):
        with patch.dict("os.environ", {}, clear=True), patch.object(continuation, "original_contract") as contract:
            with self.assertRaisesRegex(ValueError, "explicitly enabled"):
                continuation.attempt(object())
            contract.assert_not_called()


if __name__ == "__main__":
    unittest.main()
