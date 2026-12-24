"""Exercise fail-closed publication gates without network, Git writes or Lean."""
import copy
import importlib.util
from pathlib import Path
import unittest

PATH = Path(__file__).resolve().parents[1] / "calculation/direct196_odd_overflow_5c8c/publication/publish_checked_catalog.py"
spec = importlib.util.spec_from_file_location("a85_publication_test", PATH)
publication = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publication)


class PublicationReceiptTests(unittest.TestCase):
    def receipt(self):
        return {
            "status": "PASS", "source_commit": "fixture", "checked_out_commit": "fixture",
            "invocations": [{"phase": phase, "status": "COMPLETED", "returncode": 0}
                            for phase in ("tests", "write", "check", "references", "checkpoints", "preservation")],
            "declared_outputs": ["fixture" + str(i) for i in range(14)],
            "obsolete_outputs": [], "unexpected_changed_paths": [],
            "missing_outputs": [], "undeleted_obsolete_outputs": [], "head_unchanged": True,
        }

    def check(self, receipt):
        publication.check_receipt(receipt, "fixture", ["fixture" + str(i) for i in range(14)], [])

    def test_exact_passed_scope(self):
        self.check(self.receipt())

    def test_each_failed_or_missing_gate_is_rejected(self):
        for index in range(6):
            with self.subTest(index=index):
                bad = self.receipt()
                bad["invocations"][index]["returncode"] = 1
                with self.assertRaises(ValueError):
                    self.check(bad)
                bad = self.receipt()
                del bad["invocations"][index]
                with self.assertRaises(ValueError):
                    self.check(bad)

    def test_wrong_checkout_or_nonoutput_mutation_is_rejected(self):
        for key, value in (
                ("status", "FAILED"), ("source_commit", "different"),
                ("checked_out_commit", "different"), ("head_unchanged", False),
                ("unexpected_changed_paths", ["lean/P196/Changed.lean"]),
                ("missing_outputs", ["fixture0"]),
                ("undeleted_obsolete_outputs", ["old"]),
                ("declared_outputs", ["fixture0"])):
            with self.subTest(key=key):
                bad = self.receipt()
                bad[key] = value
                with self.assertRaises(ValueError):
                    self.check(bad)

    def test_proof_scope_does_not_accept_fresh_or_partial_replay(self):
        good = {
            "status": "passed", "errors": [], "source_commit": publication.PROOF_SOURCE,
            "phases": {phase: {"status": "passed"}
                       for phase in ("rules", "build", "kernel_replay", "axioms")},
            "requested_build_modules": ["Fixture" + str(i) for i in range(85)],
            "requested_audit_projects": ["Direct196FullAContinuation", "Direct196Overflow"],
            "endpoint_audits": [{} for _ in range(172)],
        }
        good["phases"]["kernel_replay"].update(
            accepted_unchanged_count=85, requested_replay_count=0, incomplete_count=0)
        publication.check_proof(good)
        for key, value in (("accepted_unchanged_count", 84), ("requested_replay_count", 1),
                           ("incomplete_count", 1)):
            bad = copy.deepcopy(good)
            bad["phases"]["kernel_replay"][key] = value
            with self.assertRaises(ValueError):
                publication.check_proof(bad)


if __name__ == "__main__":
    unittest.main()
