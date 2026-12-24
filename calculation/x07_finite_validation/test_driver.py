"""Regression checks for orchestration integrity; these are not Lean receipts."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("x07_finite_driver", HERE / "driver.py")
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class AxiomAuditTests(unittest.TestCase):
    allowed = {"propext", "Quot.sound", "Classical.choice"}

    def test_exact_endpoint_set_and_wrapped_output(self):
        text = ("'Example.a' depends on axioms: [propext,\n Classical.choice]\n"
                "'Example.b' does not depend on any axioms\n")
        self.assertEqual(driver.parse_axioms(text, ["Example.a", "Example.b"], self.allowed),
                         {"Example.a": ["propext", "Classical.choice"], "Example.b": []})

    def test_missing_endpoint_rejected(self):
        with self.assertRaises(ValueError):
            driver.parse_axioms("'Example.a' does not depend on any axioms\n",
                                ["Example.a", "Example.b"], self.allowed)

    def test_extra_endpoint_rejected(self):
        with self.assertRaises(ValueError):
            driver.parse_axioms("'Example.a' does not depend on any axioms\n"
                                "'Example.b' does not depend on any axioms\n",
                                ["Example.a"], self.allowed)

    def test_disallowed_and_sorry_axioms_rejected(self):
        for axiom in ("unexpectedAxiom", "sorryAx"):
            with self.subTest(axiom=axiom), self.assertRaises(ValueError):
                driver.parse_axioms("'Example.a' depends on axioms: [" + axiom + "]\n",
                                    ["Example.a"], self.allowed)

    def test_conflicting_duplicate_output_rejected(self):
        with self.assertRaises(ValueError):
            driver.parse_axioms("'Example.a' depends on axioms: [propext]\n"
                                "'Example.a' does not depend on any axioms\n",
                                ["Example.a"], self.allowed)


class RecoveryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.artifact = self.root / "artifact"
        self.module = "P196.Example.Dependency"
        self.source_path = self.artifact / "lean/P196/Example/Dependency.lean"
        self.object_path = self.source_path.with_suffix(".olean")
        self.trace_path = self.source_path.with_suffix(".trace")
        self.source_path.parent.mkdir(parents=True)
        self.source_path.write_bytes(b"import Lean\n")
        self.object_path.write_bytes(b"synthetic-object-for-recovery-unit-test-only")
        self.trace_path.write_bytes(b"synthetic-trace")
        self.current = self.root / "checkout.lean"
        self.current.write_bytes(self.source_path.read_bytes())
        self.toolchain = "leanprover/lean4:v4.19.0"
        digest = hashlib.sha256(self.toolchain.encode())
        digest.update(self.object_path.read_bytes())
        digest.update(self.trace_path.read_bytes())
        key = digest.hexdigest()
        files = [{"path": path.relative_to(self.artifact).as_posix(),
                  "sha256": driver.sha(path), "bytes": path.stat().st_size}
                 for path in (self.source_path, self.object_path, self.trace_path)]
        self.record = {"module": self.module, "imports": [], "files": files,
                       "source_sha256": driver.sha(self.source_path),
                       "olean_sha256": driver.sha(self.object_path),
                       "computed_kernel_key": key, "reported_kernel_key": key,
                       "current_gate_kernel_acceptance": True,
                       "fresh_replay_status": "current_gate_fresh_replay_passed"}
        self.report = {"source_modules_sha256": {self.module: driver.sha(self.source_path)},
                       "phases": {"kernel_replay": {"accepted_module_keys": {self.module: key}}}}

    def validate(self):
        return driver.validate_export_record(self.record, self.artifact, self.current,
                                             [], self.report, self.toolchain)

    def test_valid_historical_acceptance_is_not_new_acceptance(self):
        result = self.validate()
        self.assertTrue(result["historical_current_gate_acceptance"])
        self.assertFalse(result["fresh_acceptance_in_this_job"])
        self.assertEqual(result["reuse_status"], "dependency_object_recovery_only")

    def test_unselected_cached_dependency_keeps_provenance(self):
        self.record["current_gate_kernel_acceptance"] = False
        self.record["reported_kernel_key"] = None
        self.record["fresh_replay_status"] = "not_claimed"
        self.report["phases"]["kernel_replay"]["accepted_module_keys"] = {}
        result = self.validate()
        self.assertFalse(result["historical_current_gate_acceptance"])
        self.assertFalse(result["fresh_acceptance_in_this_job"])

    def test_changed_current_source_rejected(self):
        self.current.write_bytes(b"import Init\n")
        with self.assertRaises(ValueError):
            self.validate()

    def test_changed_object_rejected(self):
        self.object_path.write_bytes(b"changed")
        with self.assertRaises(ValueError):
            self.validate()

    def test_false_acceptance_key_rejected(self):
        self.report["phases"]["kernel_replay"]["accepted_module_keys"][self.module] = "0" * 64
        with self.assertRaises(ValueError):
            self.validate()

    def test_dependency_list_mismatch_rejected(self):
        self.record["imports"] = ["P196.Different.Dependency"]
        with self.assertRaises(ValueError):
            self.validate()

    def test_wrong_toolchain_key_rejected(self):
        self.toolchain = "leanprover/lean4:v4.18.0"
        with self.assertRaises(ValueError):
            self.validate()

    def test_artifact_path_escape_rejected(self):
        with self.assertRaises(ValueError):
            driver.safe_child(self.artifact, "../outside")

    def test_unmanifested_trace_rejected(self):
        self.record["files"] = [item for item in self.record["files"]
                                if not item["path"].endswith(".trace")]
        with self.assertRaises(ValueError):
            self.validate()


class AssignmentTests(unittest.TestCase):
    def test_exact_61_leaf_assignment(self):
        plan = json.loads((HERE / "plan.json").read_text())
        driver.validate_plan(plan)
        self.assertEqual(sorted(item["rows"] for item in plan["leaves"]).count(57), 6)
        self.assertEqual(sum(item["rows"] for item in plan["leaves"]
                             if item["family"] == "local"), 1761)

    def test_duplicate_assignment_rejected(self):
        plan = json.loads((HERE / "plan.json").read_text())
        changed = copy.deepcopy(plan)
        changed["shards"][0]["leaves"][0] = changed["shards"][1]["leaves"][0]
        with self.assertRaises(ValueError):
            driver.validate_plan(changed)

    def test_module_path_escape_rejected(self):
        with self.assertRaises(ValueError):
            driver.module_rel("P196.../bad")


if __name__ == "__main__":
    unittest.main()
