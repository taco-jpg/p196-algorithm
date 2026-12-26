#!/usr/bin/env python3
"""Exercise exact temporary-CI admissions before acquisition; never execute proof tools."""
import copy, hashlib, importlib.util, json, os, re, tempfile, unittest
from pathlib import Path
from unittest import mock
ROOT = Path(__file__).resolve().parents[4]
B = "calculation/direct196_odd_overflow_5c8c"
CONTROL = ROOT / B / "isolated/post36_stage1"
BRANCH = "ci/direct196-forkone-private-5288d7-5c8c105226cc"
PRIOR_BRANCH = "ci/direct196-resume12-404c1512-5c8c105226cc"
RETIRED = "research/direct196-a-suffix-outputs5-5c8c105226cc"
ORIGINAL_POLICY = ROOT / B / "isolated/post17/policy.json"
ORIGINAL_SHA = "9bf38d3cc4716f396a186012be8bc1677309253b4d067b983ed3fdcfa19a7f6c"

def load(name):
    path = CONTROL / name
    spec = importlib.util.spec_from_file_location("temporary_fixture_" + name.removesuffix(".py"), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

class ReachedOriginalInputs(Exception):
    pass

class TemporaryCIAdmissions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = CONTROL / "policy.json"
        cls.raw = cls.path.read_bytes()
        cls.policy = json.loads(cls.raw)
        cls.policy_hash = hashlib.sha256(cls.raw).hexdigest()
        cls.original_raw = ORIGINAL_POLICY.read_bytes()
        cls.original = json.loads(cls.original_raw)
        cls.entry = load("prepare_original314_resume13.py")
        cls.common = load("common_resume13.py")
        cls.prepare = load("prepare_resume13.py")
        cls.resume = load("resume_thirteen.py")

    def env(self, directory, overrides=None):
        result = {
            "GITHUB_REPOSITORY":"taco-jpg/p196-algorithm",
            "GITHUB_REF_NAME":BRANCH,
            "GITHUB_RUN_ATTEMPT":"1",
            "GITHUB_SHA":"fixture-actual-checkout",
            "RUNNER_TEMP":directory,
            "PINS_SHA256":ORIGINAL_SHA,
            "CURRENT_PINS_SHA256":self.policy_hash,
        }
        result.update(overrides or {})
        return result

    def original_admission(self, overrides=None, original=None, raw=None, changed_current=None):
        with tempfile.TemporaryDirectory() as directory:
            values = self.env(directory, overrides)
            actual_read = Path.read_bytes
            def read(path):
                if path == self.path and changed_current is not None:
                    return changed_current
                return actual_read(path)
            with mock.patch.dict(os.environ, values), \
                 mock.patch.object(self.entry.subprocess, "check_output",
                                   return_value="fixture-actual-checkout\n"), \
                 mock.patch.object(Path, "read_bytes", read), \
                 mock.patch.object(self.entry, "inspect_inputs",
                                   side_effect=ReachedOriginalInputs) as inputs:
                before = dict(os.environ)
                try:
                    self.entry.prepare(ROOT, Path(directory) / "out",
                        self.original if original is None else original,
                        self.original_raw if raw is None else raw)
                finally:
                    self.assertEqual(dict(os.environ), before)
                inputs.assert_not_called()

    def current_admission(self, overrides=None, policy=None):
        with tempfile.TemporaryDirectory() as directory:
            values = self.env(directory, dict({"PINS_SHA256":self.policy_hash}, **(overrides or {})))
            with mock.patch.dict(os.environ, values), \
                 mock.patch.object(self.common.subprocess, "check_output",
                                   return_value="fixture-actual-checkout\n"):
                before = dict(os.environ)
                result = self.common.verify(ROOT, Path(directory) / "out", self.path,
                    self.policy if policy is None else policy)
                self.assertEqual(dict(os.environ), before)
                return result

    def test_exact_reserved_original314_guard_reaches_inputs_without_acquisition(self):
        with self.assertRaises(ReachedOriginalInputs):
            self.original_admission()

    def test_retired_ref_is_rejected_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_REF_NAME":RETIRED})

    def test_previous_temporary_ref_is_rejected_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_REF_NAME":PRIOR_BRANCH})

    def test_unrelated_ref_is_rejected_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_REF_NAME":"ci/unrelated"})

    def test_wrong_repository_is_rejected_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_REPOSITORY":"unrelated/repository"})

    def test_second_attempt_is_rejected_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_RUN_ATTEMPT":"2"})

    def test_legacy_policy_branch_is_not_rewritten(self):
        changed = copy.deepcopy(self.original)
        changed["branch"] = BRANCH
        with self.assertRaises(ValueError):
            self.original_admission(original=changed)

    def test_legacy_policy_bytes_are_exact(self):
        with self.assertRaises(ValueError):
            self.original_admission(raw=self.original_raw + b" ")

    def test_current_policy_hash_is_required_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"CURRENT_PINS_SHA256":"0" * 64})

    def test_actual_checkout_is_required_before_original314_acquisition(self):
        with self.assertRaises(ValueError):
            self.original_admission({"GITHUB_SHA":"wrong-checkout"})

    def test_original_validator_pin_is_required_before_original314_acquisition(self):
        changed = copy.deepcopy(self.policy)
        changed["program_sha256"][B + "/isolated/post17/prepare.py"] = "0" * 64
        raw = (json.dumps(changed) + "\n").encode()
        with self.assertRaises(ValueError):
            self.original_admission({"CURRENT_PINS_SHA256":hashlib.sha256(raw).hexdigest()},
                                    changed_current=raw)

    def test_temporary_entry_pin_is_required_before_original314_acquisition(self):
        changed = copy.deepcopy(self.policy)
        changed["program_sha256"][B + "/isolated/post36_stage1/prepare_original314_resume13.py"] = "0" * 64
        raw = (json.dumps(changed) + "\n").encode()
        with self.assertRaises(ValueError):
            self.original_admission({"CURRENT_PINS_SHA256":hashlib.sha256(raw).hexdigest()},
                                    changed_current=raw)

    def test_exact_reserved_current_guard_accepts_all_actual_pinned_sources(self):
        self.assertEqual(self.current_admission(), self.original)

    def test_retired_ref_is_rejected_by_current_guard(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_REF_NAME":RETIRED})

    def test_previous_temporary_ref_is_rejected_by_current_guard(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_REF_NAME":PRIOR_BRANCH})

    def test_unrelated_ref_is_rejected_by_current_guard(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_REF_NAME":"ci/unrelated"})

    def test_current_policy_branch_must_match_reserved_ref(self):
        changed = copy.deepcopy(self.policy)
        changed["branch"] = RETIRED
        with self.assertRaises(ValueError):
            self.current_admission(policy=changed)

    def test_current_guard_rejects_second_attempt(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_RUN_ATTEMPT":"2"})

    def test_current_guard_rejects_wrong_repository(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_REPOSITORY":"unrelated/repository"})

    def test_current_guard_rejects_wrong_policy_hash(self):
        with self.assertRaises(ValueError):
            self.current_admission({"PINS_SHA256":"0" * 64})

    def test_current_guard_rejects_wrong_checkout(self):
        with self.assertRaises(ValueError):
            self.current_admission({"GITHUB_SHA":"wrong-checkout"})

    def test_current_prepare_uses_exact_temporary_common(self):
        module = self.prepare.control(ROOT, self.policy)
        self.assertEqual(Path(module.__file__).resolve(), (CONTROL / "common_resume13.py").resolve())
        self.assertEqual(hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest(),
                         self.policy["program_sha256"][B + "/isolated/post36_stage1/common_resume13.py"])

    def test_original_entry_and_common_files_remain_exact(self):
        pins = {
            B + "/isolated/post17/prepare.py":"a19f464784eef476a7bcf11e2d638328b4beec75015122d6b0469b6894a3e41e",
            B + "/isolated/post36_stage1/common.py":"41ca74f4597ee8e2d0c1626bbd1a4b0de020d049f4f5bb3fece00268ec32e50a",
            B + "/isolated/post36_stage1/prepare.py":"9ec64b6b6312dcec05005f5443b150f14455c86aef2d38746bbc171af0d0ecf5",
            B + "/isolated/post36_stage1/common_temporary.py":"0cb0f67dea0ec74b4a184d00efb461ad64e3c93dbbc1c0ee323d3b7096ff2935",
            B + "/isolated/post36_stage1/prepare_temporary.py":"b042735c30bcf1beba96bcf3dbb736b953d0d77f8f96a3dcb442a872a16f61c1",
            B + "/isolated/post36_stage1/prepare_original314_temporary.py":"0c03c1353a2b474b49bb8f232307639b4b8a0465371549ab527a2a1596a3ad94",
        }
        for path, wanted in pins.items():
            self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), wanted)
            self.assertEqual(self.policy["program_sha256"][path], wanted)
        self.assertEqual(hashlib.sha256(self.original_raw).hexdigest(), ORIGINAL_SHA)

    def test_resume_branch_inverse_rejects_other_names(self):
        prior = self.resume.predecessor_policy(ROOT, self.policy)
        self.assertEqual(prior["branch"], PRIOR_BRANCH)
        self.assertEqual(self.policy["branch"], BRANCH)
        for value in (RETIRED, PRIOR_BRANCH, "ci/unrelated"):
            changed = copy.deepcopy(self.policy)
            changed["branch"] = value
            with self.assertRaises(ValueError):
                self.resume.predecessor_policy(ROOT, changed)

    def test_complete_workflow_entry_route_and_policy_pins_match(self):
        workflow = (ROOT / ".github/workflows/research-direct196-a-post36-stage1-isolated.yml").read_text()
        self.assertEqual(re.findall(r"branches: \[([^\]]+)\]", workflow), [BRANCH])
        self.assertIn("PINS_SHA256: " + self.policy_hash, workflow)
        self.assertIn("CURRENT_PINS_SHA256: " + self.policy_hash, workflow)
        self.assertIn('python3 -B "$CONTROL/prepare_original314_resume13.py"', workflow)
        self.assertIn('python3 -B "$CONTROL/prepare_resume13.py"', workflow)
        self.assertIn('python3 -B "$CONTROL/resume_thirteen.py"', workflow)
        self.assertNotIn('python3 -B "$OLD_CONTROL/prepare.py"', workflow)
        self.assertNotIn('python3 -B "$CONTROL/prepare.py"', workflow)
        runner = (CONTROL / "run.py").read_text()
        self.assertIn(B + "/isolated/post36_stage1/prepare_resume13.py", runner)
        self.assertNotIn(B + "/isolated/post36_stage1/prepare.py", runner)
        output = (ROOT / ".github/workflows/research-direct196-a-post36-stage1-outputs.yml").read_text()
        self.assertIn("workflow_dispatch", output)
        self.assertNotIn("  push:", output)

if __name__ == "__main__":
    unittest.main()
