#!/usr/bin/env python3
"""Original partial-phase and exact-policy regressions; no proof action is invoked."""
import copy, hashlib, importlib.util, json, os, tempfile, unittest
from pathlib import Path
from unittest import mock
ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate4_partial_original"
FOUR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate3_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_partial_resume", CONTROL / "resume_nine_run_partial.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class PartialContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate5/policy.original.json").read_bytes())
        cls.original_policy = resume.predecessor_policy(ROOT, cls.policy)
        cls.old = resume.old_helper(ROOT, cls.policy)
        cls.records = {}
        for name, pin in cls.policy["resume_nine_run_partial"]["files"].items():
            if name.endswith(".json"):
                data = (ORIGINAL / name).read_bytes()
                assert len(data) == pin["bytes"] and hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.four = {}
        for name, pin in cls.original_policy["resume_four"]["files"].items():
            if name.endswith(".json"):
                data = (FOUR / name).read_bytes()
                assert len(data) == pin["bytes"] and hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.four[name] = json.loads(data)
        cls.leaves = cls.old.validate_contracts(cls.four, cls.four["policy.json"],
                                               cls.four["runtime.json"], cls.original_policy)
        cls.runtime = cls.records["runtime.json"]

    def check(self, case=None):
        values = [copy.deepcopy(x) for x in
                  (self.records, self.original_policy, self.runtime, self.policy, self.leaves)]
        if case:
            current = values[case["group"]]
            for key in case["path"][:-1]:
                current = current[key]
            current[case["path"][-1]] = copy.deepcopy(case["value"])
            if case["group"] == 0 and case["path"][0] == resume.NODE + "target-0.json":
                native = values[0][resume.NODE + "target-0.json"]
                local = values[0][resume.NODE + "execution.json"]
                local["targets"][resume.PARTIAL_MODULE] = copy.deepcopy(native)
                local["actions"] = [copy.deepcopy(native[k]) for k in resume.PHASE_LOGS]
                if case["path"][1] in resume.PHASE_LOGS:
                    values[3]["resume_nine_run_partial"]["successful_actions"] = copy.deepcopy(local["actions"])
            if case["group"] == 0 and case["path"][:2] == [resume.NODE + "execution.json", "full_type_audit"]:
                values[3]["resume_nine_run_partial"]["failed_action"] = copy.deepcopy(
                    values[0][resume.NODE + "execution.json"]["full_type_audit"])
        resume.predecessor_policy(ROOT, values[3])
        return resume.validate_contracts(*values)

    def test_original_three_phases_pass_without_full_acceptance(self):
        native = self.check()
        self.assertEqual(native["module"], resume.PARTIAL_MODULE)
        self.assertEqual(len(native["endpoints"]), 5)
        self.assertEqual(self.records["execution.json"]["completed_targets"], list(resume.MODULES))
        self.assertEqual(self.records[resume.NODE + "execution.json"]["full_type_audit"]["status"], "failed")

    def test_actual_predecessor_validator_and_policy_interface(self):
        normalized = resume.predecessor_policy(ROOT, self.policy)
        self.assertEqual(normalized, self.records["policy.json"])
        self.assertEqual(self.old.validate_contracts(self.four, self.four["policy.json"],
                                                    self.four["runtime.json"], normalized), self.leaves)
        self.assertEqual(sum(len(x["endpoints"]) for x in self.leaves.values()), 9)

    def test_exact_member_scope(self):
        texts, binaries = resume.fixed_members()
        self.assertEqual((len(texts), len(binaries)), (20, 1))
        self.assertEqual(texts | binaries, set(self.policy["resume_nine_run_partial"]["files"]))

    def test_exact_namespace_inverses(self):
        for repair in resume.AUDIT_REPAIRS:
            name = repair["module"]
            data = (ROOT / self.policy["targets"][name]["audit_file"]).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), repair["new_sha256"])
            addition = (b"open Direct196Overflow.AZeroZeroOneNineTail (ZeroOneTail)\n"
                        b"open Direct196Overflow.AZeroAbsorbingHigh (HighTrapped)\n") if name == resume.PARTIAL_MODULE else b"open Direct196Overflow\n"
            self.assertEqual(data.count(addition), 1)
            self.assertEqual(hashlib.sha256(data.replace(addition, b"", 1)).hexdigest(), repair["old_sha256"])

    def phase_copy_fixture(self, root):
        out, node = root / "out", root / "out/targets/04_AZeroZeroOneNineRun"
        node.mkdir(parents=True)
        original = out / "partial_resume/original"
        for filename in ["target-0.json", "AuditTarget0.lean"] + list(resume.PHASE_LOGS.values()):
            source = ORIGINAL / resume.NODE / filename
            target = original / resume.NODE / filename
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())
        return out, node

    def test_reuse_copies_exact_original_phase_files_only(self):
        with tempfile.TemporaryDirectory() as directory:
            out, node = self.phase_copy_fixture(Path(directory))
            native = self.check()
            local = resume.reuse_partial_local(out, node, self.policy, native)
            self.assertEqual(local["actions"], self.records[resume.NODE + "execution.json"]["actions"])
            self.assertEqual(local["targets"][resume.PARTIAL_MODULE], native)
            self.assertEqual(local["status"], "running")
            self.assertNotIn("full_type_audit", local)
            self.assertFalse((out / "payload").exists())
            self.assertEqual(set(x.name for x in node.iterdir()),
                             {"target-0.json", "AuditTarget0.lean"} | set(resume.PHASE_LOGS.values()))
            for file in node.iterdir():
                self.assertEqual(file.read_bytes(), (ORIGINAL / resume.NODE / file.name).read_bytes())

    def test_reuse_cannot_overwrite_any_phase_file(self):
        with tempfile.TemporaryDirectory() as directory:
            out, node = self.phase_copy_fixture(Path(directory))
            native = self.check()
            resume.reuse_partial_local(out, node, self.policy, native)
            before = {p.name:p.read_bytes() for p in node.iterdir()}
            with self.assertRaises(FileExistsError):
                resume.reuse_partial_local(out, node, self.policy, native)
            self.assertEqual(before, {p.name:p.read_bytes() for p in node.iterdir()})

    def test_original_and_transport_api_identities(self):
        for kind, prefix in (("original", "native"), ("transport", "transport")):
            cfg = self.policy["resume_nine_run_partial"][kind]
            a = json.loads((ORIGINAL / (prefix + ".artifacts.json")).read_bytes())["artifacts"][0]
            r = json.loads((ORIGINAL / (prefix + ".run.json")).read_bytes())
            j = json.loads((ORIGINAL / (prefix + ".jobs.json")).read_bytes())["jobs"][0]
            self.old.check_api(a, r, j, cfg)
            bad = copy.deepcopy(a)
            bad["digest"] = "sha256:" + "0" * 64
            with self.assertRaises(ValueError):
                self.old.check_api(bad, r, j, cfg)

    def test_partial_staging_never_claims_full_acceptance(self):
        with mock.patch.dict(os.environ, {"GITHUB_SHA":"fixture", "PINS_SHA256":"fixture"}):
            record = resume.partial_stage_record(self.policy, self.check())
        self.assertEqual(record["original_successful_actions"], 3)
        self.assertFalse(record["full_type_contract_complete"])
        self.assertFalse(record["new_mathematical_acceptance_claimed"])
        self.assertEqual(record["Lean_invocations"], 0)
        self.assertEqual(record["successful_actions_repeated"], 0)

    def test_base_policy_bytes_are_required(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / resume.BASE_POLICY
            path.parent.mkdir(parents=True)
            path.write_bytes((ROOT / resume.BASE_POLICY).read_bytes() + b"\n")
            with self.assertRaises(ValueError):
                resume.predecessor_policy(root, self.policy)

    def test_original323_context_is_identical(self):
        self.assertEqual((ORIGINAL / "accepted_inputs.json").read_bytes(),
                         (FOUR / "accepted_inputs.json").read_bytes())
        self.assertEqual(len(self.records["accepted_inputs.json"]), 323)

CASES = json.loads(r'''[
  {
    "name": "global_source_commit",
    "group": 0,
    "path": [
      "execution.json",
      "source_commit"
    ],
    "value": "0000000000000000000000000000000000000000"
  },
  {
    "name": "global_run_id",
    "group": 0,
    "path": [
      "execution.json",
      "run_id"
    ],
    "value": "1"
  },
  {
    "name": "global_run_attempt",
    "group": 0,
    "path": [
      "execution.json",
      "run_attempt"
    ],
    "value": 2
  },
  {
    "name": "global_policy_sha256",
    "group": 0,
    "path": [
      "execution.json",
      "policy_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "global_status",
    "group": 0,
    "path": [
      "execution.json",
      "status"
    ],
    "value": "ISOLATED_ACCEPTANCE"
  },
  {
    "name": "global_active_target",
    "group": 0,
    "path": [
      "execution.json",
      "active_target"
    ],
    "value": "P196.Direct196Overflow.AZeroZeroOneNineExit"
  },
  {
    "name": "global_accepted_inputs",
    "group": 0,
    "path": [
      "execution.json",
      "accepted_inputs"
    ],
    "value": 322
  },
  {
    "name": "global_accepted_provenance_counts",
    "group": 0,
    "path": [
      "execution.json",
      "accepted_provenance_counts"
    ],
    "value": {}
  },
  {
    "name": "global_utility_sha256",
    "group": 0,
    "path": [
      "execution.json",
      "utility_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "global_canonical_full_gate_pass",
    "group": 0,
    "path": [
      "execution.json",
      "canonical_full_gate_pass"
    ],
    "value": true
  },
  {
    "name": "global_native_ledger_entries_created",
    "group": 0,
    "path": [
      "execution.json",
      "native_ledger_entries_created"
    ],
    "value": true
  },
  {
    "name": "global_accepted_dependency_compilation",
    "group": 0,
    "path": [
      "execution.json",
      "accepted_dependency_compilation"
    ],
    "value": true
  },
  {
    "name": "global_accepted_dependency_replay",
    "group": 0,
    "path": [
      "execution.json",
      "accepted_dependency_replay"
    ],
    "value": true
  },
  {
    "name": "global_p196_status",
    "group": 0,
    "path": [
      "execution.json",
      "p196_status"
    ],
    "value": "PROVED"
  },
  {
    "name": "global_original_completed_actions_reused",
    "group": 0,
    "path": [
      "execution.json",
      "original_completed_actions_reused"
    ],
    "value": 15
  },
  {
    "name": "global_original_actions_repeated",
    "group": 0,
    "path": [
      "execution.json",
      "original_actions_repeated"
    ],
    "value": 1
  },
  {
    "name": "global_completed_targets",
    "group": 0,
    "path": [
      "execution.json",
      "completed_targets"
    ],
    "value": []
  },
  {
    "name": "global_completed_full_type_audits",
    "group": 0,
    "path": [
      "execution.json",
      "completed_full_type_audits"
    ],
    "value": []
  },
  {
    "name": "global_reused_native_modules",
    "group": 0,
    "path": [
      "execution.json",
      "reused_native_modules"
    ],
    "value": []
  },
  {
    "name": "global_fresh_native_modules",
    "group": 0,
    "path": [
      "execution.json",
      "fresh_native_modules"
    ],
    "value": [
      "P196.Direct196Overflow.AZeroZeroOneNineRun"
    ]
  },
  {
    "name": "global_new_mathematical_targets",
    "group": 0,
    "path": [
      "execution.json",
      "new_mathematical_targets"
    ],
    "value": []
  },
  {
    "name": "global_cumulative_source_successors",
    "group": 0,
    "path": [
      "execution.json",
      "cumulative_source_successors"
    ],
    "value": [
      "P196.Direct196Overflow.AZeroZeroOneNineRun"
    ]
  },
  {
    "name": "global_context_revalidation_targets",
    "group": 0,
    "path": [
      "execution.json",
      "context_revalidation_targets"
    ],
    "value": [
      "P196.Direct196Overflow.AZeroZeroOneNineRun"
    ]
  },
  {
    "name": "global_missing_original",
    "group": 0,
    "path": [
      "execution.json",
      "targets"
    ],
    "value": {}
  },
  {
    "name": "native_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "status"
    ],
    "value": "failed"
  },
  {
    "name": "native_stage",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "stage"
    ],
    "value": "build"
  },
  {
    "name": "native_module",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "module"
    ],
    "value": "P196.Wrong"
  },
  {
    "name": "native_source_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "source_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "native_object_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "native_endpoints",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoints"
    ],
    "value": []
  },
  {
    "name": "native_completed_predecessors",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "completed_predecessors"
    ],
    "value": [
      "P196.Direct196Overflow.AZeroZeroOneNineRun"
    ]
  },
  {
    "name": "native_predecessor_objects",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "predecessor_objects"
    ],
    "value": {
      "P196.Direct196Overflow.AZeroZeroOneNineRun": "0000000000000000000000000000000000000000000000000000000000000000"
    }
  },
  {
    "name": "native_source_unchanged",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "source_unchanged"
    ],
    "value": false
  },
  {
    "name": "native_object_unchanged",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "object_unchanged"
    ],
    "value": false
  },
  {
    "name": "native_object_unchanged_after_replay",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "object_unchanged_after_replay"
    ],
    "value": false
  },
  {
    "name": "native_strict_object_and_replayed_object_identical",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "strict_object_and_replayed_object_identical"
    ],
    "value": false
  },
  {
    "name": "native_axioms",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "axioms"
    ],
    "value": {}
  },
  {
    "name": "native_build_axioms",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build_axioms"
    ],
    "value": {}
  },
  {
    "name": "build_name",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "name"
    ],
    "value": "wrong-action"
  },
  {
    "name": "build_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "status"
    ],
    "value": "failed"
  },
  {
    "name": "build_exit_code",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "exit_code"
    ],
    "value": 1
  },
  {
    "name": "build_wall_timeout",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "wall_timeout"
    ],
    "value": true
  },
  {
    "name": "build_LEAN_NUM_THREADS",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "LEAN_NUM_THREADS"
    ],
    "value": "2"
  },
  {
    "name": "build_cpu_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "cpu_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "build_wall_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "wall_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "build_address_space_limit_bytes",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "address_space_limit_bytes"
    ],
    "value": 8589934593
  },
  {
    "name": "build_cpu_affinity",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "cpu_affinity"
    ],
    "value": []
  },
  {
    "name": "build_cwd",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "cwd"
    ],
    "value": "/different"
  },
  {
    "name": "build_LEAN_PATH",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "LEAN_PATH"
    ],
    "value": "/different"
  },
  {
    "name": "build_log",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "log"
    ],
    "value": "/different.log"
  },
  {
    "name": "build_log_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "log_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "build_command",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "build",
      "command"
    ],
    "value": [
      "unapproved"
    ]
  },
  {
    "name": "replay_name",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "name"
    ],
    "value": "wrong-action"
  },
  {
    "name": "replay_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "status"
    ],
    "value": "failed"
  },
  {
    "name": "replay_exit_code",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "exit_code"
    ],
    "value": 1
  },
  {
    "name": "replay_wall_timeout",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "wall_timeout"
    ],
    "value": true
  },
  {
    "name": "replay_LEAN_NUM_THREADS",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "LEAN_NUM_THREADS"
    ],
    "value": "2"
  },
  {
    "name": "replay_cpu_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "cpu_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "replay_wall_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "wall_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "replay_address_space_limit_bytes",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "address_space_limit_bytes"
    ],
    "value": 8589934593
  },
  {
    "name": "replay_cpu_affinity",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "cpu_affinity"
    ],
    "value": []
  },
  {
    "name": "replay_cwd",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "cwd"
    ],
    "value": "/different"
  },
  {
    "name": "replay_LEAN_PATH",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "LEAN_PATH"
    ],
    "value": "/different"
  },
  {
    "name": "replay_log",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "log"
    ],
    "value": "/different.log"
  },
  {
    "name": "replay_log_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "log_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "replay_command",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "replay",
      "command"
    ],
    "value": [
      "unapproved"
    ]
  },
  {
    "name": "endpoint_audit_name",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "name"
    ],
    "value": "wrong-action"
  },
  {
    "name": "endpoint_audit_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "status"
    ],
    "value": "failed"
  },
  {
    "name": "endpoint_audit_exit_code",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "exit_code"
    ],
    "value": 1
  },
  {
    "name": "endpoint_audit_wall_timeout",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "wall_timeout"
    ],
    "value": true
  },
  {
    "name": "endpoint_audit_LEAN_NUM_THREADS",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "LEAN_NUM_THREADS"
    ],
    "value": "2"
  },
  {
    "name": "endpoint_audit_cpu_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "cpu_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "endpoint_audit_wall_limit_seconds",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "wall_limit_seconds"
    ],
    "value": 1201
  },
  {
    "name": "endpoint_audit_address_space_limit_bytes",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "address_space_limit_bytes"
    ],
    "value": 8589934593
  },
  {
    "name": "endpoint_audit_cpu_affinity",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "cpu_affinity"
    ],
    "value": []
  },
  {
    "name": "endpoint_audit_cwd",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "cwd"
    ],
    "value": "/different"
  },
  {
    "name": "endpoint_audit_LEAN_PATH",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "LEAN_PATH"
    ],
    "value": "/different"
  },
  {
    "name": "endpoint_audit_log",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "log"
    ],
    "value": "/different.log"
  },
  {
    "name": "endpoint_audit_log_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "log_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "endpoint_audit_command",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/target-0.json",
      "endpoint_audit",
      "command"
    ],
    "value": [
      "unapproved"
    ]
  },
  {
    "name": "local_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "status"
    ],
    "value": "ISOLATED_ACCEPTANCE"
  },
  {
    "name": "local_completed_targets",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "completed_targets"
    ],
    "value": []
  },
  {
    "name": "local_targets",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "targets"
    ],
    "value": {}
  },
  {
    "name": "local_actions",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "actions"
    ],
    "value": []
  },
  {
    "name": "failed_fourth_name",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "name"
    ],
    "value": "different-audit"
  },
  {
    "name": "failed_fourth_status",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "status"
    ],
    "value": "passed"
  },
  {
    "name": "failed_fourth_exit_code",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "exit_code"
    ],
    "value": 0
  },
  {
    "name": "failed_fourth_wall_timeout",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "wall_timeout"
    ],
    "value": true
  },
  {
    "name": "failed_fourth_log_sha256",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "log_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "failed_fourth_command",
    "group": 0,
    "path": [
      "targets/04_AZeroZeroOneNineRun/execution.json",
      "full_type_audit",
      "command"
    ],
    "value": [
      "unapproved"
    ]
  },
  {
    "name": "runtime_compiler_sha256",
    "group": 2,
    "path": [
      "compiler_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "runtime_checker_sha256",
    "group": 2,
    "path": [
      "checker_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "runtime_not_passed",
    "group": 2,
    "path": [
      "status"
    ],
    "value": "failed"
  },
  {
    "name": "record_original_policy_changed",
    "group": 0,
    "path": [
      "policy.json",
      "runtime",
      "toolchain"
    ],
    "value": "other"
  },
  {
    "name": "argument_original_policy_changed",
    "group": 1,
    "path": [
      "runtime",
      "toolchain"
    ],
    "value": "other"
  },
  {
    "name": "wrong_partial_module",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "module"
    ],
    "value": "P196.Wrong"
  },
  {
    "name": "wrong_previous_policy_file",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "previous_policy_file"
    ],
    "value": "different"
  },
  {
    "name": "wrong_previous_policy_hash",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "previous_policy_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "undeclared_audit_repairs",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "audit_repairs"
    ],
    "value": []
  },
  {
    "name": "partial_pin_source_sha256",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "source_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "partial_pin_object_sha256",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "partial_pin_expected_axioms",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "expected_axioms"
    ],
    "value": {}
  },
  {
    "name": "partial_pin_original_audit_sha256",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "original_audit_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "partial_pin_resumed_audit_sha256",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "resumed_audit_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "partial_pin_source_member",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "source_member"
    ],
    "value": "different"
  },
  {
    "name": "partial_pin_object_member",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "object_member"
    ],
    "value": "different"
  },
  {
    "name": "partial_pin_target_receipt",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "target_receipt"
    ],
    "value": "different"
  },
  {
    "name": "partial_pin_local_receipt",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "local_receipt"
    ],
    "value": "different"
  },
  {
    "name": "partial_pin_original_audit_member",
    "group": 3,
    "path": [
      "resume_nine_run_partial",
      "target",
      "original_audit_member"
    ],
    "value": "different"
  },
  {
    "name": "current_source_changed",
    "group": 3,
    "path": [
      "targets",
      "P196.Direct196Overflow.AZeroZeroOneNineRun",
      "source_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "current_audit_changed",
    "group": 3,
    "path": [
      "targets",
      "P196.Direct196Overflow.AZeroZeroOneNineRun",
      "audit_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "pending_prefix_audit_changed",
    "group": 3,
    "path": [
      "targets",
      "P196.Direct196Overflow.AZeroFourteenPrefixRoom",
      "audit_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "unlisted_program",
    "group": 3,
    "path": [
      "program_sha256",
      "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/resume_four.py"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "changed_scope",
    "group": 3,
    "path": [
      "scope",
      "closure_modules"
    ],
    "value": 362
  },
  {
    "name": "previous_leaf_AZeroZeroOneNineExit",
    "group": 4,
    "path": [
      "P196.Direct196Overflow.AZeroZeroOneNineExit",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "previous_leaf_AZeroZeroOneNineBalance",
    "group": 4,
    "path": [
      "P196.Direct196Overflow.AZeroZeroOneNineBalance",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "previous_leaf_AZeroZeroOneNineTail",
    "group": 4,
    "path": [
      "P196.Direct196Overflow.AZeroZeroOneNineTail",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "previous_leaf_AZeroZeroOneFullExit",
    "group": 4,
    "path": [
      "P196.Direct196Overflow.AZeroZeroOneFullExit",
      "object_sha256"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "nine_audit_program_pin",
    "group": 3,
    "path": [
      "program_sha256",
      "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/audits/AZeroZeroOneNineRun.lean"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  },
  {
    "name": "prefix_audit_program_pin",
    "group": 3,
    "path": [
      "program_sha256",
      "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/audits/AZeroFourteenPrefixRoom.lean"
    ],
    "value": "0000000000000000000000000000000000000000000000000000000000000000"
  }
]''')

def make_rejection(case):
    def test(self):
        with self.assertRaises((ValueError, KeyError)):
            self.check(case)
    return test

for case in CASES:
    setattr(PartialContractTests, "test_reject_" + case["name"], make_rejection(case))

if __name__ == "__main__":
    unittest.main()
