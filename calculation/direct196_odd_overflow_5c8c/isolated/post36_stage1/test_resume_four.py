#!/usr/bin/env python3
"""Rejection fixtures for four original stage1 contracts and one exact projection repair."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate3_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_four.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post36_stage1_gate4/policy.original.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_four"]["files"].items():
            if name.endswith(".json"):
                path = ORIGINAL / name
                data = path.read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.old_policy = cls.records["policy.json"]
        cls.runtime = cls.records["runtime.json"]

    def check(self, mutate=None):
        records = copy.deepcopy(self.records)
        old_policy = copy.deepcopy(self.old_policy)
        runtime = copy.deepcopy(self.runtime)
        policy = copy.deepcopy(self.policy)
        if mutate:
            mutate(records, old_policy, runtime, policy)
        return resume.validate_contracts(records, old_policy, runtime, policy)

    def test_original_four_contracts_pass(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 9)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (50, 4))
        self.assertEqual(text | binary, set(self.policy["resume_four"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_four"]["original"]
        a = {"id": e["artifact_id"], "name": e["artifact_name"],
             "size_in_bytes": e["artifact_bytes"], "digest": "sha256:" + e["artifact_sha256"],
             "expired": False, "workflow_run": {"id": e["run_id"], "head_sha": e["source_commit"]}}
        r = {"id": e["run_id"], "head_sha": e["source_commit"], "run_attempt": 1,
             "status": "completed", "conclusion": "failure"}
        j = {"id": e["job_id"], "run_id": e["run_id"], "status": "completed", "conclusion": "failure"}
        resume.check_api(a, r, j, e)
        for obj, key, value in ((a,"expired",True),(a,"digest","sha256:"+"0"*64),
                                (r,"run_attempt",2),(r,"conclusion","success"),
                                (j,"id",e["job_id"]+1)):
            changed = copy.deepcopy((a,r,j))
            index = 0 if obj is a else 1 if obj is r else 2
            changed[index][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                resume.check_api(*changed,e)

def set_value(container, path, value):
    for key in path[:-1]:
        container = container[key]
    container[path[-1]] = value

SYNCHRONIZED = {"targets/00_AZeroZeroOneNineExit/target-0.json": ["targets/00_AZeroZeroOneNineExit/execution.json", "P196.Direct196Overflow.AZeroZeroOneNineExit"], "targets/01_AZeroZeroOneNineBalance/target-0.json": ["targets/01_AZeroZeroOneNineBalance/execution.json", "P196.Direct196Overflow.AZeroZeroOneNineBalance"], "targets/02_AZeroZeroOneNineTail/target-0.json": ["targets/02_AZeroZeroOneNineTail/execution.json", "P196.Direct196Overflow.AZeroZeroOneNineTail"], "targets/03_AZeroZeroOneFullExit/target-0.json": ["targets/03_AZeroZeroOneFullExit/execution.json", "P196.Direct196Overflow.AZeroZeroOneFullExit"]}
CASES = {
    "wrong_original_source": [0, ["execution.json", "source_commit"], "0000000000000000000000000000000000000000"],
    "wrong_original_run": [0, ["execution.json", "run_id"], "1"],
    "concealed_whole_failure": [0, ["execution.json", "status"], "ISOLATED_ACCEPTANCE"],
    "wrong_failed_leaf": [0, ["execution.json", "active_target"], "P196.Direct196Overflow.AZeroZeroOneNineExit"],
    "missing_completed_contract": [0, ["execution.json", "completed_targets"], ["P196.Direct196Overflow.AZeroZeroOneNineExit", "P196.Direct196Overflow.AZeroZeroOneNineBalance", "P196.Direct196Overflow.AZeroZeroOneNineTail"]],
    "missing_full_audit": [0, ["execution.json", "completed_full_type_audits"], ["P196.Direct196Overflow.AZeroZeroOneNineBalance", "P196.Direct196Overflow.AZeroZeroOneNineTail", "P196.Direct196Overflow.AZeroZeroOneFullExit"]],
    "wrong_context_count": [0, ["execution.json", "accepted_inputs"], 322],
    "wrong_context_provenance": [0, ["execution.json", "accepted_provenance_counts"], {}],
    "dependency_replay_claim": [0, ["execution.json", "accepted_dependency_replay"], True],
    "dependency_compile_claim": [0, ["execution.json", "accepted_dependency_compilation"], True],
    "canonical_claim": [0, ["execution.json", "canonical_full_gate_pass"], True],
    "ledger_claim": [0, ["execution.json", "native_ledger_entries_created"], True],
    "p196_claim": [0, ["execution.json", "p196_status"], "PROVED"],
    "old_reuse_claim": [0, ["execution.json", "reused_native_modules"], ["P196.Direct196Overflow.AZeroZeroOneNineExit"]],
    "missing_original_fresh": [0, ["execution.json", "fresh_native_modules"], ["P196.Direct196Overflow.AZeroZeroOneNineBalance", "P196.Direct196Overflow.AZeroZeroOneNineTail", "P196.Direct196Overflow.AZeroZeroOneFullExit"]],
    "wrong_original_policy": [0, ["execution.json", "policy_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "wrong_compiler": [2, ["compiler_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "wrong_checker": [2, ["checker_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "changed_original_environment": [1, ["runtime", "toolchain"], "different"],
    "changed_original_base_selection": [1, ["base_selection_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "changed_current_closure": [3, ["scope", "closure_modules"], 362],
    "changed_original_fullhigh_selection": [1, ["input_modules", "fullhigh"], []],
    "wrong_repair_origin": [1, ["targets", "P196.Direct196Overflow.AZeroZeroOneNineRun", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "wrong_repair_result": [3, ["targets", "P196.Direct196Overflow.AZeroZeroOneNineRun", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "changed_original_full_audit": [1, ["targets", "P196.Direct196Overflow.AZeroZeroOneNineRun", "audit_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "changed_current_full_audit": [3, ["targets", "P196.Direct196Overflow.AZeroZeroOneNineRun", "audit_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "undeclared_later_source": [3, ["targets", "P196.Direct196Overflow.AZeroFourteenNineForced", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "missing_source_repair_descriptor": [3, ["resume_four", "source_repairs"], []],
    "wrong_reuse_modules": [3, ["resume_four", "modules"], ["P196.Direct196Overflow.AZeroZeroOneNineBalance", "P196.Direct196Overflow.AZeroZeroOneNineTail", "P196.Direct196Overflow.AZeroZeroOneFullExit"]],
    "undeclared_control_set": [3, ["program_sha256"], {}],
    "m0_wrong_object": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "object_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m0_wrong_source": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m0_source_changed": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "source_unchanged"], False],
    "m0_replayed_object_changed": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "strict_object_and_replayed_object_identical"], False],
    "m0_extra_endpoint": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoints"], ["unreviewed"]],
    "m0_unexpected_predecessor": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "completed_predecessors"], ["unverified"]],
    "m0_wrong_original_build_log": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m0_wrong_original_replay_log": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m0_wrong_new_module_credit": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineExit", "new_module_name"], False],
    "m0_missing_new_endpoints": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineExit", "new_endpoints"], []],
    "m0_invented_retained_endpoint": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineExit", "retained_endpoints"], ["unreviewed"]],
    "m0_full_audit_timeout": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "wall_timeout"], True],
    "m0_build_status": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "status"], "failed"],
    "m0_build_cpu_limit_seconds": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "cpu_limit_seconds"], 1201],
    "m0_build_address_space_limit_bytes": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "address_space_limit_bytes"], 17179869184],
    "m0_build_LEAN_NUM_THREADS": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "LEAN_NUM_THREADS"], "2"],
    "m0_build_command": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "build", "command"], ["false"]],
    "m0_replay_status": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "status"], "failed"],
    "m0_replay_cpu_limit_seconds": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "cpu_limit_seconds"], 1201],
    "m0_replay_address_space_limit_bytes": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "address_space_limit_bytes"], 17179869184],
    "m0_replay_LEAN_NUM_THREADS": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "LEAN_NUM_THREADS"], "2"],
    "m0_replay_command": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "replay", "command"], ["false"]],
    "m0_endpoint_status": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoint_audit", "status"], "failed"],
    "m0_endpoint_cpu_limit_seconds": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoint_audit", "cpu_limit_seconds"], 1201],
    "m0_endpoint_address_space_limit_bytes": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoint_audit", "address_space_limit_bytes"], 17179869184],
    "m0_endpoint_LEAN_NUM_THREADS": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoint_audit", "LEAN_NUM_THREADS"], "2"],
    "m0_endpoint_command": [0, ["targets/00_AZeroZeroOneNineExit/target-0.json", "endpoint_audit", "command"], ["false"]],
    "m0_full_status": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "status"], "failed"],
    "m0_full_cpu_limit_seconds": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "cpu_limit_seconds"], 1201],
    "m0_full_address_space_limit_bytes": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "address_space_limit_bytes"], 17179869184],
    "m0_full_LEAN_NUM_THREADS": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "LEAN_NUM_THREADS"], "2"],
    "m0_full_command": [0, ["targets/00_AZeroZeroOneNineExit/execution.json", "full_type_audit", "command"], ["false"]],
    "m1_wrong_object": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "object_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m1_wrong_source": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m1_source_changed": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "source_unchanged"], False],
    "m1_replayed_object_changed": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "strict_object_and_replayed_object_identical"], False],
    "m1_extra_endpoint": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoints"], ["unreviewed"]],
    "m1_unexpected_predecessor": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "completed_predecessors"], ["unverified"]],
    "m1_wrong_original_build_log": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m1_wrong_original_replay_log": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m1_wrong_new_module_credit": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineBalance", "new_module_name"], False],
    "m1_missing_new_endpoints": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineBalance", "new_endpoints"], []],
    "m1_invented_retained_endpoint": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineBalance", "retained_endpoints"], ["unreviewed"]],
    "m1_full_audit_timeout": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "wall_timeout"], True],
    "m1_build_status": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "status"], "failed"],
    "m1_build_cpu_limit_seconds": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "cpu_limit_seconds"], 1201],
    "m1_build_address_space_limit_bytes": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "address_space_limit_bytes"], 17179869184],
    "m1_build_LEAN_NUM_THREADS": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "LEAN_NUM_THREADS"], "2"],
    "m1_build_command": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "build", "command"], ["false"]],
    "m1_replay_status": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "status"], "failed"],
    "m1_replay_cpu_limit_seconds": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "cpu_limit_seconds"], 1201],
    "m1_replay_address_space_limit_bytes": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "address_space_limit_bytes"], 17179869184],
    "m1_replay_LEAN_NUM_THREADS": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "LEAN_NUM_THREADS"], "2"],
    "m1_replay_command": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "replay", "command"], ["false"]],
    "m1_endpoint_status": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoint_audit", "status"], "failed"],
    "m1_endpoint_cpu_limit_seconds": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoint_audit", "cpu_limit_seconds"], 1201],
    "m1_endpoint_address_space_limit_bytes": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoint_audit", "address_space_limit_bytes"], 17179869184],
    "m1_endpoint_LEAN_NUM_THREADS": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoint_audit", "LEAN_NUM_THREADS"], "2"],
    "m1_endpoint_command": [0, ["targets/01_AZeroZeroOneNineBalance/target-0.json", "endpoint_audit", "command"], ["false"]],
    "m1_full_status": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "status"], "failed"],
    "m1_full_cpu_limit_seconds": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "cpu_limit_seconds"], 1201],
    "m1_full_address_space_limit_bytes": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "address_space_limit_bytes"], 17179869184],
    "m1_full_LEAN_NUM_THREADS": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "LEAN_NUM_THREADS"], "2"],
    "m1_full_command": [0, ["targets/01_AZeroZeroOneNineBalance/execution.json", "full_type_audit", "command"], ["false"]],
    "m2_wrong_object": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "object_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m2_wrong_source": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m2_source_changed": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "source_unchanged"], False],
    "m2_replayed_object_changed": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "strict_object_and_replayed_object_identical"], False],
    "m2_extra_endpoint": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoints"], ["unreviewed"]],
    "m2_unexpected_predecessor": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "completed_predecessors"], ["unverified"]],
    "m2_wrong_original_build_log": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m2_wrong_original_replay_log": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m2_wrong_new_module_credit": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineTail", "new_module_name"], False],
    "m2_missing_new_endpoints": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineTail", "new_endpoints"], []],
    "m2_invented_retained_endpoint": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneNineTail", "retained_endpoints"], ["unreviewed"]],
    "m2_full_audit_timeout": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "wall_timeout"], True],
    "m2_build_status": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "status"], "failed"],
    "m2_build_cpu_limit_seconds": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "cpu_limit_seconds"], 1201],
    "m2_build_address_space_limit_bytes": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "address_space_limit_bytes"], 17179869184],
    "m2_build_LEAN_NUM_THREADS": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "LEAN_NUM_THREADS"], "2"],
    "m2_build_command": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "build", "command"], ["false"]],
    "m2_replay_status": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "status"], "failed"],
    "m2_replay_cpu_limit_seconds": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "cpu_limit_seconds"], 1201],
    "m2_replay_address_space_limit_bytes": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "address_space_limit_bytes"], 17179869184],
    "m2_replay_LEAN_NUM_THREADS": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "LEAN_NUM_THREADS"], "2"],
    "m2_replay_command": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "replay", "command"], ["false"]],
    "m2_endpoint_status": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoint_audit", "status"], "failed"],
    "m2_endpoint_cpu_limit_seconds": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoint_audit", "cpu_limit_seconds"], 1201],
    "m2_endpoint_address_space_limit_bytes": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoint_audit", "address_space_limit_bytes"], 17179869184],
    "m2_endpoint_LEAN_NUM_THREADS": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoint_audit", "LEAN_NUM_THREADS"], "2"],
    "m2_endpoint_command": [0, ["targets/02_AZeroZeroOneNineTail/target-0.json", "endpoint_audit", "command"], ["false"]],
    "m2_full_status": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "status"], "failed"],
    "m2_full_cpu_limit_seconds": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "cpu_limit_seconds"], 1201],
    "m2_full_address_space_limit_bytes": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "address_space_limit_bytes"], 17179869184],
    "m2_full_LEAN_NUM_THREADS": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "LEAN_NUM_THREADS"], "2"],
    "m2_full_command": [0, ["targets/02_AZeroZeroOneNineTail/execution.json", "full_type_audit", "command"], ["false"]],
    "m3_wrong_object": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "object_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m3_wrong_source": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "source_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m3_source_changed": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "source_unchanged"], False],
    "m3_replayed_object_changed": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "strict_object_and_replayed_object_identical"], False],
    "m3_extra_endpoint": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoints"], ["unreviewed"]],
    "m3_unexpected_predecessor": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "completed_predecessors"], ["unverified"]],
    "m3_wrong_original_build_log": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m3_wrong_original_replay_log": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "log_sha256"], "0000000000000000000000000000000000000000000000000000000000000000"],
    "m3_wrong_new_module_credit": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneFullExit", "new_module_name"], False],
    "m3_missing_new_endpoints": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneFullExit", "new_endpoints"], []],
    "m3_invented_retained_endpoint": [0, ["execution.json", "targets", "P196.Direct196Overflow.AZeroZeroOneFullExit", "retained_endpoints"], ["unreviewed"]],
    "m3_full_audit_timeout": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "wall_timeout"], True],
    "m3_build_status": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "status"], "failed"],
    "m3_build_cpu_limit_seconds": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "cpu_limit_seconds"], 1201],
    "m3_build_address_space_limit_bytes": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "address_space_limit_bytes"], 17179869184],
    "m3_build_LEAN_NUM_THREADS": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "LEAN_NUM_THREADS"], "2"],
    "m3_build_command": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "build", "command"], ["false"]],
    "m3_replay_status": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "status"], "failed"],
    "m3_replay_cpu_limit_seconds": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "cpu_limit_seconds"], 1201],
    "m3_replay_address_space_limit_bytes": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "address_space_limit_bytes"], 17179869184],
    "m3_replay_LEAN_NUM_THREADS": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "LEAN_NUM_THREADS"], "2"],
    "m3_replay_command": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "replay", "command"], ["false"]],
    "m3_endpoint_status": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoint_audit", "status"], "failed"],
    "m3_endpoint_cpu_limit_seconds": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoint_audit", "cpu_limit_seconds"], 1201],
    "m3_endpoint_address_space_limit_bytes": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoint_audit", "address_space_limit_bytes"], 17179869184],
    "m3_endpoint_LEAN_NUM_THREADS": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoint_audit", "LEAN_NUM_THREADS"], "2"],
    "m3_endpoint_command": [0, ["targets/03_AZeroZeroOneFullExit/target-0.json", "endpoint_audit", "command"], ["false"]],
    "m3_full_status": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "status"], "failed"],
    "m3_full_cpu_limit_seconds": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "cpu_limit_seconds"], 1201],
    "m3_full_address_space_limit_bytes": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "address_space_limit_bytes"], 17179869184],
    "m3_full_LEAN_NUM_THREADS": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "LEAN_NUM_THREADS"], "2"],
    "m3_full_command": [0, ["targets/03_AZeroZeroOneFullExit/execution.json", "full_type_audit", "command"], ["false"]],
}
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy):
            set_value((records, old_policy, runtime, policy)[which],path,value)
            synchronized = SYNCHRONIZED
            if which == 0 and path[0] in synchronized:
                local, module = synchronized[path[0]]
                native = records[path[0]]
                records[local]["targets"][module] = copy.deepcopy(native)
                records[local]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
        with self.assertRaises(ValueError):
            self.check(mutate)
    return test
for label, case in CASES.items():
    setattr(CompleteContractTests,"test_reject_"+label,make_test(*case))

if __name__ == "__main__":
    unittest.main()
