#!/usr/bin/env python3
"""Rejection fixtures for one complete post17 contract and four exact equality-bound repairs."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/post17"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_gate3_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_completed.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL / "policy.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_completed"]["files"].items():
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

    def test_original_first_contract_passes(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 5)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (21, 1))
        self.assertEqual(text | binary, set(self.policy["resume_completed"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_completed"]["original"]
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

T = "targets/00_AZeroLowGThirdNine/target-0.json"
L = "targets/00_AZeroLowGThirdNine/execution.json"
N = "P196.Direct196Overflow.AZeroLowGThirdNine"
P = "P196.Direct196Overflow.AZeroLowGThirdNineRoot"
CASES = {
    "wrong_original_source": (0,["execution.json","source_commit"],"0"*40),
    "wrong_original_run": (0,["execution.json","run_id"],"1"),
    "concealed_whole_failure": (0,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "wrong_failed_leaf": (0,["execution.json","active_target"],N),
    "missing_completed_contract": (0,["execution.json","completed_targets"],[]),
    "wrong_dependency_count": (0,["execution.json","accepted_inputs"],313),
    "wrong_history_count": (0,["execution.json","accepted_provenance_counts","original_history_native_ledger"],217),
    "dependency_replay_claim": (0,["execution.json","accepted_dependency_replay"],True),
    "canonical_claim": (0,["execution.json","canonical_full_gate_pass"],True),
    "wrong_compiler": (2,["compiler_sha256"],"0"*64),
    "wrong_checker": (2,["checker_sha256"],"0"*64),
    "changed_old_environment": (1,["runtime","toolchain"],"different"),
    "undeclared_other_source": (3,["targets",N,"source_sha256"],"0"*64),
    "wrong_remaining_source_origin": (1,["targets",P,"source_sha256"],"0"*64),
    "wrong_original_object": (0,[T,"object_sha256"],"0"*64),
    "changed_original_source": (0,[T,"source_unchanged"],False),
    "changed_replayed_object": (0,[T,"strict_object_and_replayed_object_identical"],False),
    "extra_endpoint": (0,[T,"endpoints"],["unreviewed"]),
    "failed_native_build": (0,[T,"build","status"],"failed"),
    "replay_wrong_command": (0,[T,"replay","command"],["false"]),
    "replay_wrong_log": (0,[T,"replay","log_sha256"],"0"*64),
    "wrong_cpu_cap": (0,[T,"replay","cpu_limit_seconds"],1201),
    "wrong_memory_cap": (0,[T,"build","address_space_limit_bytes"],17179869184),
    "wrong_thread_count": (0,[T,"build","LEAN_NUM_THREADS"],"2"),
    "full_audit_timeout": (0,[L,"full_type_audit","wall_timeout"],True),
    "full_audit_missing_strict_flag": (0,[L,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_credit": (0,["execution.json","targets",N,"new_mathematical_credit"],False),
    "wrong_original_policy": (0,["execution.json","policy_sha256"],"0"*64),
    "unexpected_provenance_source": (0,["execution.json","accepted_provenance_counts","original_Global2_official_report"],1),
    "wrong_follower_count": (0,["execution.json","accepted_provenance_counts","original_Follower11_isolated_contract"],1),
    "changed_package_context": (1,["isolated_packages","Follower11","original","source_commit"],"0"*40),
    "first_full_audit_failed": (0,[L,"full_type_audit","status"],"failed"),
    "wrong_remaining_original_audit": (1,["targets",P,"audit_sha256"],"0"*64),
    "wrong_remaining_current_audit": (3,["targets",P,"audit_sha256"],"0"*64),
    "changed_local_package_context": (1,["local_carry_package","original","source_commit"],"0"*40),
    "wrong_centre_count": (0,["execution.json","accepted_provenance_counts","original_CentreLoop_isolated_contract"],0),
    "wrong_local_count": (0,["execution.json","accepted_provenance_counts","original_Local18_isolated_contract"],7),
    "wrong_suffix_count": (0,["execution.json","accepted_provenance_counts","original_Suffix19_isolated_contract"],5),
    "changed_suffix_package_context": (1,["suffix_package"],{}),
    "changed_centre_package_context": (1,["centre_loop_package","validation_policy_sha256"],"0"*64),
    "missing_first_complete_type": (0,["execution.json","completed_full_type_audits"],[]),
    "declared_equality_repair_omitted": (3,["resume_completed","source_repairs"],[]),
    "wrong_gate12_count": (0,["execution.json","accepted_provenance_counts","original_Gate12_official_report"],68),
    "wrong_nine17_count": (0,["execution.json","accepted_provenance_counts","original_NineRuns17_isolated_contract"],9),
    "changed_nine17_package": (1,["nine_runs_package"],{}),
    "changed_context_binding": (1,["context_bindings_sha256"],"0"*64),
    "missing_cumulative_accounting": (0,["execution.json","cumulative_source_successors"],[]),
    "wrong_new_module_credit": (0,["execution.json","targets",N,"new_module_name"],True),
    "changed_new_assertions": (0,["execution.json","targets",N,"new_endpoints"],[]),
    "changed_retained_assertions": (0,["execution.json","targets",N,"retained_endpoints"],[]),
    "prior_fresh_target_missing": (0,["execution.json","fresh_native_modules"],[]),
    "prior_reuse_claim": (0,["execution.json","reused_native_modules"],[N]),
    "p196_claim": (0,["execution.json","p196_status"],"PROVED"),
}
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy):
            set_value((records, old_policy, runtime, policy)[which],path,value)
            synchronized = {T:(L,N)}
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
