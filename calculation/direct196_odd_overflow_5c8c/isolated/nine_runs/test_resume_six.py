#!/usr/bin/env python3
"""Rejection fixtures for six original contracts from two preserved attempts."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/nine_runs"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate2_completed_original"
PRIOR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate1_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_six.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL / "policy.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_six"]["files"].items():
            if name.endswith(".json"):
                path = ORIGINAL / name
                data = path.read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.old_policy = cls.records["policy.json"]
        cls.runtime = cls.records["runtime.json"]
        cls.prior_records = {}
        for name, pin in cls.policy["resume_completed"]["files"].items():
            if name.endswith(".json"):
                data = (PRIOR / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.prior_records[name] = json.loads(data)
        cls.previous = resume.load_previous(ROOT, cls.policy)

    def check(self, mutate=None):
        records = copy.deepcopy(self.records)
        old_policy = copy.deepcopy(self.old_policy)
        runtime = copy.deepcopy(self.runtime)
        policy = copy.deepcopy(self.policy)
        prior_records = copy.deepcopy(self.prior_records)
        if mutate:
            mutate(records, old_policy, runtime, policy, prior_records)
        return resume.validate_contracts(records, old_policy, runtime, policy,
                                         prior_records, self.previous)

    def test_original_six_contracts_pass(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 13)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (49, 5))
        self.assertEqual(text | binary, set(self.policy["resume_six"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_six"]["original"]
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

    def test_exact_transport_size_and_digest(self):
        spec = self.policy["resume_six"]["transport"]
        resume.check_transport_spec(spec)
        self.assertEqual(spec["artifact_bytes"], resume.TRANSPORT_BYTES)
        self.assertGreater(spec["artifact_bytes"], 0)
        for key, value in (("artifact_bytes", 0),
                           ("artifact_bytes", resume.TRANSPORT_BYTES + 1),
                           ("artifact_sha256", "0"*64)):
            changed = copy.deepcopy(spec)
            changed[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                resume.check_transport_spec(changed)

    def test_unchanged_prior_two_validator(self):
        leaves = self.previous.validate_contracts(self.prior_records,
            self.prior_records["policy.json"], self.prior_records["runtime.json"],
            self.old_policy)
        self.assertEqual(list(leaves), list(resume.PRIOR_MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 4)

    def test_original_native_origins_retained(self):
        leaves = self.check()
        first_run = self.policy["resume_completed"]["original"]["run_id"]
        second_run = self.policy["resume_six"]["original"]["run_id"]
        self.assertNotEqual(first_run, second_run)
        for name in resume.PRIOR_MODULES:
            self.assertEqual(leaves[name]["original_run"], first_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/"))
        for name in resume.FRESH_ORIGINAL_MODULES:
            self.assertNotIn("original_run", leaves[name])
            self.assertTrue(leaves[name]["receipt"].startswith("targets/"))

def set_value(container, path, value):
    for key in path[:-1]:
        container = container[key]
    container[path[-1]] = value

T = "targets/02_AZeroNineRunExit/target-0.json"
L = "targets/02_AZeroNineRunExit/execution.json"
N = "P196.Direct196Overflow.AZeroNineRunExit"
PT = "targets/00_AZeroLowHSmallStrip/target-0.json"
PL = "targets/00_AZeroLowHSmallStrip/execution.json"
PN = "P196.Direct196Overflow.AZeroLowHSmallStrip"
T2 = "targets/05_AZeroBalanceFiveExit/target-0.json"
L2 = "targets/05_AZeroBalanceFiveExit/execution.json"
N2 = "P196.Direct196Overflow.AZeroBalanceFiveExit"
PT7 = "targets/01_AZeroNineRoom/target-0.json"
PL7 = "targets/01_AZeroNineRoom/execution.json"
PN7 = "P196.Direct196Overflow.AZeroNineRoom"
MT = "targets/03_AZeroNineBalance/target-0.json"
ML = "targets/03_AZeroNineBalance/execution.json"
MN = "P196.Direct196Overflow.AZeroNineBalance"
M2T = "targets/04_AZeroNineRunBalance/target-0.json"
M2L = "targets/04_AZeroNineRunBalance/execution.json"
M2N = "P196.Direct196Overflow.AZeroNineRunBalance"
P = "P196.Direct196Overflow.AZeroLowGThirdFourteen"
CASES = {
    "wrong_original_source": (0,["execution.json","source_commit"],"0"*40),
    "wrong_original_run": (0,["execution.json","run_id"],"1"),
    "concealed_whole_failure": (0,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "wrong_failed_leaf": (0,["execution.json","active_target"],N),
    "missing_completed_contract": (0,["execution.json","completed_targets"],[N]),
    "wrong_dependency_count": (0,["execution.json","accepted_inputs"],5),
    "wrong_history_count": (0,["execution.json","accepted_provenance_counts","original_history_native_ledger"],3),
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
    "wrong_local_carry_count": (0,["execution.json","accepted_provenance_counts","original_Local18_isolated_contract"],2),
}
CASES.update({
    "wrong_reused_prefix": (0,["execution.json","reused_native_modules"],[]),
    "wrong_fresh_originals": (0,["execution.json","fresh_native_modules"],[]),
    "wrong_reused_native_origin": (0,["execution.json","targets",PN,"original_run"],1),
    "concealed_prior_failure": (4,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "prior_full_audit_failed": (4,[PL,"full_type_audit","status"],"failed"),
    "prior_replayed_object_changed": (4,[PT,"strict_object_and_replayed_object_identical"],False),
    "wrong_prior_run": (4,["execution.json","run_id"],"1"),
    "wrong_prior_native_object": (4,[PT,"object_sha256"],"0"*64),
    "wrong_prior_input_count": (4,["execution.json","accepted_inputs"],5),
    "wrong_prior_compiler": (4,["runtime.json","compiler_sha256"],"0"*64),
    "wrong_fresh_pin_origin": (3,["resume_six","targets",N,"origin"],"prior_two"),
    "wrong_prior_pin_origin": (3,["resume_six","targets",PN,"origin"],"current_four"),
    "changed_prior_descriptor": (3,["resume_completed","modules"],[]),
    "wrong_fresh_object_pin": (3,["resume_six","targets",N,"object_sha256"],"0"*64),
    "wrong_prior_object_pin": (3,["resume_six","targets",PN,"object_sha256"],"0"*64),
    "prior_full_audit_missing_strict_flag": (4,[PL,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_centre_count": (0,["execution.json","accepted_provenance_counts","original_CentreLoop_isolated_contract"],0),
    "changed_centre_package": (1,["centre_loop_package","validation_policy_sha256"],"0"*64),
    "wrong_second_new_source": (0,[T2,"source_sha256"],"0"*64),
    "wrong_second_new_object": (0,[T2,"object_sha256"],"0"*64),
    "second_new_replay_failed": (0,[T2,"replay","status"],"failed"),
    "second_new_full_audit_failed": (0,[L2,"full_type_audit","status"],"failed"),
    "wrong_second_prior_source": (4,[PT7,"source_sha256"],"0"*64),
    "wrong_second_prior_object": (4,[PT7,"object_sha256"],"0"*64),
    "second_prior_full_audit_failed": (4,[PL7,"full_type_audit","status"],"failed"),
    "wrong_second_new_pin": (3,["resume_six","targets",N2,"object_sha256"],"0"*64),
    "wrong_second_prior_pin": (3,["resume_six","targets",PN7,"object_sha256"],"0"*64),
    "wrong_middle_new_object": (0,[MT,"object_sha256"],"0"*64),
    "middle_new_full_audit_failed": (0,[ML,"full_type_audit","status"],"failed"),
    "wrong_other_middle_new_object": (0,[M2T,"object_sha256"],"0"*64),
    "other_middle_new_full_audit_failed": (0,[M2L,"full_type_audit","status"],"failed"),
    "wrong_suffix_count": (0,["execution.json","accepted_provenance_counts","original_Suffix19_isolated_contract"],4),
    "changed_suffix_package": (1,["suffix_package"],{}),
})
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy, prior_records):
            set_value((records, old_policy, runtime, policy, prior_records)[which],path,value)
            current = {T:(L,N), T2:(L2,N2), MT:(ML,MN), M2T:(M2L,M2N)}
            prior = {PT:(PL,PN), PT7:(PL7,PN7)}
            if which == 0 and path[0] in current:
                local, module = current[path[0]]
                native = records[path[0]]
                records[local]["targets"][module] = copy.deepcopy(native)
                records[local]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
            if which == 4 and path[0] in prior:
                local, module = prior[path[0]]
                native = prior_records[path[0]]
                prior_records[local]["targets"][module] = copy.deepcopy(native)
                prior_records[local]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
        with self.assertRaises(ValueError):
            self.check(mutate)
    return test
for label, case in CASES.items():
    setattr(CompleteContractTests,"test_reject_"+label,make_test(*case))

if __name__ == "__main__":
    unittest.main()
