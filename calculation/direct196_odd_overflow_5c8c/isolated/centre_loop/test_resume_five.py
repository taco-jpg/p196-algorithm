#!/usr/bin/env python3
"""Rejection fixtures for five original contracts from three preserved attempts."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/centre_loop"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/centre_loop_gate4_completed_original"
PRIOR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/centre_loop_gate3_completed_original"
EARLIEST = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/centre_loop_gate2_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_five.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL / "policy.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_five"]["files"].items():
            if name.endswith(".json"):
                path = ORIGINAL / name
                data = path.read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.old_policy = cls.records["policy.json"]
        cls.runtime = cls.records["runtime.json"]
        cls.prior_records = {}
        for name, pin in cls.policy["resume_final"]["files"].items():
            if name.endswith(".json"):
                data = (PRIOR / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.prior_records[name] = json.loads(data)
        cls.previous = resume.load_previous(ROOT, cls.policy)
        cls.earliest = cls.previous.load_previous(ROOT, cls.policy)
        cls.earliest_records = {}
        for name, pin in cls.policy["resume_completed"]["files"].items():
            if name.endswith(".json"):
                data = (EARLIEST / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.earliest_records[name] = json.loads(data)

    def check(self, mutate=None):
        records = copy.deepcopy(self.records)
        old_policy = copy.deepcopy(self.old_policy)
        runtime = copy.deepcopy(self.runtime)
        policy = copy.deepcopy(self.policy)
        prior_records = copy.deepcopy(self.prior_records)
        earliest_records = copy.deepcopy(self.earliest_records)
        if mutate:
            mutate(records, old_policy, runtime, policy, prior_records, earliest_records)
        return resume.validate_contracts(records, old_policy, runtime, policy,
                                         prior_records, self.previous,
                                         earliest_records, self.earliest)

    def test_original_five_contracts_pass(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 12)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (37, 4))
        self.assertEqual(text | binary, set(self.policy["resume_five"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_five"]["original"]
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
        spec = self.policy["resume_five"]["transport"]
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
            self.old_policy, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(resume.PRIOR_MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 6)

    def test_unchanged_earliest_one_validator(self):
        leaves = self.earliest.validate_contracts(self.earliest_records,
            self.earliest_records["policy.json"], self.earliest_records["runtime.json"],
            self.prior_records["policy.json"])
        self.assertEqual(list(leaves), list(self.previous.PRIOR_MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 3)

    def test_three_fixed_member_sets(self):
        self.assertEqual(tuple(map(len,self.previous.fixed_members())),(19,2))
        self.assertEqual(tuple(map(len,self.earliest.fixed_members())),(18,1))

    def test_original_native_origins_retained(self):
        leaves = self.check()
        first_run = self.policy["resume_completed"]["original"]["run_id"]
        second_run = self.policy["resume_final"]["original"]["run_id"]
        third_run = self.policy["resume_five"]["original"]["run_id"]
        self.assertEqual(len({first_run,second_run,third_run}),3)
        for name, origin in zip(resume.PRIOR_MODULES,(first_run,second_run)):
            self.assertEqual(leaves[name]["original_run"], origin)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/"))
        for name in resume.FRESH_ORIGINAL_MODULES:
            self.assertNotIn("original_run", leaves[name])
            self.assertTrue(leaves[name]["receipt"].startswith("targets/"))

def set_value(container, path, value):
    for key in path[:-1]:
        container = container[key]
    container[path[-1]] = value

T = "targets/02_AZeroLowGSmallDelay/target-0.json"
L = "targets/02_AZeroLowGSmallDelay/execution.json"
N = "P196.Direct196Overflow.AZeroLowGSmallDelay"
P = "P196.Direct196Overflow.AZeroBinaryTailFifteenActualCenter"
PT = "targets/01_AZeroSavedExitActual/target-0.json"
PL = "targets/01_AZeroSavedExitActual/execution.json"
PN = "P196.Direct196Overflow.AZeroSavedExitActual"
ET = "targets/00_AZeroSavedExitTwoColumn/target-0.json"
EL = "targets/00_AZeroSavedExitTwoColumn/execution.json"
EN = "P196.Direct196Overflow.AZeroSavedExitTwoColumn"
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
    "wrong_follower_count": (0,["execution.json","accepted_provenance_counts","original_Follower11_isolated_contract"],2),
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
    "wrong_fresh_pin_origin": (3,["resume_five","targets",N,"origin"],"prior_two"),
    "wrong_prior_pin_origin": (3,["resume_five","targets",PN,"origin"],"current_three"),
    "changed_prior_descriptor": (3,["resume_completed","modules"],[]),
    "wrong_fresh_object_pin": (3,["resume_five","targets",N,"object_sha256"],"0"*64),
    "wrong_prior_object_pin": (3,["resume_five","targets",PN,"object_sha256"],"0"*64),
    "prior_full_audit_missing_strict_flag": (4,[PL,"full_type_audit","command"],["lean","Audit.lean"]),
})
CASES.update({
    "earliest_concealed_failure": (5,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "earliest_wrong_run": (5,["execution.json","run_id"],"1"),
    "earliest_wrong_source": (5,["execution.json","source_commit"],"0"*40),
    "earliest_wrong_object": (5,[ET,"object_sha256"],"0"*64),
    "earliest_replay_changed_object": (5,[ET,"strict_object_and_replayed_object_identical"],False),
    "earliest_full_type_failure": (5,[EL,"full_type_audit","status"],"failed"),
    "earliest_full_type_wrong_command": (5,[EL,"full_type_audit","command"],["lean","Audit.lean"]),
    "earliest_wrong_dependency_count": (5,["execution.json","accepted_inputs"],7),
    "earliest_wrong_compiler": (5,["runtime.json","compiler_sha256"],"0"*64),
    "earliest_wrong_checker": (5,["runtime.json","checker_sha256"],"0"*64),
    "earliest_wrong_thread": (5,[ET,"build","LEAN_NUM_THREADS"],"2"),
    "earliest_replay_timeout": (5,[ET,"replay","wall_timeout"],True),
    "two_stage_wrong_source": (0,["complete_resume/receipt.json","source_commit"],"0"*40),
    "two_stage_wrong_policy": (0,["complete_resume/receipt.json","policy_sha256"],"0"*64),
    "two_stage_wrong_count": (0,["complete_resume/receipt.json","original_completed_actions"],4),
    "two_stage_wrong_native_origin": (0,["complete_resume/receipt.json","bindings",EN,"original_native_run"],1),
    "two_stage_replay_claim": (0,["complete_resume/receipt.json","native_phases_repeated"],True),
    "two_stage_wrong_object": (0,["complete_resume/receipt.json","bindings",PN,"object_sha256"],"0"*64),
    "one_stage_wrong_source": (4,["complete_resume/receipt.json","source_commit"],"0"*40),
    "one_stage_wrong_policy": (4,["complete_resume/receipt.json","policy_sha256"],"0"*64),
    "one_stage_wrong_count": (4,["complete_resume/receipt.json","original_completed_actions"],8),
    "one_stage_lean_invocation": (4,["complete_resume/receipt.json","Lean_invocations"],1),
    "one_stage_audit_repeat": (4,["complete_resume/receipt.json","full_type_audits_repeated"],True),
    "one_stage_wrong_audit": (4,["complete_resume/receipt.json","bindings",EN,"audit_sha256"],"0"*64),
    "missing_source_qualification_list": (3,["resume_five","source_repairs"],[]),
    "undeclared_pending_audit_change": (3,["targets",P,"audit_sha256"],"0"*64),
    "wrong_first_native_origin_in_latest": (0,["execution.json","targets",EN,"original_run"],1),
})
for suffix in ("AZeroBinaryTailSevenActualCenter",
               "AZeroComplementaryActualCenter","AZeroOuterElevenActualCenter"):
    name = "P196.Direct196Overflow." + suffix
    CASES["wrong_new_qualification_" + suffix] = (3,["targets",name,"source_sha256"],"0"*64)
    CASES["wrong_old_qualification_" + suffix] = (1,["targets",name,"source_sha256"],"0"*64)
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy, prior_records, earliest_records):
            set_value((records, old_policy, runtime, policy, prior_records, earliest_records)[which],path,value)
            if which == 0 and path[0] == T:
                native = records[T]
                records[L]["targets"][N] = copy.deepcopy(native)
                records[L]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
            if which == 4 and path[0] == PT:
                native = prior_records[PT]
                prior_records[PL]["targets"][PN] = copy.deepcopy(native)
                prior_records[PL]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
            if which == 5 and path[0] == ET:
                native = earliest_records[ET]
                earliest_records[EL]["targets"][EN] = copy.deepcopy(native)
                earliest_records[EL]["actions"] = [copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
        with self.assertRaises(ValueError):
            self.check(mutate)
    return test
for label, case in CASES.items():
    setattr(CompleteContractTests,"test_reject_"+label,make_test(*case))

if __name__ == "__main__":
    unittest.main()
