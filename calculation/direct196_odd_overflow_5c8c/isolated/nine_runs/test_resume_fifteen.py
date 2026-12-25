#!/usr/bin/env python3
"""Rejection fixtures for fifteen original contracts from seven preserved attempts."""
import copy, hashlib, importlib.util, json, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT / "calculation/direct196_odd_overflow_5c8c/isolated/nine_runs"
ORIGINAL = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate8_completed_original"
PRECEDING = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate7_completed_original"
PRIOR = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate6_completed_original"
RECENT = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate4_completed_original"
EARLIER = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate3_completed_original"
OLDER = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate2_completed_original"
EARLIEST = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_gate1_completed_original"
spec = importlib.util.spec_from_file_location("reviewed_complete_resume", CONTROL / "resume_fifteen.py")
resume = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resume)

class CompleteContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL / "policy.json").read_bytes())
        cls.records = {}
        for name, pin in cls.policy["resume_fifteen"]["files"].items():
            if name.endswith(".json"):
                path = ORIGINAL / name
                data = path.read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.records[name] = json.loads(data)
        cls.old_policy = cls.records["policy.json"]
        cls.runtime = cls.records["runtime.json"]
        cls.preceding_records = {}
        for name, pin in cls.policy["resume_fourteen"]["files"].items():
            if name.endswith(".json"):
                data = (PRECEDING / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.preceding_records[name] = json.loads(data)
        cls.prior_records = {}
        for name, pin in cls.policy["resume_thirteen"]["files"].items():
            if name.endswith(".json"):
                data = (PRIOR / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.prior_records[name] = json.loads(data)
        cls.recent_records = {}
        for name, pin in cls.policy["resume_ten"]["files"].items():
            if name.endswith(".json"):
                data = (RECENT / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.recent_records[name] = json.loads(data)
        cls.earlier_records = {}
        for name, pin in cls.policy["resume_eight"]["files"].items():
            if name.endswith(".json"):
                data = (EARLIER / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.earlier_records[name] = json.loads(data)
        cls.older_records = {}
        for name, pin in cls.policy["resume_six"]["files"].items():
            if name.endswith(".json"):
                data = (OLDER / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.older_records[name] = json.loads(data)
        cls.earliest_records = {}
        for name, pin in cls.policy["resume_completed"]["files"].items():
            if name.endswith(".json"):
                data = (EARLIEST / name).read_bytes()
                assert len(data) == pin["bytes"]
                assert hashlib.sha256(data).hexdigest() == pin["sha256"]
                cls.earliest_records[name] = json.loads(data)
        cls.preceding = resume.load_previous(ROOT, cls.policy)
        cls.previous = cls.preceding.load_previous(ROOT, cls.policy)
        cls.recent = cls.previous.load_previous(ROOT, cls.policy)
        cls.earlier = cls.recent.load_previous(ROOT, cls.policy)
        cls.older = cls.earlier.load_previous(ROOT, cls.policy)
        cls.earliest = cls.older.load_previous(ROOT, cls.policy)

    def check(self, mutate=None):
        records = copy.deepcopy(self.records)
        old_policy = copy.deepcopy(self.old_policy)
        runtime = copy.deepcopy(self.runtime)
        policy = copy.deepcopy(self.policy)
        prior_records = copy.deepcopy(self.prior_records)
        recent_records = copy.deepcopy(self.recent_records)
        earlier_records = copy.deepcopy(self.earlier_records)
        older_records = copy.deepcopy(self.older_records)
        earliest_records = copy.deepcopy(self.earliest_records)
        preceding_records = copy.deepcopy(self.preceding_records)
        if mutate:
            mutate(records, old_policy, runtime, policy, prior_records,
                   recent_records, earlier_records, older_records, earliest_records, preceding_records)
        return resume.validate_contracts(records, old_policy, runtime, policy,
            preceding_records, self.preceding, prior_records, self.previous, recent_records, self.recent,
            earlier_records, self.earlier,
            older_records, self.older, earliest_records, self.earliest)

    def test_original_fifteen_contracts_pass(self):
        result = self.check()
        self.assertEqual(list(result), list(resume.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in result.values()), 25)

    def test_exact_fixed_member_scope(self):
        text, binary = resume.fixed_members()
        self.assertEqual((len(text), len(binary)), (22, 2))
        self.assertEqual(text | binary, set(self.policy["resume_fifteen"]["files"]))

    def test_exact_original_api_identity(self):
        e = self.policy["resume_fifteen"]["original"]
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
        spec = self.policy["resume_fifteen"]["transport"]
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

    def test_unchanged_preceding_fourteen_validator(self):
        leaves = self.preceding.validate_contracts(self.preceding_records,
            self.preceding_records["policy.json"], self.preceding_records["runtime.json"],
            self.old_policy, self.prior_records, self.previous,
            self.recent_records, self.recent, self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(resume.PRIOR_MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 22)

    def test_unchanged_prior_thirteen_validator(self):
        leaves = self.previous.validate_contracts(self.prior_records,
            self.prior_records["policy.json"], self.prior_records["runtime.json"],
            self.preceding_records["policy.json"], self.recent_records, self.recent,
            self.earlier_records, self.earlier, self.older_records, self.older,
            self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.previous.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 21)

    def test_unchanged_recent_ten_validator(self):
        leaves = self.recent.validate_contracts(self.recent_records,
            self.recent_records["policy.json"], self.recent_records["runtime.json"],
            self.prior_records["policy.json"], self.earlier_records, self.earlier,
            self.older_records, self.older, self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.recent.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 18)

    def test_unchanged_earlier_eight_validator(self):
        leaves = self.earlier.validate_contracts(self.earlier_records,
            self.earlier_records["policy.json"], self.earlier_records["runtime.json"],
            self.recent_records["policy.json"], self.older_records, self.older,
            self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.earlier.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 15)

    def test_unchanged_older_six_validator(self):
        leaves = self.older.validate_contracts(self.older_records,
            self.older_records["policy.json"], self.older_records["runtime.json"],
            self.earlier_records["policy.json"], self.earliest_records, self.earliest)
        self.assertEqual(list(leaves), list(self.older.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 13)

    def test_unchanged_earliest_two_validator(self):
        leaves = self.earliest.validate_contracts(self.earliest_records,
            self.earliest_records["policy.json"], self.earliest_records["runtime.json"],
            self.older_records["policy.json"])
        self.assertEqual(list(leaves), list(self.earliest.MODULES))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()), 4)

    def test_original_native_origins_retained(self):
        leaves = self.check()
        first_run = self.policy["resume_completed"]["original"]["run_id"]
        second_run = self.policy["resume_six"]["original"]["run_id"]
        third_run = self.policy["resume_eight"]["original"]["run_id"]
        fourth_run = self.policy["resume_ten"]["original"]["run_id"]
        fifth_run = self.policy["resume_thirteen"]["original"]["run_id"]
        sixth_run = self.policy["resume_fourteen"]["original"]["run_id"]
        seventh_run = self.policy["resume_fifteen"]["original"]["run_id"]
        self.assertEqual(len({first_run,second_run,third_run,fourth_run,fifth_run,sixth_run,seventh_run}),7)
        for name in self.earliest.MODULES:
            self.assertEqual(leaves[name]["original_run"], first_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 6))
        for name in self.older.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], second_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 5))
        for name in self.earlier.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], third_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 4))
        for name in self.recent.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], fourth_run)
            self.assertTrue(leaves[name]["receipt"].startswith(
                "complete_resume/original/" * 3))
        for name in self.previous.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], fifth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/" * 2))
        for name in self.preceding.FRESH_ORIGINAL_MODULES:
            self.assertEqual(leaves[name]["original_run"], sixth_run)
            self.assertTrue(leaves[name]["receipt"].startswith("complete_resume/original/"))
        for name in resume.FRESH_ORIGINAL_MODULES:
            self.assertNotIn("original_run", leaves[name])
            self.assertTrue(leaves[name]["receipt"].startswith("targets/"))

def set_value(container, path, value):
    for key in path[:-1]:
        container = container[key]
    container[path[-1]] = value

T = "targets/14_AZeroBalanceFourExit/target-0.json"
L = "targets/14_AZeroBalanceFourExit/execution.json"
N = "P196.Direct196Overflow.AZeroBalanceFourExit"
P = "P196.Direct196Overflow.AZeroNineRunFour"
PT = "targets/00_AZeroLowHSmallStrip/target-0.json"
PL = "targets/00_AZeroLowHSmallStrip/execution.json"
PN = "P196.Direct196Overflow.AZeroLowHSmallStrip"
T2 = "targets/11_AZeroLowGThirdNineRootActual/target-0.json"
L2 = "targets/11_AZeroLowGThirdNineRootActual/execution.json"
N2 = "P196.Direct196Overflow.AZeroLowGThirdNineRootActual"
PT7 = "targets/01_AZeroNineRoom/target-0.json"
PL7 = "targets/01_AZeroNineRoom/execution.json"
PN7 = "P196.Direct196Overflow.AZeroNineRoom"
T7 = "targets/07_AZeroLowGThirdFourteenActual/target-0.json"
L7 = "targets/07_AZeroLowGThirdFourteenActual/execution.json"
N7 = "P196.Direct196Overflow.AZeroLowGThirdFourteenActual"
MT = "targets/02_AZeroNineRunExit/target-0.json"
ML = "targets/02_AZeroNineRunExit/execution.json"
MN = "P196.Direct196Overflow.AZeroNineRunExit"
MT2 = "targets/05_AZeroBalanceFiveExit/target-0.json"
ML2 = "targets/05_AZeroBalanceFiveExit/execution.json"
MN2 = "P196.Direct196Overflow.AZeroBalanceFiveExit"
MT3 = "targets/03_AZeroNineBalance/target-0.json"
ML3 = "targets/03_AZeroNineBalance/execution.json"
MN3 = "P196.Direct196Overflow.AZeroNineBalance"
MT4 = "targets/04_AZeroNineRunBalance/target-0.json"
ML4 = "targets/04_AZeroNineRunBalance/execution.json"
MN4 = "P196.Direct196Overflow.AZeroNineRunBalance"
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
    "wrong_suffix_count": (0,["execution.json","accepted_provenance_counts","original_Suffix19_isolated_contract"],4),
    "changed_suffix_package": (1,["suffix_package","validation_policy_sha256"],"0"*64),
}
CASES.update({
    "wrong_reused_prefix": (0,["execution.json","reused_native_modules"],[]),
    "wrong_fresh_originals": (0,["execution.json","fresh_native_modules"],[]),
    "wrong_reused_native_origin": (0,["execution.json","targets",PN,"original_run"],1),
    "concealed_prior_failure": (6,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "prior_full_audit_failed": (8,[PL,"full_type_audit","status"],"failed"),
    "prior_replayed_object_changed": (8,[PT,"strict_object_and_replayed_object_identical"],False),
    "wrong_prior_run": (6,["execution.json","run_id"],"1"),
    "wrong_prior_native_object": (8,[PT,"object_sha256"],"0"*64),
    "wrong_prior_input_count": (6,["execution.json","accepted_inputs"],5),
    "wrong_prior_compiler": (6,["runtime.json","compiler_sha256"],"0"*64),
    "wrong_fresh_pin_origin": (3,["resume_fifteen","targets",N,"origin"],"prior_two"),
    "wrong_prior_pin_origin": (3,["resume_fourteen","targets",PN,"origin"],"current_two"),
    "changed_prior_descriptor": (3,["resume_thirteen","modules"],[]),
    "wrong_fresh_object_pin": (3,["resume_fifteen","targets",N,"object_sha256"],"0"*64),
    "wrong_prior_object_pin": (3,["resume_fourteen","targets",PN,"object_sha256"],"0"*64),
    "prior_full_audit_missing_strict_flag": (8,[PL,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_centre_count": (0,["execution.json","accepted_provenance_counts","original_CentreLoop_isolated_contract"],0),
    "changed_centre_package": (1,["centre_loop_package","validation_policy_sha256"],"0"*64),
    "wrong_second_new_source": (4,[T2,"source_sha256"],"0"*64),
    "wrong_second_new_object": (4,[T2,"object_sha256"],"0"*64),
    "second_new_replay_failed": (4,[T2,"replay","status"],"failed"),
    "second_new_full_audit_failed": (4,[L2,"full_type_audit","status"],"failed"),
    "wrong_second_prior_source": (8,[PT7,"source_sha256"],"0"*64),
    "wrong_second_prior_object": (8,[PT7,"object_sha256"],"0"*64),
    "second_prior_full_audit_failed": (8,[PL7,"full_type_audit","status"],"failed"),
    "wrong_second_new_pin": (3,["resume_fourteen","targets",N2,"object_sha256"],"0"*64),
    "wrong_second_prior_pin": (3,["resume_fourteen","targets",PN7,"object_sha256"],"0"*64),
})
CASES.update({
    "wrong_second_prior_fresh_source": (6,[T7,"source_sha256"],"0"*64),
    "wrong_second_prior_fresh_object": (6,[T7,"object_sha256"],"0"*64),
    "second_prior_fresh_replay_failed": (6,[T7,"replay","status"],"failed"),
    "second_prior_fresh_full_audit_failed": (6,[L7,"full_type_audit","status"],"failed"),
    "wrong_second_prior_fresh_pin": (3,["resume_fourteen","targets",N7,"object_sha256"],"0"*64),
    "wrong_middle_first_source": (7,[MT,"source_sha256"],"0"*64),
    "wrong_middle_first_object": (7,[MT,"object_sha256"],"0"*64),
    "middle_first_replay_failed": (7,[MT,"replay","status"],"failed"),
    "middle_first_full_audit_failed": (7,[ML,"full_type_audit","status"],"failed"),
    "wrong_middle_second_object": (7,[MT2,"object_sha256"],"0"*64),
    "wrong_middle_third_object": (7,[MT3,"object_sha256"],"0"*64),
    "middle_third_full_audit_failed": (7,[ML3,"full_type_audit","status"],"failed"),
    "wrong_middle_fourth_object": (7,[MT4,"object_sha256"],"0"*64),
    "middle_fourth_full_audit_failed": (7,[ML4,"full_type_audit","status"],"failed"),
    "middle_second_replay_failed": (7,[MT2,"replay","status"],"failed"),
    "middle_second_full_audit_failed": (7,[ML2,"full_type_audit","status"],"failed"),
    "wrong_middle_object_pin": (3,["resume_fourteen","targets",MN2,"object_sha256"],"0"*64),
    "wrong_middle_origin_pin": (3,["resume_fourteen","targets",MN,"origin"],"prior_two"),
    "wrong_older_run": (8,["execution.json","run_id"],"1"),
    "wrong_older_compiler": (8,["runtime.json","compiler_sha256"],"0"*64),
    "concealed_older_failure": (8,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "changed_older_descriptor": (3,["resume_six","modules"],[]),
})
AT = "targets/06_AZeroLowGThirdFourteen/target-0.json"
AL = "targets/06_AZeroLowGThirdFourteen/execution.json"
AN = "P196.Direct196Overflow.AZeroLowGThirdFourteen"
CASES.update({
    "wrong_eight_origin_source": (6,["execution.json","source_commit"],"0"*40),
    "wrong_eight_original_policy": (6,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_first_source": (6,[AT,"source_sha256"],"0"*64),
    "wrong_prior_first_object": (6,[AT,"object_sha256"],"0"*64),
    "prior_first_replay_failed": (6,[AT,"replay","status"],"failed"),
    "prior_first_full_audit_failed": (6,[AL,"full_type_audit","status"],"failed"),
    "wrong_earlier_run": (7,["execution.json","run_id"],"1"),
    "concealed_earlier_failure": (7,["execution.json","status"],"ISOLATED_ACCEPTANCE"),
    "changed_earlier_descriptor": (3,["resume_eight","modules"],[]),
})
T3 = "targets/12_AZeroNineRunSuffix/target-0.json"
L3 = "targets/12_AZeroNineRunSuffix/execution.json"
N3 = "P196.Direct196Overflow.AZeroNineRunSuffix"
BT = "targets/08_AZeroLowGThirdNine/target-0.json"
BL = "targets/08_AZeroLowGThirdNine/execution.json"
BN = "P196.Direct196Overflow.AZeroLowGThirdNine"
BT2 = "targets/09_AZeroLowGThirdNineActual/target-0.json"
BL2 = "targets/09_AZeroLowGThirdNineActual/execution.json"
BN2 = "P196.Direct196Overflow.AZeroLowGThirdNineActual"
CASES.update({
    "wrong_third_new_source": (4,[T3,"source_sha256"],"0"*64),
    "wrong_third_new_object": (4,[T3,"object_sha256"],"0"*64),
    "third_new_replay_failed": (4,[T3,"replay","status"],"failed"),
    "third_new_full_audit_failed": (4,[L3,"full_type_audit","status"],"failed"),
    "wrong_third_new_object_pin": (3,["resume_fourteen","targets",N3,"object_sha256"],"0"*64),
    "third_full_audit_missing_strict_flag": (4,[L3,"full_type_audit","command"],["lean","Audit.lean"]),
    "wrong_third_local_receipt": (4,["execution.json","targets",N3,"receipt_sha256"],"0"*64),
    "wrong_ten_origin_source": (5,["execution.json","source_commit"],"0"*40),
    "wrong_ten_original_policy": (5,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_ten_first_source": (5,[BT,"source_sha256"],"0"*64),
    "wrong_prior_ten_first_object": (5,[BT,"object_sha256"],"0"*64),
    "prior_ten_first_replay_failed": (5,[BT,"replay","status"],"failed"),
    "prior_ten_first_full_audit_failed": (5,[BL,"full_type_audit","status"],"failed"),
    "wrong_prior_ten_second_object": (5,[BT2,"object_sha256"],"0"*64),
    "changed_earliest_descriptor": (3,["resume_completed","modules"],[]),
})
RT = "targets/10_AZeroLowGThirdNineRoot/target-0.json"
RL = "targets/10_AZeroLowGThirdNineRoot/execution.json"
RN = "P196.Direct196Overflow.AZeroLowGThirdNineRoot"
CASES.update({
    "wrong_thirteen_origin_source": (4,["execution.json","source_commit"],"0"*40),
    "wrong_thirteen_original_policy": (4,["execution.json","policy_sha256"],"0"*64),
    "wrong_prior_thirteen_first_source": (4,[RT,"source_sha256"],"0"*64),
    "wrong_prior_thirteen_first_object": (4,[RT,"object_sha256"],"0"*64),
    "prior_thirteen_first_replay_failed": (4,[RT,"replay","status"],"failed"),
    "prior_thirteen_first_full_audit_failed": (4,[RL,"full_type_audit","status"],"failed"),
    "changed_recent_descriptor": (3,["resume_ten","modules"],[]),
    "wrong_thirteen_local_receipt": (4,["execution.json","targets",RN,"receipt_sha256"],"0"*64),
    "wrong_thirteen_run": (4,["execution.json","run_id"],"1"),
})
ET = "targets/13_AZeroBalanceFourEvenCenter/target-0.json"
EL = "targets/13_AZeroBalanceFourEvenCenter/execution.json"
EN = "P196.Direct196Overflow.AZeroBalanceFourEvenCenter"
PNEXT = "P196.Direct196Overflow.AZeroNineRunParity"
CASES.update({
    "wrong_preceding_fourteen_source": (9,["execution.json","source_commit"],"0"*40),
    "wrong_preceding_fourteen_policy": (9,["execution.json","policy_sha256"],"0"*64),
    "wrong_preceding_fourteen_run": (9,["execution.json","run_id"],"1"),
    "wrong_preceding_even_object": (9,[ET,"object_sha256"],"0"*64),
    "preceding_even_replay_failed": (9,[ET,"replay","status"],"failed"),
    "preceding_even_full_audit_failed": (9,[EL,"full_type_audit","status"],"failed"),
    "changed_preceding_descriptor": (3,["resume_fourteen","modules"],[]),
    "wrong_preceding_object_pin": (3,["resume_fifteen","targets",EN,"object_sha256"],"0"*64),
    "wrong_second_repair_original_source": (1,["targets",PNEXT,"source_sha256"],"0"*64),
    "wrong_second_repair_selected_source": (3,["targets",PNEXT,"source_sha256"],"0"*64),
    "wrong_second_declared_repair": (3,["resume_fifteen","source_repairs",1,"new_sha256"],"0"*64),
    "missing_declared_repairs": (3,["resume_fifteen","source_repairs"],[]),
})
def make_test(which, path, value):
    def test(self):
        def mutate(records, old_policy, runtime, policy, prior_records,
                   recent_records, earlier_records, older_records, earliest_records, preceding_records):
            set_value((records, old_policy, runtime, policy, prior_records,
                       recent_records, earlier_records, older_records, earliest_records, preceding_records)[which],path,value)
            current = {T:(L,N)}
            preceding = {ET:(EL,EN)}
            prior = {RT:(RL,RN), T2:(L2,N2), T3:(L3,N3)}
            recent = {BT:(BL,BN), BT2:(BL2,BN2)}
            earlier = {AT:(AL,AN), T7:(L7,N7)}
            older = {MT:(ML,MN), MT2:(ML2,MN2), MT3:(ML3,MN3), MT4:(ML4,MN4)}
            earliest = {PT:(PL,PN), PT7:(PL7,PN7)}
            for index, selected, table in ((0,records,current),(9,preceding_records,preceding),
                                           (4,prior_records,prior),
                                           (5,recent_records,recent),(6,earlier_records,earlier),
                                           (7,older_records,older),(8,earliest_records,earliest)):
                if which == index and path[0] in table:
                    local, module = table[path[0]]
                    native = selected[path[0]]
                    selected[local]["targets"][module] = copy.deepcopy(native)
                    selected[local]["actions"] = [
                        copy.deepcopy(native[k]) for k in ("build","replay","endpoint_audit")]
        with self.assertRaises(ValueError):
            self.check(mutate)
    return test
for label, case in CASES.items():
    setattr(CompleteContractTests,"test_reject_"+label,make_test(*case))

if __name__ == "__main__":
    unittest.main()
