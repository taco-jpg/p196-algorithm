#!/usr/bin/env python3
"""Pure rejection fixtures for the explicit36/62 intake; no network, Lean or artifact download."""
import copy, hashlib, importlib.util, json, tempfile, unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def load(name):
    spec = importlib.util.spec_from_file_location("post17_fixture_"+name,HERE/(name+".py"))
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value
prep,nine = load("prepare"),load("accepted_nine17")
POLICY = json.loads((HERE/"policy.json").read_bytes())
CONTEXT = json.loads((HERE/"accepted_context.json").read_bytes())
ORIGINAL = ROOT/"calculation/direct196_odd_overflow_5c8c/verification/nine_runs17_completed_original"
OLD = json.loads((ORIGINAL/"policy.json").read_bytes())
FULL = json.loads((ORIGINAL/"execution.json").read_bytes())
CFG = POLICY["nine_runs_package"]
CASES = json.loads("{\"scopeCases\":[[\"history_missing\",[\"required_history_modules\"],[]],[\"history_duplicate\",[\"required_history_modules\",0],\"$history1\"],[\"input_overlap\",[\"required_history_modules\",0],\"$target0\"],[\"missing_original\",[\"required_original_modules\"],[]],[\"target_missing\",[\"target_order\"],[]],[\"target_duplicate\",[\"target_order\",0],\"$target1\"],[\"new_names_wrong\",[\"new_mathematical_modules\"],[]],[\"cumulative_missing\",[\"cumulative_successor_modules\"],[]],[\"context_revalidation\",[\"context_revalidation_modules\"],[\"P196.Foreign\"]],[\"missing_prior\",[\"prior_acceptance\",\"module_bindings\"],{}],[\"wrong_scope\",[\"scope\",\"closure_modules\"],349],[\"wrong_credit\",[\"scope\",\"new_mathematical_endpoints\"],62],[\"wrong_retained\",[\"scope\",\"retained_previous_endpoints\"],0],[\"raise_cpu\",[\"limits\",\"proof_action_cpu_seconds\"],1201],[\"raise_ram\",[\"limits\",\"address_space_bytes\"],8589934593],[\"raise_threads\",[\"limits\",\"threads\"],2],[\"raise_wall\",[\"limits\",\"proof_action_wall_seconds\"],1201],[\"raise_job\",[\"limits\",\"workflow_timeout_minutes\"],41],[\"retained_omitted\",[\"targets\",\"$target0\",\"retained_endpoints\"],[]],[\"duplicate_endpoint\",[\"targets\",\"$target0\",\"endpoints\",0],\"$otherEndpoint\"],[\"retained_new_credit\",[\"targets\",\"$target0\",\"new_endpoints\"],\"$allFirstEndpoints\"],[\"wrong_successor_role\",[\"targets\",\"$target0\",\"verification_role\"],\"new_mathematical_target\"],[\"wrong_new_role\",[\"targets\",\"$target3\",\"verification_role\"],\"cumulative_source_successor\"],[\"missing_follower\",[\"required_follower_modules\"],[]],[\"foreign_follower\",[\"required_follower_modules\",0],\"P196.Foreign\"],[\"missing_follower_package\",[\"isolated_packages\",\"Follower11\",\"modules\"],[]],[\"duplicate_follower_package\",[\"isolated_packages\",\"Follower11\",\"modules\",0],\"$followerPackage1\"],[\"missing_local\",[\"required_local_modules\"],[]],[\"foreign_local\",[\"required_local_modules\",0],\"P196.Foreign\"],[\"missing_local_package\",[\"local_carry_package\",\"modules\"],[]],[\"duplicate_local_package\",[\"local_carry_package\",\"modules\",0],\"$localPackage1\"],[\"wrong_local_selection\",[\"local_carry_package\",\"selected_inputs\"],[]],[\"missing_centre\",[\"required_centre_modules\"],[]],[\"foreign_centre\",[\"required_centre_modules\",0],\"P196.Foreign\"],[\"missing_centre_package\",[\"centre_loop_package\",\"modules\"],[]],[\"duplicate_centre_package\",[\"centre_loop_package\",\"modules\",0],\"$centrePackage1\"],[\"wrong_centre_selection\",[\"centre_loop_package\",\"selected_inputs\"],[]],[\"missing_suffix\",[\"required_suffix_modules\"],[]],[\"foreign_suffix\",[\"required_suffix_modules\",0],\"P196.Foreign\"],[\"missing_suffix_package\",[\"suffix_package\",\"modules\"],[]],[\"duplicate_suffix_package\",[\"suffix_package\",\"modules\",0],\"$suffixPackage1\"],[\"wrong_suffix_selection\",[\"suffix_package\",\"selected_inputs\"],[]],[\"missing_nine\",[\"required_nine_modules\"],[]],[\"foreign_nine\",[\"required_nine_modules\",0],\"P196.Foreign\"],[\"missing_nine_package\",[\"nine_runs_package\",\"modules\"],[]],[\"duplicate_nine_package\",[\"nine_runs_package\",\"modules\",0],\"$ninePackage1\"],[\"wrong_nine_selection\",[\"nine_runs_package\",\"selected_inputs\"],[]],[\"extra_package\",[\"isolated_packages\",\"Foreign\"],{}]],\"acceptCases\":[[\"status\",[\"status\"],\"FAILED_INCOMPLETE\"],[\"head\",[\"source_commit\"],\"bad\"],[\"run\",[\"run_id\"],0],[\"attempt\",[\"run_attempt\"],2],[\"policy_hash\",[\"policy_sha256\"],\"0000000000000000000000000000000000000000000000000000000000000000\"],[\"utility\",[\"utility_sha256\"],\"0000000000000000000000000000000000000000000000000000000000000000\"],[\"order\",[\"target_order\"],[]],[\"completed\",[\"completed_targets\"],[]],[\"audits\",[\"completed_full_type_audits\"],[]],[\"target_set\",[\"targets\"],{}],[\"inputs\",[\"accepted_inputs\"],314],[\"provenance\",[\"accepted_provenance_counts\"],{}],[\"endpoints\",[\"endpoint_count\"],62],[\"audit_count\",[\"full_type_audit_count\"],16],[\"nonempty\",[\"nonempty_full_type_audit_count\"],16],[\"zero_audit\",[\"zero_endpoint_support_import_audit_count\"],1],[\"module_credit\",[\"new_mathematical_module_count\"],36],[\"endpoint_credit\",[\"new_mathematical_endpoint_count\"],62],[\"context_modules\",[\"context_revalidation_module_count\"],1],[\"context_endpoints\",[\"context_revalidation_endpoint_count\"],1],[\"new_scope\",[\"new_mathematical_targets\"],[]],[\"context_scope\",[\"context_revalidation_targets\"],[\"P196.Foreign\"]],[\"reused_names\",[\"reused_native_modules\"],[]],[\"fresh_names\",[\"fresh_native_modules\"],[]],[\"reused_count\",[\"reused_native_targets\"],14],[\"reused_audits\",[\"reused_full_type_audit_count\"],14],[\"fresh_count\",[\"fresh_native_targets\"],17],[\"fresh_audits\",[\"fresh_full_type_audit_count\"],17],[\"canonical\",[\"canonical_full_gate_pass\"],true],[\"minted_ledger\",[\"native_ledger_entries_created\"],true],[\"old_compile\",[\"accepted_dependency_compilation\"],true],[\"old_replay\",[\"accepted_dependency_replay\"],true],[\"p196_credit\",[\"p196_status\"],\"PROVED\"]],\"cfgCases\":[[\"label\",[\"label\"],\"Foreign\"],[\"modules\",[\"modules\"],[]],[\"selection\",[\"selected_inputs\"],[]],[\"input_count\",[\"expected_original_inputs\"],314],[\"endpoint_count\",[\"expected_original_endpoints\"],62],[\"source\",[\"original\",\"source_commit\"],\"bad\"],[\"run\",[\"original\",\"run_id\"],0],[\"policy\",[\"original_policy_sha256\"],\"0000000000000000000000000000000000000000000000000000000000000000\"],[\"targets\",[\"expected_original_targets\"],{}]],\"contextCases\":[[\"missing_history\",[\"history\",\"$history0\"],null,\"delete\"],[\"missing_declared\",[\"policy\",\"required_original_modules\"],[],\"set\"],[\"foreign_dependency\",[\"packs\",\"NineRuns17\",\"policy\",\"targets\",\"$nine0\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"Follower11_source_sha256\",[\"packs\",\"Follower11\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"source_sha256\"],\"bad\",\"set\"],[\"Follower11_object_sha256\",[\"packs\",\"Follower11\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"object_sha256\"],\"bad\",\"set\"],[\"Follower11_imports\",[\"packs\",\"Follower11\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"Follower11_native_source\",[\"packs\",\"Follower11\",\"execution\",\"targets\",\"$Follower11first\",\"source_sha256\"],\"bad\",\"set\"],[\"Local18_source_sha256\",[\"packs\",\"Local18\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"source_sha256\"],\"bad\",\"set\"],[\"Local18_object_sha256\",[\"packs\",\"Local18\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"object_sha256\"],\"bad\",\"set\"],[\"Local18_imports\",[\"packs\",\"Local18\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"Local18_native_source\",[\"packs\",\"Local18\",\"execution\",\"targets\",\"$Local18first\",\"source_sha256\"],\"bad\",\"set\"],[\"Centre5_source_sha256\",[\"packs\",\"Centre5\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"source_sha256\"],\"bad\",\"set\"],[\"Centre5_object_sha256\",[\"packs\",\"Centre5\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"object_sha256\"],\"bad\",\"set\"],[\"Centre5_imports\",[\"packs\",\"Centre5\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"Centre5_native_source\",[\"packs\",\"Centre5\",\"execution\",\"targets\",\"$Centre5first\",\"source_sha256\"],\"bad\",\"set\"],[\"Suffix19_source_sha256\",[\"packs\",\"Suffix19\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"source_sha256\"],\"bad\",\"set\"],[\"Suffix19_object_sha256\",[\"packs\",\"Suffix19\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"object_sha256\"],\"bad\",\"set\"],[\"Suffix19_imports\",[\"packs\",\"Suffix19\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"Suffix19_native_source\",[\"packs\",\"Suffix19\",\"execution\",\"targets\",\"$Suffix19first\",\"source_sha256\"],\"bad\",\"set\"],[\"NineRuns17_source_sha256\",[\"packs\",\"NineRuns17\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"source_sha256\"],\"bad\",\"set\"],[\"NineRuns17_object_sha256\",[\"packs\",\"NineRuns17\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"object_sha256\"],\"bad\",\"set\"],[\"NineRuns17_imports\",[\"packs\",\"NineRuns17\",\"inputs\",\"P196.Foundations.LychrelDigitSums\",\"imports\"],[\"P196.Foreign\"],\"set\"],[\"NineRuns17_native_source\",[\"packs\",\"NineRuns17\",\"execution\",\"targets\",\"$NineRuns17first\",\"source_sha256\"],\"bad\",\"set\"]]}")

def tokens(policy):
    result = {"$history0":policy["required_history_modules"][0],
        "$history1":policy["required_history_modules"][1],"$target0":policy["target_order"][0],
        "$target1":policy["target_order"][1],"$target3":policy["target_order"][3],
        "$nine0":policy["required_nine_modules"][0],
        "$otherEndpoint":policy["targets"][policy["target_order"][1]]["endpoints"][0],
        "$allFirstEndpoints":policy["targets"][policy["target_order"][0]]["endpoints"]}
    for group,cfg in (("follower",policy["isolated_packages"]["Follower11"]),
            ("local",policy["local_carry_package"]),("centre",policy["centre_loop_package"]),
            ("suffix",policy["suffix_package"]),("nine",policy["nine_runs_package"])):
        result["$"+group+"Package1"] = cfg["modules"][1]
    for label,key in (("Follower11","follower"),("Local18","local"),("Centre5","centre"),
                      ("Suffix19","suffix"),("NineRuns17","nine")):
        result["$"+label+"first"] = policy["required_"+key+"_modules"][0]
    return result

def edit(obj,path,value,values,operation="set"):
    path = [values.get(k,k) if isinstance(k,str) else k for k in path]
    value = values.get(value,value) if isinstance(value,str) else value
    cur = obj
    for k in path[:-1]:
        cur = cur[k]
    if operation == "delete":
        del cur[path[-1]]
    else:
        cur[path[-1]] = copy.deepcopy(value)

def context_fixture():
    p = copy.deepcopy(POLICY)
    history = {n:{"source_sha256":CONTEXT[n]["source_sha256"],
        "olean_sha256":CONTEXT[n]["object_sha256"],"imports":CONTEXT[n]["imports"]}
        for n in p["required_history_modules"]}
    packs = {}
    for label,key in (("Follower11","follower"),("Local18","local"),("Centre5","centre"),
                      ("Suffix19","suffix"),("NineRuns17","nine")):
        names = p["required_"+key+"_modules"]
        packs[label] = {"policy":{"targets":{n:{"source_sha256":CONTEXT[n]["source_sha256"],
                "imports":CONTEXT[n]["imports"]} for n in names}},
            "execution":{"targets":{n:{"source_sha256":CONTEXT[n]["source_sha256"],
                "object_sha256":CONTEXT[n]["object_sha256"]} for n in names}},
            "inputs":copy.deepcopy(CONTEXT)}
    return {"history":history,"packs":packs,"policy":p}

class Inputs(unittest.TestCase):
    def test_exact_scope(self):
        prep.validate_scope(copy.deepcopy(POLICY))
    def test_exact_context(self):
        x = context_fixture()
        got = prep.selected_context_compatibility(x["history"],x["packs"],x["policy"])
        self.assertEqual(len(got["selected_closure"]),314)
        self.assertEqual(len(got["identical_history_dependencies"]),287)
        self.assertEqual(set(got["original_context_closures"]),
                         {"Follower11","Local18","Centre5","Suffix19","NineRuns17"})
    def test_exact_original_acceptance(self):
        nine.validate_acceptance(copy.deepcopy(FULL),copy.deepcopy(OLD),
            copy.deepcopy(CFG),copy.deepcopy(POLICY),OLD["target_order"][:15])
    def test_fixed_final_members(self):
        text,binary = nine.fixed_members()
        self.assertEqual((len(text),len(binary)),(27,3))
        self.assertEqual(text|binary,set(CFG["files"]))
        self.assertNotIn("payload/lib/P196/Direct196Overflow/AZeroLowGThirdNine.olean",binary)
    def test_exact_current_original_projection(self):
        self.assertEqual(set(CONTEXT),set(POLICY["required_original_modules"]))
        self.assertEqual(hashlib.sha256((HERE/"accepted_context.json").read_bytes()).hexdigest(),
                         POLICY["context_bindings_sha256"])
        self.assertEqual(set(POLICY["cumulative_successor_modules"]).intersection(CONTEXT),set())
    def test_exact_prefix_credit(self):
        self.assertEqual(sum(len(t["retained_endpoints"]) for t in POLICY["targets"].values()),4)
        self.assertEqual(sum(len(t["new_endpoints"]) for t in POLICY["targets"].values()),58)
        for n in POLICY["cumulative_successor_modules"]:
            self.assertEqual(POLICY["targets"][n]["retained_endpoints"],FULL["targets"][n]["endpoints"])
            self.assertNotEqual(POLICY["targets"][n]["source_sha256"],FULL["targets"][n]["source_sha256"])
    def test_original_metadata_pins(self):
        for filename,key in (("policy.json","original_policy_sha256"),
                ("execution.json","original_execution_sha256"),("runtime.json","original_runtime_sha256"),
                ("accepted_inputs.json","original_input_map_sha256")):
            self.assertEqual(hashlib.sha256((ORIGINAL/filename).read_bytes()).hexdigest(),CFG[key])
    def test_seven_original_validator_interfaces(self):
        validator=prep.load_module(ROOT/nine.FINAL_VALIDATOR,nine.FINAL_SHA,"old_final_fixture")
        layers=(("resume_fifteen",22,2),("resume_fourteen",22,2),("resume_thirteen",40,4),
                ("resume_ten",31,3),("resume_eight",31,3),("resume_six",49,5),
                ("resume_completed",30,2))
        for i,(key,nt,nb) in enumerate(layers):
            text,binary=validator.fixed_members()
            self.assertEqual((len(text),len(binary)),(nt,nb))
            self.assertEqual(text|binary,set(OLD[key]["files"]))
            if i < len(layers)-1:
                validator.check_transport_spec(OLD[key]["transport"])
                validator=validator.load_previous(ROOT,POLICY)
    def test_exact_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"fixture-original")
            spec={"transport":{"artifact_bytes":16,"artifact_sha256":hashlib.sha256(b"fixture-original").hexdigest()},
                  "files":{"one":{}}}
            nine.check_nested(path,spec,{"one"})
    def test_changed_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"fixture-modified")
            spec={"transport":{"artifact_bytes":16,"artifact_sha256":hashlib.sha256(b"fixture-original").hexdigest()},
                  "files":{"one":{}}}
            with self.assertRaises(ValueError):nine.check_nested(path,spec,{"one"})
    def test_nested_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            target=Path(tmp)/"real";target.write_bytes(b"fixture-original")
            path=Path(tmp)/"original.zip";path.symlink_to(target)
            spec={"transport":{"artifact_bytes":16,"artifact_sha256":hashlib.sha256(b"fixture-original").hexdigest()},
                  "files":{"one":{}}}
            with self.assertRaises(ValueError):nine.check_nested(path,spec,{"one"})
    def test_nested_member_loss(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"fixture-original")
            spec={"transport":{"artifact_bytes":16,"artifact_sha256":hashlib.sha256(b"fixture-original").hexdigest()},
                  "files":{"one":{}}}
            with self.assertRaises(ValueError):nine.check_nested(path,spec,{"one","two"})

def scope_test(path,value):
    def test(self):
        p=copy.deepcopy(POLICY);edit(p,path,value,tokens(p))
        with self.assertRaises(ValueError):prep.validate_scope(p)
    return test
def acceptance_test(path,value):
    def test(self):
        f=copy.deepcopy(FULL);edit(f,path,value,{})
        with self.assertRaises(ValueError):
            nine.validate_acceptance(f,OLD,CFG,POLICY,OLD["target_order"][:15])
    return test
def config_test(path,value):
    def test(self):
        cfg=copy.deepcopy(CFG);edit(cfg,path,value,{})
        with self.assertRaises(ValueError):
            nine.validate_acceptance(FULL,OLD,cfg,POLICY,OLD["target_order"][:15])
    return test
def context_test(path,value,operation):
    def test(self):
        x=context_fixture();edit(x,path,value,tokens(x["policy"]),operation)
        with self.assertRaises(ValueError):
            prep.selected_context_compatibility(x["history"],x["packs"],x["policy"])
    return test
for name,path,value in CASES["scopeCases"]:
    setattr(Inputs,"test_scope_"+name,scope_test(path,value))
for name,path,value in CASES["acceptCases"]:
    setattr(Inputs,"test_original_"+name,acceptance_test(path,value))
for name,path,value in CASES["cfgCases"]:
    setattr(Inputs,"test_original_config_"+name,config_test(path,value))
for name,path,value,operation in CASES["contextCases"]:
    setattr(Inputs,"test_context_"+name,context_test(path,value,operation))
if __name__ == "__main__":
    unittest.main()
