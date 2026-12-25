#!/usr/bin/env python3
"""Rejection fixtures for seventeen targets and seventeen original inputs; no Lean or network."""
import copy, hashlib, importlib.util, json, os, tempfile, unittest, warnings, zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

def module(name):
    path = (HERE.parent/"ten_layer"/(name+".py") if name == "accepted_packages" else
            HERE.parent/"suffix"/(name+".py") if name == "accepted_centre5" else HERE/(name+".py"))
    spec = importlib.util.spec_from_file_location(name,path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

prep, packages, local18 = module("prepare"),module("accepted_packages"),module("accepted_local18")
centre = module("accepted_centre5")
suffix = module("accepted_suffix19")
ROOT = HERE.parents[3]
POLICY = json.loads((HERE/"policy.json").read_bytes())
D = lambda raw:hashlib.sha256(raw).hexdigest()

class Scope(unittest.TestCase):
    def test_exact_scope(self):
        prep.validate_scope(copy.deepcopy(POLICY))
    def reject(self, change):
        p = copy.deepcopy(POLICY)
        change(p)
        with self.assertRaises(ValueError):
            prep.validate_scope(p)
    def test_missing_input(self):
        self.reject(lambda p:p["required_history_modules"].pop())
    def test_duplicate_input(self):
        self.reject(lambda p:p["required_history_modules"].__setitem__(0,p["required_history_modules"][1]))
    def test_input_target_overlap(self):
        self.reject(lambda p:p["required_history_modules"].__setitem__(0,p["target_order"][0]))
    def test_extra_original(self):
        self.reject(lambda p:p["required_original_modules"].append("P196.Foreign"))
    def test_missing_target(self):
        self.reject(lambda p:p["target_order"].pop())
    def test_duplicate_target(self):
        self.reject(lambda p:p["target_order"].__setitem__(0,p["target_order"][1]))
    def test_duplicate_endpoint(self):
        self.reject(lambda p:p["targets"][p["target_order"][0]]["endpoints"].__setitem__(0,
            p["targets"][p["target_order"][1]]["endpoints"][0]))
    def test_missing_theorem(self):
        self.reject(lambda p:p["targets"][p["target_order"][0]]["endpoints"].pop())
    def test_context_expansion(self):
        self.reject(lambda p:p["context_revalidation_modules"].append("P196.Foreign"))
    def test_extra_package(self):
        self.reject(lambda p:p["isolated_packages"].__setitem__("Foreign",{}))
    def test_missing_original_package_module(self):
        self.reject(lambda p:p["isolated_packages"]["Follower11"]["modules"].pop())
    def test_cap_increase(self):
        self.reject(lambda p:p["limits"].__setitem__("proof_action_cpu_seconds",1201))

    def test_duplicate_original_package_module(self):
        self.reject(lambda p:p["isolated_packages"]["Follower11"]["modules"].__setitem__(0,
            p["isolated_packages"]["Follower11"]["modules"][1]))
    def test_prior_only_history_input(self):
        self.reject(lambda p:p["prior_acceptance"]["module_bindings"].__setitem__(
            p["required_history_modules"][0],{}))
    def test_wrong_selected_follower_input(self):
        self.reject(lambda p:p["required_follower_modules"].__setitem__(0,"P196.Foreign"))

    def test_missing_local_input(self):
        self.reject(lambda p:p["required_local_modules"].pop())
    def test_wrong_selected_local_input(self):
        self.reject(lambda p:p["required_local_modules"].__setitem__(0,"P196.Foreign"))
    def test_missing_original_local_module(self):
        self.reject(lambda p:p["local_carry_package"]["modules"].pop())
    def test_duplicate_original_local_module(self):
        self.reject(lambda p:p["local_carry_package"]["modules"].__setitem__(0,
            p["local_carry_package"]["modules"][1]))
    def test_changed_selected_package_view(self):
        self.reject(lambda p:p["local_carry_package"]["selected_inputs"].reverse())
    def test_wrong_closure_claim(self):
        self.reject(lambda p:p["scope"].__setitem__("closure_modules",20))

    def test_missing_centre_input(self):
        self.reject(lambda p:p["required_centre_modules"].pop())
    def test_wrong_selected_centre_input(self):
        self.reject(lambda p:p["required_centre_modules"].__setitem__(0,"P196.Foreign"))
    def test_missing_original_centre_module(self):
        self.reject(lambda p:p["centre_loop_package"]["modules"].pop())
    def test_duplicate_original_centre_module(self):
        self.reject(lambda p:p["centre_loop_package"]["modules"].__setitem__(0,
            p["centre_loop_package"]["modules"][1]))
    def test_changed_centre_selected_view(self):
        self.reject(lambda p:p["centre_loop_package"]["selected_inputs"].__setitem__(0,
            "P196.Foreign"))

    def test_missing_suffix_input(self):
        self.reject(lambda p:p["required_suffix_modules"].pop())
    def test_wrong_selected_suffix_input(self):
        self.reject(lambda p:p["required_suffix_modules"].__setitem__(0,p["required_local_modules"][0]))
    def test_missing_original_suffix_module(self):
        self.reject(lambda p:p["suffix_package"]["modules"].pop())
    def test_duplicate_original_suffix_module(self):
        self.reject(lambda p:p["suffix_package"]["modules"].__setitem__(0,p["suffix_package"]["modules"][1]))
    def test_changed_suffix_selected_view(self):
        self.reject(lambda p:p["suffix_package"]["selected_inputs"].reverse())
    def test_wrong_suffix_authentication_count(self):
        self.reject(lambda p:p["scope"].__setitem__("original_suffix_contracts_authenticated",18))

class SelectedContext(unittest.TestCase):
    def data(self):
        p = copy.deepcopy(POLICY)
        ns = "P196.Agent107FoldedTransducer."
        foundation = "P196.Foundations.LychrelDigitSums"
        deps = {foundation:["Std"],ns+"Agent107TransducerDefs":[foundation],
                ns+"Agent107TransducerPath":[ns+"Agent107TransducerDefs"],
                ns+"Agent107TransducerOutput":[ns+"Agent107TransducerPath"]}
        history = {n:{"source_sha256":"s:"+n,"olean_sha256":"o:"+n,"imports":d}
                   for n,d in deps.items()}
        inputs = {n:{"source_sha256":r["source_sha256"],
                     "object_sha256":r["olean_sha256"],"imports":r["imports"]}
                  for n,r in history.items()}
        def pack(names):
            targets = {n:{"source_sha256":"s:"+n,"imports":[ns+"Agent107TransducerOutput"]}
                       for n in names}
            return {"policy":{"targets":targets},
                "execution":{"targets":{n:{"source_sha256":r["source_sha256"],"object_sha256":"o:"+n}
                                         for n,r in targets.items()}},
                "inputs":copy.deepcopy(inputs)}
        packs = {"Follower11":pack(p["required_follower_modules"]),
                 "Local18":pack(p["required_local_modules"]),
                 "Centre5":pack(p["required_centre_modules"]),
                 "Suffix19":pack(p["required_suffix_modules"])}
        full, pair = p["required_follower_modules"]
        forcing, propagation, high, low, actual = p["required_local_modules"]
        packs["Local18"]["policy"]["targets"][high]["imports"] = [pair]
        packs["Local18"]["policy"]["targets"][low]["imports"] = [high]
        packs["Local18"]["policy"]["targets"][actual]["imports"] = [low,full]
        for name,row in packs["Follower11"]["policy"]["targets"].items():
            packs["Local18"]["inputs"][name] = {
                "source_sha256":row["source_sha256"],"object_sha256":"o:"+name,
                "imports":row["imports"]}
        suffix_first = p["required_suffix_modules"][0]
        packs["Suffix19"]["policy"]["targets"][suffix_first]["imports"] = [
            *p["required_local_modules"],*p["required_centre_modules"]]
        for label in ("Follower11","Local18","Centre5"):
            for name,row in packs[label]["policy"]["targets"].items():
                packs["Suffix19"]["inputs"][name] = {
                    "source_sha256":row["source_sha256"],"object_sha256":"o:"+name,
                    "imports":row["imports"]}
        return history,packs,p
    def test_exact_seventeen_input_context(self):
        history,packs,p = self.data()
        result = prep.selected_context_compatibility(history,packs,p)
        self.assertEqual(len(result["selected_closure"]),17)
        self.assertEqual(result["identical_history_dependencies"],sorted(p["required_history_modules"]))
        self.assertEqual(len(result["original_context_closures"]["Follower11"]),6)
        self.assertEqual(len(result["original_context_closures"]["Local18"]),11)
        self.assertEqual(len(result["original_context_closures"]["Centre5"]),5)
        self.assertEqual(len(result["original_context_closures"]["Suffix19"]),17)
    def reject(self, change):
        h,k,p = self.data()
        change(h,k,p)
        with self.assertRaises(ValueError):
            prep.selected_context_compatibility(h,k,p)
    def test_changed_follower_original_object(self):
        self.reject(lambda h,k,p:k["Follower11"]["inputs"][p["required_history_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_local_original_object(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"][p["required_history_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_original_source(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"][p["required_history_modules"][0]].__setitem__("source_sha256","bad"))
    def test_changed_original_imports(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"][p["required_history_modules"][0]].__setitem__("imports",[]))
    def test_missing_history_row(self):
        self.reject(lambda h,k,p:h.pop(p["required_history_modules"][0]))
    def test_missing_original_context_row(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"].pop(p["required_history_modules"][0]))
    def test_unlisted_transitive_dependency(self):
        self.reject(lambda h,k,p:k["Local18"]["policy"]["targets"][p["required_local_modules"][0]].__setitem__("imports",["P196.Foreign"]))
    def test_changed_selected_contract_source(self):
        self.reject(lambda h,k,p:k["Local18"]["execution"]["targets"][p["required_local_modules"][0]].__setitem__("source_sha256","bad"))
    def test_missing_transitive_contract(self):
        self.reject(lambda h,k,p:k["Local18"]["execution"]["targets"].pop(p["required_local_modules"][1]))

    def test_changed_centre_original_object(self):
        self.reject(lambda h,k,p:k["Centre5"]["inputs"][p["required_history_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_centre_contract_source(self):
        self.reject(lambda h,k,p:k["Centre5"]["execution"]["targets"][p["required_centre_modules"][0]].__setitem__("source_sha256","bad"))
    def test_missing_centre_contract(self):
        self.reject(lambda h,k,p:k["Centre5"]["execution"]["targets"].pop(p["required_centre_modules"][0]))
    def test_changed_cross_owner_object(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"][p["required_follower_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_cross_owner_imports(self):
        self.reject(lambda h,k,p:k["Local18"]["inputs"][p["required_follower_modules"][1]].__setitem__("imports",[]))

    def test_changed_suffix_original_object(self):
        self.reject(lambda h,k,p:k["Suffix19"]["inputs"][p["required_history_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_suffix_contract_source(self):
        self.reject(lambda h,k,p:k["Suffix19"]["execution"]["targets"][p["required_suffix_modules"][0]].__setitem__("source_sha256","bad"))
    def test_missing_suffix_contract(self):
        self.reject(lambda h,k,p:k["Suffix19"]["execution"]["targets"].pop(p["required_suffix_modules"][0]))
    def test_changed_suffix_centre_dependency(self):
        self.reject(lambda h,k,p:k["Suffix19"]["inputs"][p["required_centre_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_suffix_local_dependency(self):
        self.reject(lambda h,k,p:k["Suffix19"]["inputs"][p["required_local_modules"][0]].__setitem__("object_sha256","bad"))
    def test_changed_suffix_recursive_import(self):
        self.reject(lambda h,k,p:k["Suffix19"]["inputs"][p["required_local_modules"][-1]].__setitem__("imports",[]))

class Environment(unittest.TestCase):
    def pair(self):
        p = copy.deepcopy(POLICY)
        old = {key:copy.deepcopy(p[key]) for key in
               ("runtime","limits","utility_sha256","original","prior_acceptance")}
        runtime = {"status":"passed","compiler_sha256":p["runtime"]["compiler_sha256"],
                   "checker_sha256":p["runtime"]["checker_sha256"]}
        return runtime,old,p
    def test_exact(self):
        packages.check_environment(*self.pair())
    def test_original_metadata_extension_only(self):
        runtime,old,p = self.pair()
        for key in ("manifest_sha256","binding_sha256","ledger_sha256","toolchain"):
            old["original"].pop(key)
        packages.check_environment(runtime,old,p)
    def reject(self, change):
        r,o,p = self.pair()
        change(r,o,p)
        with self.assertRaises(ValueError):
            packages.check_environment(r,o,p)
    def test_failed_runtime(self):
        self.reject(lambda r,o,p:r.__setitem__("status","failed"))
    def test_compiler_mismatch(self):
        self.reject(lambda r,o,p:r.__setitem__("compiler_sha256","0"*64))
    def test_checker_mismatch(self):
        self.reject(lambda r,o,p:r.__setitem__("checker_sha256","0"*64))
    def test_original_run_mismatch(self):
        self.reject(lambda r,o,p:o["original"].__setitem__("run_id",1))
    def test_absent_original_identity(self):
        self.reject(lambda r,o,p:o.__setitem__("original",{}))
    def test_prior_report_mismatch(self):
        self.reject(lambda r,o,p:o["prior_acceptance"].__setitem__("report_sha256","0"*64))
    def test_original_cap_mismatch(self):
        self.reject(lambda r,o,p:o["limits"].__setitem__("proof_action_wall_seconds",1201))

class Archive(unittest.TestCase):
    def pack(self, root, body=b"{}\n", extra=None, duplicate=False):
        archive = root/"in.zip"
        with warnings.catch_warnings():
            warnings.simplefilter("ignore",UserWarning)
            with zipfile.ZipFile(archive,"w") as z:
                z.writestr("record.json",body)
                for name in packages.META:
                    z.writestr(name,b"{}\n")
                if extra:
                    z.writestr(extra,b"{}\n")
                if duplicate:
                    z.writestr("record.json",body)
        return archive,{"record.json":{"bytes":3,"sha256":D(b"{}\n")}}
    def test_exact_and_recheck(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            self.assertEqual(packages.unpack_fixed(archive,dest,files,True),{"record.json":{}})
            self.assertEqual(packages.unpack_fixed(archive,dest,files,False),{"record.json":{}})
    def test_altered_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,b"[]\n"); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_unlisted_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,extra="unlisted.json"); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_duplicate_zip_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,duplicate=True); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_changed_saved_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            packages.unpack_fixed(archive,dest,files,True)
            path=dest/"record.json"; path.chmod(0o644); path.write_bytes(b"[]\n")
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,False)
    def test_symlink_saved_member(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            packages.unpack_fixed(archive,dest,files,True)
            path=dest/"record.json"; path.unlink(); other=root/"other"; other.write_bytes(b"{}\n")
            path.symlink_to(other)
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,False)
    def test_unsafe_relative(self):
        for name in ("../file","/file","a/../file","./file","a//file",""):
            with self.subTest(name=name):
                with self.assertRaises(ValueError): packages.checked_name(name)

class CompleteLocal18(unittest.TestCase):
    def data(self):
        p = copy.deepcopy(POLICY)
        cfg = p["local_carry_package"]
        order = cfg["modules"]
        old = {"target_order":order[:],"new_mathematical_modules":order[:],
               "context_revalidation_modules":[]}
        full = {"status":"ISOLATED_ACCEPTANCE","source_commit":cfg["original"]["source_commit"],
            "run_id":str(cfg["original"]["run_id"]),"run_attempt":1,
            "policy_sha256":cfg["original_policy_sha256"],"utility_sha256":p["utility_sha256"],
            "target_order":order[:],"completed_targets":order[:],
            "completed_full_type_audits":order[:],"targets":copy.deepcopy(cfg["expected_original_targets"]),
            "accepted_inputs":6,"accepted_provenance_counts":{
                "original_history_native_ledger":4,"original_Follower11_isolated_contract":2},
            "endpoint_count":56,"full_type_audit_count":18,"nonempty_full_type_audit_count":18,
            "zero_endpoint_support_import_audit_count":0,"new_mathematical_module_count":18,
            "new_mathematical_endpoint_count":56,"context_revalidation_module_count":0,
            "context_revalidation_endpoint_count":0,"new_mathematical_targets":order[:],
            "context_revalidation_targets":[],"reused_native_modules":order[:17],
            "fresh_native_modules":[order[-1]],"reused_native_targets":17,
            "reused_full_type_audit_count":17,"fresh_native_targets":1,
            "fresh_full_type_audit_count":1,"canonical_full_gate_pass":False,
            "native_ledger_entries_created":False,"accepted_dependency_compilation":False,
            "accepted_dependency_replay":False,"p196_status":"UNDECIDED"}
        return full,old,cfg,p,order[:17]
    def test_exact_completed_scope(self):
        local18.validate_acceptance(*self.data())
    def reject(self, change):
        f,o,c,p,prior = self.data()
        change(f,o,c,p,prior)
        with self.assertRaises(ValueError):
            local18.validate_acceptance(f,o,c,p,prior)
    def test_failed_original(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("status","FAILED_INCOMPLETE"))
    def test_wrong_original_source(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("source_commit","0"*40))
    def test_wrong_original_run(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("run_id",1))
    def test_retried_original(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("run_attempt",2))
    def test_wrong_original_policy(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("policy_sha256","0"*64))
    def test_wrong_original_utility(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("utility_sha256","0"*64))
    def test_missing_original_contract(self):
        self.reject(lambda f,o,c,p,r:f["targets"].pop(local18.LAST))
    def test_changed_original_object(self):
        self.reject(lambda f,o,c,p,r:f["targets"][local18.LAST].__setitem__("object_sha256","0"*64))
    def test_changed_original_audit(self):
        self.reject(lambda f,o,c,p,r:f["targets"][local18.LAST].__setitem__("full_type_audit_sha256","0"*64))
    def test_missing_original_full_type(self):
        self.reject(lambda f,o,c,p,r:f["completed_full_type_audits"].pop())
    def test_wrong_endpoint_count(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("endpoint_count",55))
    def test_wrong_original_dependency_count(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_inputs",5))
    def test_fresh_claim_on_reused_contract(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("fresh_native_targets",2))
    def test_changed_provenance(self):
        self.reject(lambda f,o,c,p,r:f["accepted_provenance_counts"].__setitem__("original_history_native_ledger",3))
    def test_canonical_claim(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("canonical_full_gate_pass",True))
    def test_ledger_write(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("native_ledger_entries_created",True))
    def test_dependency_recompile(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_dependency_compilation",True))
    def test_dependency_replay(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_dependency_replay",True))
    def test_original_problem_claim(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("p196_status","DECIDED"))
    def test_changed_selected_modules(self):
        self.reject(lambda f,o,c,p,r:c["selected_inputs"].reverse())
    def test_unlisted_nested_member(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):local18.check_nested(path,spec,{"one","extra"})
    def test_changed_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"modified")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):local18.check_nested(path,spec,{"one"})
    def test_exact_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            local18.check_nested(path,spec,{"one"})
    def test_nested_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);target=root/"real";target.write_bytes(b"original")
            path=root/"original.zip";path.symlink_to(target)
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):local18.check_nested(path,spec,{"one"})
    def test_fixed_member_scope(self):
        text,binary=local18.fixed_members()
        self.assertEqual(len(text),18)
        self.assertEqual(len(binary),2)
        self.assertEqual(text|binary,set(POLICY["local_carry_package"]["files"]))


class CompleteSuffix19(unittest.TestCase):
    def data(self):
        p = copy.deepcopy(POLICY)
        cfg = p["suffix_package"]
        order = cfg["modules"]
        old = {"target_order":order[:],"new_mathematical_modules":order[:],
               "context_revalidation_modules":[]}
        full = {"status":"ISOLATED_ACCEPTANCE","source_commit":cfg["original"]["source_commit"],
            "run_id":str(cfg["original"]["run_id"]),"run_attempt":1,
            "policy_sha256":cfg["original_policy_sha256"],"utility_sha256":p["utility_sha256"],
            "target_order":order[:],"completed_targets":order[:],
            "completed_full_type_audits":order[:],"targets":copy.deepcopy(cfg["expected_original_targets"]),
            "accepted_inputs":11,"accepted_provenance_counts":{
                "original_history_native_ledger":4,"original_Follower11_isolated_contract":2,
                "original_Local18_isolated_contract":4,"original_CentreLoop_isolated_contract":1},
            "endpoint_count":19,"full_type_audit_count":19,"nonempty_full_type_audit_count":19,
            "zero_endpoint_support_import_audit_count":0,"new_mathematical_module_count":19,
            "new_mathematical_endpoint_count":19,"context_revalidation_module_count":0,
            "context_revalidation_endpoint_count":0,"new_mathematical_targets":order[:],
            "context_revalidation_targets":[],"reused_native_modules":order[:18],
            "fresh_native_modules":[order[-1]],"reused_native_targets":18,
            "reused_full_type_audit_count":18,"fresh_native_targets":1,
            "fresh_full_type_audit_count":1,"canonical_full_gate_pass":False,
            "native_ledger_entries_created":False,"accepted_dependency_compilation":False,
            "accepted_dependency_replay":False,"p196_status":"UNDECIDED"}
        return full,old,cfg,p,order[:18]
    def test_exact_completed_scope(self):
        suffix.validate_acceptance(*self.data())
    def reject(self, change):
        f,o,c,p,prior = self.data()
        change(f,o,c,p,prior)
        with self.assertRaises(ValueError):
            suffix.validate_acceptance(f,o,c,p,prior)
    def test_failed_original(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("status","FAILED_INCOMPLETE"))
    def test_wrong_original_source(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("source_commit","0"*40))
    def test_wrong_original_run(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("run_id",1))
    def test_retried_original(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("run_attempt",2))
    def test_wrong_original_policy(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("policy_sha256","0"*64))
    def test_wrong_original_utility(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("utility_sha256","0"*64))
    def test_missing_original_contract(self):
        self.reject(lambda f,o,c,p,r:f["targets"].pop(suffix.LAST))
    def test_changed_original_object(self):
        self.reject(lambda f,o,c,p,r:f["targets"][suffix.LAST].__setitem__("object_sha256","0"*64))
    def test_changed_original_audit(self):
        self.reject(lambda f,o,c,p,r:f["targets"][suffix.LAST].__setitem__("full_type_audit_sha256","0"*64))
    def test_missing_original_full_type(self):
        self.reject(lambda f,o,c,p,r:f["completed_full_type_audits"].pop())
    def test_wrong_endpoint_count(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("endpoint_count",18))
    def test_wrong_original_dependency_count(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_inputs",10))
    def test_fresh_claim_on_reused_contract(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("fresh_native_targets",2))
    def test_changed_provenance(self):
        self.reject(lambda f,o,c,p,r:f["accepted_provenance_counts"].__setitem__("original_history_native_ledger",3))
    def test_canonical_claim(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("canonical_full_gate_pass",True))
    def test_ledger_write(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("native_ledger_entries_created",True))
    def test_dependency_recompile(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_dependency_compilation",True))
    def test_dependency_replay(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("accepted_dependency_replay",True))
    def test_original_problem_claim(self):
        self.reject(lambda f,o,c,p,r:f.__setitem__("p196_status","DECIDED"))
    def test_changed_selected_modules(self):
        self.reject(lambda f,o,c,p,r:c["selected_inputs"].reverse())
    def test_unlisted_nested_member(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):suffix.check_nested(path,spec,{"one","extra"})
    def test_changed_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"modified")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):suffix.check_nested(path,spec,{"one"})
    def test_exact_nested_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            suffix.check_nested(path,spec,{"one"})
    def test_nested_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);target=root/"real";target.write_bytes(b"original")
            path=root/"original.zip";path.symlink_to(target)
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):suffix.check_nested(path,spec,{"one"})
    def test_fixed_member_scope(self):
        text,binary=suffix.fixed_members()
        self.assertEqual(len(text),18)
        self.assertEqual(len(binary),2)
        self.assertEqual(text|binary,set(POLICY["suffix_package"]["files"]))


class OriginalCentre5(unittest.TestCase):
    def data(self):
        p = copy.deepcopy(POLICY)
        return p["centre_loop_package"],p
    def test_exact_validation_descriptor(self):
        cfg,p = self.data()
        validation,final,previous,earliest = centre.validation_policy(
            ROOT,cfg,p,prep.load_module)
        self.assertEqual(cfg["modules"],list(final.MODULES))
        self.assertEqual(cfg["modules"][:2],list(final.PRIOR_MODULES))
        self.assertEqual(cfg["modules"][:1],list(previous.PRIOR_MODULES))
        self.assertEqual(validation["resume_five"]["files"],cfg["files"])
        self.assertEqual(list(earliest.MODULES),cfg["modules"][:1])
    def reject(self, change):
        cfg,p = self.data()
        change(cfg,p)
        with self.assertRaises(ValueError):
            centre.validation_policy(ROOT,cfg,p,prep.load_module)
    def test_wrong_selected_module(self):
        self.reject(lambda c,p:c["selected_inputs"].__setitem__(0,"P196.Foreign"))
    def test_wrong_owner_label(self):
        self.reject(lambda c,p:c.__setitem__("label","Foreign"))
    def test_wrong_original_input_count(self):
        self.reject(lambda c,p:c.__setitem__("expected_original_inputs",7))
    def test_wrong_original_endpoint_count(self):
        self.reject(lambda c,p:c.__setitem__("expected_original_completed_endpoints",11))
    def test_changed_validation_snapshot_path(self):
        self.reject(lambda c,p:c.__setitem__("validation_policy_path","unlisted.json"))
    def test_changed_validation_snapshot_hash(self):
        self.reject(lambda c,p:c.__setitem__("validation_policy_sha256","0"*64))
    def test_changed_original_validator_hash(self):
        self.reject(lambda c,p:p["program_sha256"].__setitem__(centre.FINAL_VALIDATOR,"0"*64))
    def test_changed_original_modules(self):
        self.reject(lambda c,p:c["modules"].pop())
    def test_changed_original_repairs(self):
        self.reject(lambda c,p:c["source_repairs"].pop())
    def test_changed_original_run(self):
        self.reject(lambda c,p:c["original"].__setitem__("run_id",1))
    def test_changed_original_transport(self):
        self.reject(lambda c,p:c["transport"].__setitem__("artifact_sha256","0"*64))
    def test_changed_original_policy(self):
        self.reject(lambda c,p:c.__setitem__("original_policy_sha256","0"*64))
    def test_changed_original_execution(self):
        self.reject(lambda c,p:c.__setitem__("original_execution_sha256","0"*64))
    def test_missing_original_member(self):
        self.reject(lambda c,p:c["files"].pop("execution.json"))
    def test_changed_original_object(self):
        self.reject(lambda c,p:c["targets"][centre.SELECTED[0]].__setitem__("object_sha256","0"*64))
    def test_changed_expected_contract(self):
        self.reject(lambda c,p:c["expected_original_targets"][centre.SELECTED[0]].__setitem__("object_sha256","0"*64))
    def test_fixed_full_five_member_scope(self):
        cfg,p = self.data()
        _validation,final,_previous,_earliest = centre.validation_policy(ROOT,cfg,p,prep.load_module)
        text,binary = final.fixed_members()
        self.assertEqual((len(text),len(binary)),(37,4))
        self.assertEqual(text|binary,set(cfg["files"]))
    def test_exact_nested_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            centre.check_nested(path,spec,{"one"})
    def test_changed_nested_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"modified")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):centre.check_nested(path,spec,{"one"})
    def test_incomplete_nested_member_scope(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"original.zip";path.write_bytes(b"original")
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):centre.check_nested(path,spec,{"one","extra"})
    def test_nested_archive_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);target=root/"real";target.write_bytes(b"original")
            path=root/"original.zip";path.symlink_to(target)
            spec={"transport":{"artifact_bytes":8,"artifact_sha256":D(b"original")},"files":{"one":{}}}
            with self.assertRaises(ValueError):centre.check_nested(path,spec,{"one"})

if __name__ == "__main__":
    unittest.main()
