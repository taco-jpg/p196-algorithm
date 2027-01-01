#!/usr/bin/env python3
"""Owned synthetic cases for the additive 33-module public verification boundary."""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import sys
import tempfile
import unittest

PACKAGE=Path(__file__).resolve().parent
CONTRACT_PIN={"bytes":16345,"sha256":"5b7a3ba8b84b19232621d429fade3deb0641d700fb7c7bbdd3c609c7602124fc","git_blob":"e435b05410c06e6411e717b27b0ee5067e348c82"}
SELECTION_PIN={"bytes":135805,"sha256":"3b9ca4a6c722a25ed111cc1336fd4badb57cb69853f0751d9560428bd853ab73","git_blob":"85fd10f07cf42dabf9f0d9ddbe074051dba3dfcb"}

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
raw=(PACKAGE/"canonical_delta_contract.py").read_bytes()
if pin(raw)!=CONTRACT_PIN:raise ValueError("Exact current contract fixture")
spec=importlib.util.spec_from_file_location("canonical_delta_contract",PACKAGE/"canonical_delta_contract.py")
D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D);C=D.C
raw=(PACKAGE/"selection.json").read_bytes()
if pin(raw)!=SELECTION_PIN:raise ValueError("Exact complete current source selection fixture")
SELECTION=C.strict(raw)

def binding():
    return {"schema":"p196.public-canonical-delta.binding.v1",
            "selection_status":"ROOT_SELECTED_PUBLIC_CANONICAL_DELTA","repository":"taco-jpg/p196-algorithm",
            "selection":SELECTION_PIN,
            "baseline":{"commit":"1"*40,"tree":"2"*40,"lean_tree":SELECTION["baseline_lean_tree"],"files":112010},
            "target":{"commit":"3"*40,"tree":"4"*40,"lean_tree":SELECTION["target_lean_tree"],"files":112046},
            "Root_source_adoption":pin(b"synthetic-only-source"),
            "physical_actual":pin(b"synthetic-only-actual"),"private_restore":False,
            "remote_ref_writes":False,"original_Actions_endpoint_requests":0,
            "whole_repository_native_acceptance":None}

def state():
    rows=D.sources(SELECTION)
    graph={m:sorted(set(r["imports"])-{"Std"}) for m,r in rows.items()}
    for i in range(7473):graph["P196.SyntheticDependencyFixture.M%04d"%i]=[]
    files={r["path"]:{"mode":"100644","identity":r["source"]} for r in rows.values()}
    files.update({r["path"]:{"mode":"100644","identity":r["identity"]} for r in SELECTION["registry"]})
    return {"graph":graph,"modules_sha256":{m:hashlib.sha256(m.encode()).hexdigest() for m in graph},
            "files":files,"registry":{"projects":{r["project"]:r["contract"] for r in SELECTION["registry"]}},
            "registry_sha256":"5"*64,"source_tree_sha256":"6"*64}

def inventories():
    before={"synthetic-native-input/%05d"%i:{"mode":"100644","type":"blob","git_blob":"7"*40,"bytes":i}
            for i in range(8187)}
    after=dict(before)
    after.update({r["path"]:r["after"] for r in SELECTION["operations"]})
    return before,after

def report():
    s=state();b=binding()
    keys={m:hashlib.sha256(("key:"+m).encode()).hexdigest() for m in D.new_modules(SELECTION)}
    return {"status":"passed","mode":"changed","base":b["baseline"]["commit"],"errors":[],
            "source_commit":b["target"]["commit"],"toolchain":SELECTION["toolchain"],
            "source_modules_sha256":s["modules_sha256"],"source_tree_sha256":s["source_tree_sha256"],
            "registry_sha256":s["registry_sha256"],"requested_build_modules":D.new_modules(SELECTION),
            "requested_audit_projects":sorted(r["project"] for r in SELECTION["registry"]),
            "verification_script_sha256":SELECTION["fixed_native_inputs"]["tools/verify.py"]["sha256"],
            "verification_support_sha256":{n:SELECTION["fixed_native_inputs"]["tools/"+n]["sha256"]
                                          for n in ("lean_source.py","registry_fragments.py")},
            "phases":{"rules":{"status":"passed"},"build":{"status":"passed","returncode":0,"selected_module_count":33},
                      "kernel_replay":{"status":"passed","module_count":33,"requested_replay_count":33,"batch_size":1,
                                       "accepted_unchanged_count":0,"incomplete_count":0,"errors":[],
                                       "accepted_module_keys":keys},
                      "axioms":{"status":"passed","endpoint_entries_checked":266,"errors":[]}},
            "endpoint_audits":{r["project"]:{"requested":r["contract"]["endpoints"],
                 "observed_axioms":{n:[] for n in r["contract"]["endpoints"]}} for r in SELECTION["registry"]}}

def success(metadata):
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"metadata":metadata}

def calls():
    runtime={"compiler_native":pin(b"synthetic-compiler"),"checker_native":pin(b"synthetic-checker")}
    objects={m:{"module":m,"olean":pin(("object:"+m).encode()),"trace":pin(("trace:"+m).encode()),
                "replay_key":hashlib.sha256(("key:"+m).encode()).hexdigest()} for m in D.sources(SELECTION)}
    compilation=[success({"compilation_module":m,"kind":"lean","native":runtime["compiler_native"],
                         "compilation_source_before":r["source"],"compilation_source_after":r["source"]})
                 for m,r in D.sources(SELECTION).items()]
    replays={m:[success({"kind":"checker","original_arguments":[m],"native":runtime["checker_native"],
                        "object_before":value,"object_after":value})] for m,value in objects.items()}
    return compilation,replays,objects,runtime

class CanonicalDeltaTests(unittest.TestCase):
    def reject(self,fn,*args):
        with self.assertRaises((ValueError,TypeError,KeyError)):fn(*args)

    def test01_complete_literal_profile(self):
        self.assertEqual(len(D.validate_selection(SELECTION)),52)

    def test02_duplicate_source_owner(self):
        value=copy.deepcopy(SELECTION);value["new_sources"][1]=value["new_sources"][0]
        self.reject(D.validate_selection,value)

    def test03_missing_transitive_supplier(self):
        value=copy.deepcopy(SELECTION);value["new_sources"][0]["imports"].append("P196.MissingSupplier")
        self.reject(D.validate_selection,value)

    def test04_dependency_order_is_exact(self):
        value=copy.deepcopy(SELECTION);value["topological_order"]=list(reversed(value["topological_order"]))
        self.reject(D.validate_selection,value)

    def test05_four_key_physical_tuple(self):
        value=copy.deepcopy(SELECTION);value["operations"][0]["after"]["sha256"]="a"*64
        self.reject(D.validate_selection,value)

    def test06_duplicate_public_declaration(self):
        value=copy.deepcopy(SELECTION)
        row=next(r for r in value["new_sources"] if len(r["public_declarations"])>1)
        row["public_declarations"][1]=row["public_declarations"][0]
        self.reject(D.validate_selection,value)

    def test07_registry_endpoint_coverage(self):
        value=copy.deepcopy(SELECTION);value["registry"][0]["contract"]["endpoints"].pop()
        self.reject(D.validate_selection,value)

    def test08_exact_root_binding_shape(self):
        self.assertEqual(D.validate_binding(binding(),SELECTION),binding())

    def test09_missing_actual_authority_is_refused(self):
        value=binding();value["Root_source_adoption"]=None
        self.reject(D.validate_binding,value,SELECTION)

    def test10_boolean_file_count_is_refused(self):
        value=binding();value["target"]["files"]=True
        self.reject(D.validate_binding,value,SELECTION)

    def test11_wrong_native_tree_is_refused(self):
        value=binding();value["target"]["lean_tree"]="8"*40
        self.reject(D.validate_binding,value,SELECTION)

    def test12_complete_native_tree_parser(self):
        raw=("100644 blob "+"a"*40+" 0\tlean/empty.txt\0").encode()
        self.assertEqual(D.tree_rows(raw)["lean/empty.txt"]["bytes"],0)

    def test13_symlink_native_input_is_refused(self):
        raw=("120000 blob "+"a"*40+" 1\tlean/link\0").encode()
        self.reject(D.tree_rows,raw)

    def test14_path_traversal_is_refused(self):
        raw=("100644 blob "+"a"*40+" 1\tlean/../outside\0").encode()
        self.reject(D.tree_rows,raw)

    def test15_complete_additive_native_transition(self):
        before,after=inventories()
        self.assertEqual(D.check_transition(before,after,SELECTION)["additions"],36)

    def test16_changed_old_native_leaf_is_refused(self):
        before,after=inventories();after[next(iter(before))]={"mode":"100644","type":"blob","git_blob":"8"*40,"bytes":1}
        self.reject(D.check_transition,before,after,SELECTION)

    def test17_extra_native_input_is_refused(self):
        before,after=inventories();after["lean/unselected.txt"]={"mode":"100644","type":"blob","git_blob":"8"*40,"bytes":1}
        self.reject(D.check_transition,before,after,SELECTION)

    def test18_exact_transitive_graph(self):
        self.assertEqual(len(D.check_graph(state(),SELECTION)["closure"]),52)

    def test19_unknown_import_is_refused(self):
        value=state();value["graph"][D.new_modules(SELECTION)[0]]=["P196.MissingSupplier"]
        self.reject(D.check_graph,value,SELECTION)

    def test20_old_module_importing_new_source_is_refused(self):
        value=state();value["graph"]["P196.SyntheticDependencyFixture.M0000"]=[D.new_modules(SELECTION)[0]]
        self.reject(D.check_graph,value,SELECTION)

    def test21_changed_verifier_requires_fresh_all33(self):
        value=report()
        self.assertEqual(len(D.accept_report(value,state(),SELECTION,binding())),33)
        value["phases"]["kernel_replay"]["accepted_unchanged_count"]=1
        self.reject(D.accept_report,value,state(),SELECTION,binding())

    def test22_exact_one_compile_per_closure_module(self):
        compilation,replays,objects,runtime=calls()
        self.assertEqual(D.accept_calls(compilation,replays,objects,SELECTION,runtime)["fresh_compiled"],52)
        compilation[1]=compilation[0]
        self.reject(D.accept_calls,compilation,replays,objects,SELECTION,runtime)

    def test23_changed_replay_object_is_refused(self):
        compilation,replays,objects,runtime=calls();module=next(iter(replays))
        replays=copy.deepcopy(replays)
        replays[module][0]["metadata"]["object_after"]["olean"]=pin(b"changed-object")
        self.reject(D.accept_calls,compilation,replays,objects,SELECTION,runtime)

    def test24_literal_type_queries_and_owned_runtime_children(self):
        self.assertEqual(sum(D.type_audit(r).count(b"\n#check @") for r in SELECTION["new_sources"]),266)
        self.assertEqual(sum(D.type_audit(r).count(b"\n#print axioms ") for r in SELECTION["new_sources"]),266)
        for row in SELECTION["new_sources"]:
            query=D.type_audit(row)
            self.assertEqual(query.splitlines()[:4],[
                ("import "+row["module"]).encode("utf-8"),b"set_option pp.all true",
                b"set_option pp.universes true",b"set_option format.width 1000000"])
            self.assertNotIn(b"set_option pp.width ",query)
        C.enable_reaping()
        with tempfile.TemporaryDirectory(prefix="canonical-delta-owned-") as temporary:
            root=Path(temporary);home=root/"home";home.mkdir();tmp=root/"tmp";tmp.mkdir()
            env=C.clean_environment(home,tmp,"/usr/bin:/bin")
            good=C.run([sys.executable,"-I","-B","-c","print('synthetic-owned-child')"],root,env,root/"good",10,log_cap=4096)
            C.successful(good)
            self.assertEqual((root/"good/stdout.log").read_bytes(),b"synthetic-owned-child\n")
            bad=C.run([sys.executable,"-I","-B","-c","raise SystemExit(7)"],root,env,root/"bad",10,log_cap=4096)
            self.reject(C.successful,bad)
            self.assertEqual(bad["returncode"],7)
            self.assertEqual(C.cleanup_owned(),{"killed":[],"remaining":{}})

class Results(unittest.TextTestResult):
    def startTest(self,test):
        super().startTest(test);self.case_rows.append({"name":test._testMethodName,"status":"RUNNING"})
    def addSuccess(self,test):
        super().addSuccess(test);self.case_rows[-1]["status"]="PASS"
    def addFailure(self,test,err):
        super().addFailure(test,err);self.case_rows[-1]["status"]="FAIL"
    def addError(self,test,err):
        super().addError(test,err);self.case_rows[-1]["status"]="ERROR"
    def addSkip(self,test,reason):
        super().addSkip(test,reason);self.case_rows[-1]["status"]="SKIP"
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.case_rows=[]

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    methods=sorted(n for n in dir(CanonicalDeltaTests) if n.startswith("test"))
    C.need(len(methods)==24,"Exact owned case domain")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(CanonicalDeltaTests)
    result=unittest.TextTestRunner(verbosity=2,resultclass=Results).run(suite)
    record={"schema":"p196.public-canonical-delta.owned-cases.v1","status":"PASSED" if result.wasSuccessful() else "FAILED",
            "expected":24,"ran":result.testsRun,"methods":methods,"cases":result.case_rows,
            "failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
            "native_execution":False,"original_endpoint_requests":0,"production_authority":False}
    C.atomic(Path(args.out),record,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun==24 and not result.skipped else 1
if __name__=="__main__":raise SystemExit(main())
