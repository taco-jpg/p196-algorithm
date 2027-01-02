#!/usr/bin/env python3
"""Separate bounded WidthOne cases; fixture records are not native acceptance."""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import shutil
import tempfile
import unittest

PACKAGE=Path(__file__).resolve().parent
CONTRACT_PIN={"bytes":13546,"sha256":"37ed5d69eb2eab2df0a2ad25f0d8a4127faeb9f0e00f04e5a5fdd7a01934094f","git_blob":"ffbe243af27da16463acec5be7b50617b0c568f4"}
LEXICAL_PIN={"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"}
def checked(name,expected):
    raw=(PACKAGE/name).read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=expected:raise ValueError("Exact fixture dependency: "+name)
    spec=importlib.util.spec_from_file_location("width_fixture_"+name.replace(".","_"),PACKAGE/name)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
D=checked("width_one_contract.py",CONTRACT_PIN);C=D.C
L=checked("lean_source.py",LEXICAL_PIN)
S=D.EXPECTED
SOURCE_ROOT=None

def fixture_binding():
    """Strictly local model; never emitted as an operative Root selection."""
    return {"schema":"p196.width-one.Root-binding.v1","selection_status":"ROOT_SELECTED_FRESH_WIDTH_ONE_PROOF_CHECK",
            "issuer":"Root","repository":"taco-jpg/p196-algorithm",
            "branch":"organization/physical-reorganization-checkpoint-35","selection":D.SELECTION_PIN,
            "source":copy.deepcopy(S["actual_source"]),"expected_source_parents":[S["source_parent"]["commit"]],
            "source_actual":S["actual_source_receipt"],"source_adoption":C.pin(b"fixture-only-adoption"),
            "source_review":S["actual_source_review"],"source_correspondence":S["source_pair"],
            "source_checker_result":S["source_checker_result"],"independent_source_review":S["independent_review"],
            "native_gate_review":C.pin(b"fixture-only-native-source-review"),
            "gate_input":C.pin(b"fixture-only-input"),"workflow_counter_observation":C.pin(b"fixture-only-workflow-observation"),
            "ci_parent":{"commit":"1"*40,"tree":"2"*40,"files":1},"ci_basis":C.pin(b"fixture-only-CI-basis"),
            "expected_ci_parents":["1"*40,S["actual_source"]["commit"]],
            "expected_run_number":1,"expected_attempt":1,"workflow_name":"Width-one proof-script native check",
            "issued_at":"2026-01-01T00:00:00Z","expires":"2026-01-02T00:00:00Z",
            "resource_policy":copy.deepcopy(S["resource_policy"]),"historical_endpoint_requests":0,
            "historical_object_reuse":0,"inherited_replay_credit":0,"failed_common04_product_reuse":False,
            "private_restore":False,"remote_ref_writes":False,"whole_repository_native_acceptance":None}

def passed(metadata=None):
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"metadata":metadata}

def evidence_fixture():
    compiler=C.pin(b"fixture-only-compiler");checker=C.pin(b"fixture-only-checker")
    comp=[];replays={};objects={}
    for row in S["modules"]:
        module=row["module"]
        obj={"module":module,"olean":C.pin(("fixture-olean:"+module).encode()),
             "trace":C.pin(("fixture-trace:"+module).encode()),
             "replay_key":hashlib.sha256(("fixture-replay:"+module).encode()).hexdigest()}
        objects[module]=obj
        comp.append(passed({"kind":"lean","native":compiler,"compilation_module":module,
                            "compilation_source_before":row["source"],"compilation_source_after":row["source"]}))
        replays[module]=[passed({"kind":"checker","native":checker,"original_arguments":[module],
                                "object_before":copy.deepcopy(obj),"object_after":copy.deepcopy(obj)})]
    return comp,replays,objects,{"compiler_native":compiler,"checker_native":checker}

def transition():
    return (":100644 100644 "+S["source_before"]["git_blob"]+" "+S["source_after"]["git_blob"]+
            " M\0"+D.sources(S)[S["target_module"]]["path"]+"\0").encode()

class WidthOneTests(unittest.TestCase):
    def reject(self,function,*arguments):
        with self.assertRaises((ValueError,KeyError,TypeError,FileNotFoundError)):
            function(*arguments)

    def clone(self,parent):
        root=Path(parent)/"source";root.mkdir()
        for name in [r["path"] for r in S["modules"]]+list(S["fixed_inputs"]):
            target=root/name;target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(SOURCE_ROOT/name,target)
        return root

    def test01_complete_exact_five_module_selection(self):
        self.assertEqual(set(D.validate_selection(S)),set(S["topological_order"]))
        self.assertEqual(D.dependency_modules(S),S["topological_order"][:-1])

    def test02_missing_transitive_supplier_is_refused(self):
        value=copy.deepcopy(S);value["modules"].pop(0)
        self.reject(D.validate_selection,value)

    def test03_changed_import_or_extra_module_is_refused(self):
        value=copy.deepcopy(S);value["modules"][-1]["imports"].append("P196.Other")
        self.reject(D.validate_selection,value)
        value=copy.deepcopy(S);value["topological_order"].append("P196.Other")
        self.reject(D.validate_selection,value)

    def test04_five_fresh_objects_and_replays_are_required(self):
        c,r,o,k=evidence_fixture()
        self.assertEqual(D.accept_calls(c,r,o,S,k),{"fresh_compiled":5,"fresh_official_replays":5,
                         "changed_modules":1,"existing_dependency_modules":4,"inherited_replay_credit":0})

    def test05_duplicate_or_missing_compilation_is_refused(self):
        c,r,o,k=evidence_fixture();c[-1]=copy.deepcopy(c[0])
        self.reject(D.accept_calls,c,r,o,S,k)
        c,r,o,k=evidence_fixture();c.pop()
        self.reject(D.accept_calls,c,r,o,S,k)

    def test06_compiler_source_change_is_refused(self):
        c,r,o,k=evidence_fixture();c[0]["metadata"]["compilation_source_after"]=C.pin(b"changed")
        self.reject(D.accept_calls,c,r,o,S,k)

    def test07_wrong_compiler_or_checker_is_refused(self):
        c,r,o,k=evidence_fixture();c[0]["metadata"]["native"]=C.pin(b"other")
        self.reject(D.accept_calls,c,r,o,S,k)
        c,r,o,k=evidence_fixture();r[S["target_module"]][0]["metadata"]["native"]=C.pin(b"other")
        self.reject(D.accept_calls,c,r,o,S,k)

    def test08_missing_or_duplicate_replay_is_refused(self):
        c,r,o,k=evidence_fixture();r[S["target_module"]]=[]
        self.reject(D.accept_calls,c,r,o,S,k)
        c,r,o,k=evidence_fixture();r[S["target_module"]]*=2
        self.reject(D.accept_calls,c,r,o,S,k)

    def test09_changed_object_or_trace_is_refused(self):
        for field in ("olean","trace","replay_key"):
            c,r,o,k=evidence_fixture();m=S["target_module"]
            r[m][0]["metadata"]["object_after"][field]="changed"
            self.reject(D.accept_calls,c,r,o,S,k)

    def test10_missing_trace_is_refused(self):
        c,r,o,k=evidence_fixture();m=S["target_module"];o[m]["trace"]=None
        for key in ("object_before","object_after"):r[m][0]["metadata"][key]["trace"]=None
        self.reject(D.accept_calls,c,r,o,S,k)

    def test11_failed_or_truncated_native_call_is_refused(self):
        for field,value in (("status","FAILED"),("returncode",1),("complete_streams",False),
                            ("overflow",True),("interrupted_signal",15)):
            c,r,o,k=evidence_fixture();c[0][field]=value
            self.reject(D.accept_calls,c,r,o,S,k)

    def test12_exact_external_binding_shape(self):
        begin,end=D.validate_binding(fixture_binding(),S)
        self.assertEqual(end-begin,86400)
        value=fixture_binding();value["unexpected"]=1
        self.reject(D.validate_binding,value,S)

    def test13_actual_source_or_parent_drift_is_refused(self):
        value=fixture_binding();value["source"]["commit"]="3"*40
        self.reject(D.validate_binding,value,S)
        value=fixture_binding();value["expected_source_parents"]=["3"*40]
        self.reject(D.validate_binding,value,S)

    def test14_boolean_counter_or_run_number_is_refused(self):
        for key in ("expected_run_number","expected_attempt","historical_endpoint_requests"):
            value=fixture_binding();value[key]=True
            self.reject(D.validate_binding,value,S)

    def test15_historical_credit_or_restore_is_refused(self):
        for key,value in (("historical_endpoint_requests",1),("historical_object_reuse",1),
                          ("inherited_replay_credit",1),("failed_common04_product_reuse",True),
                          ("private_restore",True),("whole_repository_native_acceptance",True)):
            b=fixture_binding();b[key]=value
            self.reject(D.validate_binding,b,S)

    def test16_ci_parent_order_and_branch_are_exact(self):
        value=fixture_binding();value["expected_ci_parents"].reverse()
        self.reject(D.validate_binding,value,S)
        value=fixture_binding();value["branch"]="main"
        self.reject(D.validate_binding,value,S)

    def test17_exact_source_transition_and_extra_change_refusal(self):
        self.assertTrue(D.validate_source_transition(transition(),S,fixture_binding()))
        self.reject(D.validate_source_transition,transition()+transition(),S,fixture_binding())
        self.reject(D.validate_source_transition,transition().replace(b" M\0",b" A\0"),S,fixture_binding())

    def test18_complete_public_headers_and_token_are_literal(self):
        body=(SOURCE_ROOT/D.sources(S)[S["target_module"]]["path"]).read_text("utf-8")
        self.assertEqual(len(D.validate_headers(body,S)),6)
        prior=body.replace("  all_goals solve\n","  all_goals first\n")
        self.assertEqual(C.pin(prior.encode()),S["source_before"])
        self.reject(D.validate_headers,prior,S)

    def test19_six_exact_full_type_and_axiom_queries(self):
        row=D.sources(S)[S["target_module"]];body=D.type_audit(row).decode()
        self.assertEqual(body.count("#check @"),6);self.assertEqual(body.count("#print axioms "),6)
        self.assertIn("set_option pp.all true\nset_option pp.universes true\n",body)
        for name in row["public_declarations"]:self.assertIn("#check @"+name+"\n#print axioms "+name+"\n",body)

    def test20_current_source_files_and_imports(self):
        files,graph=D.validate_source_files(SOURCE_ROOT,S,L)
        self.assertEqual(len(files),8);self.assertEqual(len(graph),5)

    def test21_real_source_mutation_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=self.clone(tmp);path=root/S["modules"][0]["path"]
            path.write_bytes(path.read_bytes()+b"\n")
            self.reject(D.validate_source_files,root,S,L)

    def test22_real_extra_project_source_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=self.clone(tmp);(root/"lean/P196/Extra.lean").write_text("import Std\n")
            self.reject(D.validate_source_files,root,S,L)

    def test23_real_preexisting_object_and_ledger_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/"lean").mkdir()
            self.assertTrue(D.require_empty_native_cache(root))
            (root/"lean/.lake/build").mkdir(parents=True)
            self.assertTrue(D.require_empty_native_cache(root))
            cached=root/"lean/.lake/build/cached.olean";cached.write_bytes(b"old-object")
            self.reject(D.require_empty_native_cache,root)
            cached.unlink();(root/"lean/.lake/build").rmdir()
            (root/"lean/.lake/kernel-replay-ok.json").write_text("{}")
            self.reject(D.require_empty_native_cache,root)

    def test24_real_complete_phase_streams_and_mutation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);record=passed();record["streams"]={}
            for name,raw in (("stdout",b"whole stdout\n"),("stderr",b"")):
                (root/(name+".log")).write_bytes(raw)
                record["streams"][name]={"path":name+".log",**C.pin(raw)}
            self.assertTrue(D.verify_phase_streams(root,record))
            (root/"stdout.log").write_bytes(b"changed")
            self.reject(D.verify_phase_streams,root,record)

    def test25_original_resource_and_object_limits(self):
        self.assertEqual(S["resource_policy"]["address_space_bytes"],8589934592)
        self.assertEqual(S["resource_policy"]["cpu_seconds_per_native_call"],1200)
        self.assertEqual(S["resource_policy"]["wall_seconds_per_native_call"],1200)
        self.assertEqual(S["object_bounds"],{"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736})
        value=fixture_binding();value["resource_policy"]["cpu_seconds_per_native_call"]+=1
        self.reject(D.validate_binding,value,S)

    def test26_real_source_symlink_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=self.clone(tmp);path=root/S["modules"][0]["path"];other=Path(tmp)/"external"
            path.rename(other);path.symlink_to(other)
            self.reject(D.validate_source_files,root,S,L)

    def test27_original_public_axiom_domain(self):
        names=D.sources(S)[S["target_module"]]["public_declarations"]
        raw="".join("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names).encode()
        self.assertEqual(set(C.observe_axioms(raw,names)),set(names))
        self.reject(C.observe_axioms,raw.replace(b"Quot.sound",b"sorryAx"),names)
        self.reject(C.observe_axioms,raw+b"warning: incomplete\n",names)

    def test28_complete_selected_before_after_measurement(self):
        expected={r["path"]:r["source"] for r in S["modules"]};expected.update(S["fixed_inputs"])
        measured={name:C.file_pin(SOURCE_ROOT/name) for name in expected}
        self.assertEqual(measured,expected)
        value=fixture_binding();value["source_actual"]=C.pin(b"other-actual")
        self.reject(D.validate_binding,value,S)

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
    global SOURCE_ROOT
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True)
    parser.add_argument("--source-root",required=True);args=parser.parse_args()
    SOURCE_ROOT=Path(args.source_root).resolve()
    methods=sorted(n for n in dir(WidthOneTests) if n.startswith("test"))
    C.need(len(methods)==28,"Exact owned case domain")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(WidthOneTests)
    result=unittest.TextTestRunner(verbosity=2,resultclass=Results).run(suite)
    record={"schema":"p196.width-one.owned-cases.v1","status":"PASSED" if result.wasSuccessful() else "FAILED",
            "expected":28,"ran":result.testsRun,"methods":methods,"cases":result.case_rows,
            "failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
            "native_execution":False,"original_endpoint_requests":0,"production_authority":False}
    C.atomic(Path(args.out),record,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun==28 and not result.skipped else 1
if __name__=="__main__":raise SystemExit(main())
