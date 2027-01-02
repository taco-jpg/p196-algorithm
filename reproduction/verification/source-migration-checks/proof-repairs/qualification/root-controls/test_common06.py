#!/usr/bin/env python3
"""Separate bounded fresh54 Common06 cases; fixture records are not native acceptance."""
from pathlib import Path
import argparse
import ast
import base64
import subprocess
import sys
import copy
import hashlib
import importlib.util
import json
import os
import shutil
import tempfile
import unittest

PACKAGE=Path(__file__).resolve().parent
CONTRACT_PIN={"bytes":17028,"sha256":"4486ebb0f04de52ae9dee19bfb7aea807e2bc63f54e59641ce5278a4d5377a81","git_blob":"e0bdfa6b6765d5109fe37cd4af0890b8f44cd979"}
LEXICAL_PIN={"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"}
def checked(name,expected):
    raw=(PACKAGE/name).read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=expected:raise ValueError("Exact fixture dependency: "+name)
    spec=importlib.util.spec_from_file_location("width_fixture_"+name.replace(".","_"),PACKAGE/name)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
D=checked("common06_contract.py",CONTRACT_PIN);C=D.C
L=checked("lean_source.py",LEXICAL_PIN)
S=D.EXPECTED
SOURCE_ROOT=None

def fixture_binding():
    """Strictly local model; never emitted as an operative Root selection."""
    return {"schema":"p196.common06.Root-binding.v1","selection_status":"ROOT_SELECTED_FRESH_COMMON06_PROOF_CHECK",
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
            "expected_run_number":1,"expected_attempt":1,"workflow_name":"Common06 two-proof native check",
            "issued_at":"2026-01-01T00:00:00Z","expires":"2026-01-02T00:00:00Z",
            "resource_policy":copy.deepcopy(S["resource_policy"]),"historical_endpoint_requests":0,
            "historical_object_reuse":0,"inherited_replay_credit":0,"failed_common06_product_reuse":False,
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
    return b"".join((":100644 100644 "+r["source_before"]["git_blob"]+" "+r["source"]["git_blob"]+
                    " M\0"+r["path"]+"\0").encode()
                   for r in sorted((D.sources(S)[m] for m in S["target_modules"]),key=lambda r:r["path"]))

def fixture_replay_phases(root):
    """Synthetic process observations only; no compiler, proof, or Root authority."""
    rows=[]
    for i,module in enumerate(S["topological_order"]):
        name="fresh-replay-%02d"%i;relative="phases/%03d-%s"%(i+1,name)
        directory=Path(root)/relative;directory.mkdir(parents=True)
        record=passed();record["streams"]={}
        for stream,body in (("stdout",("fixture replay "+module+"\n").encode()),("stderr",b"")):
            (directory/(stream+".log")).write_bytes(body)
            record["streams"][stream]={"path":stream+".log",**C.pin(body)}
        identity=C.atomic(directory/"receipt.json",record,initial=True)
        rows.append({"name":name,"receipt":relative+"/receipt.json","identity":identity,"status":"PASSED"})
    return rows

def source_methods(path):
    return sorted(n.name for cls in ast.parse(Path(path).read_text()).body if isinstance(cls,ast.ClassDef)
                  for n in cls.body if isinstance(n,ast.FunctionDef) and n.name.startswith("test"))

def fixture_diagnostic_domain(root):
    root=Path(root);rows=fixture_replay_phases(root);bundle=D.replay_phase_bundle(root,rows,S)
    bundle_pin=C.atomic(root/"official-replay-phases.json",bundle,initial=True)
    execution={"schema":"p196.common06.fresh-native-execution.v1","status":"FIXTURE_ONLY",
               "phases":rows,"complete_official_replay_phase_bundle":bundle_pin,"native_acceptance":False}
    domains=[("antecedent-width-one/test_canonical_delta.py","antecedent-cases.json","antecedent_cases",
              "p196.public-moving-cuts-periodic-forcing.owned-cases.v1",36),
             ("antecedent-width-one/test_width_one.py","width-one-cases.json","width_one_cases",
              "p196.width-one.owned-cases.v1",28),
             ("test_common06.py","owned-cases.json","owned_cases","p196.common06.owned-cases.v1",32)]
    for path,name,key,schema,count in domains:
        methods=source_methods(PACKAGE/path)
        record={"schema":schema,"status":"PASSED","expected":count,"ran":count,"methods":methods,
                "cases":[{"name":n,"status":"PASS"} for n in methods],
                "failures":0,"errors":0,"skipped":0,"native_execution":False,
                "production_authority":False,"original_endpoint_requests":0}
        execution[key]=C.atomic(root/name,record,initial=True)
    C.atomic(root/"controls-before.json",{"fixture_only":True},initial=True)
    C.atomic(root/"execution.json",execution,initial=True)
    return rows,bundle,execution

class Common06Tests(unittest.TestCase):
    def reject(self,function,*arguments):
        with self.assertRaises((ValueError,KeyError,TypeError,FileNotFoundError)):
            function(*arguments)

    def clone(self,parent):
        root=Path(parent)/"source";root.mkdir()
        for name in [r["path"] for r in S["modules"]]+list(S["fixed_inputs"]):
            target=root/name;target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(SOURCE_ROOT/name,target)
        return root

    def test01_complete_exact_54_module_selection(self):
        self.assertEqual(set(D.validate_selection(S)),set(S["topological_order"]))
        self.assertEqual(len(D.new_modules(S)),2)
        self.assertEqual(D.dependency_modules(S),[m for m in S["topological_order"] if m not in S["target_modules"]])
        self.assertEqual(len(D.dependency_modules(S)),52)

    def test02_missing_transitive_supplier_is_refused(self):
        value=copy.deepcopy(S);value["modules"].pop(0)
        self.reject(D.validate_selection,value)

    def test03_changed_import_or_extra_module_is_refused(self):
        value=copy.deepcopy(S);value["modules"][-1]["imports"].append("P196.Other")
        self.reject(D.validate_selection,value)
        value=copy.deepcopy(S);value["topological_order"].append("P196.Other")
        self.reject(D.validate_selection,value)

    def test04_all54_fresh_objects_and_replays_are_required(self):
        c,r,o,k=evidence_fixture()
        self.assertEqual(D.accept_calls(c,r,o,S,k),{"fresh_compiled":54,"fresh_official_replays":54,
                         "changed_modules":2,"existing_dependency_modules":52,"inherited_replay_credit":0})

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
        c,r,o,k=evidence_fixture();r[S["target_modules"][0]][0]["metadata"]["native"]=C.pin(b"other")
        self.reject(D.accept_calls,c,r,o,S,k)

    def test08_missing_or_duplicate_replay_is_refused(self):
        c,r,o,k=evidence_fixture();r[S["target_modules"][0]]=[]
        self.reject(D.accept_calls,c,r,o,S,k)
        c,r,o,k=evidence_fixture();r[S["target_modules"][0]]*=2
        self.reject(D.accept_calls,c,r,o,S,k)

    def test09_changed_object_or_trace_is_refused(self):
        for field in ("olean","trace","replay_key"):
            c,r,o,k=evidence_fixture();m=S["target_modules"][0]
            r[m][0]["metadata"]["object_after"][field]="changed"
            self.reject(D.accept_calls,c,r,o,S,k)

    def test10_missing_trace_is_refused(self):
        c,r,o,k=evidence_fixture();m=S["target_modules"][0];o[m]["trace"]=None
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
                          ("inherited_replay_credit",1),("failed_common06_product_reuse",True),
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

    def test18_complete_public_headers_and_two_insertions_are_literal(self):
        counts=[]
        for module,hypothesis in zip(S["target_modules"],("hh","hb")):
            row=D.sources(S)[module];body=(SOURCE_ROOT/row["path"]).read_text("utf-8")
            counts.append(len(D.validate_headers(body,S,module)))
            insertion="  have _ := "+hypothesis+"\n"
            self.assertEqual(body.count(insertion),1)
            prior=body.replace(insertion,"",1)
            self.assertEqual(C.pin(prior.encode()),row["source_before"])
            self.reject(D.validate_headers,prior,S,module)
        self.assertEqual(sorted(counts),[5,18])

    def test19_all23_exact_full_type_and_axiom_queries(self):
        count=0;originals=[]
        for module in S["target_modules"]:
            row=D.sources(S)[module];body=D.type_audit(row).decode()
            self.assertEqual(body.count("#check @"),len(row["public_declarations"]))
            self.assertEqual(body.count("#print axioms "),len(row["public_declarations"]))
            self.assertIn("set_option pp.all true\nset_option pp.universes true\n",body)
            for name in row["public_declarations"]:self.assertIn("#check @"+name+"\n#print axioms "+name+"\n",body)
            count+=len(row["public_declarations"]);originals+=row["original_queries"]
        self.assertEqual(count,23);self.assertEqual(len(originals),3)

    def test20_current_source_files_and_imports(self):
        files,graph=D.validate_source_files(SOURCE_ROOT,S,L)
        self.assertEqual(len(files),57);self.assertEqual(len(graph),54)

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
        names=[n for m in S["target_modules"] for n in D.sources(S)[m]["public_declarations"]]
        self.assertEqual(len(names),23)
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

    def test29_real_lossless_complete54_replay_bundle(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows=fixture_replay_phases(tmp);bundle=D.replay_phase_bundle(tmp,rows,S)
            self.assertEqual(bundle["file_count"],162)
            self.assertEqual(bundle["modules"],S["topological_order"])
            self.assertEqual(bundle["phases"],rows)
            total=0
            for name,record in bundle["files"].items():
                body=base64.b64decode(record["base64"],validate=True)
                self.assertEqual(body,(Path(tmp)/name).read_bytes())
                self.assertEqual(C.pin(body),record["identity"]);total+=len(body)
            self.assertEqual(total,bundle["whole_original_bytes"])
            self.assertLessEqual(len(C.encoded(bundle)),4194304)

    def test30_replay_bundle_missing_duplicate_order_and_stream_refusal(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows=fixture_replay_phases(tmp)
            self.reject(D.replay_phase_bundle,tmp,rows[:-1],S)
            duplicate=copy.deepcopy(rows);duplicate[-1]=duplicate[0]
            self.reject(D.replay_phase_bundle,tmp,duplicate,S)
            self.reject(D.replay_phase_bundle,tmp,list(reversed(rows)),S)
            source=Path(tmp)/rows[0]["receipt"];source.with_name("stderr.log").write_bytes(b"changed")
            self.reject(D.replay_phase_bundle,tmp,rows,S)

    def test31_replay_bundle_path_size_and_failed_phase_refusal(self):
        with tempfile.TemporaryDirectory() as tmp:
            rows=fixture_replay_phases(tmp);bad=copy.deepcopy(rows)
            bad[0]["receipt"]="../outside/receipt.json"
            self.reject(D.replay_phase_bundle,tmp,bad,S)
            bad=copy.deepcopy(rows);bad[0]["identity"]["bytes"]=1048577
            self.reject(D.replay_phase_bundle,tmp,bad,S)
            receipt=Path(tmp)/rows[0]["receipt"];record=C.strict(receipt.read_bytes())
            record["status"]="FAILED";rows[0]["identity"]=C.atomic(receipt,record)
            self.reject(D.replay_phase_bundle,tmp,rows,S)
        with tempfile.TemporaryDirectory() as tmp:
            rows=fixture_replay_phases(tmp);receipt=Path(tmp)/rows[0]["receipt"]
            raw=b"x"*4194305;receipt.with_name("stdout.log").write_bytes(raw)
            record=C.strict(receipt.read_bytes());record["streams"]["stdout"]={"path":"stdout.log",**C.pin(raw)}
            rows[0]["identity"]=C.atomic(receipt,record)
            self.reject(D.replay_phase_bundle,tmp,rows,S)

    def test32_real_exporter_full_bundle_and_inner_corruption_refusal(self):
        self.assertIn("complete_official_replay_phase_bundle=replay_bundle_pin",
                      (PACKAGE/"common06_native.py").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            rows,bundle,execution=fixture_diagnostic_domain(tmp);root=Path(tmp)
            command=[sys.executable,"-I","-B",str(PACKAGE/"export_diagnostics.py"),tmp]
            process=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
            self.assertEqual(process.returncode,0,process.stderr.decode())
            prefix=b"PUBLIC_COMMON06_COMPLETE_DIAGNOSTICS "
            frames=[json.loads(line[len(prefix):]) for line in process.stdout.splitlines() if line.startswith(prefix)]
            self.assertEqual(len(frames),len(process.stdout.splitlines()))
            self.assertEqual(frames[0]["manifest"]["complete54_replay_bundle"],True)
            self.assertLessEqual(len(process.stdout),8388608)
            files={}
            for row in frames:
                if row["kind"]=="file":files[row["path"]]=bytearray()
                if row["kind"]=="chunk":
                    target=files[row["path"]]
                    self.assertEqual(row["byte_offset"],len(target))
                    target.extend(base64.b64decode(row["base64"],validate=True))
                if row["kind"]=="end":self.assertEqual(C.pin(bytes(files[row["path"]])),row["whole"])
            self.assertEqual(bytes(files["official-replay-phases.json"]),(root/"official-replay-phases.json").read_bytes())
            first=next(iter(bundle["files"]));bundle["files"][first]["base64"]="YQ=="
            execution["complete_official_replay_phase_bundle"]=C.atomic(root/"official-replay-phases.json",bundle)
            C.atomic(root/"execution.json",execution)
            failed=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
            self.assertNotEqual(failed.returncode,0)
            self.assertEqual(failed.stdout,b"")
            (root/"official-replay-phases.json").unlink()
            absent=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
            self.assertNotEqual(absent.returncode,0)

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
    methods=sorted(n for n in dir(Common06Tests) if n.startswith("test"))
    C.need(len(methods)==32,"Exact owned case domain")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Common06Tests)
    result=unittest.TextTestRunner(verbosity=2,resultclass=Results).run(suite)
    record={"schema":"p196.common06.owned-cases.v1","status":"PASSED" if result.wasSuccessful() else "FAILED",
            "expected":32,"ran":result.testsRun,"methods":methods,"cases":result.case_rows,
            "failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
            "native_execution":False,"original_endpoint_requests":0,"production_authority":False}
    C.atomic(Path(args.out),record,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun==32 and not result.skipped else 1
if __name__=="__main__":raise SystemExit(main())
