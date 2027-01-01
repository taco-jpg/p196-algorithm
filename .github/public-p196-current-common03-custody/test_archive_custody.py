#!/usr/bin/env python3
"""Offline common03 prefix/failure fixtures; no original endpoint or native invocation."""
from pathlib import Path
import ast
import base64
import copy
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

spec=importlib.util.spec_from_file_location("common03_custody_under_test",Path(__file__).with_name("archive_custody.py"))
D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
M=D.M;O=D.O
CFG=M.strict(Path(__file__).with_name("custody.json").read_bytes())
enc=O.encoded
PREFIX="p196-public-evidence/"
CENSUS="p196-public-runtime/diagnostic-census.json"
DELIVERY="public-shared-delivery.json"

def metadata():
    s=CFG["original"]
    run={"id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"event":"push",
         "head_branch":CFG["branch"].removeprefix("refs/heads/"),"name":s["workflow"],
         "path":s["workflow_path"],"status":"completed","conclusion":"failure",
         "repository":{"id":CFG["repository_id"],"full_name":CFG["repository"]}}
    job={"id":s["job"],"run_id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],
         "name":s["job_name"],"status":"completed","conclusion":"failure"}
    artifact={"id":s["artifact"],"name":s["name"],"size_in_bytes":s["bytes"],
              "digest":"sha256:"+s["sha256"],"expired":False,
              "workflow_run":{"id":s["run"],"head_sha":s["head"],"repository_id":CFG["repository_id"],
                              "head_repository_id":CFG["repository_id"]}}
    return run,job,artifact

def receipt(files,path,status="PASSED",code=0,stdout=b"fixture output\n",stderr=b""):
    parent=path.rsplit("/",1)[0]+"/";streams={}
    for name,raw in (("stdout",stdout),("stderr",stderr)):
        files[parent+name+".log"]=raw;streams[name]={"path":name+".log",**O.pin(raw)}
    row={"status":status,"returncode":code,"streams":streams,
         "metadata":{"kind":"lean","compilation_module":"P196.SyntheticFixture",
                     "compilation_source_before":O.pin(b"synthetic; never executed"),
                     "compilation_source_after":O.pin(b"synthetic; never executed"),
                     "native":O.pin(b"synthetic binary identity"),
                     "original_arguments":["SyntheticFixture.lean"],"object_before":None,"object_after":None}}
    files[path]=enc(row)
    return O.pin(files[path]),len(stdout)+len(stderr)

def fixture():
    cfg=copy.deepcopy(CFG);files={};phases=[]
    tail=b"FULL_TAIL_DIAGNOSTIC\n"
    stdout=b"x"*(315247-len(tail))+tail
    for number in range(1,17):
        name="public-shared-compile" if number==16 else "fixture-%02d"%number
        path="phases/%03d-%s/receipt.json"%(number,name)
        status="FAILED" if number==16 else "PASSED"
        pin,_=receipt(files,path,status,1 if number==16 else 0,
                      stdout if number==16 else b"phase fixture\n",
                      b"error: build failed\n" if number==16 else b"")
        phases.append({"name":name,"receipt":path,"identity":pin,"status":status})
    total=0
    for number,code in ((1,0),(2,1)):
        _,amount=receipt(files,"calls/call-%05d/receipt.json"%number,
                         "PASSED" if code==0 else "FAILED",code,
                         b"compiler fixture\n",b"source fixture error\n" if code else b"")
        total+=amount
    s=cfg["original"]
    provider={"GITHUB_REPOSITORY":cfg["repository"],"GITHUB_REF":cfg["branch"],
              "GITHUB_SHA":s["head"],"GITHUB_RUN_ID":str(s["run"]),
              "GITHUB_RUN_ATTEMPT":str(s["attempt"]),"GITHUB_WORKFLOW":s["workflow"],
              "GITHUB_JOB":s["job_name"],"GITHUB_EVENT_NAME":"push"}
    execution={"schema":"p196.public-full.execution.v1","status":"FAILED_OR_INCOMPLETE",
               "mode":"compile","partition":3,"provider":provider,"snapshot":s["snapshot"],
               "Root_acceptance":None,"final_repository_acceptance":False,"private_restore":False,
               "protected_cache_selected":False,"Serotine_ownership_granted":False,"remote_ref_writes":False,
               "final_cleanup":{"killed":[],"remaining":{}},"phases":phases}
    files["execution.json"]=enc(execution)
    s["execution"]=O.pin(files["execution.json"])
    last=phases[-1]["receipt"];parent=last.rsplit("/",1)[0]+"/"
    s["failed_phase"]={"path":last,"identity":O.pin(files[last]),
                       "stdout":O.pin(files[parent+"stdout.log"]),"stderr":O.pin(files[parent+"stderr.log"])}
    files["driver-error.txt"]=b"synthetic original traceback: Complete zero command required\n"
    s["driver_error"]=O.pin(files["driver-error.txt"])
    files["calls.json"]=enc({"count":2,"bytes":total,"reserved":0});files["calls.lock"]=b""
    for name,test,count in (("owned-cases.json","test_public_full.py",25),
                            ("shared-owned-cases.json","test_public_schedule.py",40)):
        files[name]=enc({"status":"PASSED","ran":count,"expected":count,
                         "methods":cfg["original_fixture_methods"][test],"failures":[],"errors":[],
                         "skipped":[],"native_execution":False,"production_authority":None})
    for name in ("controls-before.json","inputs-before.json","source-rules.json"):
        files[name]=enc({"synthetic":True,"not_native_acceptance":True})
    return files,cfg

def archive(files):
    result={PREFIX+name:raw for name,raw in files.items()}
    result[CENSUS]=enc({"schema":"p196.public-full.complete-diagnostics.v1",
                       "files":{name:O.pin(raw) for name,raw in files.items()},
                       "file_count":len(files),"total_bytes":sum(map(len,files.values())),
                       "native_scope":"FAILED_OR_INCOMPLETE","Root_acceptance":None})
    result[DELIVERY]=enc({"synthetic":True,"data_only":True})
    return result

def zipped(files):
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED) as z:
        for name,raw in files.items():z.writestr(name,raw)
    return out.getvalue()

def repin_execution(files,cfg,row):
    files["execution.json"]=enc(row);cfg["original"]["execution"]=O.pin(files["execution.json"])

def report(names,pins):
    return {"schema":"p196.public-native-diagnostic.custody-cases.v1","status":"PASSED",
            "ran":len(names),"expected":len(names),"methods":names,"started_ids":names,"passed_ids":names,
            "failures":[],"errors":[],"skipped":[],"expected_failures":[],"unexpected_successes":[],
            "custody_source":pins["reader"],"test_source":pins["tests"],"configuration":pins["configuration"],
            "native_execution":False,"endpoint_requests":0}

class Common03CustodyTests(unittest.TestCase):
    def test01_prefixed_real_zip_preserves_full_failure_tail_without_acceptance(self):
        files,cfg=fixture();rows=archive(files);cfg["original"]["regular_files"]=len(rows)
        recovered,inventory,total=D.diagnostic_members(zipped(rows),cfg)
        self.assertEqual(recovered,rows);self.assertEqual(total,sum(map(len,rows.values())))
        result=D.inspect_diagnostics(recovered,cfg)
        self.assertEqual(result["status"],"COMPLETE_ORIGINAL_DIAGNOSTIC_DATA_PRESERVED")
        self.assertEqual(result["original_job_conclusion"],"failure")
        self.assertEqual(result["original_call_count"],2)
        self.assertEqual(result["original_calls"][-1]["returncode"],1)
        self.assertTrue(result["derived_call_census_from_complete_original_receipts"])
        self.assertFalse(result["original_native_call_index_present"])
        self.assertFalse(result["original_inputs_after_present"])
        self.assertFalse(result["native_acceptance"]);self.assertIsNone(result["official_replay_acceptance"])
        self.assertIsNone(result["full_product_admission"]);self.assertEqual(result["current_native_invocations"],0)
        path=PREFIX+"phases/016-public-shared-compile/stdout.log"
        self.assertEqual(len(recovered[path]),315247)
        self.assertTrue(recovered[path].endswith(b"FULL_TAIL_DIAGNOSTIC\n"))
        self.assertEqual(len(inventory),len(rows))

    def test02_flat_wrong_prefix_extra_side_missing_side_and_unsafe_names_refuse(self):
        files,cfg=fixture();base=archive(files)
        variants=[dict(files),{name.replace(PREFIX,"wrong/",1):raw for name,raw in base.items()}]
        for key in (CENSUS,DELIVERY):
            changed=dict(base);del changed[key];variants.append(changed)
        for name in ("execution.json","p196-public-runtime/unselected.json",PREFIX+"",PREFIX+"../escape",
                     PREFIX+"a//b",PREFIX+"/absolute"):
            changed=dict(base);changed[name]=b"{}";variants.append(changed)
        for number,changed in enumerate(variants):
            with self.subTest(number=number),self.assertRaises(ValueError):
                D.inspect_diagnostics(changed,cfg)

    def test03_exact_failed_common03_provider_and_no_product_selection(self):
        self.assertEqual(D.original_metadata(*metadata(),CFG)["original_job_conclusion"],"failure")
        for slot,key,value in ((1,"conclusion","success"),(1,"name","common00"),(1,"id",True),
                               (0,"run_attempt",2),(0,"head_sha","f"*40),
                               (2,"id",18383340740),(2,"size_in_bytes",CFG["original"]["bytes"]+1),
                               (2,"digest","sha256:"+"f"*64),(2,"expired",True)):
            args=list(metadata());args[slot][key]=value
            with self.subTest(slot=slot,key=key),self.assertRaises(ValueError):
                D.original_metadata(*args,CFG)
        self.assertIsNone(CFG["original_product_selection"])
        self.assertFalse(CFG["native_acceptance"])

    def test04_whole_execution_driver_failed_receipt_and_both_stream_pins_refuse_mutation(self):
        for path in ("execution.json","driver-error.txt","phases/016-public-shared-compile/receipt.json",
                     "phases/016-public-shared-compile/stdout.log","phases/016-public-shared-compile/stderr.log"):
            files,cfg=fixture();files[path]+=b" "
            with self.subTest(path=path),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        for key,value in (("partition",False),("partition",0),("status","PASSED_PUBLIC_SHARED_BATCH_ONLY"),
                          ("Root_acceptance",{}),("private_restore",True),("final_cleanup",{"killed":[1],"remaining":{}})):
            files,cfg=fixture();row=M.strict(files["execution.json"]);row[key]=value
            repin_execution(files,cfg,row)
            with self.subTest(key=key,value=value),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)

    def test05_success_only_records_cannot_be_invented_for_failed_producer(self):
        for path in CFG["diagnostic_namespace"]["success_only_files_absent"]:
            files,cfg=fixture();files[path]=enc({"unchanged":True,"calls":[]})
            with self.subTest(path=path),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        files,cfg=fixture();result=D.inspect_diagnostics(archive(files),cfg)
        self.assertTrue(result["current_source_unchanged_not_inferred"])
        self.assertIsNone(result["Root_native_acceptance"])
        self.assertFalse(result["final_repository_acceptance"])

    def test06_complete_call_domain_streams_integer_accounting_and_failed_call_preservation(self):
        for key,value in (("count",True),("count",2.0),("count",1),("count",3),
                          ("reserved",True),("reserved",1),("bytes",False),("bytes",0)):
            files,cfg=fixture();state=M.strict(files["calls.json"]);state[key]=value;files["calls.json"]=enc(state)
            with self.subTest(key=key,value=value),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        for path in ("calls/call-00002/receipt.json","calls/call-00002/stdout.log"):
            files,cfg=fixture();del files[path]
            with self.subTest(path=path),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        for extra in ("calls/unlisted","calls/call-00003/receipt.json"):
            files,cfg=fixture();files[extra]=b"{}"
            with self.subTest(extra=extra),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        files,cfg=fixture();path="calls/call-00002/receipt.json"
        row=M.strict(files[path]);row["returncode"]=True;files[path]=enc(row)
        with self.assertRaises(ValueError):D.inspect_diagnostics(archive(files),cfg)

    def test07_exact_sixteen_ordered_phases_and_failure_position(self):
        for fault in ("missing","reorder","earlier-failure","final-success"):
            files,cfg=fixture();execution=M.strict(files["execution.json"])
            if fault=="missing":execution["phases"].pop()
            elif fault=="reorder":execution["phases"][0],execution["phases"][1]=execution["phases"][1],execution["phases"][0]
            else:
                index=0 if fault=="earlier-failure" else -1
                row=execution["phases"][index];path=row["receipt"];value=M.strict(files[path])
                value["status"]="FAILED" if index==0 else "PASSED";value["returncode"]=1 if index==0 else 0
                files[path]=enc(value);row["status"]=value["status"];row["identity"]=O.pin(files[path])
            repin_execution(files,cfg,execution)
            with self.subTest(fault=fault),self.assertRaises(ValueError):
                D.inspect_diagnostics(archive(files),cfg)
        files,cfg=fixture();receipt(files,"phases/017-extra/receipt.json")
        with self.assertRaises(ValueError):D.inspect_diagnostics(archive(files),cfg)

    def test08_complete_original_census_rejects_wrong_domain_types_counts_and_bytes(self):
        files,cfg=fixture();base=archive(files)
        for fault in ("count","bytes","count-bool","extra","missing","pin","pin-float","scope"):
            rows=dict(base);value=M.strict(rows[CENSUS])
            if fault=="count":value["file_count"]-=1
            elif fault=="bytes":value["total_bytes"]+=1
            elif fault=="count-bool":value["file_count"]=True
            elif fault=="extra":value["files"]["extra"]=O.pin(b"")
            elif fault=="missing":del value["files"]["execution.json"]
            elif fault=="pin":value["files"]["execution.json"]["sha256"]="f"*64
            elif fault=="pin-float":value["files"]["execution.json"]["bytes"]=float(value["files"]["execution.json"]["bytes"])
            else:value["native_scope"]="PASSED"
            rows[CENSUS]=enc(value)
            with self.subTest(fault=fault),self.assertRaises(ValueError):D.inspect_diagnostics(rows,cfg)

    def test09_all_prior_twenty_and_current_twelve_reports_are_required_before_acquisition(self):
        prior=report(CFG["prior_domain_case_names"],CFG["prior_domain_source"])
        current=report(CFG["case_names"],{"reader":O.pin(Path(D.__file__).read_bytes()),
                         "tests":CFG["test_source"],"configuration":D.CONFIG_PIN})
        self.assertEqual(D.validate_prior_domain_cases(enc(prior),CFG)["ran"],20)
        self.assertEqual(D.validate_new_cases(enc(current),CFG)["ran"],12)
        for validator,original in ((D.validate_prior_domain_cases,prior),(D.validate_new_cases,current)):
            for key,value in (("ran",True),("passed_ids",original["methods"][:-1]),("skipped",[["x","y"]]),
                              ("expected_failures",[["x","y"]]),("endpoint_requests",False),("test_source",{})):
                row=copy.deepcopy(original);row[key]=value
                with self.subTest(validator=validator.__name__,key=key),self.assertRaises(ValueError):
                    validator(enc(row),CFG)

    def test10_network_archive_transport_and_all_prior_case_bodies_remain_literal(self):
        root=Path(__file__).resolve().parents[2]
        prior=root/".github/public-p196-current-common00-custody"
        raw=(prior/"archive_custody.py").read_bytes()
        self.assertEqual(O.pin(raw),CFG["prior_domain_source"]["reader"])
        old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)}
        new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(Path(D.__file__).read_bytes()).body if isinstance(n,ast.FunctionDef)}
        for name in ("local_pin","load_transport","provider","once","fetch_original_metadata","fetch_original_archive",
                     "retain_original_archive","body_json","joined_receipt","validate_new_cases","read_case"):
            self.assertEqual(old[name],new[name],name)
        for path,wanted,count,class_name,names in (
            (prior/"test_archive_custody.py",CFG["prior_domain_source"]["tests"],20,"DiagnosticCustodyTests",CFG["prior_domain_case_names"]),
            (root/".github/public-p196-full-domain-custody/test_publish_measurement.py",
             CFG["prior_controls"][".github/public-p196-full-domain-custody/test_publish_measurement.py"],
             12,"CustodyTests",CFG["prior_case_names"])):
            raw=path.read_bytes();self.assertEqual(O.pin(raw),wanted)
            actual=sorted(n.name for c in ast.parse(raw).body if isinstance(c,ast.ClassDef) and c.name==class_name
                          for n in c.body if isinstance(n,ast.FunctionDef) and n.name.startswith("test"))
            self.assertEqual(actual,names);self.assertEqual(len(actual),count)
        ast.parse(Path(D.__file__).read_bytes());ast.parse(Path(__file__).read_bytes())

    def test11_exact_679_member_domain_fifteen_parts_and_finite_707_write_budget(self):
        cfg=copy.deepcopy(CFG)
        self.assertEqual(cfg["original"]["regular_files"],679)
        expected={"regular_files":679,"archive_parts":15,"success_blob_writes_upper_bound":706,
                  "including_failure_blob_writes_upper_bound":707,"max_blob_writes":768}
        self.assertEqual(D.publication_budget(cfg,679),expected)
        with self.assertRaises(ValueError):D.publication_budget(cfg,680)
        cfg["limits"]["max_blob_writes"]=706
        with self.assertRaises(ValueError):D.publication_budget(cfg,679)
        cfg=copy.deepcopy(CFG);rows={"file-%04d"%n:b"x" for n in range(679)}
        recovered,_,_=D.diagnostic_members(zipped(rows),cfg)
        self.assertEqual(recovered,rows)
        for count in (678,680):
            changed={"file-%04d"%n:b"x" for n in range(count)}
            with self.subTest(count=count),self.assertRaises(ValueError):D.diagnostic_members(zipped(changed),cfg)
        self.assertEqual(CFG["limits"]["members"],1024)
        self.assertEqual(CFG["limits"]["max_blob_writes"],768)
        self.assertEqual(CFG["limits"]["zip_bytes"],33554432)

    def test12_complete_binary_archive_parts_and_whole_inverse_without_network(self):
        raw=bytes(range(256))*1600+b"complete synthetic binary tail"
        cfg=copy.deepcopy(CFG);cfg["original"]["bytes"]=len(raw);cfg["original"]["sha256"]=O.pin(raw)["sha256"]
        published={};binary_roles=[]
        def post(role,body,binary=False):
            published[role]=body
            if binary:binary_roles.append(role)
            return O.pin(body)
        with patch.object(M,"post_verified",side_effect=post):
            envelope=D.retain_original_archive(raw,cfg)
        value=M.strict(published["archive/envelope.json"])
        self.assertEqual(value["binary"],O.pin(raw))
        self.assertEqual(envelope,O.pin(published["archive/envelope.json"]))
        rebuilt=b""
        for row in value["parts"]:
            encoded=published[row["role"]]
            self.assertEqual(O.pin(encoded),row["base64_identity"])
            self.assertEqual(row["offset"],len(rebuilt));self.assertTrue(encoded.endswith(b"\n"))
            part=base64.b64decode(encoded[:-1],validate=True)
            self.assertEqual(O.pin(part),row["raw_identity"])
            self.assertEqual(row["end"],row["offset"]+len(part));rebuilt+=part
        self.assertEqual(rebuilt,raw);self.assertEqual(published["archive/original.zip"],raw)
        self.assertEqual(binary_roles,["archive/original.zip"])
        self.assertTrue(value["complete_raw_binary_inverse"]);self.assertFalse(value["native_acceptance"])

class RecordedResult(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started_ids=[];self.passed_ids=[]
    def startTest(self,test):
        self.started_ids.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):
        self.passed_ids.append(test._testMethodName);super().addSuccess(test)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(Common03CustodyTests) if n.startswith("test"))
    if names!=CFG["case_names"]:raise SystemExit("Complete named common03 case domain")
    result=unittest.TextTestRunner(verbosity=2,resultclass=RecordedResult).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(Common03CustodyTests))
    passed=(result.wasSuccessful() and result.testsRun==12 and result.started_ids==names
            and result.passed_ids==names and not result.skipped and not result.expectedFailures
            and not result.unexpectedSuccesses)
    report={"schema":"p196.public-native-diagnostic.custody-cases.v1","expected":12,"ran":result.testsRun,
            "methods":names,"started_ids":result.started_ids,"passed_ids":result.passed_ids,
            "failures":[{"case":str(a),"traceback":b} for a,b in result.failures],
            "errors":[{"case":str(a),"traceback":b} for a,b in result.errors],"skipped":result.skipped,
            "expected_failures":[{"case":str(a),"traceback":b} for a,b in result.expectedFailures],
            "unexpected_successes":[str(a) for a in result.unexpectedSuccesses],
            "status":"PASSED" if passed else "FAILED",
            "custody_source":O.pin(Path(D.__file__).read_bytes()),"test_source":O.pin(Path(__file__).read_bytes()),
            "configuration":D.CONFIG_PIN,"native_execution":False,"endpoint_requests":0}
    raw=enc(report);path=Path(sys.argv[2])
    with path.open("xb") as stream:stream.write(raw)
    if path.read_bytes()!=raw:raise SystemExit("Complete local common03 case report inverse")
    print("P196_COMMON03_CUSTODY_CASES "+json.dumps({"status":report["status"],"ran":result.testsRun,
          "receipt":O.pin(raw)},sort_keys=True,separators=(",",":")),flush=True)
    raise SystemExit(0 if passed else 1)
