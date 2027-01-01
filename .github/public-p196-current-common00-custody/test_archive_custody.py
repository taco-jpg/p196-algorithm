#!/usr/bin/env python3
"""Offline original-diagnostic custody fixtures; no endpoint or native invocation."""
from pathlib import Path
import ast
import base64
import copy
import hashlib
import importlib.util
import io
import json
import stat
import sys
import unittest
from unittest.mock import patch
import zipfile

spec=importlib.util.spec_from_file_location("common00_custody_under_test",Path(__file__).with_name("archive_custody.py"))
D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
M=D.M;O=D.O
CFG=M.strict(Path(__file__).with_name("custody.json").read_bytes())
enc=O.encoded

def environment():
    return {"GITHUB_REPOSITORY":CFG["repository"],"GITHUB_REF":CFG["branch"],"GITHUB_SHA":"a"*40,
            "GITHUB_RUN_ID":"123","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_NUMBER":"1",
            "GITHUB_WORKFLOW":CFG["workflow"],"GITHUB_JOB":CFG["custody_job"],"GITHUB_EVENT_NAME":"push"}

def metadata():
    s=CFG["original"]
    run={"id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],"event":"push",
         "head_branch":CFG["branch"].removeprefix("refs/heads/"),"name":s["workflow"],
         "path":s["workflow_path"],"status":"in_progress","conclusion":None,
         "repository":{"id":CFG["repository_id"],"full_name":CFG["repository"]}}
    job={"id":s["job"],"run_id":s["run"],"run_attempt":s["attempt"],"head_sha":s["head"],
         "name":s["job_name"],"status":"completed","conclusion":"success"}
    artifact={"id":s["artifact"],"name":s["name"],"size_in_bytes":s["bytes"],
              "digest":"sha256:"+s["sha256"],"expired":False,
              "workflow_run":{"id":s["run"],"head_sha":s["head"],"repository_id":CFG["repository_id"],
                              "head_repository_id":CFG["repository_id"]}}
    return run,job,artifact

def add_receipt(files,prefix,kind="lean",text=b"original synthetic output\n"):
    streams={}
    for name,body in (("stdout",text),("stderr",b"")):
        files[prefix+name+".log"]=body;streams[name]={"path":name+".log",**O.pin(body)}
    source=O.pin(b"synthetic source; never executed")
    row={"status":"PASSED","returncode":0,"streams":streams,
         "metadata":{"kind":kind,"compilation_module":"P196.Fixture",
                     "compilation_source_before":source,"compilation_source_after":source,
                     "native":O.pin(b"synthetic binary identity"),"original_arguments":["fixture.lean"],
                     "object_before":None,"object_after":None}}
    files[prefix+"receipt.json"]=enc(row)
    return O.pin(files[prefix+"receipt.json"]),len(text)

def fixture():
    cfg=copy.deepcopy(CFG);files={}
    phase_pin,_=add_receipt(files,"phases/001-compile/")
    call_pin,total=add_receipt(files,"calls/call-00001/")
    original=cfg["original"]
    provider={"GITHUB_REPOSITORY":cfg["repository"],"GITHUB_REF":cfg["branch"],
              "GITHUB_SHA":original["head"],"GITHUB_RUN_ID":str(original["run"]),
              "GITHUB_RUN_ATTEMPT":str(original["attempt"]),"GITHUB_WORKFLOW":original["workflow"],
              "GITHUB_JOB":original["job_name"],"GITHUB_EVENT_NAME":"push"}
    execution={"schema":"p196.public-full.execution.v1","status":"PASSED_PUBLIC_SHARED_BATCH_ONLY",
               "mode":"compile","partition":0,"provider":provider,"snapshot":original["snapshot"],
               "Root_acceptance":None,"final_repository_acceptance":False,"private_restore":False,
               "protected_cache_selected":False,"Serotine_ownership_granted":False,"remote_ref_writes":False,
               "phases":[{"name":"compile","receipt":"phases/001-compile/receipt.json",
                          "identity":phase_pin,"status":"PASSED"}]}
    files["execution.json"]=enc(execution);cfg["original"]["execution"]=O.pin(files["execution.json"])
    files["native-call-index.json"]=enc({"calls":[{"path":"calls/call-00001/receipt.json",
        "identity":call_pin,"kind":"lean","returncode":0}],"count":1,"stream_bytes":total})
    files["calls.json"]=enc({"count":1,"bytes":total,"reserved":0});files["calls.lock"]=b""
    for name,test,count in (("owned-cases.json","test_public_full.py",25),
                            ("shared-owned-cases.json","test_public_schedule.py",40)):
        files[name]=enc({"status":"PASSED","ran":count,"expected":count,
                         "methods":cfg["original_fixture_methods"][test],"failures":[],"errors":[],
                         "skipped":[],"native_execution":False,"production_authority":None})
    for name in ("controls-before.json","inputs-before.json","inputs-after.json","source-rules.json"):
        files[name]=enc({"synthetic":True})
    cfg["original"]["regular_files"]=len(files)
    return files,cfg

def zipped(rows,compression=zipfile.ZIP_DEFLATED):
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",compression=compression) as z:
        for name,body in rows:z.writestr(name,body)
    return out.getvalue()

def journal():
    return {"original_requests":{"run":0,"job":0,"artifact":0,"ZIP":0,"storage":0},
            "original_artifact_endpoint_requests":0,"signed_download_requests":0,
            "immutable_blob_create_intents":0,"immutable_blob_readbacks":0}

class DiagnosticCustodyTests(unittest.TestCase):
    def test01_complete_archive_and_receipt_joins_remain_data_only(self):
        files,cfg=fixture();raw=zipped(list(files.items()))
        recovered,inventory,total=D.diagnostic_members(raw,cfg)
        self.assertEqual(recovered,files);self.assertEqual(total,sum(map(len,files.values())))
        result=D.inspect_diagnostics(recovered,cfg)
        self.assertEqual(result["original_call_count"],1)
        self.assertFalse(result["native_acceptance"]);self.assertIsNone(result["full_product_admission"])
        self.assertEqual(result["current_native_invocations"],0)
        self.assertEqual(len(inventory),len(files))

    def test02_exact_artifact_id_name_digest_size_and_product_refusal(self):
        for key,value in (("id",18379236940),("name","unselected-product"),("digest","sha256:"+"f"*64),
                          ("size_in_bytes",CFG["original"]["bytes"]+1),("expired",True)):
            args=list(metadata());args[2][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):D.original_metadata(*args,CFG)

    def test03_exact_original_run_job_attempt_head_and_integer_types(self):
        for slot,key,value in ((0,"id",1),(0,"run_attempt",2),(0,"head_sha","f"*40),
                               (1,"id",True),(1,"name","common01"),(1,"conclusion","failure"),
                               (1,"run_id",1),(2,"size_in_bytes",float(CFG["original"]["bytes"]))):
            args=list(metadata());args[slot][key]=value
            with self.subTest(slot=slot,key=key),self.assertRaises(ValueError):D.original_metadata(*args,CFG)
        args=list(metadata());args[0]["status"]="completed";args[0]["conclusion"]="failure"
        self.assertFalse(D.original_metadata(*args,CFG)["native_acceptance"])

    def test04_one_new_workflow_attempt_and_run_number_only(self):
        self.assertEqual(D.provider(environment(),CFG)["GITHUB_RUN_NUMBER"],"1")
        for key,value in (("GITHUB_RUN_ATTEMPT","2"),("GITHUB_RUN_NUMBER","2"),("GITHUB_JOB","measure"),
                          ("GITHUB_EVENT_NAME","workflow_dispatch"),("GITHUB_REF","refs/heads/main")):
            p=environment();p[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):D.provider(p,CFG)

    def test05_unsafe_duplicate_collision_and_symlink_members_refuse(self):
        for rows in ([("../escape",b"x")],[("same",b"a"),("same",b"b")],
                     [("parent",b"a"),("parent/child",b"b")],[("a\\b",b"x")]):
            cfg=copy.deepcopy(CFG);cfg["original"]["regular_files"]=len(rows)
            with self.subTest(rows=rows),self.assertRaises(ValueError):D.diagnostic_members(zipped(rows),cfg)
        link=zipfile.ZipInfo("link");link.create_system=3;link.external_attr=(stat.S_IFLNK|0o777)<<16
        cfg=copy.deepcopy(CFG);cfg["original"]["regular_files"]=1
        with self.assertRaises(ValueError):D.diagnostic_members(zipped([(link,b"target")]),cfg)

    def test06_complete_crc_validation_refuses_one_changed_original_byte(self):
        cfg=copy.deepcopy(CFG);cfg["original"]["regular_files"]=1
        raw=zipped([("receipt.txt",b"exact-original-content")],zipfile.ZIP_STORED)
        offset=raw.index(b"exact-original-content");wrong=raw[:offset]+b"X"+raw[offset+1:]
        with self.assertRaises(zipfile.BadZipFile):D.diagnostic_members(wrong,cfg)

    def test07_file_count_entry_member_and_total_caps_are_exact(self):
        rows=[("a",b"ab"),("b",b"cd")];cfg=copy.deepcopy(CFG);cfg["original"]["regular_files"]=2
        self.assertEqual(len(D.diagnostic_members(zipped(rows),cfg)[0]),2)
        for change in (("files",1),("members",1),("member_bytes",1),("expanded_bytes",3),("total_output_bytes",3)):
            changed=copy.deepcopy(cfg)
            if change[0]=="files":changed["original"]["regular_files"]=change[1]
            else:changed["limits"][change[0]]=change[1]
            with self.subTest(change=change),self.assertRaises(ValueError):D.diagnostic_members(zipped(rows),changed)

    def test08_non_utf8_member_is_preserved_as_binary_without_execution(self):
        cfg=copy.deepcopy(CFG);cfg["original"]["regular_files"]=2
        values={"binary.bin":b"\x00\xffretained\x00","source.py":b"raise RuntimeError('must never execute')\n"}
        files,inventory,_=D.diagnostic_members(zipped(list(values.items())),cfg)
        self.assertEqual(files,values);self.assertEqual(inventory[0]["encoding"],"binary")
        self.assertEqual(inventory[0]["identity"],O.pin(values["binary.bin"]))

    def test09_complete_execution_pin_provider_and_authority_joins(self):
        files,cfg=fixture();files["execution.json"]+=b" "
        with self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)
        for field,value in (("partition",True),("Root_acceptance",True),("private_restore",True),
                            ("final_repository_acceptance",True),("status","FAILED_OR_INCOMPLETE")):
            files,cfg=fixture();row=M.strict(files["execution.json"]);row[field]=value
            files["execution.json"]=enc(row);cfg["original"]["execution"]=O.pin(files["execution.json"])
            with self.subTest(field=field),self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)

    def test10_missing_extra_or_unpinned_call_receipt_is_refused(self):
        for fault in ("missing","extra","identity","index"):
            files,cfg=fixture()
            if fault=="missing":del files["calls/call-00001/stderr.log"]
            elif fault=="extra":files["calls/extra.txt"]=b"x"
            else:
                row=M.strict(files["native-call-index.json"])
                if fault=="identity":del row["calls"][0]["identity"]
                else:row["calls"][0]["path"]="calls/call-00002/receipt.json"
                files["native-call-index.json"]=enc(row)
            with self.subTest(fault=fault),self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)

    def test11_phase_and_native_stream_bytes_and_statuses_are_bound(self):
        for path in ("phases/001-compile/stdout.log","calls/call-00001/stdout.log"):
            files,cfg=fixture();files[path]+=b"changed"
            with self.subTest(path=path),self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)
        files,cfg=fixture();row=M.strict(files["execution.json"]);row["phases"][0]["status"]="FAILED"
        files["execution.json"]=enc(row);cfg["original"]["execution"]=O.pin(files["execution.json"])
        with self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)

    def test12_call_count_exit_and_stream_accounting_reject_bool_float_or_gap(self):
        for path,key,value in (("calls.json","count",True),("calls.json","reserved",False),
                               ("native-call-index.json","count",1.0),("calls.json","bytes",9999)):
            files,cfg=fixture();row=M.strict(files[path]);row[key]=value;files[path]=enc(row)
            with self.subTest(path=path,key=key),self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)
        files,cfg=fixture();row=M.strict(files["native-call-index.json"]);row["calls"][0]["returncode"]=False
        files["native-call-index.json"]=enc(row)
        with self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)

    def test13_original_fixture_names_counts_and_no_native_credit_remain_exact(self):
        for key,value in (("ran",True),("expected",25.0),("methods",[]),("skipped",[["case","reason"]]),
                          ("native_execution",True),("production_authority","invented")):
            files,cfg=fixture();row=M.strict(files["owned-cases.json"]);row[key]=value
            files["owned-cases.json"]=enc(row)
            with self.subTest(key=key),self.assertRaises(ValueError):D.inspect_diagnostics(files,cfg)

    def test14_failed_original_request_is_reserved_before_dispatch_and_never_retried(self):
        old=M.J;M.J=journal()
        try:
            with patch.object(M,"persist_journal"),patch.object(O,"request",side_effect=RuntimeError("wire failed")) as request:
                with self.assertRaises(RuntimeError):D.fetch_original_archive(CFG)
                self.assertEqual(M.J["original_requests"]["ZIP"],1)
                with self.assertRaises(ValueError):D.fetch_original_archive(CFG)
                self.assertEqual(request.call_count,1)
        finally:M.J=old

    def test15_exact_710_file_publication_and_one_over_budget(self):
        result=D.publication_budget(CFG,710)
        self.assertEqual(result["archive_parts"],16)
        self.assertEqual(result["success_blob_writes_upper_bound"],737)
        self.assertEqual(result["including_failure_blob_writes_upper_bound"],738)
        self.assertEqual(result["max_blob_writes"],768)
        cfg=copy.deepcopy(CFG);cfg["limits"]["max_blob_writes"]=737
        with self.assertRaises(ValueError):D.publication_budget(cfg,710)
        with self.assertRaises(ValueError):D.publication_budget(CFG,711)

    def test16_whole_binary_archive_and_every_base64_part_inverse(self):
        raw=bytes(range(256))*(D.RAW_ARCHIVE_PART_BYTES//256+1);saved={};binary=[]
        def post(role,body,binary=False):
            saved[role]=body
            if binary:binary_roles.append(role)
            return O.pin(body)
        binary_roles=[]
        with patch.object(M,"post_verified",side_effect=post):D.retain_original_archive(raw,CFG)
        envelope=M.strict(saved["archive/envelope.json"]);rebuilt=[]
        for row in envelope["parts"]:
            body=base64.b64decode(saved[row["role"]][:-1],validate=True)
            self.assertEqual(O.pin(body),row["raw_identity"]);rebuilt.append(body)
        self.assertEqual(b"".join(rebuilt),raw);self.assertEqual(saved["archive/original.zip"],raw)
        self.assertEqual(binary_roles,["archive/original.zip"]);self.assertFalse(envelope["native_acceptance"])

    def test17_uncertain_immutable_readback_retains_the_pending_intent(self):
        old=(M.J,M.CONFIG,M.PUBLISHED,M.BY_BLOB);M.J=journal();M.CONFIG=CFG;M.PUBLISHED={};M.BY_BLOB={}
        try:
            with patch.object(M,"persist_journal"),patch.object(O,"post_blob",return_value=O.pin(b"whole")),\
                 patch.object(M,"get_exact_git_blob",return_value=b"wrong"):
                with self.assertRaises(ValueError):M.post_verified("fixture",b"whole")
            self.assertEqual(M.J["pending_immutable_write"]["state"],"ACKNOWLEDGED_READBACK_PENDING")
            self.assertEqual(M.PUBLISHED,{})
        finally:M.J,M.CONFIG,M.PUBLISHED,M.BY_BLOB=old

    def test18_signed_storage_has_no_token_and_cannot_redirect_again(self):
        raw=b"synthetic archive";cfg=copy.deepcopy(CFG)
        cfg["original"]["bytes"]=len(raw);cfg["original"]["sha256"]=hashlib.sha256(raw).hexdigest()
        old=M.J;M.J=journal()
        try:
            with patch.object(M,"persist_journal"),patch.object(O,"save"),\
                 patch.object(O,"request",side_effect=[(None,"https://unit.blob.core.windows.net/signed"),(raw,None)]) as request:
                self.assertEqual(D.fetch_original_archive(cfg),raw)
                self.assertTrue(request.call_args_list[0].kwargs["auth"])
                self.assertFalse(request.call_args_list[1].kwargs["auth"])
                self.assertEqual(M.J["original_requests"]["storage"],1)
            M.J=journal()
            with patch.object(M,"persist_journal"),\
                 patch.object(O,"request",return_value=(None,"https://unselected.example/object")) as request:
                with self.assertRaises(ValueError):D.fetch_original_archive(cfg)
                self.assertEqual(request.call_count,1);self.assertEqual(M.J["original_requests"]["storage"],0)
        finally:M.J=old

    def test19_complete_new_case_receipt_requires_every_named_success(self):
        names=CFG["case_names"]
        row={"schema":"p196.public-native-diagnostic.custody-cases.v1","status":"PASSED",
             "ran":len(names),"expected":len(names),"methods":names,"started_ids":names,"passed_ids":names,
             "failures":[],"errors":[],"skipped":[],"expected_failures":[],"unexpected_successes":[],
             "custody_source":O.pin(Path(D.__file__).read_bytes()),"test_source":CFG["test_source"],
             "configuration":D.CONFIG_PIN,"native_execution":False,"endpoint_requests":0}
        self.assertEqual(D.validate_new_cases(enc(row),CFG)["ran"],20)
        for key,value in (("ran",True),("passed_ids",names[:-1]),("expected_failures",[["x","y"]]),
                          ("endpoint_requests",False),("configuration",{})):
            changed=copy.deepcopy(row);changed[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):D.validate_new_cases(enc(changed),CFG)

    def test20_literal_predecessor_twelve_and_all_current_sources_parse(self):
        root=Path(__file__).resolve().parents[2]
        path=".github/public-p196-full-domain-custody/test_publish_measurement.py"
        raw=(root/path).read_bytes()
        self.assertEqual(O.pin(raw),CFG["prior_controls"][path])
        tree=ast.parse(raw);names=sorted(n.name for node in tree.body if isinstance(node,ast.ClassDef)
             and node.name=="CustodyTests" for n in node.body if isinstance(n,ast.FunctionDef) and n.name.startswith("test"))
        self.assertEqual(len(names),12)
        self.assertEqual(names,CFG["prior_case_names"])
        for path in (Path(D.__file__),Path(__file__)):ast.parse(path.read_bytes(),filename=str(path))
        self.assertIsNone(CFG["original_product_selection"])
        self.assertFalse(CFG["native_acceptance"])

class RecordedResult(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started_ids=[];self.passed_ids=[]
    def startTest(self,test):
        self.started_ids.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):
        self.passed_ids.append(test._testMethodName);super().addSuccess(test)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(DiagnosticCustodyTests) if n.startswith("test"))
    if names!=CFG["case_names"]:raise SystemExit("Complete named diagnostic case domain")
    result=unittest.TextTestRunner(verbosity=2,resultclass=RecordedResult).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(DiagnosticCustodyTests))
    passed=(result.wasSuccessful() and result.testsRun==20 and result.started_ids==names
            and result.passed_ids==names and not result.skipped and not result.expectedFailures
            and not result.unexpectedSuccesses)
    report={"schema":"p196.public-native-diagnostic.custody-cases.v1","expected":20,"ran":result.testsRun,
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
    if path.read_bytes()!=raw:raise SystemExit("Complete local diagnostic case report inverse")
    print("P196_COMMON00_CUSTODY_CASES "+json.dumps({"status":report["status"],"ran":result.testsRun,
          "receipt":O.pin(raw)},sort_keys=True,separators=(",",":")),flush=True)
    raise SystemExit(0 if passed else 1)
