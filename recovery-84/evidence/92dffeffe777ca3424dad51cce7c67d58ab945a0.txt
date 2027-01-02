#!/usr/bin/env python3
"""Real filesystem, archive and refusal fixtures; synthetic objects confer no native authority."""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import io
import json
import os
import sys
import tempfile
import unittest
import urllib.request
import zipfile
from unittest.mock import patch
PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={"bytes":4832,"sha256":"bdd73231017c7e879e5cab1747dfb79440348cac5380606ca753d4f29aeddbae","git_blob":"4f8f3f21d69ddaebb4d2145b91b1d27ffd8d9913"}
CORE_PIN={"bytes":46304,"sha256":"cd625da28084fc6be6c5d3665350ace83bbcc0a092ede41cfcb9878a67ee4eb0","git_blob":"92c4a486a275112103f3ac4684ae5e460c7c7c4e"}
DELIVERY_PIN={"bytes":3854,"sha256":"480fdd3168afb3144a5b2bee3ec0bbf8ff5d063bb011b631a6fca3defa78dd96","git_blob":"a7583ce0241debb5d8bcde71a5c99ac61a4b2f4b"}
DRIVER_PIN={"bytes":29222,"sha256":"208e78f60d2bd517e75f6e1db0d3cf8bd04d1c3924e0abf82ddd47a5b8a26b03","git_blob":"dddb7ed18ad4d77f8d5ed2b270650c3db0cc26ad"}
def bootstrap():
    p=PACKAGE/"resume_bootstrap.py";raw=p.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if p.is_symlink() or identity!=BOOTSTRAP_PIN:raise ValueError("Whole test bootstrap")
    spec=importlib.util.spec_from_file_location("resume_cases_bootstrap",p);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v);return v
B=bootstrap();C,K,S,P=B.C,B.K,B.S,B.P
R=B.local_module("resume_core.py",CORE_PIN);T=R.T;L=B.local_module("resume_delivery.py",DELIVERY_PIN)
CONFIG=C.strict((PACKAGE/"configuration.json").read_bytes());FILES=C.strict((PACKAGE/"current-inventory.json").read_bytes())
SELECTION=C.strict((PACKAGE/"retained-selection.json").read_bytes())
OLD_CONFIG=C.strict((B.CLEAN/"configuration.json").read_bytes());OLD_FILES=C.strict((B.CLEAN/"current-inventory.json").read_bytes())
OLD_ROOT=C.strict((B.CLEAN/"Root-INPUT.json").read_bytes());QUERIES=C.strict((B.CLEAN/"queries.json").read_bytes())
ORIGINAL=C.strict((B.CLEAN.parent/"public-p196-shared/public_input.json").read_bytes())
def source_check(config=None,files=None,queries=None,old_config=None,old_files=None):
    return R.source_selection(CONFIG if config is None else config,FILES if files is None else files,
      QUERIES if queries is None else queries,OLD_CONFIG if old_config is None else old_config,
      OLD_FILES if old_files is None else old_files,OLD_ROOT,SELECTION,ORIGINAL)
def put(path,value):
    path=Path(path);path.parent.mkdir(mode=0o700,parents=True,exist_ok=True);path.write_bytes(C.encoded(value));return C.file_pin(path)
def provider():
    return {"GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_SHA":"a"*40,
      "GITHUB_RUN_ID":"100","GITHUB_RUN_ATTEMPT":"1","GITHUB_REF":"refs/heads/fixture",
      "GITHUB_WORKFLOW":R.WORKFLOW,"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"common04"}
def needs(index):
    jobs=["retained",*[S.job(i) for i in S.predecessors(index) if i>=4]]
    return {j:{"result":"success","outputs":{"artifact_id":str(1000+i),"artifact_digest":("%064x"%(i+1))}} for i,j in enumerate(jobs)}
def delivery(index):
    return L.select(index,needs(index),provider())
def grant():
    return {"original_archive_grants":[{"artifact_id":p["artifact"]["id"],"bytes":p["artifact"]["bytes"],"sha256":p["artifact"]["sha256"],
      "prior_original_requests":0,"max_original_requests":1,"max_signed_requests":1,"max_original_LOG_requests":0,"retries":0} for p in SELECTION["parts"]]}
def extraction_fixture(root,change=None,corrupt=False):
    root=Path(root);payload={"lib/lean/P196/F.olean":b"synthetic opaque object","lib/lean/P196/F.trace":b"synthetic trace"}
    proof={"execution.json":C.encoded({"synthetic":True,"native_acceptance":False})}
    manifest={"files":{n:{"mode":"100644","identity":C.pin(b)} for n,b in payload.items()},
      "clean_proof":{"evidence":{n:C.pin(b) for n,b in proof.items()}}}
    files={"manifest.json":C.encoded(manifest),**{"payload/"+n:b for n,b in payload.items()},**{"evidence/"+n:b for n,b in proof.items()}}
    if change:change(files)
    path=root/"fixture.zip"
    with zipfile.ZipFile(path,"w",compression=zipfile.ZIP_STORED) as z:
        for name,raw in sorted(files.items()):
            info=zipfile.ZipInfo(name,date_time=(2020,1,1,0,0,0));info.compress_type=zipfile.ZIP_STORED;info.external_attr=0o100644<<16
            z.writestr(info,raw)
    if corrupt:
        with zipfile.ZipFile(path) as z:info=z.getinfo("payload/lib/lean/P196/F.olean")
        raw=bytearray(path.read_bytes());at=info.header_offset+30+len(info.filename.encode())+len(info.extra);raw[at]^=1;path.write_bytes(raw)
    identity=C.file_pin(path)
    part={"artifact":{"id":1,"name":"synthetic-unselected","bytes":identity["bytes"],"sha256":identity["sha256"]},
          "manifest":C.pin(C.encoded(manifest))}
    return path,root/"quarantine",part,copy.deepcopy(SELECTION["bounds"])
def install_fixture(root):
    root=Path(root);directories={};expected={};modules=["P196.F0","P196.F1"]
    for i,module in enumerate(modules):
        folder=root/("product%d"%i);payload=folder/"payload";payload.mkdir(parents=True)
        rows={}
        for suffix in (".olean",".trace"):
            name="lib/lean/"+module.replace(".","/")+suffix;p=payload/name;p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(("synthetic "+module+suffix).encode());rows[name]={"mode":"100644","identity":C.file_pin(p)}
        put(folder/"manifest.json",{"files":rows});directories[i]=folder;expected.update(rows)
    objects={}
    for i,module in enumerate(modules):objects.update(K.payload_objects(directories[i]/"payload",[module],"leanprover/lean4:v4.19.0"))
    return directories,expected,modules,objects
class Response(io.BytesIO):
    def __init__(self,body,code=200,headers=None):super().__init__(body);self.code=code;self.headers=headers or {}
    def __enter__(self):return self
    def __exit__(self,*args):self.close()

class ResumeCases(unittest.TestCase):
    def test01_exact_current_source_inverse(self):
        value=source_check();self.assertEqual(len(value["modules"]),7768);self.assertEqual(value["retained_compilations"],871)
    def test02_unrelated_current_source_change_refused(self):
        files=copy.deepcopy(FILES);path=next(n for n in files if n!=CONFIG["source_change"]["path"]);files[path]["identity"]=C.pin(b"wrong")
        cfg=copy.deepcopy(CONFIG);cfg["current_inventory"]=C.pin(C.encoded(files))
        with self.assertRaises(ValueError):source_check(cfg,files)
    def test03_unrepaired_widthone_refused(self):
        files=copy.deepcopy(FILES);files[CONFIG["source_change"]["path"]]=copy.deepcopy(OLD_FILES[CONFIG["source_change"]["path"]])
        cfg=copy.deepcopy(CONFIG);cfg["current_inventory"]=C.pin(C.encoded(files))
        with self.assertRaises(ValueError):source_check(cfg,files)
    def test04_changed_query_source_refused(self):
        rows=copy.deepcopy(QUERIES);rows[0]["source"]=C.pin(b"wrong source")
        with self.assertRaises(ValueError):source_check(queries=rows)
    def test05_current_repository_count_refused(self):
        cfg=copy.deepcopy(CONFIG);cfg["source"]["files"]+=1
        with self.assertRaises(ValueError):source_check(cfg)
    def test06_weaker_address_limit_refused(self):
        cfg=copy.deepcopy(CONFIG);cfg["resource_policy"]["address_space_bytes"]*=2
        with self.assertRaises(ValueError):source_check(cfg)
    def test07_weaker_object_bound_refused(self):
        cfg=copy.deepcopy(CONFIG);cfg["object_bounds"]["max_total_bytes"]*=2
        with self.assertRaises(ValueError):source_check(cfg)
    def test08_stale_current_inventory_refused(self):
        cfg=copy.deepcopy(CONFIG);cfg["current_inventory"]=OLD_CONFIG["current_inventory"]
        with self.assertRaises(ValueError):source_check(cfg)
    def test09_original_source_relabel_refused(self):
        old=copy.deepcopy(OLD_CONFIG);old["source"]=CONFIG["source"]
        with self.assertRaises(ValueError):source_check(old_config=old)
    def test10_inherited_replay_credit_refused(self):
        cfg=copy.deepcopy(CONFIG);cfg["inherited_replay_credit"]=1
        with self.assertRaises(ValueError):source_check(cfg)
    def test11_first_suffix_uses_only_current_bridge(self):
        d=delivery(4);self.assertEqual(d["parts"],[]);self.assertEqual(R.current_delivery(C.encoded(d),None,4,provider()),d)
    def test12_missing_current_bridge_refused(self):
        d=delivery(4);d.pop("bridge")
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,4,provider())
    def test13_original_product_cannot_masquerade_as_bridge(self):
        d=delivery(4);d["bridge"]["artifact_name"]=SELECTION["parts"][0]["artifact"]["name"]
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,4,provider())
    def test14_wrong_bridge_producer_refused(self):
        d=delivery(4);d["bridge"]["producer_job"]="common00"
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,4,provider())
    def test15_duplicate_artifact_identity_refused(self):
        d=delivery(5);d["parts"][0]["artifact_id"]=d["bridge"]["artifact_id"]
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,5,provider())
    def test16_missing_predecessor_refused(self):
        d=delivery(6);d["parts"].pop()
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,6,provider())
    def test17_foreign_current_run_refused(self):
        d=delivery(5);d["run_id"]="101"
        with self.assertRaises(ValueError):R.current_delivery(C.encoded(d),None,5,provider())
    def test18_failed_same_run_needs_refused(self):
        n=needs(5);n["common04"]["result"]="failure"
        with self.assertRaises(ValueError):L.select(5,n,provider())
    def test19_tail_has_all_common_and_no_other_tail(self):
        d=delivery(34);self.assertEqual([r["partition"] for r in d["parts"]],list(range(4,32)))
        self.assertEqual(R.current_delivery(C.encoded(d),None,34,provider()),d)
    def test20_final_has_all32_new_products(self):
        d=delivery(36);self.assertEqual([r["partition"] for r in d["parts"]],list(range(4,36)))
        self.assertEqual(R.current_delivery(C.encoded(d),None,36,provider()),d)


    def test21_original_failure_run_and_successful_job_are_distinct(self):
        selected=T.profile(SELECTION,0);o=selected["original"]
        run={"id":o["run"],"run_number":o["run_number"],"run_attempt":o["attempt"],"head_sha":o["head"],"head_branch":o["branch"],
             "path":o["workflow"],"workflow_id":o["workflow_id"],"status":"completed","conclusion":"failure",
             "repository":{"full_name":SELECTION["repository"]},"head_commit":{"id":o["head"],"tree_id":o["tree"]}}
        T.validate_run(run,selected);run["conclusion"]="success"
        with self.assertRaises(ValueError):T.validate_run(run,selected)
        job={"id":o["job"],"run_id":o["run"],"run_attempt":o["attempt"],"head_sha":o["head"],"head_branch":o["branch"],
             "name":o["job_name"],"status":"completed","conclusion":"success","steps":o["expected_steps"],
             "run_url":T.D.API+"/repos/"+SELECTION["repository"]+"/actions/runs/"+str(o["run"])}
        T.validate_job(job,selected);job["conclusion"]="failure"
        with self.assertRaises(ValueError):T.validate_job(job,selected)
    def test22_original_artifact_digest_exact(self):
        s=T.profile(SELECTION,0);o=s["original"];a=o["artifact"]
        value={"id":a["id"],"name":a["name"],"size_in_bytes":a["bytes"],"digest":"sha256:"+a["sha256"],"expired":False,
          "workflow_run":{"id":o["run"],"head_sha":o["head"],"head_branch":o["branch"]},
          "archive_download_url":T.D.API+"/repos/"+s["repository"]+"/actions/artifacts/"+str(a["id"])+"/zip"}
        T.D.validate_artifact(value,s);value["digest"]="sha256:"+"0"*64
        with self.assertRaises(ValueError):T.D.validate_artifact(value,s)
    def test23_previous_original_request_refused(self):
        root=grant();T.archive_grants(root,SELECTION);root["original_archive_grants"][0]["prior_original_requests"]=1
        with self.assertRaises(ValueError):T.archive_grants(root,SELECTION)
    def test24_extra_or_reordered_original_selection_refused(self):
        root=grant();root["original_archive_grants"].reverse()
        with self.assertRaises(ValueError):T.archive_grants(root,SELECTION)
        root=grant();root["original_archive_grants"].append(root["original_archive_grants"][0])
        with self.assertRaises(ValueError):T.archive_grants(root,SELECTION)
    def test25_all12_metadata_checks_precede_four_archives(self):
        trace=[]
        class Fake:
            def __init__(self,directory,selection,token):self.directory=Path(directory);self.selection=selection
            def metadata(self,role):trace.append(("metadata",self.selection["role"],role))
            def archive(self):trace.append(("archive",self.selection["role"]));return self.directory/"synthetic"
        with tempfile.TemporaryDirectory() as d,patch.object(T,"Acquisition",Fake),patch.object(T,"extract_product",return_value={"synthetic":True}),patch.object(T,"validate_closed_acquisitions",return_value={"synthetic":True}):
            root=Path(d);T.acquire_four(root/"acquisition",root/"products",SELECTION,grant(),"fixture-not-a-credential")
        self.assertEqual([x[0] for x in trace],["metadata"]*12+["archive"]*4)
        class Failing(Fake):
            def metadata(self,role):
                super().metadata(role)
                if self.selection["role"]=="part03" and role=="artifact":raise ValueError("synthetic last metadata refusal")
        trace.clear()
        with tempfile.TemporaryDirectory() as d,patch.object(T,"Acquisition",Failing):
            root=Path(d)
            with self.assertRaises(ValueError):T.acquire_four(root/"acquisition",root/"products",SELECTION,grant(),"fixture-not-a-credential")
        self.assertFalse(any(x[0]=="archive" for x in trace))
    def test26_signed_request_has_no_authorization_and_no_retry(self):
        raw=b"synthetic selected archive transport";s=T.profile(SELECTION,0);s["original"]["artifact"].update(bytes=len(raw),sha256=C.pin(raw)["sha256"])
        requests=[]
        def opener(request,timeout):
            requests.append(request)
            if request.full_url.startswith(T.D.API):return Response(b"",302,{"Location":"https://fixture.blob.core.windows.net/blob?sig=synthetic"})
            return Response(raw,200,{"Content-Length":str(len(raw))})
        with tempfile.TemporaryDirectory() as d:
            acq=T.Acquisition(Path(d),s,"synthetic-token",opener=opener)
            acq.state["metadata"]={k:{"status":"COMPLETE_VALIDATED"} for k in ("run","job","artifact")}
            path=acq.archive();self.assertEqual(path.read_bytes(),raw)
            self.assertEqual(acq.state["original_archive_requests"],1);self.assertEqual(acq.state["signed_requests"],1)
            self.assertIsNotNone(requests[0].get_header("Authorization"));self.assertIsNone(requests[1].get_header("Authorization"))
            with self.assertRaises(ValueError):acq.archive()
            self.assertEqual(len(requests),2)
    def test27_complete_real_zip_crc_eof_and_member_identity(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d));result=T.extract_product(*args)
            self.assertTrue(result["all_member_CRCs_read"]);self.assertTrue(result["all_members_read_to_EOF"])
            self.assertEqual(len(result["files"]),4);self.assertEqual(result["files"],{r["path"]:r["identity"] for r in result["members"]})
    def test28_extra_archive_member_refused_before_quarantine(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d),lambda files:files.update({"unselected":b"extra"}))
            with self.assertRaises(ValueError):T.extract_product(*args)
            self.assertFalse(args[1].exists())
    def test29_missing_archive_member_refused_before_quarantine(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d),lambda files:files.pop("payload/lib/lean/P196/F.trace"))
            with self.assertRaises(ValueError):T.extract_product(*args)
            self.assertFalse(args[1].exists())
    def test30_bad_member_crc_is_not_admitted(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d),corrupt=True)
            with self.assertRaises((ValueError,zipfile.BadZipFile)):T.extract_product(*args)
            self.assertFalse((Path(d)/"build").exists())
    def test31_parent_path_refused_before_quarantine(self):
        with tempfile.TemporaryDirectory() as d:
            name="escape-"+Path(d).name;outside=Path(d).parent/name
            self.assertFalse(outside.exists())
            args=extraction_fixture(Path(d),lambda files:files.update({"../"+name:b"forbidden"}))
            with self.assertRaises(ValueError):T.extract_product(*args)
            self.assertFalse(args[1].exists());self.assertFalse(outside.exists())
    def test32_declared_aggregate_bound_precedes_extraction(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d));args[3]["payload_total_bytes"]=1
            with self.assertRaises(ValueError):T.extract_product(*args)
            self.assertFalse(args[1].exists())
    def test33_unselected_whole_manifest_refused(self):
        with tempfile.TemporaryDirectory() as d:
            args=extraction_fixture(Path(d));args[2]["manifest"]=C.pin(b"unselected")
            with self.assertRaises(ValueError):T.extract_product(*args)
            self.assertFalse(args[1].exists())


    def test34_real_opaque_object_trace_restoration(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);args=install_fixture(root);dest=root/"build"
            R.install_payloads(dest,*args,K.CAPS,"leanprover/lean4:v4.19.0")
            self.assertEqual(P.census(dest,set(args[2]),K.CAPS),args[1])
            self.assertEqual(K.payload_objects(dest,args[2],"leanprover/lean4:v4.19.0"),args[3])
    def test35_late_payload_failure_leaves_build_absent(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);args=install_fixture(root);dest=root/"build"
            next((args[0][1]/"payload").rglob("*.trace")).write_bytes(b"changed late prerequisite")
            with self.assertRaises(ValueError):R.install_payloads(dest,*args,K.CAPS,"leanprover/lean4:v4.19.0")
            self.assertFalse(dest.exists())
    def test36_existing_build_is_never_overwritten(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);args=install_fixture(root);dest=root/"build";dest.mkdir();(dest/"keep").write_bytes(b"untouched")
            with self.assertRaises(ValueError):R.install_payloads(dest,*args,K.CAPS,"leanprover/lean4:v4.19.0")
            self.assertEqual((dest/"keep").read_bytes(),b"untouched")
    def test37_runtime_mismatch_precedes_original_file_use(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);wrong=copy.deepcopy(SELECTION["runtime_key"]);wrong["compiler_native"]=C.pin(b"other compiler")
            with self.assertRaises(ValueError):
                R.validate_retained_products(root/"absent-products",root/"absent-journal",SELECTION,grant(),None,wrong,
                                             OLD_FILES,QUERIES,ORIGINAL["toolchain"],K.CAPS)
            self.assertFalse((root/"absent-products").exists())
    def test38_incomplete_original_journal_leaves_build_absent(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);products=root/"incoming";products.mkdir();selected=delivery(4)
            bridge=products/selected["bridge"]["artifact_name"];bridge.mkdir()
            for name in ("products","acquisition","evidence"):(bridge/name).mkdir()
            for i in range(4):(bridge/"acquisition"/("part%02d"%i)).mkdir()
            part=bridge/"acquisition/part00"
            put(part/"acquisition.json",{"schema":"p196.common04.acquisition.v1","status":"ORIGINAL_REQUEST_IN_FLIGHT"})
            (part/"artifact.zip").write_bytes(b"unaccepted partial bytes")
            for name in ("run-metadata.json","job-metadata.json","artifact-metadata.json","MEMBERS.json"):put(part/name,{})
            corr={"current_source":{"synthetic":True},"synthetic":True};put(bridge/"source-bridge.json",corr);put(bridge/"old-prefix-barrier.json",{})
            rootpin=C.pin(b"synthetic no grant");control=C.pin(b"synthetic controls");cfg=C.pin(b"synthetic config")
            manifest={"schema":"p196.resume7768.same-run-retained-bridge.v1","status":"VALIDATED_ORIGINAL_PREFIX_AND_FRESH_CURRENT_QUERIES",
              "provider":{**provider(),"GITHUB_JOB":"retained"},"source":corr["current_source"],"source_correspondence":C.pin(C.encoded(corr)),
              "retained_selection":C.pin(C.encoded(SELECTION)),"Root_input":rootpin,"controls":control,"configuration":cfg,
              "original_barrier":C.file_pin(bridge/"old-prefix-barrier.json"),"closed_acquisitions":C.pin(b"unclosed"),
              "fresh_prefix_queries":C.pin(b"not executed"),"objects":{},"files":R.bridge_census(bridge),
              "retained_compilations":871,"fresh_compilations":0,"fresh_public_queries":9,"inherited_replay_credit":0,"Root_acceptance":None}
            put(bridge/"manifest.json",manifest);evidence=root/"consumer-evidence";evidence.mkdir();dest=root/"build"
            with self.assertRaises(ValueError):
                R.restore(products,dest,None,4,corr["current_source"],corr,SELECTION["runtime_key"],provider(),K.CAPS,evidence,selected,
                          grant(),rootpin,control,cfg,FILES,OLD_FILES,QUERIES,ORIGINAL["toolchain"],SELECTION)
            self.assertFalse(dest.exists());self.assertFalse((evidence/"resume-prerequisite-barrier.json").exists())
    def test39_direct_current_import_reuses_literal_runtime(self):
        with patch.object(T.Acquisition,"open_once",side_effect=AssertionError("No network during source import")):
            module=B.local_module("resume_native.py",DRIVER_PIN)
        self.assertIs(module.Runtime.prepare,module.D.Runtime.prepare)
        self.assertIs(module.Runtime.call_evidence,module.D.Runtime.call_evidence)
        self.assertIs(module.Runtime.current_compilation_calls,module.D.Runtime.current_compilation_calls)
        self.assertIs(module.Runtime.command,module.D.Runtime.command)
    def test40_original_full_verifier_and_five_audits_literal(self):
        old=(B.CLEAN/"clean_native.py").read_text("utf-8");current=(PACKAGE/"resume_native.py").read_text("utf-8")
        start='        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--report-json",str(report_path)]'
        a=old.index(start);end=old.index("        self.check_after()",a)
        self.assertIn(old[a:end],current)
        self.assertEqual(CONFIG["resource_policy"],OLD_CONFIG["resource_policy"])
        self.assertEqual(len(ORIGINAL["audits"]),5)
        original=(B.CLEAN.parent/"public-p196-shared/public_full_verify.py").read_text("utf-8")
        current_runtime=(B.RUNTIME/"public_full_verify.py").read_text("utf-8")
        old_branch='self.provider["GITHUB_REF"]=="refs/heads/organization/synthetic-migration-fixtures-01"'
        new_branch='self.provider["GITHUB_REF"]=="refs/heads/organization/physical-reorganization-checkpoint-35"'
        self.assertEqual(original.count(old_branch),1)
        self.assertEqual(current_runtime,original.replace(old_branch,new_branch))
        self.assertEqual(CONFIG["current_runtime"],B.CURRENT_RUNTIME_DESCRIPTOR)
        bad=copy.deepcopy(CONFIG);bad["current_runtime"]["after"]=C.pin(b"other current Runtime")
        with self.assertRaises(ValueError):source_check(config=bad)
        bad=copy.deepcopy(CONFIG);bad["branch"]="other-branch"
        with self.assertRaises(ValueError):source_check(config=bad)
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    paths=sorted([*PACKAGE.glob("*.py"),*PACKAGE.glob("*.json"),*B.CLEAN.glob("*.py"),*B.CLEAN.glob("*.json"),
                  *(B.CLEAN.parent/"public-p196-shared").glob("*.py"),*(B.CLEAN.parent/"public-p196-shared").glob("*.json"),
                  *B.RUNTIME.glob("*.py"),*B.RUNTIME.glob("*.json")])
    before={str(p):C.file_pin(p,16777216) for p in paths}
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(ResumeCases);methods=[x.id().rsplit(".",1)[-1] for x in suite]
    C.need(len(methods)==40,"Exactly40 unfiltered resumed tests")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    after={str(p):C.file_pin(p,16777216) for p in paths};R.same(before,after,"All original and current control sources unchanged")
    report={"schema":"p196.resume7768.owned-cases.v1","status":"PASSED" if result.wasSuccessful() and not result.skipped else "FAILED",
      "ran":result.testsRun,"expected":40,"methods":methods,"errors":[[c.id(),m] for c,m in result.errors],
      "failures":[[c.id(),m] for c,m in result.failures],"skipped":[[c.id(),m] for c,m in result.skipped],
      "source_before":before,"source_after":after,"interpreter":sys.version,"native_compilation_executed":False,
      "qualification":"Actual Python filesystem/ZIP/import cases with explicitly synthetic data; no genuine Root grant, original endpoint or Lean acceptance."}
    C.atomic(Path(args.out),report,initial=True);return 0 if report["status"]=="PASSED" and result.testsRun==40 else 1
if __name__=="__main__":raise SystemExit(main())
