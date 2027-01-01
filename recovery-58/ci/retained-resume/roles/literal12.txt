#!/usr/bin/env python3
"""Local custody contract fixtures. No API, original archive, Lean or native program."""
from pathlib import Path
import base64
import copy
import hashlib
import importlib.util
import io
import json
import stat
import sys
import unittest
import zipfile

spec=importlib.util.spec_from_file_location("public_custody_under_test",Path(__file__).with_name("publish_measurement.py"))
M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
CFG=M.strict(Path(__file__).with_name("custody.json").read_bytes())
S=M.load_planners(CFG)
enc=M.source_encoded

def environment():
    return {"GITHUB_REPOSITORY":CFG["repository"],"GITHUB_REF":CFG["branch"],"GITHUB_SHA":"a"*40,
            "GITHUB_RUN_ID":"123","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":CFG["workflow"],
            "GITHUB_JOB":CFG["custody_job"],"GITHUB_EVENT_NAME":"push"}

def metadata():
    p=M.provider(environment(),CFG)
    run={"id":123,"run_attempt":1,"head_sha":"a"*40,"event":"push",
         "head_branch":CFG["branch"].removeprefix("refs/heads/"),"name":CFG["workflow"],
         "path":CFG["workflow_path"],"repository":{"id":CFG["repository_id"],"full_name":CFG["repository"]}}
    jobs={"total_count":2,"jobs":[{"id":1,"name":"measure","run_id":123,"run_attempt":1,
          "head_sha":"a"*40,"status":"completed","conclusion":"success"},
          {"id":2,"name":"custody","run_id":123,"run_attempt":1,"head_sha":"a"*40,"status":"in_progress","conclusion":None}]}
    outputs={"artifact_id":"77","artifact_name":CFG["artifact_prefix"]+"123-1",
             "artifact_digest":"b"*64,"upload_outcome":"success","source_conclusion":"success"}
    artifact={"id":77,"name":outputs["artifact_name"],"expired":False,"size_in_bytes":500,
              "digest":"sha256:"+outputs["artifact_digest"],
              "workflow_run":{"id":123,"head_sha":"a"*40,"repository_id":CFG["repository_id"],
                              "head_repository_id":CFG["repository_id"]}}
    return run,jobs,artifact,outputs,p

def delivery(values,cfg):
    files={};rows={};count=0;total=0
    for name in cfg["whole_output_names"]:
        raw=values[name] if isinstance(values[name],bytes) else enc(values[name])
        files[name]=raw;parts=[]
        for offset in range(0,len(raw),cfg["limits"]["part_bytes"]):
            block=raw[offset:offset+cfg["limits"]["part_bytes"]];path="parts/%04d.part"%count
            files[path]=block;parts.append({"path":path,"offset":offset,"end":offset+len(block),"identity":M.O.pin(block)});count+=1
        rows[name]={"identity":M.O.pin(raw),"parts":parts};total+=len(raw)
    index={"schema":"p196.public-full.source-measurement-delivery.v1","encoding":"utf-8",
           "part_bytes":cfg["limits"]["part_bytes"],"max_output_bytes":cfg["limits"]["output_bytes"],
           "max_total_output_bytes":cfg["limits"]["total_output_bytes"],"native_acceptance":False,
           "original_Actions_endpoint_requests":0,"remote_ref_writes":0,
           "files":rows,"part_count":count,"total_bytes":total}
    files["delivery-index.json"]=enc(index)
    return files,index

def fixture():
    cfg=copy.deepcopy(CFG);p=environment()
    cfg["expected_counts"]={"expected_input_files":5,"expected_lean_files":5,
                            "expected_modules":4,"expected_registry_fragments":1}
    graph={"P196.A":[],"P196.B":["P196.A"],"P196.C":["P196.A"],"P196.D":["P196.B"]}
    entries={"lean/"+n.replace(".","/")+".lean":{"mode":"100644","identity":M.O.pin(("source:"+n).encode())} for n in graph}
    entries["lean/registry.d/fixture.json"]={"mode":"100644","identity":M.O.pin(b"registry fixture")}
    modules={n:entries["lean/"+n.replace(".","/")+".lean"]["identity"]["sha256"] for n in graph}
    weights={n:entries["lean/"+n.replace(".","/")+".lean"]["identity"]["bytes"] for n in graph}
    registry={"projects":{"fixture":{"modules":sorted(graph)}},"allowed_axioms":["Classical.choice","Quot.sound","propext"]}
    registry_sha=hashlib.sha256(json.dumps(registry,sort_keys=True).encode()).hexdigest()
    tree_sha=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":registry_sha,
                                      "toolchain":"leanprover/lean4:v4.19.0"},sort_keys=True).encode()).hexdigest()
    source={"snapshot":cfg["snapshot"],"input_inventory":M.O.pin(enc(entries)),
            "source_tree_sha256":tree_sha,"module_count":len(graph)}
    four=S.P.plan(set(graph),graph,weights);shared=S.plan(set(graph),graph,weights)
    values={"current-inputs-before.json":{"source":source,"files":entries},
            "current-graph-and-weights.json":{"snapshot":cfg["snapshot"],"graph":graph,"weights":weights,
                                              "registry_sha256":registry_sha,"source_tree_sha256":tree_sha},
            "current-four-plan.json":four,"current-shared-plan.json":shared,"current-registry.json":registry,
            "current-source-domain.json":{"snapshot":cfg["snapshot"],"counts":cfg["expected_counts"],
                "modules_sha256":dict(sorted(modules.items())),"registry_sha256":registry_sha,
                "source_tree_sha256":tree_sha,"native_acceptance":False,"inherited_replay_keys":0},
            "current-inputs-after.json":{"source":source,"files":entries,"unchanged":True}}
    files,index=delivery(values,cfg)
    controls={n:v for n,v in cfg["measurement_files"].items()
              if n not in ("measure_public_domain.py","measurement.json","control_manifest.json")}
    files["controls-before.json"]=enc({"manifest":cfg["measurement_files"]["control_manifest.json"],"files":controls})
    for name,test,count in (("owned-cases.json","test_public_full.py",25),("shared-owned-cases.json","test_public_schedule.py",40)):
        files[name]=enc({"status":"PASSED","ran":count,"expected":count,"methods":cfg["fixture_methods"][test],
                         "failures":[],"errors":[],"skipped":[],"native_execution":False,"production_authority":None})
    files["measured-counts.json"]=enc({"expected":cfg["expected_counts"],"observed":cfg["expected_counts"],
                                      "snapshot":cfg["snapshot"],"count_match":True,"native_acceptance":False})
    files["native-call-index.json"]=enc({"calls":[],"count":0,"stream_bytes":0})
    files["calls.json"]=enc({"count":0,"bytes":0,"reserved":0});files["calls.lock"]=b""
    source_provider={**p,"GITHUB_JOB":"measure"}
    summary={"schema":"p196.public-full.source-measurement-result.v1","status":"SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED",
             "source_only":True,"native_execution":False,"native_selection_created":False,
             "original_product_admission":None,"Root_native_acceptance":None,
             "original_Actions_endpoint_requests":0,"remote_ref_writes":0,
             "provider":source_provider,"snapshot":cfg["snapshot"],"counts":cfg["expected_counts"],"fixture_cases":65,
             "controls":controls,"measurement_controls":{n:cfg["measurement_files"][n] for n in ("measure_public_domain.py","measurement.json")},
             "files":{n:M.O.pin(files[n]) for n in cfg["whole_output_names"]},"delivery":M.O.pin(files["delivery-index.json"]),
             "common_modules":shared["common_modules"],"exclusive_modules":shared["exclusive_modules"],
             "common_batches":32,"total_batches":36,"graph_sha256":shared["graph_sha256"],
             "fresh_compilation_required":4,"fresh_official_replays_required":4,"literal_audits_required":5}
    files["source-measurement.json"]=enc(summary)
    phases=[]
    for number,name in enumerate(["owned-cases","shared-owned-cases"]+["git"]*12,1):
        prefix="phases/%03d-%s/"%(number,name);streams={}
        for stream in ("stdout","stderr"):
            body=("synthetic source phase %d"%number).encode() if stream=="stdout" else b""
            files[prefix+stream+".log"]=body;streams[stream]={"path":stream+".log",**M.O.pin(body)}
        receipt={"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
                 "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"streams":streams}
        files[prefix+"receipt.json"]=enc(receipt)
        phases.append({"name":name,"receipt":prefix+"receipt.json","status":"PASSED","identity":M.O.pin(files[prefix+"receipt.json"])})
    files["execution.json"]=enc({"status":"SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED","mode":"source-measurement",
        "source_only":True,"native_execution":False,"Root_acceptance":None,"final_repository_acceptance":False,
        "provider":source_provider,"snapshot":cfg["snapshot"],"measurement":M.O.pin(files["source-measurement.json"]),
        "measurement_input":cfg["measurement_files"]["measurement.json"],"phases":phases})
    return files,cfg,p,{"conclusion":"success"}

def zipped(rows,compression=zipfile.ZIP_DEFLATED):
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",compression=compression) as archive:
        for name,body in rows:archive.writestr(name,body)
    return out.getvalue()

class CustodyTests(unittest.TestCase):
    def test01_complete_positive_measurement_and_real_literal_plans(self):
        files,cfg,p,job=fixture()
        result=M.validate_measurement(files,job,p,cfg,S)
        self.assertTrue(result["source_guard_satisfied"])
        self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["fresh_compilation_required"],4)
        self.assertEqual(result["fresh_official_replays_required"],4)
        args=metadata();self.assertEqual(M.metadata_binding(*args,CFG)["id"],1)

    def test02_other_run_is_refused(self):
        args=list(metadata());args[0]["id"]=124
        with self.assertRaises(ValueError):M.metadata_binding(*args,CFG)

    def test03_attempt_head_and_source_conclusion_are_exact(self):
        for slot,key,value in ((0,"run_attempt",2),(0,"head_sha","c"*40)):
            args=list(metadata());args[slot][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):M.metadata_binding(*args,CFG)
        args=list(metadata());args[1]["jobs"][0]["conclusion"]="failure"
        with self.assertRaises(ValueError):M.metadata_binding(*args,CFG)

    def test04_upload_metadata_domains_are_not_interchangeable(self):
        for key,value in (("id",78),("name","other"),("digest","sha256:"+"c"*64),("expired",True),
                          ("size_in_bytes",CFG["limits"]["zip_bytes"]+1)):
            args=list(metadata());args[2][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):M.metadata_binding(*args,CFG)
        args=list(metadata());args[1]["total_count"]=3
        with self.assertRaises(ValueError):M.metadata_binding(*args,CFG)

    def test05_complete_multiple_part_inverse(self):
        values={name:b"x"*(CFG["limits"]["part_bytes"]+13) for name in CFG["whole_output_names"]}
        files,index=delivery(values,CFG)
        result=M.validate_parts(files,index,CFG)
        self.assertEqual(result["parts"],14)
        self.assertEqual(result["whole_output_bytes"],sum(map(len,values.values())))

    def test06_part_mutation_gap_order_and_extra_are_refused(self):
        files,cfg,_,_=fixture();index=M.strict(files["delivery-index.json"])
        altered=dict(files);altered["parts/0000.part"]=b"!"+altered["parts/0000.part"][1:]
        with self.assertRaises(ValueError):M.validate_parts(altered,index,cfg)
        changed=copy.deepcopy(index);first=next(iter(changed["files"].values()))["parts"][0]
        first["offset"]=True
        with self.assertRaises(ValueError):M.validate_parts(files,changed,cfg)
        changed=dict(files);changed["parts/9999.part"]=b"extra"
        with self.assertRaises(ValueError):M.validate_parts(changed,index,cfg)

    def test07_native_promotion_or_current_count_mismatch_is_refused(self):
        for key,value in (("native_execution",True),("Root_native_acceptance",True),("fixture_cases",64)):
            files,cfg,p,job=fixture();row=M.strict(files["source-measurement.json"]);row[key]=value
            files["source-measurement.json"]=enc(row)
            with self.subTest(key=key),self.assertRaises(ValueError):M.validate_measurement(files,job,p,cfg,S)

    def test08_failed_job_is_retained_without_success_or_invented_outputs(self):
        result=M.validate_measurement({},{"conclusion":"failure"},environment(),CFG,S)
        self.assertFalse(result["source_guard_satisfied"]);self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["source_conclusion"],"failure")
        files,cfg,p,_=fixture()
        result=M.validate_measurement(files,{"conclusion":"failure"},p,cfg,S)
        self.assertIn("available_delivery_inverse",result);self.assertFalse(result["source_guard_satisfied"])

    def test09_whole_zip_crc_and_hashes_are_read(self):
        raw=zipped([("receipt.json",b"{}\n"),("parts/0000.part",b"retained bytes")])
        selected,inventory,total=M.archive_members(raw,CFG)
        self.assertEqual(selected,{"receipt.json":b"{}\n","parts/0000.part":b"retained bytes"})
        self.assertEqual(total,17);self.assertEqual(len(inventory),2)
        self.assertEqual(inventory[0]["identity"],M.O.pin(b"{}\n"))

    def test10_unsafe_duplicate_link_and_crc_archive_refusals(self):
        for rows in ([("../escape",b"data")],[("same",b"a"),("same",b"b")],[("parent",b"a"),("parent/child",b"b")]):
            with self.subTest(rows=rows),self.assertRaises(ValueError):M.archive_members(zipped(rows),CFG)
        link=zipfile.ZipInfo("link");link.create_system=3;link.external_attr=(stat.S_IFLNK|0o777)<<16
        with self.assertRaises(ValueError):M.archive_members(zipped([(link,b"target")]),CFG)
        raw=zipped([("receipt.txt",b"proof-data")],zipfile.ZIP_STORED)
        at=raw.index(b"proof-data");broken=raw[:at]+b"X"+raw[at+1:]
        with self.assertRaises(zipfile.BadZipFile):M.archive_members(broken,CFG)

    def test11_immutable_binary_bridge_is_an_exact_base64_inverse(self):
        body=b"\x00\xffretained\x00";pin=M.O.pin(body)
        value={"sha":pin["git_blob"],"size":pin["bytes"],"encoding":"base64",
               "content":base64.b64encode(body).decode()+"\n"}
        self.assertEqual(M.decode_git_blob(enc(value),pin),body)
        wrong=dict(value);wrong["content"]=base64.b64encode(body+b"x").decode()
        with self.assertRaises(ValueError):M.decode_git_blob(enc(wrong),pin)
        wrong=dict(value);wrong["sha"]="f"*40
        with self.assertRaises(ValueError):M.decode_git_blob(enc(wrong),pin)
        with self.assertRaises(ValueError):M.strict(b'{"duplicate":1,"duplicate":2}')

    def test12_exact_old_method_domain_and_complete_outputs_are_required(self):
        files,cfg,p,job=fixture();row=M.strict(files["owned-cases.json"])
        row["methods"]=row["methods"][:-1]+["different"]
        files["owned-cases.json"]=enc(row)
        with self.assertRaises(ValueError):M.validate_measurement(files,job,p,cfg,S)
        files,cfg,p,job=fixture();del files["current-inputs-after.json"]
        with self.assertRaises(ValueError):M.validate_measurement(files,job,p,cfg,S)
        self.assertEqual(M.J["same_run_ZIP_requests"],0)
        self.assertEqual(M.J["original_artifact_endpoint_requests"],0)
        self.assertEqual(M.J["immutable_blob_create_intents"],0)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    names=sorted(n for n in dir(CustodyTests) if n.startswith("test"))
    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(CustodyTests))
    report={"schema":"p196.public-full.custody-owned-cases.v1","expected":12,"ran":result.testsRun,
            "methods":names,"failures":[{"case":str(a),"traceback":b} for a,b in result.failures],
            "errors":[{"case":str(a),"traceback":b} for a,b in result.errors],"skipped":result.skipped,
            "status":"PASSED" if result.wasSuccessful() and result.testsRun==12 and not result.skipped else "FAILED",
            "publisher_source":M.O.pin(Path(__file__).with_name("publish_measurement.py").read_bytes()),
            "test_source":M.O.pin(Path(__file__).read_bytes()),"native_execution":False,"endpoint_requests":0}
    Path(sys.argv[2]).write_bytes(enc(report))
    raise SystemExit(0 if report["status"]=="PASSED" else 1)
