#!/usr/bin/env python3
"""Synthetic object custody only; no Lean invocation, real Root approval, or replay credit."""
from pathlib import Path
import copy
import importlib.util
import os
import shutil
import sys
import tempfile
import unittest

def load(name):
    path=Path(__file__).with_name(name+".py")
    spec=importlib.util.spec_from_file_location(name,path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
R=load("public_resume");C=R.C;S=R.S;P=R.P
CAPS=dict(R.CAPS)
def success():
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}}}
def selection():
    owners={0:["P196.A"],1:["P196.B"],2:["P196.C"],3:["P196.D"],
            32:["P196.E"],33:["P196.F"],34:["P196.G"],35:["P196.H"]}
    parts=[{"index":i,"kind":"common" if i<32 else "downstream","job":S.job(i),
            "targets":owners.get(i,[]),"predecessors":S.predecessors(i)} for i in range(36)]
    return {"schema":"p196.public-full.closed-prefix-schedule.v1","common_batches":32,
            "parts":parts,"module_owners":{n:i for i,names in owners.items() for n in names}}
def payload(root,names):
    for name in names:
        for suffix in (".olean",".trace"):
            p=root/("lib/lean/"+name.replace(".","/")+suffix)
            p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(("SYNTHETIC:"+name+suffix).encode())
def calls(sel,index,source,runtime,pins):
    context={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
             "toolchain":"leanprover/lean4:v4.19.0","checker":None,
             "native_call_source":{"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"},
             "lean":{"native_identity":runtime["compiler_native"]},
             "compilation_domain":S.domain(sel,index,source)}
    result=[]
    for name in S.part(sel,index)["targets"]:
        row=success();row["metadata"]={"kind":"lean","compilation_module":name,"context":C.pin(C.encoded(context)),
                 "native":runtime["compiler_native"],"compilation_source_before":pins[name],
                 "compilation_source_after":pins[name],"per_module_wall_seconds":1200,"per_module_address_space":8589934592}
        result.append(row)
    phase=success();phase["argv"]=S.command(sel,index)
    return phase,result,context
def fixture(root):
    sel=selection();pins={n:C.pin(("SYNTHETIC_SOURCE:"+n).encode()) for n in sel["module_owners"]}
    old={"snapshot":{"commit":"a"*40,"tree":"b"*40,"lean_tree":"c"*40},"input_inventory":C.pin(b"old synthetic inputs"),
         "source_tree_sha256":"d"*64,"module_count":8}
    current={**old,"snapshot":{"commit":"e"*40,"tree":"f"*40,"lean_tree":"1"*40}}
    runtime={"compiler_native":C.pin(b"synthetic compiler"),"official_libraries":C.pin(b"synthetic libraries"),
             "lake":C.pin(b"synthetic lake"),"shared_library":C.pin(b"synthetic library"),
             "compiler_flags":list(C.FIXED_FLAGS),"per_file_cpu":1200,"per_file_wall":1200,"address_space":8589934592}
    provider={"GITHUB_REPOSITORY":R.REPOSITORY,"GITHUB_SHA":"2"*40,"GITHUB_REF":R.BRANCH,
              "GITHUB_RUN_ID":"99999","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"Synthetic resumed fixtures",
              "GITHUB_JOB":"verify","GITHUB_EVENT_NAME":"push"}
    boundary={"old_selection":sel,"current_selection":sel,"old_source":old,"current_source":current,
              "old_pins":pins,"current_pins":pins,"modules":["P196.A","P196.B"]}
    originals=root/"originals";originals.mkdir();products=root/"all-current";products.mkdir()
    manifests={};rows_by_part={};expected=[]
    for i in (0,1):
        prior=S.prefix_rows(rows_by_part,S.predecessors(i));prior_modules=[] if i==0 else ["P196.A"]
        build=root/("old-build%d"%i);build.mkdir();payload(build,prior_modules+S.part(sel,i)["targets"])
        phase,cc,ctx=calls(sel,i,old,runtime,pins)
        prefix={"modules":prior_modules,"files":prior,"manifests":{str(k):v for k,v in manifests.items()}}
        directory=originals/S.job(i)
        value=S.emit(build,directory,sel,i,old,runtime,R.original_provider(i),phase,CAPS,prefix,cc,ctx,pins)
        manifest=C.file_pin(directory/"manifest.json");manifests[i]=manifest;rows_by_part[i]=value["files"]
        artifact={"id":100+i,"name":S.artifact_name(R.original_provider(i),i),"digest":"3"*64,"bytes":1000+i}
        ap={"id":artifact["id"],"name":artifact["name"],"digest":"sha256:"+artifact["digest"],"size_in_bytes":artifact["bytes"],
            "expired":False,"workflow_run":{"id":int(R.OLD_RUN),"head_sha":R.OLD_HEAD}}
        jp={"id":200+i,"run_id":int(R.OLD_RUN),"run_attempt":1,"head_sha":R.OLD_HEAD,"name":S.job(i),
            "status":"completed","conclusion":"success"}
        (directory/"artifact-provider.json").write_bytes(C.encoded(ap));(directory/"job-provider.json").write_bytes(C.encoded(jp))
        expected.append({"partition":i,"manifest":manifest,"artifact":artifact,"job_id":200+i,
                         "artifact_provider":C.pin(C.encoded(ap)),"job_provider":C.pin(C.encoded(jp))})
    selected={"parts":expected,"Root_input":C.pin(b"SYNTHETIC_NO_AUTHORITY"),
              "original_custody":C.pin(b"SYNTHETIC_NO_REAL_ARTIFACT")}
    return {"root":root,"originals":originals,"products":products,"boundary":boundary,"runtime":runtime,
            "provider":provider,"selected":selected}
def admit(f):
    return R.admit_originals(f["originals"],f["boundary"],f["runtime"],f["selected"],f["provider"],CAPS)
def alter_manifest(f,index,fn,rebind=True):
    path=f["originals"]/S.job(index)/"manifest.json";value=C.strict(path.read_bytes());fn(value)
    path.write_bytes(C.encoded(value))
    if rebind:f["selected"]["parts"][index]["manifest"]=C.file_pin(path)
def alter_provider(f,index,kind,fn):
    filename=kind+"-provider.json";path=f["originals"]/S.job(index)/filename
    value=C.strict(path.read_bytes());fn(value);path.write_bytes(C.encoded(value))
    f["selected"]["parts"][index][kind+"_provider"]=C.file_pin(path)
def restored(f,index,label):
    products=f["root"]/("input-"+label);products.mkdir();parts=[]
    for number in R.required(index):
        name=R.artifact_name(f["provider"],number)
        shutil.copytree(f["products"]/name,products/name)
        parts.append({"partition":number,"producer_job":S.job(number),"artifact_id":str(1000+number),
                      "artifact_digest":"4"*64,"artifact_name":name})
    delivered={"schema":"p196.public-resume.same-run-delivery.v1","repository":R.REPOSITORY,
               "head":f["provider"]["GITHUB_SHA"],"run_id":f["provider"]["GITHUB_RUN_ID"],
               "attempt":"1","parts":parts}
    evidence=f["root"]/("evidence-"+label);evidence.mkdir();build=f["root"]/("new-build-"+label)
    prefix=R.restore(products,f["originals"],build,f["boundary"],index,f["runtime"],f["provider"],CAPS,evidence,delivered,f["selected"])
    return prefix,build
def complete(f):
    for index in range(2,36):
        prefix,build=restored(f,index,str(index))
        own=S.part(f["boundary"]["current_selection"],index)["targets"];payload(build,own)
        phase,cc,ctx=calls(f["boundary"]["current_selection"],index,f["boundary"]["current_source"],f["runtime"],f["boundary"]["current_pins"])
        R.emit(build,f["products"]/R.artifact_name(f["provider"],index),f["boundary"],index,f["runtime"],
               {**f["provider"],"GITHUB_JOB":S.job(index)},phase,CAPS,prefix,cc,ctx)
    return restored(f,36,"all")
def replay_rows(union):
    result={}
    for module in union["modules"]:
        stem="lib/lean/"+module.replace(".","/")
        obj={"module":module,"olean":union["files"][stem+".olean"]["identity"],
             "trace":union["files"][stem+".trace"]["identity"],"replay_key":"5"*64}
        row=success();row["metadata"]={"kind":"checker","original_arguments":[module],"effective_arguments":[module],
                                     "object_before":copy.deepcopy(obj),"object_after":copy.deepcopy(obj)}
        result[module]=[row]
    return result
class ResumeTests(unittest.TestCase):
    def test01_complete_original_prefix_bytes_remain_original_compilation_only(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));before={p.relative_to(f["originals"]).as_posix():C.file_pin(p) for p in f["originals"].rglob("*") if p.is_file()}
            got=admit(f)
            self.assertEqual(got["modules"],["P196.A","P196.B"]);self.assertFalse(got["kernel_replay_acceptance"])
            self.assertEqual(got["inherited_replay_keys"],0)
            self.assertEqual(before,{p.relative_to(f["originals"]).as_posix():C.file_pin(p) for p in f["originals"].rglob("*") if p.is_file()})
    def test02_current_same_run_delivery_rejects_original_ids_and_attempt(self):
        f={"GITHUB_REPOSITORY":R.REPOSITORY,"GITHUB_SHA":"2"*40,"GITHUB_REF":R.BRANCH,"GITHUB_EVENT_NAME":"push",
           "GITHUB_RUN_ID":R.OLD_RUN,"GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"fixture"}
        with self.assertRaisesRegex(ValueError,"Distinct current"):R.current_provider(f)
    def test03_failed_common02_folder_is_never_admitted(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));(f["originals"]/"common02").mkdir()
            with self.assertRaisesRegex(ValueError,"common02"):admit(f)
    def test04_original_manifest_is_pinned_before_semantic_read(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v.update(targets=[]),False)
            with self.assertRaisesRegex(ValueError,"Whole file identity"):admit(f)
    def test05_partial_manifest_status_refused_even_when_test_pin_updated(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v.update(status="PARTIAL_DATA_ONLY_NO_NATIVE_ACCEPTANCE"))
            with self.assertRaisesRegex(ValueError,"never partial"):admit(f)
    def test06_wrong_original_run_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v["provider"].update(GITHUB_RUN_ID="7"))
            with self.assertRaisesRegex(ValueError,"Original product provider"):admit(f)
    def test07_wrong_job_name_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_provider(f,0,"job",lambda v:v.update(name="common02"))
            with self.assertRaisesRegex(ValueError,"producer job"):admit(f)
    def test08_failed_original_job_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_provider(f,0,"job",lambda v:v.update(conclusion="failure"))
            with self.assertRaisesRegex(ValueError,"producer job"):admit(f)
    def test09_typed_original_artifact_id_not_boolean(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_provider(f,0,"artifact",lambda v:v.update(id=True))
            with self.assertRaisesRegex(ValueError,"artifact metadata"):admit(f)
    def test10_wrong_archive_digest_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_provider(f,0,"artifact",lambda v:v.update(digest="sha256:"+"9"*64))
            with self.assertRaisesRegex(ValueError,"artifact metadata"):admit(f)
    def test11_expired_original_artifact_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_provider(f,0,"artifact",lambda v:v.update(expired=True))
            with self.assertRaisesRegex(ValueError,"artifact metadata"):admit(f)
    def test12_original_full_source_inventory_cannot_be_replaced_by_source_name(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v["source"].update(input_inventory=C.pin(b"other")))
            with self.assertRaisesRegex(ValueError,"Original product source"):admit(f)
    def test13_different_compiler_bytes_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));f["runtime"]["compiler_native"]=C.pin(b"other compiler")
            with self.assertRaisesRegex(ValueError,"runtime_key"):admit(f)
    def test14_different_complete_library_inventory_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));f["runtime"]["official_libraries"]=C.pin(b"other libraries")
            with self.assertRaisesRegex(ValueError,"runtime_key"):admit(f)
    def test15_different_lake_bytes_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));f["runtime"]["lake"]=C.pin(b"other lake")
            with self.assertRaisesRegex(ValueError,"runtime_key"):admit(f)
    def test16_original_compiler_command_must_succeed(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v["compile_command"].update(returncode=1,status="FAILED"))
            with self.assertRaisesRegex(ValueError,"Complete zero"):admit(f)
    def test17_original_command_target_domain_is_exact(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v["compile_command"].update(argv=["lake","build","P196.B"]))
            with self.assertRaisesRegex(ValueError,"compiler command"):admit(f)
    def test18_original_call_count_is_complete(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v.update(compiled_calls=[]))
            with self.assertRaisesRegex(ValueError,"compiled exactly once"):admit(f)
    def test19_original_call_source_after_must_match(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v["compiled_calls"][0]["metadata"].update(compilation_source_after=C.pin(b"other")))
            with self.assertRaisesRegex(ValueError,"source after"):admit(f)
    def test20_replay_claim_in_original_compilation_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,0,lambda v:v.update(kernel_replay_acceptance=True))
            with self.assertRaisesRegex(ValueError,"never supplies replay"):admit(f)
    def test21_prerequisite_manifest_lineage_must_be_exact(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,1,lambda v:v.update(predecessor_manifests={}))
            with self.assertRaisesRegex(ValueError,"predecessor_manifests"):admit(f)
    def test22_prerequisite_object_inventory_must_be_exact(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));alter_manifest(f,1,lambda v:v.update(prerequisite_inventory=C.pin(b"other objects")))
            with self.assertRaisesRegex(ValueError,"prerequisite_inventory"):admit(f)
    def test23_changed_object_bytes_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));p=f["originals"]/"common00/payload/lib/lean/P196/A.olean";p.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError,"product mode"):admit(f)
    def test24_missing_trace_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));(f["originals"]/"common00/payload/lib/lean/P196/A.trace").unlink()
            with self.assertRaisesRegex(ValueError,"object and trace"):admit(f)
    def test25_replay_ledger_cannot_enter_product_universe(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));(f["originals"]/"common00/payload/kernel-replay-ok.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"No control"):admit(f)
    def test26_symlink_payload_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));p=f["originals"]/"common00/payload/lib/lean/P196/A.olean";p.unlink();p.symlink_to("/dev/null")
            with self.assertRaisesRegex(ValueError,"symlink"):admit(f)
    def test27_two_original_parts_are_not_relabelled_current(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));result=admit(f)
            self.assertEqual([r["original_provider"]["GITHUB_RUN_ID"] for r in result["received"]],[R.OLD_RUN,R.OLD_RUN])
            self.assertEqual(result["current_provider"]["GITHUB_RUN_ID"],"99999")
            self.assertTrue(all(r["current_compilation_claim"] is False for r in result["received"]))
    def test28_complete_four_tail_union_uses_only_each_declared_predecessor(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,build=complete(f)
            self.assertEqual(set(union["modules"]),set(f["boundary"]["current_pins"]))
            self.assertEqual(P.census(build,set(union["modules"]),CAPS),union["files"])
            self.assertEqual(union["original_modules"],["P196.A","P196.B"])
            self.assertEqual(len(union["received_current"]),34)
    def test29_fresh_product_cannot_change_original_prerequisites(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));prefix,build=restored(f,2,"changed")
            (build/"lib/lean/P196/A.olean").write_bytes(b"changed");payload(build,["P196.C"])
            phase,cc,ctx=calls(f["boundary"]["current_selection"],2,f["boundary"]["current_source"],f["runtime"],f["boundary"]["current_pins"])
            with self.assertRaisesRegex(ValueError,"prerequisite remains"):
                R.emit(build,f["products"]/"out",f["boundary"],2,f["runtime"],f["provider"],phase,CAPS,prefix,cc,ctx)
    def test30_original_and_new_object_replays_join_exact_bytes(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,build=complete(f);R.object_replay_links(union,replay_rows(union))
            self.assertEqual(P.census(build,set(union["modules"]),CAPS),union["files"])
    def test31_matching_source_or_module_name_does_not_excuse_changed_replayed_object(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,_=restored(f,2,"join");rows=replay_rows(union)
            rows["P196.A"][0]["metadata"]["object_before"]["olean"]=C.pin(b"other")
            with self.assertRaisesRegex(ValueError,"Replay uses"):R.object_replay_links(union,rows)
    def test32_changed_trace_after_replay_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,_=restored(f,2,"trace");rows=replay_rows(union)
            rows["P196.A"][0]["metadata"]["object_after"]["trace"]=C.pin(b"other")
            with self.assertRaisesRegex(ValueError,"Replay retains"):R.object_replay_links(union,rows)
    def test33_missing_fresh_replay_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,_=restored(f,2,"missing");rows=replay_rows(union);rows.pop("P196.A")
            with self.assertRaisesRegex(ValueError,"Complete selected"):R.object_replay_links(union,rows)
    def test34_duplicate_replay_is_not_fresh_complete_credit(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,_=restored(f,2,"duplicate");rows=replay_rows(union);rows["P196.A"]*=2
            with self.assertRaisesRegex(ValueError,"One fresh"):R.object_replay_links(union,rows)
    def test35_small_synthetic_join_cannot_pass_full7492_boundary(self):
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));union,build=restored(f,2,"small")
            with self.assertRaisesRegex(ValueError,"All7492"):R.replay_union(union,replay_rows(union),build,CAPS)
    def test36_original_or_failed_stage_indices_cannot_emit_current_artifacts(self):
        for index in (0,1,-1,True,2.0,37):
            with self.subTest(index=index),self.assertRaises(ValueError):R.required(index)
    def test37_current_delivery_rejects_cross_run_and_old_schema(self):
        provider={"GITHUB_REPOSITORY":R.REPOSITORY,"GITHUB_SHA":"2"*40,"GITHUB_REF":R.BRANCH,
                  "GITHUB_RUN_ID":"99999","GITHUB_RUN_ATTEMPT":"1","GITHUB_EVENT_NAME":"push","GITHUB_WORKFLOW":"fixture"}
        value={"schema":"p196.public-full.shared-artifact-delivery.v1","repository":R.REPOSITORY,
               "head":"2"*40,"run_id":"99999","attempt":"1","parts":[]}
        with self.assertRaisesRegex(ValueError,"Distinct resumed"):R.delivery(C.encoded(value),2,provider)
        value.update(schema="p196.public-resume.same-run-delivery.v1",run_id=R.OLD_RUN)
        with self.assertRaisesRegex(ValueError,"Exact resumed current"):R.delivery(C.encoded(value),2,provider)
    def test38_unbound_or_mistyped_root_identity_refused(self):
        for value in (None,{},{"bytes":True,"sha256":"a"*64,"git_blob":"b"*40},
                      {"bytes":1,"sha256":"a"*64,"git_blob":"b"*40,"extra":0}):
            with self.subTest(value=value),self.assertRaises(ValueError):R.pin_shape(value)
        with tempfile.TemporaryDirectory() as d:
            f=fixture(Path(d));p=C.pin(b"SYNTHETIC_FIXTURE_NO_ROOT_AUTHORITY")
            bound={"schema":"p196.public-resume.fixed-prefix-binding.v1",
                   "status":"ROOT_SELECTED_PUBLIC_COMPILATION_PREFIX_ONLY",
                   "repair_SOURCE":R.REPAIR_SOURCE,"mechanism_SOURCE":p,"Root_source":p,"Root_input":p,
                   "original_custody":p,"current_source":f["boundary"]["current_source"],
                   "current_selection":C.pin(C.encoded(f["boundary"]["current_selection"])),
                   "original_source":f["boundary"]["old_source"],
                   "original_selection":C.pin(C.encoded(f["boundary"]["old_selection"])),
                   "parts":f["selected"]["parts"],"replay_acceptance":False,
                   "private_restore":False,"production_authority":None}
            raw=C.encoded(bound)
            self.assertEqual(R.binding(raw,C.pin(raw),f["boundary"],f["provider"]),bound)
            for key in ("mechanism_SOURCE","Root_source","Root_input","original_custody"):
                bad=copy.deepcopy(bound);bad[key]=None;raw=C.encoded(bad)
                with self.subTest(key=key),self.assertRaisesRegex(ValueError,"Exact typed"):
                    R.binding(raw,C.pin(raw),f["boundary"],f["provider"])
            for field in ("partition","job_id"):
                bad=copy.deepcopy(bound);bad["parts"][0][field]=False;raw=C.encoded(bad)
                with self.subTest(field=field),self.assertRaises(ValueError):
                    R.binding(raw,C.pin(raw),f["boundary"],f["provider"])
            raw=C.encoded(bound).rstrip()+b" \n"
            with self.assertRaisesRegex(ValueError,"Canonical whole"):
                R.binding(raw,C.pin(raw),f["boundary"],f["provider"])
    def test39_literal_old_helpers_and_resource_limits_remain_selected(self):
        for name,pin in R.PINS.items():C.match(Path(__file__).with_name(name),pin,1048576)
        self.assertEqual(C.FIXED_FLAGS,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"])
        self.assertEqual(CAPS,{"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736})
        self.assertEqual(R.FIRST_FRESH,2);self.assertEqual(R.PREFIX_MODULES,417)
    def test40_unselected_source_boundary_cannot_promote_an_arbitrary_fixture(self):
        old=C.strict(Path(__file__).with_name("old_public_input.json").read_bytes())
        with self.assertRaisesRegex(ValueError,"Exact unchanged full"):
            R.prepare_boundary({"files":{},"modules_sha256":{}},old)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(ResumeTests)
    names=sorted(n for n in dir(ResumeTests) if n.startswith("test"))
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":"p196.public-resume.owned-fixtures.v1","expected":40,"ran":result.testsRun,"methods":names,
            "failures":[{"case":str(a),"traceback":b} for a,b in result.failures],
            "errors":[{"case":str(a),"traceback":b} for a,b in result.errors],"skipped":result.skipped,
            "status":"PASSED" if result.wasSuccessful() and result.testsRun==40 and not result.skipped else "FAILED",
            "native_execution":False,"real_original_artifacts":False,"Root_acceptance":None}
    Path(sys.argv[2]).write_bytes(C.encoded(record))
    raise SystemExit(0 if record["status"]=="PASSED" else 1)
