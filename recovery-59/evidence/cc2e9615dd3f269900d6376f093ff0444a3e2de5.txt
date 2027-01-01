#!/usr/bin/env python3
"""Real-file synthetic bridge tests; no original request, native result, or Root authority."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

BOOTSTRAP_PIN={"bytes":3577,"sha256":"9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e","git_blob":"d3d469226b8fda4256be75884ec7f40fcb601fef"}
def bootstrap():
    path=Path(__file__).with_name("resume_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact continuation bootstrap")
    spec=importlib.util.spec_from_file_location("resume_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S=B.C,B.P,B.S

import argparse
import io
import tempfile
import unittest
import zipfile

CORE_PIN={"bytes":32139,"sha256":"71ef9555423b22320d7976bc29ffd81f11f1eb4f47fedc00d8159a420adba950","git_blob":"864a0d2d6b0d601e93efbde68cc0cdf298986493"}
TRANSPORT_PIN={"bytes":27278,"sha256":"96dbb1b18c9bfb94db453b600497cb6119c2768959c1991f314d9f50abb10474","git_blob":"9160c7d4a477a4f65395cc5054b47c2b8c57fd87"}
R=B.local_module("resume_core.py",CORE_PIN)
X=B.local_module("resume_transport.py",TRANSPORT_PIN)

def json_write(path,value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    return C.atomic(path,value,initial=True)

def successful(argv,metadata=None,text=b"synthetic fixture stream\n"):
    return {"schema":"p196.public-full.command.v1","status":"PASSED","argv":list(argv),"cwd":"/synthetic",
      "returncode":0,"complete_streams":True,"overflow":False,"interrupted_signal":None,
      "cleanup":{"killed":[],"remaining":{}},"metadata":metadata,
      "streams":{"stdout":{"path":"stdout.log",**C.pin(text)},"stderr":{"path":"stderr.log",**C.pin(b"")}},
      "duration_seconds":0.01,"wall_seconds":1200,"cpu_seconds":1200,"address_space_bytes":8589934592}

def receipt_files(directory,receipt,text=b"synthetic fixture stream\n"):
    directory=Path(directory);directory.mkdir(parents=True)
    json_write(directory/"receipt.json",receipt)
    (directory/"stdout.log").write_bytes(text);(directory/"stderr.log").write_bytes(b"")

def payload(build,names):
    for n in names:
        for suffix in (".olean",".trace"):
            path=Path(build)/("lib/lean/"+n.replace(".","/")+suffix);path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(("SYNTHETIC UNIT OBJECT "+n+suffix+"\n").encode("ascii"))

def context(selection,index,source,runtime,audits):
    return {"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
       "compilation_domain":S.domain(selection,index,source),
       "lean":{"native_identity":runtime["compiler_native"],"native_path":"/synthetic/lean.public-native-v419",
               "bounded_path":"/synthetic/compiler-bounded","bounded_identity":C.pin(C.compiler_wrapper_bytes("/synthetic/lean.public-native-v419"))},
       "audit":{"native_identity":runtime["compiler_native"],"native_path":"/synthetic/lean.public-native-v419",
                "bounded_path":"/synthetic/audit-bounded","bounded_identity":C.pin(C.wrapper_bytes("/synthetic/lean.public-native-v419"))},
       "checker":None,"native_call_source":B.OLD_PINS["public_native_call.py"],"audits":audits}

def calls_for(selection,index,source,runtime,ctx,pins):
    result=[]
    for name in S.part(selection,index)["targets"]:
        m={"kind":"lean","context":C.pin(C.encoded(ctx)),"native":runtime["compiler_native"],
           "compilation_module":name,"compilation_source_before":pins[name],"compilation_source_after":pins[name],
           "per_module_wall_seconds":1200,"per_module_address_space":8589934592,
           "object_before":None,"object_after":None,"literal_source":None,
           "original_arguments":[name.replace(".","/")+".lean"],"effective_arguments":[name.replace(".","/")+".lean"]}
        result.append(successful(["synthetic-compiler",name],m))
    return result

def zip_tree(root,target):
    with zipfile.ZipFile(target,"w",zipfile.ZIP_DEFLATED) as z:
        for path in sorted(Path(root).rglob("*")):
            if path.is_file():z.write(path,path.relative_to(root).as_posix())
    return C.file_pin(target)

def native_job(want,cfg):
    return {"id":want["id"],"name":want["name"],"run_id":cfg["original"]["run"],"run_attempt":1,
      "head_sha":cfg["original"]["head"],"status":"completed","conclusion":"success",
      "steps":[{"number":i+1,"name":name,"status":"completed","conclusion":"success"} for i,name in enumerate(
         ("Compile one disjoint current public batch","Preserve complete disjoint current compilation products",
          "Preserve complete public diagnostics on every outcome"))]}

def native_run(cfg):
    return {"id":cfg["original"]["run"],"run_attempt":1,"head_sha":cfg["original"]["head"],
      "head_branch":cfg["branch"],"event":"push","status":"completed","conclusion":"failure",
      "name":cfg["original"]["workflow"],"path":cfg["original"]["workflow_path"],
      "repository":{"full_name":cfg["repository"],"id":1417407400},
      "head_repository":{"full_name":cfg["repository"],"id":1417407400}}

def native_artifact(a,cfg):
    return {"id":a["id"],"name":a["name"],"size_in_bytes":a["bytes"],"digest":"sha256:"+a["sha256"],"expired":False,
       "workflow_run":{"id":cfg["original"]["run"],"head_sha":cfg["original"]["head"],
          "head_branch":cfg["branch"],"repository_id":1417407400,"head_repository_id":1417407400}}

def current_source(cfg,held):
    old=held["original-inputs.json"];g=held["original-graph.json"]
    files=copy.deepcopy(old["files"]);change=cfg["changed_source"]
    files[change["path"]]={"mode":"100644","identity":change["after"]}
    modules={n:p["sha256"] for n,p in S.module_pins(files).items()}
    weights={n:p["bytes"] for n,p in S.module_pins(files).items()}
    tree=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":g["registry_sha256"],
         "toolchain":"leanprover/lean4:v4.19.0"},sort_keys=True).encode()).hexdigest()
    return {"files":files,"modules_sha256":modules,"weights":weights,"graph":g["graph"],
            "registry_sha256":g["registry_sha256"],"source_tree_sha256":tree}

def source_key(cfg,observed):
    return {"snapshot":cfg["current"],"input_inventory":C.pin(C.encoded(observed["files"])),
       "source_tree_sha256":observed["source_tree_sha256"],"module_count":len(observed["modules_sha256"])}

def diagnostic_fixture(root,index,cfg,held,manifest,manifests,prefix,runtime,libraries):
    evidence=Path(root)/"p196-public-evidence";evidence.mkdir(parents=True)
    old=held["original-inputs.json"];plan=held["original-plan.json"]
    json_write(evidence/"inputs-before.json",old)
    json_write(evidence/"inputs-after.json",{**old,"unchanged":True})
    json_write(evidence/"compilation-partitions.json",plan)
    old_manifest=B.regular_json(B.OLD/"control_manifest.json")[1]
    json_write(evidence/"controls-before.json",{"manifest":B.OLD_PINS["control_manifest.json"],"files":old_manifest["files"]})
    json_write(evidence/"official-library-inventory.json",libraries)
    ctx=manifest["native_context"]
    json_write(evidence/"runtime-preparation.json",{"runtime_key":runtime,"official_libraries":runtime["official_libraries"],
      "context":C.pin(C.encoded(ctx)),"context_body":ctx,"checker_native":None,"protected_cache":False,"native_acceptance":False})
    modules={n:p["sha256"] for n,p in S.module_pins(old["files"]).items()}
    rules={"status":"passed","mode":"rules-only","errors":[],"source_modules_sha256":modules,
           "source_tree_sha256":old["source"]["source_tree_sha256"],
           "phases":{k:{"status":"not-run"} for k in ("build","kernel_replay","axioms")}}
    rulepin=json_write(evidence/"source-rules.json",rules)
    for name,n,schema in (("owned-cases.json",25,"p196.public-full.owned-fixtures.v1"),
                         ("shared-owned-cases.json",40,"p196.public-full.shared-owned-fixtures.v1")):
        json_write(evidence/name,{"schema":schema,"status":"PASSED","ran":n,"expected":n,
           "failures":[],"errors":[],"skipped":[],"methods":["synthetic_case_%02d"%i for i in range(n)]})
    receipt_files(evidence/"phases/001-public-shared-compile",manifest["compile_command"])
    callrows=[];total=0
    for i,call in enumerate(manifest["compiled_calls"]):
        path=evidence/"calls"/("call-%05d"%(i+1));receipt_files(path,call)
        total+=sum(v["bytes"] for v in call["streams"].values())
        callrows.append({"path":path.relative_to(evidence).as_posix()+"/receipt.json",
           "identity":C.file_pin(path/"receipt.json"),"kind":"lean","returncode":0})
    json_write(evidence/"calls.json",{"count":len(callrows),"bytes":total,"reserved":0})
    (evidence/"calls.lock").write_bytes(b"")
    json_write(evidence/"native-call-index.json",{"calls":callrows,"count":len(callrows),"stream_bytes":total})
    delivery=R.old_delivery(cfg,index)
    json_write(evidence/"artifact-delivery.json",delivery);json_write(Path(root)/"public-shared-delivery.json",delivery)
    json_write(evidence/"public-object-prefix.json",prefix)
    for i in range(index):json_write(evidence/("shared-batch-%02d-manifest.json"%i),manifests[i])
    execution={"schema":"p196.public-full.execution.v1","status":"PASSED_PUBLIC_SHARED_BATCH_ONLY","mode":"compile",
      "partition":index,"provider":{**cfg["original"]["provider"],"GITHUB_JOB":S.job(index)},
      "kernel_replay_acceptance":False,"full_native_acceptance":False,"Root_acceptance":None,
      "final_repository_acceptance":False,"private_restore":False,"protected_cache_selected":False,
      "remote_ref_writes":False,"Serotine_ownership_granted":False,"final_cleanup":{"killed":[],"remaining":{}},
      "elapsed_seconds":1.0,"snapshot":old["source"]["snapshot"],"public_artifact_manifest":C.pin(C.encoded(manifest)),
      "fresh_compiled_modules":len(plan["parts"][index]["targets"]),"duplicated_current_compilation":0,"source_rules":rulepin,
      "phases":[{"name":"public-shared-compile","receipt":"phases/001-public-shared-compile/receipt.json",
                 "identity":C.file_pin(evidence/"phases/001-public-shared-compile/receipt.json"),"status":"PASSED"}]}
    json_write(evidence/"execution.json",execution)
    rows={p.relative_to(evidence).as_posix():C.file_pin(p) for p in sorted(evidence.rglob("*")) if p.is_file()}
    json_write(Path(root)/"p196-public-runtime/diagnostic-census.json",
       {"schema":"p196.public-full.complete-diagnostics.v1","files":rows,"file_count":len(rows),
        "total_bytes":sum(p["bytes"] for p in rows.values()),"native_scope":"PASSED_PUBLIC_SHARED_BATCH_ONLY","Root_acceptance":None})

def fixture(root):
    root=Path(root);cfg=B.regular_json(B.PACKAGE/"configuration.json")[1];held=R.data(cfg)
    observed=current_source(cfg,held);selection,automatic,boundary=R.source_boundary(cfg,held,observed)
    current=source_key(cfg,observed);cfg=copy.deepcopy(cfg)
    libraries={"lib/lean/Init.olean":{"mode":"100644","identity":C.pin(b"SYNTHETIC UNIT LIBRARY")}}
    runtime={"toolchain":"leanprover/lean4:v4.19.0","lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa",
      "compiler_native":C.pin(b"SYNTHETIC UNIT COMPILER"),"shared_library":C.pin(b"SYNTHETIC UNIT SHARED"),
      "lake":C.pin(b"SYNTHETIC UNIT LAKE"),"official_libraries":C.pin(C.encoded(libraries)),
      "compiler_flags":C.FIXED_FLAGS,"per_file_cpu":1200,"per_file_wall":1200,"address_space":8589934592}
    build=root/"build";build.mkdir();products=root/"products";products.mkdir()
    old_plan=held["original-plan.json"];oldsource=held["original-inputs.json"]["source"]
    pins=S.module_pins(held["original-inputs.json"]["files"])
    oldcfg=B.regular_json(B.OLD/"public_input.json")[1]
    manifests={};prefixes={};prefix={"modules":[],"files":{},"manifests":{},"kernel_replay_acceptance":False,"inherited_replay_keys":0}
    for i in (0,1,2):
        own=S.part(old_plan,i)["targets"];payload(build,own);prefixes[i]=copy.deepcopy(prefix)
        ctx=context(old_plan,i,oldsource,runtime,oldcfg["audits"]);calls=calls_for(old_plan,i,oldsource,runtime,ctx,pins)
        phase=successful(S.command(old_plan,i))
        a=next(a for a in cfg["original"]["artifacts"] if a["kind"]=="product" and a["partition"]==i)
        manifests[i]=S.emit(build,products/a["name"],old_plan,i,oldsource,runtime,
          {**cfg["original"]["provider"],"GITHUB_JOB":S.job(i)},phase,cfg["artifact_limits"],prefix,calls,ctx,pins)
        modules=sorted(set(prefix["modules"])|set(own))
        prefix={"modules":modules,"files":P.census(build,set(modules),cfg["artifact_limits"]),
          "manifests":{str(j):C.pin(C.encoded(manifests[j])) for j in range(i+1)},
          "kernel_replay_acceptance":False,"inherited_replay_keys":0}
    proof=root/"proof";proof.mkdir();(proof/"diagnostics").mkdir();(proof/"inventories").mkdir();(proof/"providers").mkdir()
    archives=root/"archives";archives.mkdir();originals={}
    # Freeze synthetic product ZIP identities before building the source diagnostic predecessor-delivery rows.
    for a in cfg["original"]["artifacts"]:
        if a["kind"]!="product":continue
        archive=archives/(str(a["id"])+".zip");identity=zip_tree(products/a["name"],archive)
        a["bytes"]=identity["bytes"];a["sha256"]=identity["sha256"];originals[str(a["id"])]=identity
        extracted=root/("extract-"+str(a["id"]))
        inv=X.extract_archive(archive,extracted,"product",set(S.part(old_plan,a["partition"])["targets"]),cfg["artifact_limits"])
        json_write(proof/"inventories"/(str(a["id"])+".json"),inv);shutil.rmtree(extracted)
    for i in (0,1,2):
        target=proof/"diagnostics"/("%02d"%i)
        diagnostic_fixture(target,i,cfg,held,manifests[i],manifests,prefixes[i],runtime,libraries)
        a=next(a for a in cfg["original"]["artifacts"] if a["kind"]=="diagnostic" and a["partition"]==i)
        archive=archives/(str(a["id"])+".zip");identity=zip_tree(target,archive)
        a["bytes"]=identity["bytes"];a["sha256"]=identity["sha256"];originals[str(a["id"])]=identity
        extracted=root/("extract-"+str(a["id"]))
        inv=X.extract_archive(archive,extracted,"diagnostic",set(),cfg["artifact_limits"])
        json_write(proof/"inventories"/(str(a["id"])+".json"),inv);shutil.rmtree(extracted)
    json_write(proof/"providers/run.json",native_run(cfg))
    for j in cfg["original"]["jobs"]:json_write(proof/"providers"/(j["name"]+".json"),native_job(j,cfg))
    for a in cfg["original"]["artifacts"]:json_write(proof/"providers"/(str(a["id"])+".json"),native_artifact(a,cfg))
    rootpin=C.pin(b"SYNTHETIC UNIT ROOT-INPUT; NO AUTHORITY")
    custody={"schema":"p196.public-native.original-prefix-acquisition.v1","Root_input":rootpin,
       "original_LOG_requests":0,"original_ZIP_requests":{k:1 for k in originals},
       "signed_requests":{k:1 for k in originals},"metadata_requests":10,"remote_ref_writes":0,
       "native_acceptance":False,"archives":originals,"status":"COMPLETE_ORIGINAL_ARCHIVE_CUSTODY_NO_NATIVE_ACCEPTANCE","no_retry":True}
    json_write(proof/"original-custody.json",custody)
    provider={**cfg["original"]["provider"],"GITHUB_SHA":"a"*40,"GITHUB_RUN_ID":"123456",
              "GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"Public exact-prefix continued P196 full verification","GITHUB_JOB":"common03"}
    fresh=root/"fresh";fresh.mkdir()
    own=S.part(selection,3)["targets"];payload(build,own)
    ctx=context(selection,3,current,runtime,oldcfg["audits"]);cpins=S.module_pins(observed["files"])
    calls=calls_for(selection,3,current,runtime,ctx,cpins)
    bridge=C.pin(b"SYNTHETIC UNIT BRIDGE")
    R.emit_fresh(build,fresh/R.fresh_name(provider,3),cfg,selection,3,current,runtime,provider,
                 successful(S.command(selection,3)),prefix,calls,ctx,cpins,bridge)
    return {"root":root,"cfg":cfg,"held":held,"observed":observed,"selection":selection,"boundary":boundary,
            "runtime":runtime,"current":current,"provider":provider,"prefix":prefix,"manifests":manifests,
            "rootpin":rootpin,"bridge":bridge,"libraries":libraries}

class ContinuationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base=tempfile.TemporaryDirectory(prefix="p196-resume-fixtures-")
        cls.f=fixture(cls.base.name)

    @classmethod
    def tearDownClass(cls):
        cls.base.cleanup()

    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix="p196-resume-case-");self.root=Path(self.temp.name)
        self.addCleanup(self.temp.cleanup)

    def boundary(self,observed=None,cfg=None,held=None):
        return R.source_boundary(cfg or self.f["cfg"],held or self.f["held"],observed or self.f["observed"])

    def products(self):
        target=self.root/"products";shutil.copytree(self.f["root"]/"products",target);return target

    def restore(self,products=None,runtime=None,cfg=None,held=None):
        evidence=self.root/"evidence";evidence.mkdir(exist_ok=True)
        return R.restore_original(products or self.products(),self.root/"destination",
          cfg or self.f["cfg"],held or self.f["held"],runtime or self.f["runtime"],evidence)

    def edit_manifest(self,products,index,mutate):
        a=next(a for a in self.f["cfg"]["original"]["artifacts"] if a["kind"]=="product" and a["partition"]==index)
        path=products/a["name"]/"manifest.json";value=B.regular_json(path)[1];mutate(value)
        C.atomic(path,value)

    def proof(self):
        target=self.root/"proof";shutil.copytree(self.f["root"]/"proof",target);return target

    def original_check(self,proof=None,products=None,runtime=None):
        return R.verify_old_proof(proof or self.proof(),products or self.products(),
            self.f["cfg"],self.f["held"],runtime or self.f["runtime"],X)

    def delivery(self,index=4):
        p=self.f["provider"]
        return {"schema":"p196.public-full.continuation-delivery.v1","repository":p["GITHUB_REPOSITORY"],
          "head":p["GITHUB_SHA"],"run_id":p["GITHUB_RUN_ID"],"attempt":p["GITHUB_RUN_ATTEMPT"],
          "bridge":{"partition":-1,"producer_job":"prefix","artifact_id":"100","artifact_digest":"a"*64,
                    "artifact_name":R.bridge_name(p),
                    "custody":{"artifact_id":"99","artifact_digest":"c"*64,"artifact_name":R.custody_name(p)}},
          "parts":[{"partition":i,"producer_job":S.job(i),"artifact_id":str(101+i),
                    "artifact_digest":"b"*64,"artifact_name":R.fresh_name(p,i)}
                   for i in S.predecessors(index) if i>=3]}

    def suffix(self,mutate=None):
        old=self.restore()
        products=self.root/"fresh";shutil.copytree(self.f["root"]/"fresh",products)
        if mutate is not None:mutate(products)
        return R.restore_suffix(products,self.root/"destination",self.f["cfg"],self.f["held"],
          self.f["current"],self.f["selection"],4,self.f["runtime"],self.f["provider"],
          self.root/"evidence",self.delivery(),S.module_pins(self.f["observed"]["files"]),old,self.f["bridge"])

    def test_01_actual_source_transport_has_exact_619_and_6906(self):
        selected,automatic,proof=self.boundary()
        self.assertEqual(len(proof["reused_modules"]),619)
        self.assertEqual(sum(len(selected["parts"][i]["targets"]) for i in range(3,36)),6906)
        self.assertEqual([p["targets"] for p in selected["parts"]],[p["targets"] for p in self.f["held"]["original-plan.json"]["parts"]])
        self.assertFalse(selected["continuation"]["automatic_membership_selected"])
        self.assertEqual(selected["continuation"]["current_automatic_plan"],C.pin(C.encoded(automatic)))
        self.assertEqual(selected["continuation"]["fresh_official_replays_required"],7525)

    def test_02_changed_prefix_source_refused(self):
        value=copy.deepcopy(self.f["observed"]);module=self.f["boundary"]["reused_modules"][0]
        value["files"]["lean/"+module.replace(".","/")+".lean"]["identity"]=C.pin(b"changed")
        with self.assertRaises(ValueError):self.boundary(value)

    def test_03_unrelated_outside_source_change_refused(self):
        value=copy.deepcopy(self.f["observed"]);value["files"]["tools/verify.py"]["identity"]=C.pin(b"changed")
        with self.assertRaises(ValueError):self.boundary(value)

    def test_04_old_cores_relabelled_as_repaired_refused(self):
        value=copy.deepcopy(self.f["observed"]);c=self.f["cfg"]["changed_source"]
        value["files"][c["path"]]["identity"]=c["before"]
        with self.assertRaises(ValueError):self.boundary(value)

    def test_05_import_change_refused(self):
        value=copy.deepcopy(self.f["observed"]);n=next(iter(value["graph"]));value["graph"][n]=["P196.Unselected"]
        with self.assertRaises(ValueError):self.boundary(value)

    def test_06_registry_change_refused(self):
        value=copy.deepcopy(self.f["observed"]);value["registry_sha256"]="0"*64
        with self.assertRaises(ValueError):self.boundary(value)

    def test_07_unselected_weight_change_refused(self):
        value=copy.deepcopy(self.f["observed"]);n=self.f["boundary"]["reused_modules"][0];value["weights"][n]+=1
        with self.assertRaises(ValueError):self.boundary(value)

    def test_08_public_header_change_not_the_selected_pair_refused(self):
        held=copy.deepcopy(self.f["held"]);held["Cores-pair.json"]["after"]["body"]+="\naxiom fabricated : False\n"
        with self.assertRaises(ValueError):self.boundary(held=held)

    def test_09_boolean_module_count_refused(self):
        cfg=copy.deepcopy(self.f["cfg"]);cfg["exact_domain"]["modules"]=True
        with self.assertRaises(ValueError):self.boundary(cfg=cfg)

    def test_10_original_membership_replacement_refused(self):
        held=copy.deepcopy(self.f["held"]);held["original-plan.json"]["parts"][0]["targets"]=[]
        with self.assertRaises(ValueError):self.boundary(held=held)

    def test_11_full_current_input_omission_refused(self):
        value=copy.deepcopy(self.f["observed"]);value["files"].pop(next(iter(value["files"])))
        with self.assertRaises(ValueError):self.boundary(value)

    def test_12_actual_cores_change_is_outside_closed_prefix(self):
        n=self.f["cfg"]["changed_source"]["path"][5:-5].replace("/",".")
        self.assertNotIn(n,self.f["boundary"]["reused_modules"])
        self.assertEqual(self.f["selection"]["module_owners"][n],3)
        self.assertTrue(all(set(self.f["observed"]["graph"][m])<=set(self.f["boundary"]["reused_modules"])
                            for m in self.f["boundary"]["reused_modules"]))

    def test_13_literal_old_restore_moves_real_619_objects(self):
        result=self.restore()
        self.assertEqual(len(result["modules"]),619)
        self.assertEqual(P.census(self.root/"destination",set(result["modules"]),self.f["cfg"]["artifact_limits"]),result["files"])
        self.assertEqual(result["inherited_replay_keys"],0)
        self.assertFalse(result["kernel_replay_acceptance"])

    def test_14_original_source_cannot_be_relabelled_current(self):
        held=copy.deepcopy(self.f["held"]);held["original-inputs.json"]["source"]=self.f["current"]
        with self.assertRaises(ValueError):self.restore(held=held)

    def test_15_original_provider_cannot_be_relabelled_current(self):
        cfg=copy.deepcopy(self.f["cfg"]);cfg["original"]["provider"]["GITHUB_SHA"]=self.f["provider"]["GITHUB_SHA"]
        with self.assertRaises(ValueError):self.restore(cfg=cfg)

    def test_16_original_compilation_source_mismatch_refused(self):
        products=self.products()
        self.edit_manifest(products,0,lambda v:v["compiled_calls"][0]["metadata"].update(compilation_source_after=C.pin(b"changed")))
        with self.assertRaises(ValueError):self.restore(products)

    def test_17_changed_official_runtime_refused(self):
        runtime=copy.deepcopy(self.f["runtime"]);runtime["official_libraries"]=C.pin(b"different library inventory")
        with self.assertRaises(ValueError):self.restore(runtime=runtime)

    def test_18_failed_partial_schema_refused(self):
        products=self.products()
        self.edit_manifest(products,0,lambda v:v.update(schema="p196.public-full.unaccepted-shared-partial.v1",
                                                        status="PARTIAL_DATA_ONLY_NO_NATIVE_ACCEPTANCE"))
        with self.assertRaises(ValueError):self.restore(products)

    def test_19_product_trace_corruption_refused(self):
        products=self.products();path=next(products.rglob("*.trace"));path.write_bytes(b"changed trace")
        with self.assertRaises(ValueError):self.restore(products)

    def test_20_missing_original_object_refused(self):
        products=self.products();next(products.rglob("*.olean")).unlink()
        with self.assertRaises(ValueError):self.restore(products)

    def test_21_existing_destination_refused(self):
        products=self.products();(self.root/"destination").mkdir()
        with self.assertRaises(ValueError):self.restore(products)

    def test_22_original_ledger_payload_refused(self):
        products=self.products();directory=next(products.iterdir())/"payload"
        (directory/"kernel-replay-ok.json").write_bytes(b"{}")
        with self.assertRaises(ValueError):self.restore(products)

    def test_23_original_predecessor_pin_mismatch_refused(self):
        products=self.products()
        self.edit_manifest(products,1,lambda v:v["predecessor_manifests"].update({"0":C.pin(b"substituted")}))
        with self.assertRaises(ValueError):self.restore(products)

    def test_24_original_prerequisite_bytes_mismatch_refused(self):
        products=self.products()
        self.edit_manifest(products,1,lambda v:v.update(prerequisite_inventory=C.pin(b"substituted inventory")))
        with self.assertRaises(ValueError):self.restore(products)

    def test_25_real_original_diagnostic_manifest_and_stream_join(self):
        custody,manifests,checks=self.original_check()
        self.assertEqual(set(manifests),{0,1,2})
        self.assertEqual(sum(r["compiled_modules"] for r in checks),619)
        self.assertTrue(all(r["old_replay_credit"]==0 for r in checks))
        self.assertEqual(sum(custody["original_ZIP_requests"].values()),6)

    def test_26_corrupt_complete_original_stdout_refused(self):
        proof=self.proof();path=next((proof/"diagnostics").rglob("stdout.log"));path.write_bytes(b"changed")
        with self.assertRaises(ValueError):self.original_check(proof)

    def test_27_complete_product_zip_crc_and_inverse(self):
        a=next(a for a in self.f["cfg"]["original"]["artifacts"] if a["kind"]=="product")
        archive=self.f["root"]/"archives"/(str(a["id"])+".zip");target=self.root/"decoded"
        with zipfile.ZipFile(archive,"a") as z:z.writestr("payload/",b"")
        a=copy.deepcopy(a);a.update({k:v for k,v in C.file_pin(archive).items() if k in ("bytes","sha256")})
        value=X.extract_archive(archive,target,"product",set(self.f["held"]["original-plan.json"]["parts"][a["partition"]]["targets"]),self.f["cfg"]["artifact_limits"])
        self.assertTrue(value["all_member_CRCs_read"])
        self.assertEqual(R.validate_archive_inventory(value,target,a),
                         R.tree_inventory(self.f["root"]/"products"/a["name"],self.f["cfg"]["artifact_limits"]))

    def test_28_zip_traversal_refused_before_write(self):
        archive=self.root/"bad.zip"
        with zipfile.ZipFile(archive,"w") as z:z.writestr("../outside",b"bad")
        with self.assertRaises(ValueError):X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])
        self.assertFalse((self.root/"outside").exists())

    def test_29_duplicate_zip_member_refused(self):
        archive=self.root/"bad.zip"
        with zipfile.ZipFile(archive,"w") as z:
            z.writestr("public-shared-delivery.json",b"{}")
            z.writestr("public-shared-delivery.json",b"{}")
        with self.assertRaises(ValueError):X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])

    def test_30_zip_symlink_refused(self):
        archive=self.root/"bad.zip";info=zipfile.ZipInfo("public-shared-delivery.json")
        info.external_attr=(stat.S_IFLNK|0o777)<<16
        with zipfile.ZipFile(archive,"w") as z:z.writestr(info,b"/outside")
        with self.assertRaises(ValueError):X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])

    def test_31_zip_crc_corruption_refused(self):
        archive=self.root/"bad.zip"
        with zipfile.ZipFile(archive,"w",zipfile.ZIP_STORED) as z:z.writestr("public-shared-delivery.json",b"fixture")
        with zipfile.ZipFile(archive) as z:info=z.getinfo("public-shared-delivery.json");offset=info.header_offset+30+len(info.filename.encode())+len(info.extra)
        body=bytearray(archive.read_bytes());body[offset]^=1;archive.write_bytes(body)
        with self.assertRaises(zipfile.BadZipFile):X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])
        for defect in ("crc","local-name"):
            with self.subTest(directory_defect=defect):
                directory=self.root/(defect+".zip")
                with zipfile.ZipFile(directory,"w",zipfile.ZIP_STORED) as z:z.writestr("p196-public-evidence/",b"")
                body=bytearray(directory.read_bytes());central=body.index(b"PK\x01\x02")
                if defect=="crc":
                    body[14:18]=(1).to_bytes(4,"little");body[central+16:central+20]=(1).to_bytes(4,"little")
                else:body[30]^=1
                directory.write_bytes(body)
                with self.assertRaises(zipfile.BadZipFile):
                    X.extract_archive(directory,self.root/("out-"+defect),"diagnostic",set(),self.f["cfg"]["artifact_limits"])

    def test_32_product_unknown_module_refused(self):
        archive=self.root/"bad.zip"
        with zipfile.ZipFile(archive,"w") as z:z.writestr("payload/lib/lean/P196/Unselected.olean",b"bad")
        with self.assertRaises(ValueError):X.extract_archive(archive,self.root/"out","product",set(),self.f["cfg"]["artifact_limits"])

    def test_33_unexpected_diagnostic_upload_prefix_refused(self):
        archive=self.root/"bad.zip"
        with zipfile.ZipFile(archive,"w") as z:z.writestr("execution/inputs-before.json",b"{}")
        with self.assertRaises(ValueError):X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])

    def test_34_native_metadata_complete_positive_domain(self):
        cfg=self.f["cfg"]
        X.run_metadata(native_run(cfg),cfg)
        for job in cfg["original"]["jobs"]:X.job_metadata(native_job(job,cfg),job,cfg)
        for a in cfg["original"]["artifacts"]:X.artifact_metadata(native_artifact(a,cfg),a,cfg)

    def test_35_native_artifact_identity_refusals(self):
        cfg=self.f["cfg"];a=cfg["original"]["artifacts"][0]
        for key,bad in (("expired",True),("size_in_bytes",True),("digest","sha256:"+"0"*64),("name","unselected")):
            with self.subTest(key=key):
                value=native_artifact(a,cfg);value[key]=bad
                with self.assertRaises(ValueError):X.artifact_metadata(value,a,cfg)

    def test_36_simplified_job_wrapper_is_not_native_provider(self):
        cfg=self.f["cfg"];want=cfg["original"]["jobs"][0]
        for field in ("run_attempt","head_sha"):
            value=native_job(want,cfg);value.pop(field)
            with self.assertRaises(ValueError):X.job_metadata(value,want,cfg)

    def test_37_failed_or_unuploaded_original_job_refused(self):
        cfg=self.f["cfg"];want=cfg["original"]["jobs"][0]
        for i in (0,1,2):
            value=native_job(want,cfg);value["steps"][i]["conclusion"]="failure"
            with self.assertRaises(ValueError):X.job_metadata(value,want,cfg)

    def test_38_other_run_attempt_and_fork_refused(self):
        cfg=self.f["cfg"]
        for key,bad in (("run_attempt",2),("head_sha","f"*40),("event","pull_request")):
            value=native_run(cfg);value[key]=bad
            with self.assertRaises(ValueError):X.run_metadata(value,cfg)
        value=native_run(cfg);value["head_repository"]["id"]=1
        with self.assertRaises(ValueError):X.run_metadata(value,cfg)

    def test_39_same_current_delivery_exact_domain(self):
        value=self.delivery()
        self.assertEqual(R.current_delivery(value,self.f["selection"],4,self.f["provider"]),value)
        self.assertEqual(value["bridge"]["partition"],-1)
        self.assertEqual([r["partition"] for r in value["parts"]],[3])

    def test_40_cross_run_duplicate_and_original_relabel_delivery_refused(self):
        for change in ("run","duplicate","original"):
            value=self.delivery()
            if change=="run":value["run_id"]="9"
            elif change=="duplicate":value["parts"][0]["artifact_id"]=value["bridge"]["artifact_id"]
            else:value["parts"][0]["artifact_name"]=S.artifact_name(self.f["cfg"]["original"]["provider"],0)
            with self.assertRaises(ValueError):R.current_delivery(value,self.f["selection"],4,self.f["provider"])

    def test_41_literal_fresh_emission_has_truthful_separate_envelope(self):
        directory=next((self.f["root"]/"fresh").iterdir())
        raw,literal=B.regular_json(directory/"current-batch.json")
        envelope=B.regular_json(directory/"manifest.json")[1]
        self.assertEqual(envelope["literal_current_batch"],C.pin(raw))
        self.assertEqual(literal["schema"],"p196.public-full.same-run-shared-products.v1")
        self.assertEqual(literal["source"],self.f["current"])
        self.assertNotEqual(literal["provider"]["GITHUB_SHA"],self.f["cfg"]["original"]["provider"]["GITHUB_SHA"])
        self.assertFalse(envelope["kernel_replay_acceptance"])

    def test_42_real_fresh_suffix_restoration_preserves_original_bytes(self):
        result=self.suffix()
        self.assertEqual(result["original_compilation_modules"],619)
        self.assertEqual(set(result["modules"]),set(self.f["prefix"]["modules"])|set(self.f["selection"]["parts"][3]["targets"]))
        self.assertEqual(result["files"],P.census(self.root/"destination",set(result["modules"]),self.f["cfg"]["artifact_limits"]))
        self.assertEqual(result["inherited_replay_keys"],0)

    def test_43_suffix_bridge_substitution_refused(self):
        def mutate(root):
            path=next(root.iterdir())/"manifest.json";v=B.regular_json(path)[1]
            v["original_prefix_bridge"]=C.pin(b"other bridge");C.atomic(path,v)
        with self.assertRaises(ValueError):self.suffix(mutate)

    def test_44_suffix_compiler_call_loss_refused(self):
        def mutate(root):
            directory=next(root.iterdir());path=directory/"current-batch.json";v=B.regular_json(path)[1]
            v["compiled_calls"].pop();C.atomic(path,v)
            e=B.regular_json(directory/"manifest.json")[1];e["literal_current_batch"]=C.file_pin(path);C.atomic(directory/"manifest.json",e)
        with self.assertRaises(ValueError):self.suffix(mutate)

    def test_45_suffix_payload_change_refused(self):
        def mutate(root):next(root.rglob("*.olean")).write_bytes(b"changed")
        with self.assertRaises(ValueError):self.suffix(mutate)

    def test_46_suffix_predecessor_source_relabel_refused(self):
        def mutate(root):
            directory=next(root.iterdir());path=directory/"current-batch.json";v=B.regular_json(path)[1]
            v["source"]=self.f["held"]["original-inputs.json"]["source"];C.atomic(path,v)
            e=B.regular_json(directory/"manifest.json")[1];e["literal_current_batch"]=C.file_pin(path);C.atomic(directory/"manifest.json",e)
        with self.assertRaises(ValueError):self.suffix(mutate)

    def test_47_prefix_bridge_complete_real_file_roundtrip(self):
        products=self.products();proof=self.proof()
        self.original_check(proof,products)
        keep=self.root/"original-manifests";keep.mkdir()
        for i in (0,1,2):json_write(keep/("%02d.json"%i),self.f["manifests"][i])
        old=self.restore(products)
        destination=self.root/"bridge"
        provider={**self.f["provider"],"GITHUB_JOB":"prefix"}
        cert=R.publish_bridge(self.root/"destination",destination,self.f["cfg"],self.f["held"],self.f["current"],
          self.f["selection"],self.f["runtime"],provider,self.f["boundary"],proof,old)
        evidence=self.root/"second-evidence";evidence.mkdir()
        restored,pin=R.restore_bridge(destination,self.root/"second-build",self.f["cfg"],self.f["held"],
          self.f["current"],self.f["selection"],self.f["runtime"],self.f["provider"],self.f["boundary"],
          evidence,X,self.f["rootpin"])
        self.assertEqual(pin,C.pin(C.encoded(cert)))
        self.assertEqual(restored["files"],old["files"])
        self.assertEqual(cert["current_fresh_compilation_credit"],0)
        self.assertIsNone(cert["Root_native_acceptance"])

    def test_48_native_diagnostic_census_omission_refused(self):
        proof=self.proof();path=proof/"diagnostics/00/p196-public-runtime/diagnostic-census.json"
        value=B.regular_json(path)[1];value["files"].pop(next(iter(value["files"])));C.atomic(path,value)
        with self.assertRaises(ValueError):self.original_check(proof)

    def test_49_unrequested_original_retry_is_refused_before_network(self):
        root=self.root/"custody"
        acquisition=X.Acquisition(root,self.f["cfg"],self.f["rootpin"],"synthetic-not-a-token")
        want=self.f["cfg"]["original"]["artifacts"][0]
        acquisition.state["original_ZIP_requests"][str(want["id"])]=1
        with self.assertRaisesRegex(ValueError,"Never retry"):acquisition.archive(want)
        self.assertEqual(list((root/"archives").iterdir()),[])

    def test_50_token_scope_and_signed_host_refusals_do_not_request(self):
        acquisition=X.Acquisition(self.root/"custody",self.f["cfg"],self.f["rootpin"],"synthetic-not-a-token")
        for url,auth in (("https://example.com/private",True),("http://api.github.com/repos/taco-jpg/p196-algorithm",True),
                         ("https://api.github.com/repos/other/repo/actions",True),
                         ("https://example.com/signed?secret=synthetic",False)):
            with self.assertRaises(ValueError):acquisition.open(url,auth)

    def test_51_no_compilation_to_replay_promotion(self):
        products=self.products()
        self.edit_manifest(products,0,lambda v:v.update(kernel_replay_acceptance=True,inherited_replay_keys=619))
        with self.assertRaises(ValueError):self.restore(products)

    def test_52_all_product_and_per_process_limits_remain_literal(self):
        cfg=self.f["cfg"];old=B.regular_json(B.OLD/"public_input.json")[1]
        self.assertEqual(cfg["artifact_limits"],{k:old["public_handoff"][k] for k in ("max_files","max_file_bytes","max_total_bytes","partitions")})
        self.assertEqual(C.FIXED_FLAGS,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"])
        self.assertEqual(C.LIMITS["address_space"],8589934592)
        self.assertEqual(C.LIMITS["job_wall"],20880)
        self.assertEqual(C.LIMITS["cpu"],1200)
        self.assertEqual(C.LIMITS["wall"],1200)
        self.assertEqual(C.LIMITS["verifier_wall"],18480)
        self.assertEqual(B.OLD_PINS["public_schedule.py"]["git_blob"],"6a19215153583de096230e270489ca82c6d2795b")

    def test_53_real_zip_nul_original_name_refused_before_truncation(self):
        archive=self.root/"nul.zip";name="public-shared-delivery.jsonXsuffix"
        with zipfile.ZipFile(archive,"w",zipfile.ZIP_STORED) as z:z.writestr(name,b"fixture")
        body=archive.read_bytes();encoded=name.encode("ascii");replacement=encoded.replace(b"X",b"\0")
        self.assertEqual(body.count(encoded),2)
        archive.write_bytes(body.replace(encoded,replacement))
        with zipfile.ZipFile(archive) as z:
            info=z.infolist()[0];self.assertIn("\0",info.orig_filename)
            self.assertEqual(info.filename,"public-shared-delivery.json")
        with self.assertRaisesRegex(ValueError,"untruncated"):
            X.extract_archive(archive,self.root/"out","diagnostic",set(),self.f["cfg"]["artifact_limits"])
        self.assertFalse((self.root/"out/public-shared-delivery.json").exists())

    def authority_fixture(self):
        # This is pure validation data, never written as Root-INPUT or passed to a native Runtime.
        controls=B.regular_json(B.PACKAGE/"controls.json")[1]
        native=B.local_module("resume_native.py",controls["files"]["resume_native.py"])
        cfg=self.f["cfg"];config_pin=C.pin(C.encoded(cfg));manifest_pin=C.pin(C.encoded(controls))
        value={"schema":"p196.public-native.resume619-root-input.v1",
          "selection_status":"ROOT_SELECTED_SIX_ORIGINAL_ARCHIVES_AND_CURRENT_NATIVE_CONTINUATION",
          "repository":cfg["repository"],"branch":cfg["branch"],"current_snapshot":cfg["current"],
          "configuration":config_pin,"controls_manifest":manifest_pin,
          "original_run":{k:cfg["original"][k] for k in ("run","attempt","head")},
          "original_jobs":cfg["original"]["jobs"],"original_artifacts":cfg["original"]["artifacts"],
          "original_request_counts_before":{str(a["id"]):0 for a in cfg["original"]["artifacts"]},
          "original_LOG_requests_authorized":0,"original_ZIP_requests_per_artifact_authorized":1,
          "fresh_suffix_compilations":6906,"fresh_same_object_replays":7525,"literal_audits":5,
          "expected_ci_parents":["a"*40],"expected_workflow":native.WORKFLOW,"expected_run_number":1,"expected_attempt":1,
          "source_actual":cfg["current_actual"],"root_review":C.pin(b"SYNTHETIC UNIT REVIEW; NO AUTHORITY"),
          "native_acceptance":None,"remote_ref_writes":False}
        return native,cfg,config_pin,manifest_pin,value

    def test_54_authority_schema_requires_exact_six_requests_and_all_replays(self):
        native,cfg,cp,mp,value=self.authority_fixture()
        self.assertEqual(native.root_authority(value,cfg,cp,mp),value)
        for key,bad in (("fresh_same_object_replays",6906),("fresh_suffix_compilations",7525),
                        ("original_LOG_requests_authorized",1),("original_ZIP_requests_per_artifact_authorized",2),
                        ("native_acceptance",True),("remote_ref_writes",True)):
            changed=copy.deepcopy(value);changed[key]=bad
            with self.assertRaises(ValueError):native.root_authority(changed,cfg,cp,mp)

    def test_55_authority_missing_extra_boolean_or_already_requested_refused(self):
        native,cfg,cp,mp,value=self.authority_fixture()
        variants=[]
        v=copy.deepcopy(value);v.pop("root_review");variants.append(v)
        v=copy.deepcopy(value);v["extra_grant"]=True;variants.append(v)
        v=copy.deepcopy(value);v["expected_attempt"]=True;variants.append(v)
        v=copy.deepcopy(value);v["original_request_counts_before"][next(iter(v["original_request_counts_before"]))]=1;variants.append(v)
        v=copy.deepcopy(value);v["original_artifacts"].append(copy.deepcopy(v["original_artifacts"][0]));variants.append(v)
        for changed in variants:
            with self.assertRaises(ValueError):native.root_authority(changed,cfg,cp,mp)

    def test_56_authority_exact_source_and_external_control_pins_required(self):
        native,cfg,cp,mp,value=self.authority_fixture()
        for key in ("configuration","controls_manifest","source_actual"):
            changed=copy.deepcopy(value);changed[key]["sha256"]="0"*64
            with self.assertRaises(ValueError):native.root_authority(changed,cfg,cp,mp)
        changed=copy.deepcopy(value);changed["expected_ci_parents"]=["b"*40,"c"*40]
        with self.assertRaises(ValueError):native.root_authority(changed,cfg,cp,mp)

def main():
    import sys
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    out=Path(args.out).resolve();C.need(not out.exists() and not out.is_symlink(),"Fresh owned case report")
    before={n:C.file_pin(B.OLD/n) for n in B.OLD_PINS}
    source_names=("resume_bootstrap.py","resume_core.py","resume_transport.py","resume_native.py","resume_delivery.py",
                  "test_resume.py","configuration.json","original-inputs.json","original-graph.json","original-plan.json",
                  "Cores-pair.json","original-providers.json","controls.json")
    current={n:C.file_pin(B.PACKAGE/n,16777216) for n in source_names}
    C.enable_reaping();suite=unittest.defaultTestLoader.loadTestsFromTestCase(ContinuationTests)
    methods=[name for name in dir(ContinuationTests) if name.startswith("test_")]
    C.need(len(methods)==56 and suite.countTestCases()==56,"Exactly 56 real-file and refusal methods")
    result=unittest.TextTestRunner(stream=sys.stderr,verbosity=2).run(suite)
    cleanup=C.cleanup_owned()
    unchanged=before=={n:C.file_pin(B.OLD/n) for n in B.OLD_PINS} and current=={n:C.file_pin(B.PACKAGE/n,16777216) for n in source_names}
    good=result.wasSuccessful() and not result.skipped and result.testsRun==56 and unchanged and cleanup=={"killed":[],"remaining":{}}
    report={"schema":"p196.public-native.continuation-cases.v1","status":"PASSED" if good else "FAILED",
      "ran":result.testsRun,"expected":56,"methods":methods,"failures":[str(x[0]) for x in result.failures],
      "errors":[str(x[0]) for x in result.errors],"skipped":[str(x[0]) for x in result.skipped],
      "unchanged_inputs":unchanged,"cleanup":cleanup,"original_endpoint_requests":0,
      "native_execution":False,"Root_authority":None}
    C.atomic(out,report,initial=True);print(json.dumps({"report":C.file_pin(out),"status":report["status"],"ran":result.testsRun},sort_keys=True))
    return 0 if good else 1

if __name__=="__main__":raise SystemExit(main())
