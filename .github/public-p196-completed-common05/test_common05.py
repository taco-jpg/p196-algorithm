#!/usr/bin/env python3
"""Owned source, file, ZIP and refusal cases; no endpoints or native execution."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

BOOTSTRAP_PIN={"bytes":3323,"sha256":"45a51e8140160aa37349b138c10e779b67e52c60837c70a6854ca75f9e7d3f43","git_blob":"7f62b786ba5b6785d858884d1c15b1ef4febee42"}
def bootstrap():
    path=Path(__file__).with_name("common05_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-prefix bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R2,X2=B.C,B.P,B.S,B.R2,B.X2

import argparse
import io
import stat
import struct
import sys
import tempfile
import unittest
import zipfile
from unittest import mock

NATIVE_PIN={"bytes":28203,"sha256":"4be59e6349a080c95230f7c939c45b4bf184858aa16a98ee824fbd865d776e32","git_blob":"b2e37bd0a41d52e438a789acbde1f9ea9980421f"}
CORE_PIN={"bytes":36166,"sha256":"b069f087874fed24aa954d20d1e0bc499098c214339a9f986db95ac094dc9c1e","git_blob":"acdf207c6c23aed4d482204a3058c8534b41489d"}
TRANSPORT_PIN={"bytes":25118,"sha256":"ce924e17d8353c635f722fedbd3f3aed3e5ce9264418ac848fc05183006fd837","git_blob":"0c4748ddf43994dc860003395a42bf6da85945e3"}
DELIVERY_PIN={"bytes":4470,"sha256":"b96ed7dd01c3cc4f216fbde9c0bfe75ce497012fd7eb919552329c8ba991bab5","git_blob":"0be3f4c958ba15901441bc18c89526dc2ac68cb4"}
N=B.local_module("common05_native.py",NATIVE_PIN)
R=B.local_module("common05_core.py",CORE_PIN)
X=B.local_module("common05_transport.py",TRANSPORT_PIN)
Delivery=B.local_module("common05_delivery.py",DELIVERY_PIN)
R6=R.R6;R2=R6.R2;X2=X.X2
OldCases=B.N.B.local_module("test_nexttrim.py",B.PREVIOUS_MANIFEST["files"]["test_nexttrim.py"])

def observed_source(cfg,held):
    value=OldCases.observed_source(held["run6_configuration"],held["run6_held"])
    files=copy.deepcopy(value["files"])
    for row in held["source_edits"]["files"]:
        files[row["path"]]={"mode":"100644","identity":row["after"]["identity"]}
    return R.rederive_source(value,files,cfg["toolchain"])

def synthetic_authority(cfg):
    cp=C.file_pin(B.PACKAGE/"configuration.json");mp=C.file_pin(B.PACKAGE/"controls.json")
    root={"schema":"p196.public-native.completed-run6-current7526-root-input.v1",
      "selection_status":"ROOT_SELECTED_FOUR_RUN6_ARCHIVES_AND_CURRENT_NATIVE_CONTINUATION",
      "repository":cfg["repository"],"branch":cfg["branch"],"current_snapshot":cfg["current"],
      "configuration":cp,"controls_manifest":mp,
      "run6_run":{k:cfg["original"][k] for k in ("run","attempt","head")},
      "run6_jobs":cfg["original"]["jobs"],"run6_artifacts":cfg["original"]["artifacts"],
      "run6_request_counts_before":{str(x["id"]):0 for x in cfg["original"]["artifacts"]},
      "closed_older_request_counts":{str(i):1 for i in R.CLOSED_ORIGINAL_IDS},
      "original_LOG_requests_authorized":0,"run6_ZIP_requests_per_artifact_authorized":1,
      "validated_prior_compilation_modules":1239,"fresh_suffix_compilations":6287,
      "fresh_same_object_replays":7526,"literal_audits":5,
      "expected_ci_parents":["1"*40],"expected_workflow":N.WORKFLOW,
      "expected_run_number":7,"expected_attempt":1,
      "source_actual":cfg["current_actual"],"source_repair_actual":cfg["source_repair_actual"],
      "root_review":C.pin(b"UNIT FIXTURE ONLY; NO ROOT GRANT"),
      "native_acceptance":None,"remote_ref_writes":False,"early_source_precheck":cfg["early_precheck"],
      "previous_failed_run6":cfg["prior_run6"],"run6_Root_input":B.ROOT_PIN}
    return cp,mp,root

def delivery_for(provider,index):
    required=[i for i in S.predecessors(index) if i>=6]
    def outputs(i):
        return {"artifact_id":str(900000+i),"artifact_digest":str((i%8)+1)*64}
    needs={"prefix":{"result":"success","outputs":{**outputs(0),"custody_artifact_id":"900099",
       "custody_artifact_digest":"f"*64}}}
    for i in required:needs[S.job(i)]={"result":"success","outputs":outputs(i)}
    return Delivery.make(needs,index,provider),needs

def write_zip(path,rows):
    with zipfile.ZipFile(path,"w",compression=zipfile.ZIP_DEFLATED) as archive:
        for name,body in rows:archive.writestr(name,body)
    return path

def good_phase(argv):
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"argv":argv}

def suffix_fixture(root):
    root=Path(root);build=root/"build";build.mkdir()
    prior_names=["P196.Unit.P%04d"%i for i in range(1239)]
    own="P196.Unit.Fresh"
    splits=[prior_names[:206],prior_names[206:412],prior_names[412:619],prior_names[619:826],prior_names[826:1033],prior_names[1033:]]
    parts=[{"index":i,"job":S.job(i),"predecessors":S.predecessors(i),
            "targets":splits[i] if i<6 else [own] if i==6 else []} for i in range(36)]
    selection={"schema":"p196.public-full.closed-prefix-schedule.v1","common_batches":32,
               "module_count":1240,"parts":parts,
               "module_owners":{n:i for i,r in enumerate(parts) for n in r["targets"]}}
    caps={"max_file_bytes":2147483648,"max_files":65536,"max_total_bytes":68719476736,"partitions":36}
    for name in [*prior_names,own]:
        for suffix in (".olean",".trace"):
            path=build/("lib/lean/"+name.replace(".","/")+suffix)
            path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes((name+suffix).encode())
    prefix_files=P.census(build,set(prior_names)|{own},caps)
    prefix_files={n:r for n,r in prefix_files.items() if P.output_module(n,set(prior_names)|{own})!=own}
    original={"manifests":{str(i):C.pin(("original-%s"%i).encode()) for i in range(6)},
              "files":prefix_files,"modules":prior_names}
    provider={**R.RUN6_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
    source={"snapshot":{"commit":"b"*40},"input_inventory":C.pin(b"synthetic inputs"),
            "module_count":1240,"source_tree_sha256":"c"*64}
    runtime={"compiler_native":C.pin(b"synthetic official compiler")}
    context={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
             "lean":{"native_identity":runtime["compiler_native"]},"compilation_domain":S.domain(selection,6,source)}
    pins={own:C.pin(b"synthetic source")}
    call={**good_phase(["synthetic compiler"]),"metadata":{"compilation_module":own,"kind":"lean",
         "context":C.pin(C.encoded(context)),"native":runtime["compiler_native"],
         "compilation_source_before":pins[own],"compilation_source_after":pins[own],
         "per_module_wall_seconds":1200,"per_module_address_space":8589934592}}
    cfg={"artifact_limits":caps};bridge=C.pin(b"synthetic current1033 certificate")
    products=root/"products";products.mkdir()
    destination=products/R.fresh_name(provider,6)
    envelope,batch=R.emit_fresh(build,destination,cfg,selection,6,source,runtime,
             {**provider,"GITHUB_JOB":"common06"},good_phase(S.command(selection,6)),original,[call],context,pins,bridge)
    restored=root/"restored";restored.mkdir()
    for name,row in prefix_files.items():R2.copy_file(build/name,restored/name,row["identity"],caps["max_file_bytes"])
    evidence=root/"evidence";evidence.mkdir()
    delivered,_=delivery_for(provider,7)
    return {"root":root,"build":build,"products":products,"destination":destination,"restored":restored,
            "evidence":evidence,"cfg":cfg,"selection":selection,"source":source,"runtime":runtime,
            "provider":provider,"pins":pins,"original":original,"bridge":bridge,"delivered":delivered,
            "envelope":envelope,"batch":batch,"own":own,"prior":{"selection":selection}}

def restore_fixture(f):
    return R.restore_suffix(f["products"],f["restored"],f["cfg"],{},f["source"],f["selection"],7,
         f["runtime"],f["provider"],f["evidence"],f["delivered"],f["pins"],f["original"],f["bridge"],f["prior"])


def diagnostic_fixture(root,producer,cfg,held,prior):
    root=Path(root);evidence=root/"p196-public-evidence";evidence.mkdir(parents=True)
    (evidence/"calls").mkdir()
    def save(name,value):
        target=evidence/name;target.parent.mkdir(parents=True,exist_ok=True);C.atomic(target,value,initial=True);return C.file_pin(target)
    prefix_job=producer=="prefix";index=36 if prefix_job else 5
    names=sorted(set().union(*(set(S.part(prior["selection"],i)["targets"]) for i in (0,1,2,3,4))))
    prefix_manifest={"manifests":{str(i):C.pin(("synthetic original manifest "+str(i)).encode()) for i in (0,1,2,3,4)},
                     "files":{},"modules":names}
    nested=({"Root_input":B.ROOT_PIN,"synthetic_not_actual_custody":True},[])
    libraries={};libpin=C.pin(C.encoded(libraries));compiler=C.pin(b"synthetic official native bytes")
    runtime_key={"compiler_native":compiler,"official_libraries":libpin}
    context={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
             "native_call_source":B.A.B.OLD_PINS["public_native_call.py"],
             "audits":B.N.B.regular_json(B.A.B.OLD/"public_input.json")[1]["audits"],
             "compilation_domain":S.domain(prior["selection"],index,prior["source_key"]),"checker":None}
    for name in ("lean","audit"):
        native="/unit/official-compiler";bounded="/unit/bounded-"+name
        recipe=C.compiler_wrapper_bytes(native) if name=="lean" else C.wrapper_bytes(native)
        context[name]={"native_path":native,"native_identity":compiler,"bounded_path":bounded,"bounded_identity":C.pin(recipe)}
    runtime={"runtime_key":runtime_key,"official_libraries":libpin,"context_body":context,
             "context":C.pin(C.encoded(context)),"checker_native":None,"protected_cache":False,"native_acceptance":False}
    save("runtime-preparation.json",runtime);save("official-library-inventory.json",libraries)
    before={"source":prior["source_key"],"files":prior["source"]["files"]}
    save("inputs-before.json",before);save("inputs-after.json",{**before,"unchanged":True})
    save("compilation-partitions.json",prior["selection"])
    save("current-automatic-plan-unselected.json",prior["automatic"])
    save("complete-source-boundary.json",prior["boundary"])
    old_manifest=B.N.B.regular_json(B.A.B.OLD/"control_manifest.json")[1]
    save("controls-before.json",{"manifest":B.A.B.OLD_PINS["control_manifest.json"],"files":old_manifest["files"]})
    rules={"status":"passed","mode":"rules-only","errors":[],"source_modules_sha256":prior["source"]["modules_sha256"],
           "source_tree_sha256":prior["source_key"]["source_tree_sha256"],
           "phases":{k:{"status":"not-run"} for k in ("build","kernel_replay","axioms")}}
    rulespin=save("source-rules.json",rules)
    for name,count,schema in (("owned-cases.json",25,"p196.public-full.owned-fixtures.v1"),
            ("shared-owned-cases.json",40,"p196.public-full.shared-owned-fixtures.v1"),
            ("continuation-owned-cases.json",56,"p196.public-native.continuation-cases.v1"),
            ("current-domain-owned-cases.json",17,"p196.public-native.current7526-domain-cases.v1"),
            ("completed-prefix-owned-cases.json",40,"p196.public-native.completed-run2-cases.v1"),
            ("common04-owned-cases.json",40,"p196.public-native.completed-common04-cases.v1"),
            ("nexttrim-owned-cases.json",40,"p196.public-native.nexttrim-continuation-cases.v1")):
        save(name,{"schema":schema,"status":"PASSED","ran":count,"expected":count,"methods":["synthetic%03d"%i for i in range(count)],
                   "failures":[],"errors":[],"skipped":[],"expected_failures":[],"unexpected_successes":[],
                   "started":["synthetic%03d"%i for i in range(count)],"passed":["synthetic%03d"%i for i in range(count)],"unchanged_inputs":True,"cleanup":{"killed":[],"remaining":{}}})
    def receipt(name,argv,metadata=None):
        path=evidence/name;path.parent.mkdir(parents=True,exist_ok=True)
        streams={}
        for stream in ("stdout","stderr"):
            (path.parent/(stream+".log")).write_bytes(b"")
            streams[stream]={"path":stream+".log",**C.pin(b"")}
        value={**good_phase(argv),"streams":streams}
        if metadata is not None:value["metadata"]=metadata
        save(name,value);return value
    phase_name="wrapped-compiler-version" if prefix_job else "public-shared-compile"
    relative="phases/000-"+phase_name+"/receipt.json"
    phase=receipt(relative,["synthetic version"] if prefix_job else S.command(prior["selection"],5))
    calls=[];rows=[]
    for i,module in enumerate([] if prefix_job else S.part(prior["selection"],5)["targets"]):
        relative_call="calls/call-%05d/receipt.json"%i
        pin=S.module_pins(prior["source"]["files"])[module]
        metadata={"kind":"lean","compilation_module":module,"object_before":None,"object_after":None,"literal_source":None,
                  "native":compiler,"context":runtime["context"],"compilation_source_before":pin,"compilation_source_after":pin,
                  "per_module_wall_seconds":1200,"per_module_address_space":8589934592}
        value=receipt(relative_call,["synthetic compiler",module],metadata);calls.append(value)
        rows.append({"path":relative_call,"identity":C.file_pin(evidence/relative_call),"kind":"lean","returncode":0})
    save("native-call-index.json",{"calls":rows,"count":len(rows),"stream_bytes":0})
    save("calls.json",{"count":len(rows),"bytes":0,"reserved":0})
    save("public-object-prefix.json",{"manifests":prefix_manifest["manifests"],"files":{},
                  "modules":names,"kernel_replay_acceptance":False,"inherited_replay_keys":0})
    batch={"compile_command":phase,"native_context":context,"compiled_calls":calls}
    envelope={"literal_current_batch":C.pin(C.encoded(batch))}
    if prefix_job:
        save("run4-diagnostic-validation.json",{"jobs":nested[1],"Root_input":B.ROOT_PIN,
             "validated_prior_compilation_memberships":1033,"inherited_official_replays":0})
    else:
        save("completed-run4-admission.json",{"certificate":C.pin(C.encoded(prefix_manifest)),"diagnostics":nested[1],
             "prior_manifests":prefix_manifest["manifests"],"current_source":prior["source_key"],
             "fresh_replay_credit":0,"Root_native_acceptance":None})
        save("artifact-delivery.json",cfg["run6_common05_delivery"])
        C.atomic(root/"public-resumed-delivery.json",cfg["run6_common05_delivery"],initial=True)
    status="PASSED_VALIDATED_COMPLETED_RUN4_PREFIX_ONLY" if prefix_job else "PASSED_PUBLIC_SHARED_BATCH_ONLY"
    execution={"schema":"p196.public-full.completed-run4-execution.v1","status":status,
       "provider":{**cfg["original"]["provider"],"GITHUB_JOB":producer},"mode":"prefix" if prefix_job else "compile",
       "partition":None if prefix_job else 5,"kernel_replay_acceptance":False,"full_native_acceptance":False,
       "Root_acceptance":None,"final_repository_acceptance":False,"private_restore":False,
       "protected_cache_selected":False,"remote_ref_writes":False,"Serotine_ownership_granted":False,
       "final_cleanup":{"killed":[],"remaining":{}},"elapsed_seconds":1,
       "snapshot":held["run6_configuration"]["current"],"Root_input":B.ROOT_PIN,"continuation_controls":B.MANIFEST_PIN,
       "run4_scope":held["run6_configuration"]["original"],"validated_prior_compilation_prefix_selected":1033,
       "fresh_compilation_suffix_required":6493,"required_fresh_same_object_replays":7526,"required_literal_audits":5,
       "original_replay_credit":0,"exact_validated_prior_compilation_modules":1033,
       "fresh_compiled_modules":0 if prefix_job else 206,"source_rules":rulespin,
       "phases":[{"name":phase_name,"receipt":relative,"identity":C.file_pin(evidence/relative),"status":"PASSED"}]}
    if prefix_job:
        execution.update(current_prefix_certificate=C.pin(C.encoded(prefix_manifest)),run4_custody=C.pin(C.encoded(nested[0])))
    else:
        execution.update(public_artifact_manifest=C.pin(C.encoded(envelope)),literal_current_batch=C.pin(C.encoded(batch)),
                         duplicated_current_compilation=0,exact_reused_prerequisites=1033)
    ep=save("execution.json",execution)
    current=copy.deepcopy(cfg);current["execution_pins"][producer]=ep
    files={x.relative_to(evidence).as_posix():C.file_pin(x) for x in sorted(evidence.rglob("*")) if x.is_file()}
    census={"schema":"p196.public-full.complete-diagnostics.v1","native_scope":status,"Root_acceptance":None,
            "files":files,"file_count":len(files),"total_bytes":sum(x["bytes"] for x in files.values())}
    (root/"p196-public-runtime").mkdir()
    C.atomic(root/"p196-public-runtime/diagnostic-census.json",census,initial=True)
    return (root,producer,current,held,prior,prefix_manifest,envelope,batch,runtime_key,nested)

class CompletedCommon05Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg=B.regular_json(B.PACKAGE/"configuration.json")[1]
        cls.held=R.data(cls.cfg)
        cls.observed=observed_source(cls.cfg,cls.held)
        cls.selection,cls.automatic,cls.boundary,cls.prior=R.source_boundary(cls.cfg,cls.held,cls.observed)

    def test_01_actual_source_domain_1239_plus6287_and7526_required_replays(self):
        self.assertEqual((len(self.observed["files"]),len(self.observed["modules_sha256"])),(8230,7526))
        self.assertEqual(len(self.boundary["completed_modules"]),1239)
        self.assertEqual(len(self.boundary["source_changes"]),3)
        self.assertEqual(sum(len(x["targets"]) for x in self.selection["parts"][6:]),6287)
        self.assertEqual(self.selection["continuation"]["fresh_same_object_replays"],7526)
        self.assertEqual(self.selection["continuation"]["literal_audits"],5)
        self.assertFalse(self.boundary["native_acceptance"])

    def test_02_every_prefix_import_and_input_is_literal_and_all3_have_exact_fresh_owners(self):
        names=set(self.boundary["completed_modules"])
        for name in names:
            self.assertLess(self.prior["selection"]["module_owners"][name],6)
            self.assertLessEqual(set(self.observed["graph"][name]),names)
            path="lean/"+name.replace(".","/")+".lean"
            self.assertEqual(self.observed["files"][path],self.prior["source"]["files"][path])
        for row in self.boundary["source_changes"]:
            module=row["path"][5:-5].replace("/",".")
            self.assertEqual(self.prior["selection"]["module_owners"][module],R.REPAIR_OWNERS[module])
        self.assertEqual(sum(self.observed["files"][p]==r for p,r in self.prior["source"]["files"].items()),8227)

    def test_03_undeclared_prefix_byte_drift_refuses(self):
        value=copy.deepcopy(self.observed)
        path="lean/"+self.boundary["completed_modules"][0].replace(".","/")+".lean"
        value["files"][path]["identity"]=C.pin(b"wrong original source")
        value=R.rederive_source(value,value["files"],self.cfg["toolchain"])
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

    def test_04_missing_duplicate_or_unselected_repair_refuses(self):
        for change in ("missing","duplicate","extra"):
            held=copy.deepcopy(self.held)
            rows=held["source_edits"]["files"]
            if change=="missing":rows.pop()
            elif change=="duplicate":rows[-1]=copy.deepcopy(rows[0])
            else:rows.append(copy.deepcopy(rows[0]))
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_05_wrong_offsets_and_inverse_bodies_refuse(self):
        for key,value in (("offset",-1),("offset",True),("before","wrong before"),("after","wrong after")):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0]["spans"][0][key]=value
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_06_whole_before_after_identities_are_required(self):
        for side in ("before","after"):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0][side]["utf8"]+="\n"
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        for side in ("before","after"):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0][side]["identity"]["bytes"]=True
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_07_new_import_and_registry_drift_refuse(self):
        value=copy.deepcopy(self.observed);name=self.boundary["completed_modules"][0]
        value["graph"][name]=[*value["graph"][name],"P196.Unit.Unselected"]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)
        value=copy.deepcopy(self.observed);value["registry"]["projects"]["unselected"]={}
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

    def test_08_scope_types_and_old_source_relabel_refuse(self):
        for key,value in (("completed_modules",True),("completed_modules",1240),("fresh_suffix_modules",6286),
                          ("required_fresh_official_replays",1239)):
            cfg=copy.deepcopy(self.cfg);cfg["exact_domain"][key]=value
            with self.assertRaises(ValueError):R.source_boundary(cfg,self.held,self.observed)
        held=copy.deepcopy(self.held);held["run6_configuration"]["current"]["commit"]=self.cfg["current"]["commit"]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

    def test_09_exact_current_target_and_physical_repair_proof_refuse_drift(self):
        for key in ("current_snapshot","physical_proof"):
            held=copy.deepcopy(self.held);held["source_edits"][key]={}
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        value=copy.deepcopy(self.observed);value["files"]["lean/P196/Extra.lean"]={"mode":"100644","identity":C.pin(b"extra")}
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

    def test_10_all_frozen_memberships_and_literal_schedule_commands(self):
        self.assertEqual(self.selection["module_owners"],self.prior["selection"]["module_owners"])
        for i in range(36):
            self.assertEqual(S.part(self.selection,i)["targets"],S.part(self.prior["selection"],i)["targets"])
            self.assertEqual(S.command(self.selection,i),S.command(self.prior["selection"],i))
        self.assertFalse(self.selection["continuation"]["automatic_membership_selected"])
        self.assertEqual(self.selection["continuation"]["inherited_replay_credit"],0)
        for key in ("run6_selected_plan","run6_source_key"):
            cfg=copy.deepcopy(self.cfg);cfg[key]={}
            with self.assertRaises(ValueError):R.source_boundary(cfg,self.held,self.observed)

    def test_11_early_literal_view_compiles_one_module_without_credit(self):
        early=R2.early_selection(self.cfg,self.selection)
        self.assertEqual(len(early["parts"]),36)
        self.assertEqual(S.part(early,3)["targets"],[self.cfg["independent_source"]["module"]])
        self.assertEqual(S.command(early,3),["lake","build",self.cfg["independent_source"]["module"]])
        self.assertFalse(early["early_precheck"]["compiled_prefix_reuse"])
        self.assertEqual(early["early_precheck"]["kernel_replay_acceptance"],False)

    def test_12_exact_root_scope_accepts_only_the_synthetic_contract(self):
        cp,mp,value=synthetic_authority(self.cfg)
        self.assertEqual(N.root_authority(value,self.cfg,cp,mp),value)
        self.assertEqual(value["validated_prior_compilation_modules"],1239)
        self.assertIsNone(value["native_acceptance"])
        for key,replacement in (("expected_run_number",2),("expected_attempt",2),("fresh_suffix_compilations",6493),
                ("fresh_same_object_replays",1239),("literal_audits",True),("native_acceptance",True),
                ("remote_ref_writes",True),("original_LOG_requests_authorized",1)):
            changed=copy.deepcopy(value);changed[key]=replacement
            with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

    def test_13_root_closed_sixteen_and_unrequested_four_are_distinct(self):
        cp,mp,value=synthetic_authority(self.cfg)
        for field,key,replacement in (("closed_older_request_counts",str(R.CLOSED_ORIGINAL_IDS[0]),0),
             ("run6_request_counts_before",str(self.cfg["original"]["artifacts"][0]["id"]),1)):
            changed=copy.deepcopy(value);changed[field][key]=replacement
            with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)
        changed=copy.deepcopy(value);changed["run6_artifacts"].append(copy.deepcopy(self.held["run6_configuration"]["original"]["artifacts"][0]))
        with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

    def test_14_original_run_failure_and_real_provider_identity_are_preserved(self):
        row=self.held["run6_providers"]["original_run"]
        self.assertEqual(X.run_metadata(row,self.cfg),row)
        for key,value in (("conclusion","success"),("run_number",4),("head_sha",self.cfg["current"]["commit"]),
                          ("run_attempt",True),("path",".github/workflows/other.yml")):
            changed=copy.deepcopy(row);changed[key]=value
            with self.assertRaises(ValueError):X.run_metadata(changed,self.cfg)

    def test_15_two_successful_jobs_and_all_required_delivery_steps(self):
        jobs=self.held["run6_providers"]["complete_jobs"]["jobs"]
        for want in self.cfg["original"]["jobs"]:
            row=next(x for x in jobs if x["id"]==want["id"])
            self.assertEqual(X.job_metadata(row,want,self.cfg),row)
            for key,value in (("conclusion","failure"),("run_id",0),("run_attempt",True),("name","common06")):
                changed=copy.deepcopy(row);changed[key]=value
                with self.assertRaises(ValueError):X.job_metadata(changed,want,self.cfg)
            changed=copy.deepcopy(row)
            changed["steps"]=[x for x in changed["steps"] if x["name"]!="Preserve complete public diagnostics on every outcome"]
            with self.assertRaises(ValueError):X.job_metadata(changed,want,self.cfg)

    def test_16_whole_artifact_metadata_and_source_digest_refusals(self):
        rows=self.held["run6_providers"]["complete_artifact_metadata"]["artifacts"]
        for want in self.cfg["original"]["artifacts"]:
            row=next(x for x in rows if x["id"]==want["id"])
            self.assertEqual(X.artifact_metadata(row,want,self.cfg),row)
            for key,value in (("expired",True),("size_in_bytes",want["bytes"]+1),("digest","sha256:"+"0"*64)):
                changed=copy.deepcopy(row);changed[key]=value
                with self.assertRaises(ValueError):X.artifact_metadata(changed,want,self.cfg)
            changed=copy.deepcopy(row);changed["workflow_run"]["head_sha"]=self.cfg["current"]["commit"]
            with self.assertRaises(ValueError):X.artifact_metadata(changed,want,self.cfg)


    def test_17_acquisition_initialization_never_reopens_closed_sixteen(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            self.assertEqual(value.state["closed_original_request_counts"],{str(i):0 for i in R.CLOSED_ORIGINAL_IDS})
            self.assertEqual(value.state["original_ZIP_requests"],{})
            with mock.patch.object(X2.Acquisition,"archive",side_effect=AssertionError("no network")) as blocked:
                for archive in self.held["run6_configuration"]["original"]["artifacts"]:
                    with self.assertRaises(ValueError):value.archive(archive)
                for identifier in R.CLOSED_ORIGINAL_IDS:
                    with self.assertRaises(ValueError):value.archive({"id":identifier})
                self.assertEqual(len(R.CLOSED_ORIGINAL_IDS),16)
                blocked.assert_not_called()

    def test_18_metadata_only_seven_exact_routes_before_any_network(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            with mock.patch.object(X2.Acquisition,"open",side_effect=AssertionError("no network")) as blocked:
                for path,name in (("/actions/runs/53102893263","run.json"),
                   ("/actions/artifacts/18387478095","18387478095.json"),
                   ("/actions/jobs/164540630008","common05.json")):
                    with self.assertRaises(ValueError):value.metadata(path,name)
                value.state["metadata_requests"]=7
                with self.assertRaises(ValueError):value.metadata("/actions/runs/53133762438","run.json")
                blocked.assert_not_called()

    def test_19_direct_and_single_signed_archive_paths_with_complete_real_bytes(self):
        class Response(io.BytesIO):
            status=200
        for signed in (False,True):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                raw=b"synthetic original ZIP transport bytes"
                cfg=copy.deepcopy(self.cfg);want=cfg["original"]["artifacts"][0]
                want["bytes"]=len(raw);want["sha256"]=C.pin(raw)["sha256"]
                value=X.Acquisition(Path(tmp)/"custody",cfg,C.pin(b"unit grant only"),"unit-no-network")
                replies=[(None,"https://example.blob.core.windows.net/synthetic"),(Response(raw),None)] if signed else [(Response(raw),None)]
                with mock.patch.object(X2.Acquisition,"open",side_effect=replies) as opened:
                    path,pin=value.archive(want)
                    self.assertEqual(path.read_bytes(),raw);self.assertEqual(pin,C.pin(raw))
                    self.assertEqual(opened.call_count,2 if signed else 1)
                    self.assertEqual(value.state["signed_requests"][str(want["id"])],int(signed))
                    with self.assertRaises(ValueError):value.archive(want)
                    self.assertEqual(opened.call_count,2 if signed else 1)

    def test_20_wrong_archive_bytes_digest_and_second_signed_redirect_fail_closed(self):
        class Response(io.BytesIO):
            status=200
        for fault in ("short","long","digest","redirect"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                raw=b"abc";cfg=copy.deepcopy(self.cfg);want=cfg["original"]["artifacts"][0]
                want["bytes"]=3;want["sha256"]=C.pin(raw)["sha256"]
                value=X.Acquisition(Path(tmp)/"custody",cfg,C.pin(b"unit grant only"),"unit-no-network")
                if fault=="redirect":
                    replies=[(None,"https://example.blob.core.windows.net/one"),(None,"https://example.blob.core.windows.net/two")]
                else:replies=[(Response(b"ab" if fault=="short" else b"abcd" if fault=="long" else b"xyz"),None)]
                with mock.patch.object(X2.Acquisition,"open",side_effect=replies):
                    with self.assertRaises(ValueError):value.archive(want)
                self.assertEqual(value.state["original_ZIP_requests"],{str(want["id"]):1})
                self.assertEqual(value.state["archives"],{})

    def test_21_finish_requires_every_four_archive_and_exact_signed_counts(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            for row in self.cfg["original"]["artifacts"]:
                key=str(row["id"]);value.state["archives"][key]=C.pin(b"synthetic")
                value.state["original_ZIP_requests"][key]=1;value.state["signed_requests"][key]=0
            value.state["metadata_requests"]=7
            self.assertEqual(value.finish()["status"],"COMPLETE_FOUR_RUN6_ARCHIVES_NO_NATIVE_ACCEPTANCE")
            base=copy.deepcopy(value.state);key=str(self.cfg["original"]["artifacts"][0]["id"])
            for field,replacement in (("signed_requests",2),("signed_requests",True),
                       ("original_ZIP_requests",True),("original_ZIP_requests",0)):
                value.state=copy.deepcopy(base);value.state[field][key]=replacement
                with self.assertRaises(ValueError):value.finish()
            value.state=copy.deepcopy(base);value.state["closed_original_request_counts"][str(R.CLOSED_ORIGINAL_IDS[0])]=1
            with self.assertRaises(ValueError):value.finish()

    def test_22_real_prefix_archive_full_member_inverse(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);path=write_zip(root/"prefix.zip",[
                ("manifest.json",b"{}\n"),("run4_products/",b""),("run4_products/old/manifest.json",b"{}\n"),
                ("proof/",b""),("proof/providers/run.json",b'{"whole":"retained"}\n')])
            pin=C.file_pin(path)
            inv=X.extract_archive(path,root/"decoded","prefix-product",set(),self.cfg["artifact_limits"])
            archive={"bytes":pin["bytes"],"sha256":pin["sha256"]}
            rows=R2.validate_archive_inventory(inv,root/"decoded",archive)
            self.assertEqual(len(rows),3);self.assertTrue(inv["all_member_CRCs_read"])
            self.assertEqual((root/"decoded/proof/providers/run.json").read_bytes(),b'{"whole":"retained"}\n')

    def test_23_real_common05_archive_objects_trace_and_literal_manifests(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);name="P196.Unit.Case"
            path=write_zip(root/"batch.zip",[("manifest.json",b"{}"),("current-batch.json",b"{}"),
              ("payload/lib/lean/P196/Unit/Case.olean",b"object"),("payload/lib/lean/P196/Unit/Case.trace",b"trace")])
            inv=X.extract_archive(path,root/"decoded","common05-product",{name},self.cfg["artifact_limits"])
            self.assertEqual(inv["files"],4)
            self.assertEqual(len(P.census(root/"decoded/payload",{name},self.cfg["artifact_limits"])),2)

    def test_24_real_diagnostic_upload_roots_and_whole_decoded_bytes(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);path=write_zip(root/"diag.zip",[
                ("p196-public-evidence/",b""),("p196-public-evidence/execution.json",b"{}"),
                ("p196-public-runtime/",b""),("p196-public-runtime/diagnostic-census.json",b"{}"),
                ("public-resumed-delivery.json",b"{}")])
            inv=X.extract_archive(path,root/"decoded","diagnostic",set(),self.cfg["artifact_limits"])
            self.assertEqual(inv["files"],3);self.assertEqual(len(inv["members"]),5)
            wrong=write_zip(root/"wrong.zip",[("execution.json",b"{}")])
            with self.assertRaises(ValueError):X.extract_archive(wrong,root/"bad","diagnostic",set(),self.cfg["artifact_limits"])

    def test_25_real_zip_traversal_duplicate_and_name_collision_refusals(self):
        variants=[[("../escape",b"no")],[("/absolute",b"no")],[("proof/x",b"a"),("proof/x",b"b")],
                  [("proof/x",b"x"),("proof/x/",b"")],[("payload/unselected.olean",b"no")]]
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp)
            for i,rows in enumerate(variants):
                path=write_zip(root/(str(i)+".zip"),rows)
                with self.assertRaises(ValueError):X.extract_archive(path,root/("out"+str(i)),"prefix-product",set(),self.cfg["artifact_limits"])

    def test_26_real_zip_nul_name_and_empty_directory_crc_refuse(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp)
            path=write_zip(root/"nul.zip",[("proof/xx",b"body")])
            raw=path.read_bytes().replace(b"proof/xx",b"proof/\0x")
            path.write_bytes(raw)
            with self.assertRaises(ValueError):X.extract_archive(path,root/"nul-out","prefix-product",set(),self.cfg["artifact_limits"])
            path=write_zip(root/"crc.zip",[("proof/",b"")]);raw=bytearray(path.read_bytes())
            a=raw.index(b"PK\x03\x04");b=raw.index(b"PK\x01\x02")
            struct.pack_into("<I",raw,a+14,1);struct.pack_into("<I",raw,b+16,1);path.write_bytes(raw)
            with self.assertRaises((ValueError,zipfile.BadZipFile)):
                X.extract_archive(path,root/"crc-out","prefix-product",set(),self.cfg["artifact_limits"])

    def test_27_current_delivery_prefix_only_and_exact_fresh_predecessors(self):
        provider={**R.RUN6_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
        first,needs=delivery_for(provider,6)
        self.assertEqual(first["parts"],[]);self.assertEqual(set(needs),{"prefix"})
        final,needs=delivery_for(provider,36)
        self.assertEqual([x["partition"] for x in final["parts"]],list(range(6,36)))
        self.assertEqual(len(needs),31);self.assertEqual(R.current_delivery(final,{},36,provider),final)

    def test_28_current_delivery_refuses_old_run_wrong_names_missing_and_duplicate(self):
        provider={**R.RUN6_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
        original,needs=delivery_for(provider,7)
        for mutation in ("old-run","old-name","missing","duplicate","custody"):
            value=copy.deepcopy(original)
            if mutation=="old-run":value["run_id"]="53146273741"
            elif mutation=="old-name":value["bridge"]["artifact_name"]="p196-prefix826-53133762438-1"
            elif mutation=="missing":value["parts"]=[]
            elif mutation=="duplicate":value["parts"][0]["artifact_id"]=value["bridge"]["artifact_id"]
            else:value["bridge"]["custody"]["artifact_digest"]=False
            with self.assertRaises(ValueError):R.current_delivery(value,{},7,provider)
        wrong=copy.deepcopy(needs);wrong["common06"]["result"]="failure"
        with self.assertRaises(ValueError):Delivery.make(wrong,7,provider)

    def test_29_whole_transport_copy_and_symlink_refusal(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);source=root/"source";source.mkdir();(source/"sub").mkdir()
            (source/"sub/file").write_bytes(b"unchanged typed file")
            actual=R.copy_transport(source,root/"copy",self.cfg["artifact_limits"])
            self.assertEqual((root/"copy/sub/file").read_bytes(),b"unchanged typed file")
            self.assertEqual(actual,R2.tree_inventory(root/"copy",self.cfg["artifact_limits"]))
            (source/"link").symlink_to(source/"sub/file")
            with self.assertRaises(ValueError):R.copy_transport(source,root/"bad",self.cfg["artifact_limits"])

    def test_30_literal_run6_restore_gets_real_old_scope_not_current_labels(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();(products/"retained").write_bytes(b"unmoved")
            evidence=root/"evidence";evidence.mkdir()
            prefix={"modules":self.boundary["completed_modules"],"validated_prior_compilation_modules":1033,
                    "fresh_current_compilation_modules":206,"kernel_replay_acceptance":False,"inherited_replay_keys":0}
            runtime={"synthetic_runtime":"equality-is-checked-by-the-literal-old-restore"}
            with mock.patch.object(R6,"restore_current",return_value=prefix) as old:
                result=R.restore_run6(products,root/"build",self.cfg,self.held,self.prior,runtime,evidence,X)
                self.assertEqual(result,prefix)
                args=old.call_args.args
                self.assertEqual(args[2],self.held["run6_configuration"])
                self.assertEqual(args[4],self.prior["source_key"])
                self.assertEqual(args[5],self.prior["selection"])
                self.assertEqual(args[6],6);self.assertEqual(args[7],runtime)
                self.assertEqual(args[8],R.RUN6_PROVIDER)
                self.assertEqual(args[-1],B.ROOT_PIN);self.assertIs(args[-2],R.X6)
                self.assertEqual(args[10],self.prior["antecedent"])
            self.assertEqual((products/"retained").read_bytes(),b"unmoved")
            self.assertFalse((root/"run6-validation-products").exists())

    def test_31_literal_restore_failure_and_wrong_scope_are_never_promoted(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();evidence=root/"evidence";evidence.mkdir()
            with mock.patch.object(R6,"restore_current",side_effect=ValueError("original runtime mismatch")):
                with self.assertRaises(ValueError):
                    R.restore_run6(products,root/"build",self.cfg,self.held,self.prior,{},evidence,X)
            self.assertTrue((root/"run6-validation-products").exists())
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();evidence=root/"evidence";evidence.mkdir()
            old={"modules":self.boundary["completed_modules"],"validated_prior_compilation_modules":1033,
                 "fresh_current_compilation_modules":206,"kernel_replay_acceptance":True,"inherited_replay_keys":1}
            with mock.patch.object(R6,"restore_current",return_value=old):
                with self.assertRaises(ValueError):R.restore_run6(products,root/"build",self.cfg,self.held,self.prior,{},evidence,X)

    def test_32_new_certificate_records_old_failure_and_zero_replay_credit(self):
        old={"modules":self.boundary["completed_modules"],"manifests":{"0":C.pin(b"original")},
             "files":{"synthetic":C.pin(b"original object")}}
        certificate=R.bridge_certificate(self.cfg,self.held,R.source_key(self.cfg,self.observed),
              self.selection,{"compiler":"synthetic"},R.RUN6_PROVIDER,self.boundary,{"Root_input":"synthetic"},old)
        self.assertEqual(certificate["whole_run6_status"],"FAILED")
        self.assertEqual(certificate["validated_prior_compilation_modules"],1239)
        self.assertEqual(certificate["underlying_validated_compilation_modules"],1033)
        self.assertEqual(certificate["successful_run6_fresh_compilation_modules"],206)
        self.assertEqual(certificate["run6_provider"],R.RUN6_PROVIDER)
        self.assertEqual(certificate["current_fresh_compilation_credit"],0)
        self.assertEqual(certificate["inherited_replay_keys"],0)
        self.assertIsNone(certificate["Root_native_acceptance"])
        self.assertFalse(certificate["kernel_replay_acceptance"])

    def test_33_literal_emit_and_full_real_file_suffix_roundtrip(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            f=suffix_fixture(tmp);result=restore_fixture(f)
            self.assertEqual(len(result["modules"]),1240)
            self.assertEqual(result["validated_prior_compilation_modules"],1239)
            self.assertEqual(result["fresh_current_compilation_modules"],1)
            self.assertEqual(result["manifests"]["6"],C.pin(C.encoded(f["batch"])))
            self.assertEqual(result["files"],P.census(f["restored"],set(result["modules"]),f["cfg"]["artifact_limits"]))
            self.assertEqual(result["inherited_replay_keys"],0)

    def test_34_restore_refuses_changed_current_runtime_and_source(self):
        for field in ("runtime_key","source","selection"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp);batch=copy.deepcopy(f["batch"]);batch[field]={}
                C.atomic(f["destination"]/"current-batch.json",batch)
                envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

    def test_35_restore_refuses_foreign_producer_and_replay_flag(self):
        for mutation in ("old-run","wrong-job","replay","private"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp);batch=copy.deepcopy(f["batch"])
                if mutation=="old-run":batch["provider"]["GITHUB_RUN_ID"]="53146273741"
                elif mutation=="wrong-job":batch["provider"]["GITHUB_JOB"]="common05"
                elif mutation=="replay":batch["inherited_replay_keys"]=1
                else:batch["private_cache"]=True
                C.atomic(f["destination"]/"current-batch.json",batch)
                envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

    def test_36_restore_refuses_predecessor_lineage_and_inventory_drift(self):
        for key in ("predecessor_manifests","prerequisite_inventory"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp);batch=copy.deepcopy(f["batch"]);batch[key]={}
                C.atomic(f["destination"]/"current-batch.json",batch)
                envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

    def test_37_restore_refuses_product_tamper_unknown_ledger_and_incomplete_stream(self):
        for mutation in ("bytes","ledger","phase"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp)
                if mutation=="bytes":
                    (f["destination"]/"payload/lib/lean/P196/Unit/Fresh.olean").write_bytes(b"tampered")
                elif mutation=="ledger":
                    (f["destination"]/"payload/kernel-replay-ok.json").write_bytes(b"{}")
                else:
                    batch=copy.deepcopy(f["batch"]);batch["compile_command"]["complete_streams"]=False
                    C.atomic(f["destination"]/"current-batch.json",batch)
                    envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                    C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

    def test_38_whole_source_and_runtime_compilation_calls_keep_strict_limits(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            f=suffix_fixture(tmp)
            for field,value in (("per_module_wall_seconds",1201),("per_module_address_space",8589934593),
                                ("compilation_source_before",C.pin(b"wrong source"))):
                call=copy.deepcopy(f["batch"]["compiled_calls"]);call[0]["metadata"][field]=value
                with self.assertRaises(ValueError):S.validate_calls(call,f["batch"]["native_context"],
                        f["selection"],6,f["source"],f["runtime"],f["pins"])
            self.assertEqual(self.cfg["artifact_limits"],self.held["run6_configuration"]["artifact_limits"])

    def test_39_complete_archive_inventory_refuses_any_missing_extra_or_modified_byte(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);path=write_zip(root/"diag.zip",[("p196-public-evidence/x",b"x"),
                                  ("p196-public-runtime/diagnostic-census.json",b"{}")])
            inv=X.extract_archive(path,root/"decoded","diagnostic",set(),self.cfg["artifact_limits"])
            archive={"bytes":C.file_pin(path)["bytes"],"sha256":C.file_pin(path)["sha256"]}
            R2.validate_archive_inventory(inv,root/"decoded",archive)
            target=root/"decoded/p196-public-evidence/x";target.write_bytes(b"y")
            with self.assertRaises(ValueError):R2.validate_archive_inventory(inv,root/"decoded",archive)
            target.write_bytes(b"x");(root/"decoded/p196-public-evidence/extra").write_bytes(b"x")
            with self.assertRaises(ValueError):R2.validate_archive_inventory(inv,root/"decoded",archive)

    def test_40_original_metadata_selected_scope_and_prior_custody_are_not_mutable_labels(self):
        for producer in ("prefix","common05"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                args=diagnostic_fixture(Path(tmp)/"diagnostic",producer,self.cfg,self.held,self.prior)
                result=X.verify_diagnostic(*args)
                self.assertEqual(result["compiled_modules"],0 if producer=="prefix" else 206)
                self.assertFalse(result["current_native_acceptance"])
                (args[0]/"p196-public-evidence/phases").joinpath("000-"+("wrapped-compiler-version" if producer=="prefix" else "public-shared-compile"),"stderr.log").write_bytes(b"unreported bytes")
                with self.assertRaises(ValueError):X.verify_diagnostic(*args)
        self.assertEqual({x["id"] for x in self.cfg["original"]["artifacts"]},
                         {18418447218,18417864183,18420566634,18419978038})
        self.assertEqual(self.cfg["prior_run6"]["whole_run_status"],"failure")
        self.assertFalse(self.cfg["prior_run6"]["partial_failed_products_selected"])
        delivered=R.run6_delivery(self.cfg)
        self.assertEqual(delivered["run_id"],"53179385038")
        self.assertEqual(delivered["bridge"]["artifact_id"],"18418447218")
        self.assertEqual(delivered["parts"][0]["artifact_id"],"18420566634")
        self.assertEqual(delivered["bridge"]["custody"],self.cfg["run6_original_custody_artifact"])
        self.assertNotIn(18417343062,{x["id"] for x in self.cfg["original"]["artifacts"]})
        cp,mp,value=synthetic_authority(self.cfg)
        changed=copy.deepcopy(value);changed["previous_failed_run6"]["whole_run_status"]="success"
        with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

class OwnedResult(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs);self.started=[];self.passed=[]
    def startTest(self,test):
        self.started.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):
        self.passed.append(test._testMethodName);super().addSuccess(test)

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--out",required=True);args=parser.parse_args()
    out=Path(args.out).resolve();C.need(not out.exists() and not out.is_symlink(),"Fresh exact current case report")
    names=sorted(N.FILES|{"controls.json"})
    before={n:C.file_pin(B.PACKAGE/n,16777216) for n in names}
    prior=B.previous_manifest();antecedent=N.A.antecedent_inputs()
    C.enable_reaping();suite=unittest.defaultTestLoader.loadTestsFromTestCase(CompletedCommon05Tests)
    methods=unittest.defaultTestLoader.getTestCaseNames(CompletedCommon05Tests)
    C.need(len(methods)==40 and suite.countTestCases()==40,"Exactly40 owned completed-run6 cases")
    result=unittest.TextTestRunner(stream=sys.stderr,verbosity=2,resultclass=OwnedResult).run(suite)
    cleanup=C.cleanup_owned()
    unchanged=before=={n:C.file_pin(B.PACKAGE/n,16777216) for n in names} and B.previous_manifest()==prior and N.A.antecedent_inputs()==antecedent
    good=result.wasSuccessful() and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses and result.testsRun==40 and result.started==result.passed==methods and unchanged and cleanup=={"killed":[],"remaining":{}}
    report={"schema":"p196.public-native.completed-common05-cases.v1","status":"PASSED" if good else "FAILED",
      "ran":result.testsRun,"expected":40,"methods":methods,"started":result.started,"passed":result.passed,
      "failures":[str(x[0]) for x in result.failures],"errors":[str(x[0]) for x in result.errors],
      "skipped":[str(x[0]) for x in result.skipped],"expected_failures":[str(x[0]) for x in result.expectedFailures],
      "unexpected_successes":[str(x) for x in result.unexpectedSuccesses],
      "unchanged_inputs":unchanged,"cleanup":cleanup,"original_endpoint_requests":0,"native_execution":False,"Root_authority":None}
    C.atomic(out,report,initial=True)
    print(json.dumps({"report":C.file_pin(out),"status":report["status"],"ran":result.testsRun},sort_keys=True),flush=True)
    return 0 if good else 1

if __name__=="__main__":raise SystemExit(main())
