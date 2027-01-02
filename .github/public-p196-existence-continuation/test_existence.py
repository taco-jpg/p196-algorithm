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

BOOTSTRAP_PIN={"bytes":3354,"sha256":"35bc4861dd6b0df898b86f7381a39ceaa2243eb2662def2b3bf3d36f4b2e82e9","git_blob":"3885264ce47366e91e5512fbde770d7d1b29f0a3"}
def bootstrap():
    path=Path(__file__).with_name("existence_bootstrap.py");raw=path.read_bytes()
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

NATIVE_PIN={"bytes":32453,"sha256":"776bdf7755d728cca6225b6d5457b83daf2e8f5b6adeeded31e9e8ec1647414b","git_blob":"9c514009c9e4cc24c0f7cd0a60dbfae2f2978e6a"}
CORE_PIN={"bytes":32699,"sha256":"31d87b8a357f7f3e9290f5a9ea62d6178bc3ffb30a64fcc2399adf51caf1cfa5","git_blob":"15f20497597e4ff7d7aa79dfdd6e30e3206ad090"}
TRANSPORT_PIN={"bytes":40983,"sha256":"382cd2a78911d43330dda6b3818f8641c694c038e523f84fcca1b7fefd2514ba","git_blob":"4cbb0baee994cf2f2bde55becc70d2ada2fac6d6"}
DELIVERY_PIN={"bytes":4473,"sha256":"c723379c19844b81957d473e3dcceac772a43bc1fec1f9afdf12ad2392796bd3","git_blob":"9dfecd90e513e7ebc4f9cfcd0b34b961a05cd2f5"}
N=B.local_module("existence_native.py",NATIVE_PIN)
R=B.local_module("existence_core.py",CORE_PIN)
X=B.local_module("existence_transport.py",TRANSPORT_PIN)
Delivery=B.local_module("existence_delivery.py",DELIVERY_PIN)
R8=R.R8;R2=B.R2;X2=X.X2
CaseHelpers=N.CaseHelpers
OldCases=CaseHelpers.helpers(B)

def observed_source(cfg,held):
    value=OldCases.observed_source(held["run8_configuration"],held["run8_held"])
    files=copy.deepcopy(value["files"])
    for row in held["source_edits"]["files"]:
        files[row["path"]]={"mode":"100644","identity":row["after"]["identity"]}
    return R.rederive_source(value,files,cfg["toolchain"])

def synthetic_authority(cfg):
    cp=C.file_pin(B.PACKAGE/"configuration.json");mp=C.file_pin(B.PACKAGE/"controls.json")
    root={"schema":"p196.public-native.completed-run8-current7526-root-input.v1",
      "selection_status":"ROOT_SELECTED_TWO_RUN8_ARCHIVES_AND_CURRENT_NATIVE_CONTINUATION",
      "repository":cfg["repository"],"branch":cfg["branch"],"current_snapshot":cfg["current"],
      "configuration":cp,"controls_manifest":mp,
      "run8_run":{k:cfg["original"][k] for k in ("run","attempt","head")},
      "run8_jobs":cfg["original"]["jobs"],"run8_artifacts":cfg["original"]["artifacts"],
      "run8_request_counts_before":{str(x["id"]):0 for x in cfg["original"]["artifacts"]},
      "closed_older_request_counts":cfg["journal_barrier"]["known_closed_historical_counts"],
      "required_native8_closed_request_counts":cfg["journal_barrier"]["required_native8_historical_counts"],
      "journal_barrier":cfg["journal_barrier"],
      "original_LOG_requests_authorized":0,"run8_ZIP_requests_per_artifact_authorized":1,
      "validated_prior_compilation_modules":1239,"fresh_suffix_compilations":6287,
      "fresh_same_object_replays":7526,"literal_audits":5,
      "expected_ci_parents":["1"*40],"expected_workflow":N.WORKFLOW,
      "expected_run_number":11,"expected_attempt":1,
      "source_actual":cfg["current_actual"],"source_repair_actual":cfg["source_repair_actual"],
      "root_review":C.pin(b"UNIT FIXTURE ONLY; NO ROOT GRANT"),
      "native_acceptance":None,"remote_ref_writes":False,"early_source_precheck":cfg["early_precheck"],
      "previous_failed_run8":cfg["prior_run8"],"run8_Root_input":B.ROOT_PIN}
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
    provider={**R.RUN8_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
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
    cfg={"artifact_limits":caps};bridge=C.pin(b"synthetic current1239 certificate")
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
    C.need(producer=="prefix","Synthetic exact prefix only");index=36
    names=sorted(set().union(*(set(S.part(prior["selection"],i)["targets"]) for i in (0,1,2,3,4,5))))
    prefix_manifest={"manifests":{str(i):C.pin(("synthetic original manifest "+str(i)).encode()) for i in (0,1,2,3,4,5)},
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
            ("nexttrim-owned-cases.json",40,"p196.public-native.nexttrim-continuation-cases.v1"),
            ("common05-owned-cases.json",40,"p196.public-native.completed-common05-cases.v1"),
            ("euler-orders-owned-cases.json",16,"p196.public-native.euler-orders-cases.v1")):
        methods=list(OldCases.EXPECTED_METHODS) if count==16 else ["synthetic%03d"%i for i in range(count)]
        save(name,{"schema":schema,"status":"PASSED","ran":count,"expected":count,"methods":methods,
                   "failures":[],"errors":[],"skipped":[],"expected_failures":[],"unexpected_successes":[],
                   "started":methods,"passed":methods,"unchanged_inputs":True,"cleanup":{"killed":[],"remaining":{}}})
    def receipt(name,argv,metadata=None):
        path=evidence/name;path.parent.mkdir(parents=True,exist_ok=True)
        streams={}
        for stream in ("stdout","stderr"):
            (path.parent/(stream+".log")).write_bytes(b"")
            streams[stream]={"path":stream+".log",**C.pin(b"")}
        value={**good_phase(argv),"streams":streams}
        if metadata is not None:value["metadata"]=metadata
        save(name,value);return value
    phase_name="wrapped-compiler-version"
    relative="phases/000-"+phase_name+"/receipt.json"
    phase=receipt(relative,["synthetic version"])
    calls=[];rows=[]
    # A synthetic version-only call gives the file-only ZIP a complete calls directory.
    for i,module in enumerate([None]):
        relative_call="calls/call-%05d/receipt.json"%i
        pin=None
        metadata={"kind":"lean","compilation_module":module,"object_before":None,"object_after":None,"literal_source":None,
                  "native":compiler,"context":runtime["context"],"compilation_source_before":pin,"compilation_source_after":pin,
                  "per_module_wall_seconds":1200,"per_module_address_space":8589934592}
        value=receipt(relative_call,["synthetic compiler","--version"],metadata);calls.append(value)
        rows.append({"path":relative_call,"identity":C.file_pin(evidence/relative_call),"kind":"lean","returncode":0})
    save("native-call-index.json",{"calls":rows,"count":len(rows),"stream_bytes":0})
    save("calls.json",{"count":len(rows),"bytes":0,"reserved":0})
    save("public-object-prefix.json",{"manifests":prefix_manifest["manifests"],"files":{},
                  "modules":names,"kernel_replay_acceptance":False,"inherited_replay_keys":0})
    save("run7-diagnostic-validation.json",{"jobs":nested[1],"Root_input":B.ROOT_PIN,
         "validated_prior_compilation_memberships":1239,"inherited_official_replays":0})
    status="PASSED_VALIDATED_COMPLETED_RUN7_PREFIX_ONLY"
    execution={"schema":"p196.public-full.completed-run7-execution.v1","status":status,
       "provider":{**cfg["original"]["provider"],"GITHUB_JOB":producer},"mode":"prefix",
       "partition":None,"kernel_replay_acceptance":False,"full_native_acceptance":False,
       "Root_acceptance":None,"final_repository_acceptance":False,"private_restore":False,
       "protected_cache_selected":False,"remote_ref_writes":False,"Serotine_ownership_granted":False,
       "final_cleanup":{"killed":[],"remaining":{}},"elapsed_seconds":1,
       "snapshot":held["run8_configuration"]["current"],"Root_input":B.ROOT_PIN,"continuation_controls":B.MANIFEST_PIN,
       "run7_scope":held["run8_configuration"]["original"],"validated_prior_compilation_prefix_selected":1239,
       "fresh_compilation_suffix_required":6287,"required_fresh_same_object_replays":7526,"required_literal_audits":5,
       "original_replay_credit":0,"exact_validated_prior_compilation_modules":1239,
       "fresh_compiled_modules":0,"source_rules":rulespin,
       "phases":[{"name":phase_name,"receipt":relative,"identity":C.file_pin(evidence/relative),"status":"PASSED"}]}
    execution.update(current_prefix_certificate=C.pin(C.encoded(prefix_manifest)),run7_custody=C.pin(C.encoded(nested[0])))
    ep=save("execution.json",execution)
    current=copy.deepcopy(cfg);current["execution_pins"][producer]=ep
    files={x.relative_to(evidence).as_posix():C.file_pin(x) for x in sorted(evidence.rglob("*")) if x.is_file()}
    census={"schema":"p196.public-full.complete-diagnostics.v1","native_scope":status,"Root_acceptance":None,
            "files":files,"file_count":len(files),"total_bytes":sum(x["bytes"] for x in files.values())}
    (root/"p196-public-runtime").mkdir()
    C.atomic(root/"p196-public-runtime/diagnostic-census.json",census,initial=True)
    return (root,producer,current,held,prior,prefix_manifest,runtime_key,nested)


def metadata_fixtures(cfg,held):
    """Explicit synthetic native-response fixtures derived from retained old shapes."""
    old=held["run8_held"]["run7_providers"]
    run=copy.deepcopy(old["original_run"])
    run.update(id=cfg["original"]["run"],run_number=8,run_attempt=1,head_sha=cfg["original"]["head"],
               status="completed",conclusion="failure",event="push",head_branch=cfg["branch"],
               path=cfg["original"]["workflow_path"],name=cfg["original"]["workflow"])
    previous=next(x for x in old["complete_jobs"]["jobs"] if x["name"]=="prefix")
    job=copy.deepcopy(previous)
    job.update(id=cfg["original"]["jobs"][0]["id"],run_id=cfg["original"]["run"],run_attempt=1,
               head_sha=cfg["original"]["head"],name="prefix",status="completed",conclusion="success")
    job["steps"]=copy.deepcopy(held["run8_providers"]["complete_jobs_query"]["structuredContent"]["jobs"][1]["steps"])
    rows=[]
    for want in cfg["original"]["artifacts"]:
        previous_id=next(x["id"] for x in held["run8_configuration"]["original"]["artifacts"] if x["kind"]==want["kind"])
        row=copy.deepcopy(next(x for x in old["complete_artifact_metadata"]["artifacts"] if x["id"]==previous_id))
        row.update(id=want["id"],name=want["name"],size_in_bytes=want["bytes"],digest="sha256:"+want["sha256"],expired=False,
          url="https://api.github.com/repos/"+cfg["repository"]+"/actions/artifacts/"+str(want["id"]),
          archive_download_url="https://api.github.com/repos/"+cfg["repository"]+"/actions/artifacts/"+str(want["id"])+"/zip")
        row["workflow_run"].update(id=cfg["original"]["run"],head_sha=cfg["original"]["head"],head_branch=cfg["branch"])
        rows.append(row)
    return run,[job],rows

def journal_fixture(cfg,held):
    """Synthetic unit journal only; no actual archive, acquisition, or Root grant."""
    oldrows=held["run8_configuration"]["original"]["artifacts"]
    known=cfg["journal_barrier"]["known_closed_historical_counts"]
    old={"schema":"p196.public-native.completed-run7-acquisition.v1",
       "status":"COMPLETE_TWO_RUN7_ARCHIVES_NO_NATIVE_ACCEPTANCE","no_retry":True,
       "native_acceptance":False,"original_LOG_requests":0,"remote_ref_writes":0,
       "Root_input":B.ROOT_PIN,"metadata_requests":4,
       "archives":{str(a["id"]):{"bytes":a["bytes"],"sha256":a["sha256"],"git_blob":"1"*40} for a in oldrows},
       "original_ZIP_requests":{str(a["id"]):1 for a in oldrows},"signed_requests":{str(a["id"]):0 for a in oldrows},
       "closed_original_request_counts":{k:0 for k in known}}
    current={"Root_input":C.pin(b"UNIT FIXTURE NO AUTHORITY"),
       "original_ZIP_requests":{str(a["id"]):1 for a in cfg["original"]["artifacts"]},
       "closed_original_request_counts":{str(i):0 for i in R.CLOSED_ORIGINAL_IDS}}
    first={"product_requests_at_check":0,"object_restoration_performed":False,"native_acceptance":False,
           "validation":{"execution":cfg["execution_pins"]["prefix"],"pending_original_journal":C.pin(C.encoded(old))}}
    execution={"run7_custody":C.pin(C.encoded(old))}
    return current,first,old,execution

def diagnostic_zip_fixture(root,cfg,held,prior):
    root=Path(root)
    args=diagnostic_fixture(root/"diagnostic","prefix",cfg,held,prior)
    path=write_zip(root/"small.zip",[(p.relative_to(args[0]).as_posix(),p.read_bytes())
                   for p in sorted(args[0].rglob("*")) if p.is_file()])
    selected=copy.deepcopy(args[2]);want=selected["original"]["artifacts"][0]
    pin=C.file_pin(path);want.update(bytes=pin["bytes"],sha256=pin["sha256"])
    return args,selected,path

class ExistenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg=B.regular_json(B.PACKAGE/"configuration.json")[1]
        cls.held=R.data(cls.cfg)
        cls.observed=observed_source(cls.cfg,cls.held)
        cls.selection,cls.automatic,cls.boundary,cls.prior=R.source_boundary(cls.cfg,cls.held,cls.observed)

    def test_01_complete_source_prefix_and_frozen_owner_domain(self):
        self.assertEqual((len(self.observed["files"]),len(self.observed["modules_sha256"])),(8230,7526))
        self.assertEqual(len(self.boundary["completed_modules"]),1239)
        self.assertEqual(len(self.boundary["source_changes"]),1)
        self.assertEqual(sum(len(x["targets"]) for x in self.selection["parts"][6:]),6287)
        self.assertEqual(self.selection["continuation"]["fresh_same_object_replays"],7526)
        self.assertEqual(self.selection["continuation"]["literal_audits"],5)
        self.assertFalse(self.boundary["native_acceptance"])

        names=set(self.boundary["completed_modules"])
        for name in names:
            self.assertLess(self.prior["selection"]["module_owners"][name],6)
            self.assertLessEqual(set(self.observed["graph"][name]),names)
            path="lean/"+name.replace(".","/")+".lean"
            self.assertEqual(self.observed["files"][path],self.prior["source"]["files"][path])
        for row in self.boundary["source_changes"]:
            module=row["path"][5:-5].replace("/",".")
            self.assertEqual(self.prior["selection"]["module_owners"][module],R.REPAIR_OWNERS[module])
        self.assertEqual(sum(self.observed["files"][p]==r for p,r in self.prior["source"]["files"].items()),8229)

        self.assertEqual(self.selection["module_owners"],self.prior["selection"]["module_owners"])
        for i in range(36):
            self.assertEqual(S.part(self.selection,i)["targets"],S.part(self.prior["selection"],i)["targets"])
            self.assertEqual(S.command(self.selection,i),S.command(self.prior["selection"],i))
        self.assertFalse(self.selection["continuation"]["automatic_membership_selected"])
        self.assertEqual(self.selection["continuation"]["inherited_replay_credit"],0)
        for key in ("run8_selected_plan","run8_source_key"):
            cfg=copy.deepcopy(self.cfg);cfg[key]={}
            with self.assertRaises(ValueError):R.source_boundary(cfg,self.held,self.observed)

        early=R2.early_selection(self.cfg,self.selection)
        self.assertEqual(len(early["parts"]),36)
        self.assertEqual(S.part(early,3)["targets"],[self.cfg["independent_source"]["module"]])
        self.assertEqual(S.command(early,3),["lake","build",self.cfg["independent_source"]["module"]])
        self.assertFalse(early["early_precheck"]["compiled_prefix_reuse"])
        self.assertEqual(early["early_precheck"]["kernel_replay_acceptance"],False)

    def test_02_whole_source_pair_inverse_and_undeclared_drift_refusals(self):
        value=copy.deepcopy(self.observed)
        path="lean/"+self.boundary["completed_modules"][0].replace(".","/")+".lean"
        value["files"][path]["identity"]=C.pin(b"wrong original source")
        value=R.rederive_source(value,value["files"],self.cfg["toolchain"])
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

        for change in ("missing","duplicate","extra"):
            held=copy.deepcopy(self.held)
            rows=held["source_edits"]["files"]
            if change=="missing":rows.pop()
            elif change=="duplicate":rows.append(copy.deepcopy(rows[0]))
            else:rows.append(copy.deepcopy(rows[0]))
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

        for key,value in (("offset",-1),("offset",True),("before","wrong before"),("after","wrong after")):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0]["spans"][0][key]=value
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

        for side in ("before","after"):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0][side]["utf8"]+="\n"
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        for side in ("before","after"):
            held=copy.deepcopy(self.held);held["source_edits"]["files"][0][side]["identity"]["bytes"]=True
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

        value=copy.deepcopy(self.observed);name=self.boundary["completed_modules"][0]
        value["graph"][name]=[*value["graph"][name],"P196.Unit.Unselected"]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)
        value=copy.deepcopy(self.observed);value["registry"]["projects"]["unselected"]={}
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

        for key,value in (("completed_modules",True),("completed_modules",1240),("fresh_suffix_modules",6286),
                          ("required_fresh_official_replays",1239)):
            cfg=copy.deepcopy(self.cfg);cfg["exact_domain"][key]=value
            with self.assertRaises(ValueError):R.source_boundary(cfg,self.held,self.observed)
        held=copy.deepcopy(self.held);held["run8_configuration"]["current"]["commit"]=self.cfg["current"]["commit"]
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)

        for key in ("current_snapshot","physical_proof"):
            held=copy.deepcopy(self.held);held["source_edits"][key]={}
            with self.assertRaises(ValueError):R.source_boundary(self.cfg,held,self.observed)
        value=copy.deepcopy(self.observed);value["files"]["lean/P196/Extra.lean"]={"mode":"100644","identity":C.pin(b"extra")}
        with self.assertRaises(ValueError):R.source_boundary(self.cfg,self.held,value)

    def test_03_exact_two_new_archive_root_and_twenty_closed_scopes(self):
        cp,mp,value=synthetic_authority(self.cfg)
        self.assertEqual(N.root_authority(value,self.cfg,cp,mp),value)
        self.assertEqual(value["validated_prior_compilation_modules"],1239)
        self.assertIsNone(value["native_acceptance"])
        for key,replacement in (("expected_run_number",2),("expected_attempt",2),("fresh_suffix_compilations",6493),
                ("fresh_same_object_replays",1239),("literal_audits",True),("native_acceptance",True),
                ("remote_ref_writes",True),("original_LOG_requests_authorized",1)):
            changed=copy.deepcopy(value);changed[key]=replacement
            with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

        cp,mp,value=synthetic_authority(self.cfg)
        for field,key,replacement in (("closed_older_request_counts",next(iter(self.cfg["journal_barrier"]["known_closed_historical_counts"])),0),
             ("run8_request_counts_before",str(self.cfg["original"]["artifacts"][0]["id"]),1)):
            changed=copy.deepcopy(value);changed[field][key]=replacement
            with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)
        changed=copy.deepcopy(value);changed["run8_artifacts"].append(copy.deepcopy(self.held["run8_configuration"]["original"]["artifacts"][0]))
        with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

    def test_04_complete_original_run_prefix_and_artifact_metadata(self):
        row,jobs,rows=metadata_fixtures(self.cfg,self.held)
        self.assertEqual(X.run_metadata(row,self.cfg),row)
        for key,value in (("conclusion","success"),("run_number",4),("head_sha",self.cfg["current"]["commit"]),
                          ("run_attempt",True),("path",".github/workflows/other.yml")):
            changed=copy.deepcopy(row);changed[key]=value
            with self.assertRaises(ValueError):X.run_metadata(changed,self.cfg)

        for want in self.cfg["original"]["jobs"]:
            row=next(x for x in jobs if x["id"]==want["id"])
            self.assertEqual(X.job_metadata(row,want,self.cfg),row)
            for key,value in (("conclusion","failure"),("run_id",0),("run_attempt",True),("name","common06")):
                changed=copy.deepcopy(row);changed[key]=value
                with self.assertRaises(ValueError):X.job_metadata(changed,want,self.cfg)
            changed=copy.deepcopy(row)
            changed["steps"]=[x for x in changed["steps"] if x["name"]!="Preserve complete public diagnostics on every outcome"]
            with self.assertRaises(ValueError):X.job_metadata(changed,want,self.cfg)

        for want in self.cfg["original"]["artifacts"]:
            row=next(x for x in rows if x["id"]==want["id"])
            self.assertEqual(X.artifact_metadata(row,want,self.cfg),row)
            for key,value in (("expired",True),("size_in_bytes",want["bytes"]+1),("digest","sha256:"+"0"*64)):
                changed=copy.deepcopy(row);changed[key]=value
                with self.assertRaises(ValueError):X.artifact_metadata(changed,want,self.cfg)
            changed=copy.deepcopy(row);changed["workflow_run"]["head_sha"]=self.cfg["current"]["commit"]
            with self.assertRaises(ValueError):X.artifact_metadata(changed,want,self.cfg)

    def test_05_closed_archive_and_four_metadata_route_refusals(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            self.assertEqual(value.state["closed_original_request_counts"],{str(i):0 for i in R.CLOSED_ORIGINAL_IDS})
            self.assertEqual(value.state["original_ZIP_requests"],{})
            with mock.patch.object(X2.Acquisition,"archive",side_effect=AssertionError("no network")) as blocked:
                for archive in self.held["run8_configuration"]["original"]["artifacts"]:
                    with self.assertRaises(ValueError):value.archive(archive)
                for identifier in R.CLOSED_ORIGINAL_IDS:
                    with self.assertRaises(ValueError):value.archive({"id":identifier})
                self.assertEqual(len(R.CLOSED_ORIGINAL_IDS),22)
                blocked.assert_not_called()

        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            with mock.patch.object(X2.Acquisition,"open",side_effect=AssertionError("no network")) as blocked:
                for path,name in (("/actions/runs/53102893263","run.json"),
                   ("/actions/artifacts/18387478095","18387478095.json"),
                   ("/actions/jobs/164540630008","common05.json")):
                    with self.assertRaises(ValueError):value.metadata(path,name)
                value.state["metadata_requests"]=4
                with self.assertRaises(ValueError):value.metadata("/actions/runs/"+str(self.cfg["original"]["run"]),"run.json")
                blocked.assert_not_called()

    def test_06_real_transport_direct_signed_and_failure_preservation(self):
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

    def test_07_exact_two_archive_finish_and_once_only_counts(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            value=X.Acquisition(Path(tmp)/"custody",self.cfg,C.pin(b"unit grant only"),"unit-no-network")
            for row in self.cfg["original"]["artifacts"]:
                key=str(row["id"]);value.state["archives"][key]=C.pin(b"synthetic")
                value.state["original_ZIP_requests"][key]=1;value.state["signed_requests"][key]=0
            value.state["metadata_requests"]=4
            value._diagnostic_validated=True;value.state["diagnostic_first"]={"synthetic_finish_fixture":True}
            value.state["request_order"]=[r["id"] for r in self.cfg["original"]["artifacts"]]
            self.assertEqual(value.finish()["status"],"QUARANTINED_TWO_RUN8_ARCHIVES_NO_RESTORE")
            base=copy.deepcopy(value.state);key=str(self.cfg["original"]["artifacts"][0]["id"])
            for field,replacement in (("signed_requests",2),("signed_requests",True),
                       ("original_ZIP_requests",True),("original_ZIP_requests",0)):
                value.state=copy.deepcopy(base);value.state[field][key]=replacement
                with self.assertRaises(ValueError):value.finish()
            value.state=copy.deepcopy(base);value.state["closed_original_request_counts"][str(R.CLOSED_ORIGINAL_IDS[0])]=1
            with self.assertRaises(ValueError):value.finish()

    def test_08_real_zip_layout_crc_and_member_refusals(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);path=write_zip(root/"prefix.zip",[
                ("manifest.json",b"{}\n"),("run7_products/",b""),("run7_products/old/manifest.json",b"{}\n"),
                ("proof/",b""),("proof/providers/run.json",b'{"whole":"retained"}\n')])
            pin=C.file_pin(path)
            inv=X.extract_archive(path,root/"decoded","prefix-product",set(),self.cfg["artifact_limits"])
            archive={"bytes":pin["bytes"],"sha256":pin["sha256"]}
            rows=R2.validate_archive_inventory(inv,root/"decoded",archive)
            self.assertEqual(len(rows),3);self.assertTrue(inv["all_member_CRCs_read"])
            self.assertEqual((root/"decoded/proof/providers/run.json").read_bytes(),b'{"whole":"retained"}\n')

        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);path=write_zip(root/"diag.zip",[
                ("p196-public-evidence/",b""),("p196-public-evidence/execution.json",b"{}"),
                ("p196-public-runtime/",b""),("p196-public-runtime/diagnostic-census.json",b"{}"),
                ("public-resumed-delivery.json",b"{}")])
            inv=X.extract_archive(path,root/"decoded","diagnostic",set(),self.cfg["artifact_limits"])
            self.assertEqual(inv["files"],3);self.assertEqual(len(inv["members"]),5)
            wrong=write_zip(root/"wrong.zip",[("execution.json",b"{}")])
            with self.assertRaises(ValueError):X.extract_archive(wrong,root/"bad","diagnostic",set(),self.cfg["artifact_limits"])

        variants=[[("../escape",b"no")],[("/absolute",b"no")],[("proof/x",b"a"),("proof/x",b"b")],
                  [("proof/x",b"x"),("proof/x/",b"")],[("payload/unselected.olean",b"no")]]
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp)
            for i,rows in enumerate(variants):
                path=write_zip(root/(str(i)+".zip"),rows)
                with self.assertRaises(ValueError):X.extract_archive(path,root/("out"+str(i)),"prefix-product",set(),self.cfg["artifact_limits"])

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

    def test_09_complete_original_diagnostic_and_exact_two_archive_provenance(self):
        with tempfile.TemporaryDirectory(prefix="p196-existence-cases-") as tmp:
            args=diagnostic_fixture(Path(tmp)/"diagnostic","prefix",self.cfg,self.held,self.prior)
            result=X.verify_diagnostic(*args)
            self.assertEqual(result["compiled_modules"],0)
            self.assertFalse(result["current_native_acceptance"])
            (args[0]/"p196-public-evidence/phases/000-wrapped-compiler-version/stderr.log").write_bytes(b"unreported bytes")
            with self.assertRaises(ValueError):X.verify_diagnostic(*args)
        self.assertEqual({x["id"] for x in self.cfg["original"]["artifacts"]},{18431821588,18431981290})
        self.assertEqual(self.cfg["prior_run8"]["whole_run_status"],"failure")
        self.assertFalse(self.cfg["prior_run8"]["partial_failed_products_selected"])
        delivered=R.run8_delivery(self.cfg)
        self.assertEqual(delivered["run_id"],"53211896484")
        self.assertEqual(delivered["bridge"]["artifact_id"],"18431821588")
        self.assertEqual(delivered["parts"],[])
        self.assertEqual(delivered["bridge"]["custody"],self.cfg["run8_original_custody_artifact"])
        self.assertNotIn(18432085464,{x["id"] for x in self.cfg["original"]["artifacts"]})
        cp,mp,value=synthetic_authority(self.cfg)
        changed=copy.deepcopy(value);changed["previous_failed_run8"]["whole_run_status"]="success"
        with self.assertRaises(ValueError):N.root_authority(changed,self.cfg,cp,mp)

    def test_10_whole_diagnostic_scope_cases_and_census_refuse_relabeling(self):
        for fault in ("root","source","replay","fresh","case-skip","missing-input","nested-replay"):
            with tempfile.TemporaryDirectory(prefix="p196-existence-cases-") as tmp:
                args=list(diagnostic_fixture(Path(tmp)/"diagnostic","prefix",self.cfg,self.held,self.prior))
                evidence=args[0]/"p196-public-evidence"
                execution=B.regular_json(evidence/"execution.json")[1]
                if fault=="root":execution["Root_input"]=C.pin(b"foreign Root")
                elif fault=="source":execution["snapshot"]=self.cfg["current"]
                elif fault=="replay":execution["kernel_replay_acceptance"]=True
                elif fault=="fresh":execution["fresh_compiled_modules"]=1
                elif fault=="case-skip":
                    path=evidence/"common05-owned-cases.json";row=B.regular_json(path)[1]
                    row["skipped"]=["synthetic000"];C.atomic(path,row)
                elif fault=="missing-input":(evidence/"inputs-after.json").unlink()
                else:
                    path=evidence/"run7-diagnostic-validation.json";row=B.regular_json(path)[1]
                    row["inherited_official_replays"]=1;C.atomic(path,row)
                C.atomic(evidence/"execution.json",execution)
                args[2]["execution_pins"]["prefix"]=C.file_pin(evidence/"execution.json")
                files={p.relative_to(evidence).as_posix():C.file_pin(p) for p in sorted(evidence.rglob("*")) if p.is_file()}
                census={"schema":"p196.public-full.complete-diagnostics.v1","native_scope":execution["status"],
                        "Root_acceptance":None,"files":files,"file_count":len(files),
                        "total_bytes":sum(v["bytes"] for v in files.values())}
                C.atomic(args[0]/"p196-public-runtime/diagnostic-census.json",census)
                with self.assertRaises((ValueError,FileNotFoundError)):X.verify_diagnostic(*args)

    def test_11_literal_native8_restore_scope_and_failure_nonpromotion(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();(products/"retained").write_bytes(b"unmoved")
            evidence=root/"evidence";evidence.mkdir()
            prefix={"modules":self.boundary["completed_modules"],"validated_prior_compilation_modules":1239,
                    "fresh_current_compilation_modules":0,"kernel_replay_acceptance":False,"inherited_replay_keys":0}
            runtime={"synthetic_runtime":"equality-is-checked-by-the-literal-old-restore"}
            with mock.patch.object(R8,"restore_current",return_value=prefix) as old:
                result=R.restore_run8(products,root/"build",self.cfg,self.held,self.prior,runtime,evidence,X)
                self.assertEqual(result,prefix)
                args=old.call_args.args
                self.assertEqual(args[2],self.held["run8_configuration"])
                self.assertEqual(args[4],self.prior["source_key"])
                self.assertEqual(args[5],self.prior["selection"])
                self.assertEqual(args[6],6);self.assertEqual(args[7],runtime)
                self.assertEqual(args[8],R.RUN8_PROVIDER)
                self.assertEqual(args[-1],B.ROOT_PIN);self.assertIs(args[-2],R.X8)
                self.assertEqual(args[10],self.prior["antecedent"])
            self.assertEqual((products/"retained").read_bytes(),b"unmoved")
            self.assertFalse((root/"run8-validation-products").exists())

        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();evidence=root/"evidence";evidence.mkdir()
            with mock.patch.object(R8,"restore_current",side_effect=ValueError("original runtime mismatch")):
                with self.assertRaises(ValueError):
                    R.restore_run8(products,root/"build",self.cfg,self.held,self.prior,{},evidence,X)
            self.assertTrue((root/"run8-validation-products").exists())
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);products=root/"products";products.mkdir();evidence=root/"evidence";evidence.mkdir()
            old={"modules":self.boundary["completed_modules"],"validated_prior_compilation_modules":1239,
                 "fresh_current_compilation_modules":0,"kernel_replay_acceptance":True,"inherited_replay_keys":1}
            with mock.patch.object(R8,"restore_current",return_value=old):
                with self.assertRaises(ValueError):R.restore_run8(products,root/"build",self.cfg,self.held,self.prior,{},evidence,X)

    def test_12_new_bridge_retains_original_failure_and_zero_replay_credit(self):
        old={"modules":self.boundary["completed_modules"],"manifests":{"0":C.pin(b"original")},
             "files":{"synthetic":C.pin(b"original object")}}
        certificate=R.bridge_certificate(self.cfg,self.held,R.source_key(self.cfg,self.observed),
              self.selection,{"compiler":"synthetic"},R.RUN8_PROVIDER,self.boundary,{"Root_input":"synthetic"},old,{"synthetic_barrier_only":True})
        self.assertEqual(certificate["whole_run8_status"],"FAILED")
        self.assertEqual(certificate["validated_prior_compilation_modules"],1239)
        self.assertEqual(certificate["underlying_validated_compilation_modules"],1239)
        self.assertEqual(certificate["successful_run8_fresh_compilation_modules"],0)
        self.assertEqual(certificate["run8_provider"],R.RUN8_PROVIDER)
        self.assertEqual(certificate["current_fresh_compilation_credit"],0)
        self.assertEqual(certificate["inherited_replay_keys"],0)
        self.assertIsNone(certificate["Root_native_acceptance"])
        self.assertFalse(certificate["kernel_replay_acceptance"])

    def test_13_literal_suffix_roundtrip_and_complete_current_refusals(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            f=suffix_fixture(tmp);result=restore_fixture(f)
            self.assertEqual(len(result["modules"]),1240)
            self.assertEqual(result["validated_prior_compilation_modules"],1239)
            self.assertEqual(result["fresh_current_compilation_modules"],1)
            self.assertEqual(result["manifests"]["6"],C.pin(C.encoded(f["batch"])))
            self.assertEqual(result["files"],P.census(f["restored"],set(result["modules"]),f["cfg"]["artifact_limits"]))
            self.assertEqual(result["inherited_replay_keys"],0)

        for field in ("runtime_key","source","selection"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp);batch=copy.deepcopy(f["batch"]);batch[field]={}
                C.atomic(f["destination"]/"current-batch.json",batch)
                envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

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

        for key in ("predecessor_manifests","prerequisite_inventory"):
            with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
                f=suffix_fixture(tmp);batch=copy.deepcopy(f["batch"]);batch[key]={}
                C.atomic(f["destination"]/"current-batch.json",batch)
                envelope=copy.deepcopy(f["envelope"]);envelope["literal_current_batch"]=C.pin(C.encoded(batch))
                C.atomic(f["destination"]/"manifest.json",envelope)
                with self.assertRaises(ValueError):restore_fixture(f)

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

    def test_14_exact_same_run_delivery_and_qualified_custody(self):
        provider={**R.RUN8_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
        first,needs=delivery_for(provider,6)
        self.assertEqual(first["parts"],[]);self.assertEqual(set(needs),{"prefix"})
        final,needs=delivery_for(provider,36)
        self.assertEqual([x["partition"] for x in final["parts"]],list(range(6,36)))
        self.assertEqual(len(needs),31);self.assertEqual(R.current_delivery(final,{},36,provider),final)

        provider={**R.RUN8_PROVIDER,"GITHUB_RUN_ID":"999001","GITHUB_SHA":"a"*40}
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

    def test_15_complete_retained_transport_and_inventory_bytes(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            root=Path(tmp);source=root/"source";source.mkdir();(source/"sub").mkdir()
            (source/"sub/file").write_bytes(b"unchanged typed file")
            actual=R.copy_transport(source,root/"copy",self.cfg["artifact_limits"])
            self.assertEqual((root/"copy/sub/file").read_bytes(),b"unchanged typed file")
            self.assertEqual(actual,R2.tree_inventory(root/"copy",self.cfg["artifact_limits"]))
            (source/"link").symlink_to(source/"sub/file")
            with self.assertRaises(ValueError):R.copy_transport(source,root/"bad",self.cfg["artifact_limits"])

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

    def test_16_same_source_runtime_limits_and_input_pin_guards(self):
        with tempfile.TemporaryDirectory(prefix="p196-completed-cases-") as tmp:
            f=suffix_fixture(tmp)
            for field,value in (("per_module_wall_seconds",1201),("per_module_address_space",8589934593),
                                ("compilation_source_before",C.pin(b"wrong source"))):
                call=copy.deepcopy(f["batch"]["compiled_calls"]);call[0]["metadata"][field]=value
                with self.assertRaises(ValueError):S.validate_calls(call,f["batch"]["native_context"],
                        f["selection"],6,f["source"],f["runtime"],f["pins"])
            self.assertEqual(self.cfg["artifact_limits"],self.held["run8_configuration"]["artifact_limits"])

        with tempfile.TemporaryDirectory(prefix="p196-existence-import-") as tmp:
            root=Path(tmp);path=root/"fixture.py";path.write_bytes(b"VALUE = 17\n")
            with mock.patch.object(B,"PACKAGE",root):
                self.assertEqual(B.local_module("fixture.py",C.file_pin(path)).VALUE,17)
                with mock.patch.object(B.importlib.util,"spec_from_file_location",side_effect=AssertionError("no import before pin")) as spec:
                    with self.assertRaises(ValueError):B.local_module("fixture.py",C.pin(b"wrong"))
                    spec.assert_not_called()
            self.assertEqual(path.read_bytes(),b"VALUE = 17\n")

        self.assertEqual(CaseHelpers.validate_report(OldCases.PROJECTION_REPORT),OldCases.PROJECTION_REPORT)
        with tempfile.TemporaryDirectory(prefix="p196-existence-projection-") as tmp:
            root=Path(tmp);marker=root/"unselected-side-effect"
            fn="def selected(cfg,held):\n    return cfg + held"
            body=("raise AssertionError('unselected module entrypoint')\n"
                  +"open("+repr(str(marker))+",'w').write('must not run')\n"+fn+"\n").encode()
            projected=CaseHelpers.project(body,C.pin(body),str(root/"selected.py"),"selected",C.pin(fn.encode()),{})
            self.assertEqual(projected.selected(3,4),7);self.assertFalse(marker.exists())
            with mock.patch.object(CaseHelpers.ast,"parse",side_effect=AssertionError("no AST before whole pin")) as parse:
                with self.assertRaises(ValueError):
                    CaseHelpers.project(body,C.pin(b"wrong"),"selected.py","selected",C.pin(fn.encode()),{})
                parse.assert_not_called()
            invalid=(fn+"\n"+fn,"@decorate\n"+fn,fn.replace("cfg,held","cfg,held=side_effect()"),
                     fn.replace("cfg,held","cfg:int,held"),fn.replace("def selected","async def selected"),
                     "def selected(cfg,held):\n    import os\n    return cfg",
                     "def selected(cfg,held):\n    def nested():\n        return held\n    return cfg")
            for text in invalid:
                with self.subTest(projection_refusal=text.splitlines()[0]):
                    data=text.encode()
                    with self.assertRaises(ValueError):
                        CaseHelpers.project(data,C.pin(data),"selected.py","selected",C.pin(data),{})
            with self.assertRaises(ValueError):
                CaseHelpers.project(body,C.pin(body),"selected.py","selected",C.pin(b"wrong function"),{})
            with self.assertRaises(ValueError):
                CaseHelpers.project(body,C.pin(body),"selected.py","selected",C.pin(fn.encode()),{"__builtins__":{}})
            for value in ("('x',)*16","tuple(['x']*16)","(17,)"):
                tree=CaseHelpers.ast.parse("EXPECTED_METHODS="+value)
                with self.assertRaises(ValueError):CaseHelpers.method_tuple(tree,CaseHelpers.EXPECTED_16)
        for field,value in (("projected_functions",5),("historical_test_entrypoints_executed",1),
                            ("new_imports",["unselected_test"]),("rebound_imports",["existing_module"]),
                            ("whole_sources_rechecked",False),("native_execution",True)):
            report=copy.deepcopy(OldCases.PROJECTION_REPORT);report[field]=value
            with self.assertRaises(ValueError):CaseHelpers.validate_report(report)
        report=copy.deepcopy(OldCases.PROJECTION_REPORT)
        report["sources"][0]["whole"]["git_blob"]="0"*40
        with self.assertRaises(ValueError):CaseHelpers.validate_report(report)
        report=copy.deepcopy(OldCases.PROJECTION_REPORT)
        report["memory_before"]["address_space_bytes"]=report["memory_after"]["address_space_bytes"]=[8589934593,8589934593]
        with self.assertRaises(ValueError):CaseHelpers.validate_report(report)

    def test_17_real_small_diagnostic_precedes_single_product_request(self):
        class Response(io.BytesIO):
            status=200
        with tempfile.TemporaryDirectory(prefix="p196-existence-barrier-") as tmp:
            root=Path(tmp);args,cfg,path=diagnostic_zip_fixture(root,self.cfg,self.held,self.prior)
            call_members={"p196-public-evidence/calls/call-00000/"+name
                          for name in ("receipt.json","stdout.log","stderr.log")}
            with zipfile.ZipFile(path) as archive:
                self.assertLessEqual(call_members,set(archive.namelist()))
                self.assertTrue(all(not archive.getinfo(name).is_dir() for name in call_members))
            product=write_zip(root/"product.zip",[("manifest.json",b"{}\n"),("run7_products/old",b"retained"),
                                                 ("proof/completed-custody.json",b"{}\n")])
            pp=C.file_pin(product);cfg["original"]["artifacts"][1].update(bytes=pp["bytes"],sha256=pp["sha256"])
            acq=X.Acquisition(root/"custody",cfg,C.pin(b"UNIT FIXTURE ONLY"),"unit-no-network")
            acq.state["metadata_requests"]=4
            replies=[(Response(path.read_bytes()),None),(Response(product.read_bytes()),None)]
            with mock.patch.object(X2.Acquisition,"open",side_effect=replies) as opened, \
                 mock.patch.object(R8,"restore_current",side_effect=AssertionError("no restoration during quarantine")) as restore:
                with self.assertRaises(ValueError):acq.archive(cfg["original"]["artifacts"][1])
                self.assertEqual(opened.call_count,0)
                original,identity=acq.archive(cfg["original"]["artifacts"][0])
                inv,first=acq.diagnostic_first(original,root/"decoded",args[3],args[4],args[6])
                self.assertTrue(inv["all_member_CRCs_read"]);self.assertEqual(first["product_requests_at_check"],0)
                self.assertEqual(first["validation"]["scope"],"DIAGNOSTIC_ONLY_NO_PRODUCT_OR_RESTORE")
                decoded=root/"decoded/p196-public-evidence"
                call=decoded/"calls/call-00000"
                self.assertEqual({p.name for p in call.iterdir()},{"receipt.json","stdout.log","stderr.log"})
                value=B.regular_json(call/"receipt.json")[1]
                self.assertEqual(value["argv"],["synthetic compiler","--version"])
                for key in ("compilation_module","compilation_source_before","compilation_source_after",
                            "object_before","object_after","literal_source"):
                    self.assertIsNone(value["metadata"][key])
                self.assertEqual(B.regular_json(decoded/"native-call-index.json")[1],
                    {"calls":[{"path":"calls/call-00000/receipt.json","identity":C.file_pin(call/"receipt.json"),
                               "kind":"lean","returncode":0}],"count":1,"stream_bytes":0})
                self.assertEqual(B.regular_json(decoded/"calls.json")[1],{"count":1,"bytes":0,"reserved":0})
                self.assertEqual(first["validation"]["compiled_modules"],0)
                self.assertFalse(first["object_restoration_performed"])
                self.assertEqual(acq.state["request_order"],[18431981290])
                raw_product,product_pin=acq.archive(cfg["original"]["artifacts"][1])
                self.assertEqual(raw_product.read_bytes(),product.read_bytes())
                self.assertEqual(product_pin,pp)
                X.extract_archive(raw_product,root/"quarantined-product","prefix-product",set(),cfg["artifact_limits"])
                result=acq.finish()
                self.assertEqual(result["status"],"QUARANTINED_TWO_RUN8_ARCHIVES_NO_RESTORE")
                self.assertEqual(result["request_order"],[18431981290,18431821588])
                self.assertEqual(result["original_ZIP_requests"],{"18431981290":1,"18431821588":1})
                self.assertEqual(opened.call_count,2);restore.assert_not_called()
                with self.assertRaises(ValueError):acq.archive(cfg["original"]["artifacts"][1])
                self.assertEqual(opened.call_count,2)

    def test_18_failed_diagnostic_never_opens_product_endpoint(self):
        class Response(io.BytesIO):
            status=200
        for fault in ("execution","case16","phase-stream","call-stream","call-index",
                      "call-budget","call-file","call-compilation"):
            with tempfile.TemporaryDirectory(prefix="p196-existence-refusal-") as tmp:
                root=Path(tmp);args,cfg,path=diagnostic_zip_fixture(root,self.cfg,self.held,self.prior)
                evidence=args[0]/"p196-public-evidence"
                if fault=="execution":
                    target=evidence/"execution.json";value=B.regular_json(target)[1];value["fresh_compiled_modules"]=1
                    C.atomic(target,value);cfg["execution_pins"]["prefix"]=C.file_pin(target)
                elif fault=="case16":
                    target=evidence/"euler-orders-owned-cases.json";value=B.regular_json(target)[1]
                    value["methods"]=value["methods"][:-1]+["unselected_method"];value["started"]=value["passed"]=value["methods"]
                    C.atomic(target,value)
                elif fault=="phase-stream":(evidence/"phases/000-wrapped-compiler-version/stderr.log").write_bytes(b"unaccounted stream")
                elif fault=="call-stream":(evidence/"calls/call-00000/stdout.log").write_bytes(b"unaccounted call stream")
                elif fault=="call-index":
                    target=evidence/"native-call-index.json";value=B.regular_json(target)[1]
                    value["calls"]=[];value["count"]=0;C.atomic(target,value)
                elif fault=="call-budget":
                    target=evidence/"calls.json";value=B.regular_json(target)[1];value["count"]=0;C.atomic(target,value)
                elif fault=="call-file":(evidence/"calls/call-00000/stdout.log").unlink()
                else:
                    target=evidence/"calls/call-00000/receipt.json";value=B.regular_json(target)[1]
                    value["metadata"]["compilation_module"]=self.boundary["completed_modules"][0];C.atomic(target,value)
                    target_index=evidence/"native-call-index.json";index=B.regular_json(target_index)[1]
                    index["calls"][0]["identity"]=C.file_pin(target);C.atomic(target_index,index)
                files={p.relative_to(evidence).as_posix():C.file_pin(p) for p in sorted(evidence.rglob("*")) if p.is_file()}
                census=B.regular_json(args[0]/"p196-public-runtime/diagnostic-census.json")[1]
                census.update(files=files,file_count=len(files),total_bytes=sum(v["bytes"] for v in files.values()))
                C.atomic(args[0]/"p196-public-runtime/diagnostic-census.json",census)
                broken=write_zip(root/"broken.zip",[(p.relative_to(args[0]).as_posix(),p.read_bytes())
                       for p in sorted(args[0].rglob("*")) if p.is_file()])
                pin=C.file_pin(broken);cfg["original"]["artifacts"][0].update(bytes=pin["bytes"],sha256=pin["sha256"])
                acq=X.Acquisition(root/"custody",cfg,C.pin(b"UNIT FIXTURE ONLY"),"unit-no-network");acq.state["metadata_requests"]=4
                with mock.patch.object(X2.Acquisition,"open",return_value=(Response(broken.read_bytes()),None)) as opened:
                    original,_=acq.archive(cfg["original"]["artifacts"][0])
                    with self.assertRaises(ValueError):acq.diagnostic_first(original,root/"decoded",args[3],args[4],args[6])
                    with self.assertRaises(ValueError):acq.archive(cfg["original"]["artifacts"][1])
                    self.assertEqual(opened.call_count,1)
                    self.assertEqual(acq.state["original_ZIP_requests"],{"18431981290":1})
                    self.assertIsNone(acq.state["diagnostic_first"])
                    with self.assertRaises(ValueError):acq.finish()

    def test_19_complete_original_journal_counter_and_identity_barrier(self):
        current,first,old,execution=journal_fixture(self.cfg,self.held)
        result=R.journal_closure(current,first,C.encoded(old),old,execution,self.cfg,self.held)
        self.assertEqual(result["complete_original_journal"],old)
        self.assertEqual(len(result["observed_historical_original_request_counts"]),22)
        self.assertTrue(all(v==1 for v in result["observed_historical_original_request_counts"].values()))
        self.assertFalse(result["object_restoration_performed"]);self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["original_journal_identity"],C.pin(C.encoded(old)))
        for fault in ("journal-byte","execution-pin","root","missing-counter","count-zero","count-bool",
                      "count-two","signed-two","metadata","old-request","current-request","prior-observation","first-product"):
            current,first,old,execution=journal_fixture(self.cfg,self.held);cfg=copy.deepcopy(self.cfg)
            key=next(iter(old["original_ZIP_requests"]));oldkey=next(iter(old["closed_original_request_counts"]))
            if fault=="root":old["Root_input"]=C.pin(b"wrong original Root")
            elif fault=="missing-counter":old["original_ZIP_requests"].pop(key)
            elif fault=="count-zero":old["original_ZIP_requests"][key]=0
            elif fault=="count-bool":old["original_ZIP_requests"][key]=True
            elif fault=="count-two":old["original_ZIP_requests"][key]=2
            elif fault=="signed-two":old["signed_requests"][key]=2
            elif fault=="metadata":old["metadata_requests"]=True
            elif fault=="old-request":old["closed_original_request_counts"][oldkey]=1
            elif fault=="current-request":current["closed_original_request_counts"][key]=1
            elif fault=="prior-observation":cfg["journal_barrier"]["observed_native8_historical_counts"]={key:1}
            elif fault=="first-product":first["product_requests_at_check"]=1
            raw=C.encoded(old);execution["run7_custody"]=C.pin(raw)
            first["validation"]["pending_original_journal"]=C.pin(raw)
            if fault=="journal-byte":raw+=b" "
            elif fault=="execution-pin":execution["run7_custody"]=C.pin(b"wrong journal")
            with self.assertRaises(ValueError):R.journal_closure(current,first,raw,old,execution,cfg,self.held)

    def test_20_restore_is_after_complete_barrier_and_retains_exact_closure(self):
        with tempfile.TemporaryDirectory(prefix="p196-existence-restore-barrier-") as tmp:
            root=Path(tmp);directory=root/"bridge";directory.mkdir()
            (directory/"proof").mkdir();(directory/"run8_products").mkdir()
            evidence=root/"evidence";evidence.mkdir()
            source=R.source_key(self.cfg,self.observed);provider={**R.RUN8_PROVIDER,"GITHUB_JOB":"common06"}
            current,first,old_journal,execution=journal_fixture(self.cfg,self.held)
            barrier=R.journal_closure(current,first,C.encoded(old_journal),old_journal,execution,self.cfg,self.held)
            old={"modules":self.boundary["completed_modules"],"manifests":{"0":C.pin(b"synthetic original manifest")},
                 "files":{}}
            certificate=R.bridge_certificate(self.cfg,self.held,source,self.selection,{},provider,
                         self.boundary,current,old,barrier)
            certificate["provider"]={**provider,"GITHUB_JOB":"prefix"}
            C.atomic(directory/"manifest.json",certificate,initial=True)
            with mock.patch.object(R,"verify_run8_proof",side_effect=ValueError("unclosed historical journal")) as verify, \
                 mock.patch.object(R,"restore_run8",side_effect=AssertionError("must remain quarantined")) as restore:
                with self.assertRaises(ValueError):
                    R.restore_bridge(directory,root/"build",self.cfg,self.held,source,self.selection,{},provider,
                        self.boundary,self.prior,evidence,X,current["Root_input"])
                verify.assert_called_once();restore.assert_not_called()
            order=[]
            def verified(*args):
                order.append("complete-journal");return current,[],barrier
            def restored(*args):
                order.append("restore");return old
            with mock.patch.object(R,"verify_run8_proof",side_effect=verified),mock.patch.object(R,"restore_run8",side_effect=restored):
                restored_prefix,pin=R.restore_bridge(directory,root/"build",self.cfg,self.held,source,self.selection,{},provider,
                    self.boundary,self.prior,evidence,X,current["Root_input"])
            self.assertEqual(order,["complete-journal","restore"]);self.assertEqual(restored_prefix,old)
            self.assertEqual(pin,C.file_pin(directory/"manifest.json"))
            report=B.regular_json(evidence/"completed-run8-admission.json")[1]
            self.assertEqual(report["complete_runtime_journal_barrier"],barrier)
            self.assertEqual(report["fresh_replay_credit"],0);self.assertIsNone(report["Root_native_acceptance"])


EXPECTED_METHODS=("test_01_complete_source_prefix_and_frozen_owner_domain","test_02_whole_source_pair_inverse_and_undeclared_drift_refusals","test_03_exact_two_new_archive_root_and_twenty_closed_scopes","test_04_complete_original_run_prefix_and_artifact_metadata","test_05_closed_archive_and_four_metadata_route_refusals","test_06_real_transport_direct_signed_and_failure_preservation","test_07_exact_two_archive_finish_and_once_only_counts","test_08_real_zip_layout_crc_and_member_refusals","test_09_complete_original_diagnostic_and_exact_two_archive_provenance","test_10_whole_diagnostic_scope_cases_and_census_refuse_relabeling","test_11_literal_native8_restore_scope_and_failure_nonpromotion","test_12_new_bridge_retains_original_failure_and_zero_replay_credit","test_13_literal_suffix_roundtrip_and_complete_current_refusals","test_14_exact_same_run_delivery_and_qualified_custody","test_15_complete_retained_transport_and_inventory_bytes","test_16_same_source_runtime_limits_and_input_pin_guards","test_17_real_small_diagnostic_precedes_single_product_request","test_18_failed_diagnostic_never_opens_product_endpoint","test_19_complete_original_journal_counter_and_identity_barrier","test_20_restore_is_after_complete_barrier_and_retains_exact_closure")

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
    C.enable_reaping();suite=unittest.defaultTestLoader.loadTestsFromTestCase(ExistenceTests)
    methods=unittest.defaultTestLoader.getTestCaseNames(ExistenceTests)
    C.need(methods==list(EXPECTED_METHODS),"Exact ordered current case names")
    C.need(len(methods)==20 and suite.countTestCases()==20,"Exactly20 owned Existence and custody-barrier cases")
    result=unittest.TextTestRunner(stream=sys.stderr,verbosity=2,resultclass=OwnedResult).run(suite)
    cleanup=C.cleanup_owned()
    unchanged=before=={n:C.file_pin(B.PACKAGE/n,16777216) for n in names} and B.previous_manifest()==prior and N.A.antecedent_inputs()==antecedent
    good=result.wasSuccessful() and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses and result.testsRun==20 and result.started==result.passed==methods and unchanged and cleanup=={"killed":[],"remaining":{}}
    report={"schema":"p196.public-native.existence-cases.v1","status":"PASSED" if good else "FAILED",
      "ran":result.testsRun,"expected":20,"methods":methods,"started":result.started,"passed":result.passed,
      "failures":[str(x[0]) for x in result.failures],"errors":[str(x[0]) for x in result.errors],
      "skipped":[str(x[0]) for x in result.skipped],"expected_failures":[str(x[0]) for x in result.expectedFailures],
      "unexpected_successes":[str(x) for x in result.unexpectedSuccesses],
      "helper_projection":OldCases.PROJECTION_REPORT,
      "unchanged_inputs":unchanged,"cleanup":cleanup,"original_endpoint_requests":0,"native_execution":False,"Root_authority":None}
    C.atomic(out,report,initial=True)
    print(json.dumps({"report":C.file_pin(out),"status":report["status"],"ran":result.testsRun},sort_keys=True),flush=True)
    return 0 if good else 1

if __name__=="__main__":raise SystemExit(main())
