#!/usr/bin/env python3
"""Exact completed-run6 prefix admission, fresh suffix, and unchanged final native gates."""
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
import signal
import sys
import time
import traceback

N,A,D,V=B.N,B.A,B.D,B.V
CORE_PIN={"bytes":32699,"sha256":"31d87b8a357f7f3e9290f5a9ea62d6178bc3ffb30a64fcc2399adf51caf1cfa5","git_blob":"15f20497597e4ff7d7aa79dfdd6e30e3206ad090"}
TRANSPORT_PIN={"bytes":40983,"sha256":"382cd2a78911d43330dda6b3818f8641c694c038e523f84fcca1b7fefd2514ba","git_blob":"4cbb0baee994cf2f2bde55becc70d2ada2fac6d6"}
R=B.local_module("existence_core.py",CORE_PIN)
X=B.local_module("existence_transport.py",TRANSPORT_PIN)
CASE_HELPERS_PIN={"bytes":19436,"sha256":"f02668e4fe8e6512113a9649c45476dec104fddb43c80954cf12693a88e990ed","git_blob":"d37afbc0754fadc0cb2def34e2ce62f544eee703"}
CaseHelpers=B.local_module("case_helpers.py",CASE_HELPERS_PIN)
FILES={"existence_bootstrap.py","existence_core.py","existence_transport.py","existence_native.py",
       "existence_delivery.py","test_existence.py","configuration.json","source-repairs.json","run8-providers.json","case_helpers.py"}
WORKFLOW="Public exact-prefix continued P196 full verification"

def root_authority(value,configuration,configuration_pin,controls_pin):
    keys={"schema","selection_status","repository","branch","current_snapshot","configuration","controls_manifest",
          "run8_run","run8_jobs","run8_artifacts","run8_request_counts_before","closed_older_request_counts",
          "original_LOG_requests_authorized","run8_ZIP_requests_per_artifact_authorized",
          "validated_prior_compilation_modules","fresh_suffix_compilations","fresh_same_object_replays","literal_audits",
          "expected_ci_parents","expected_workflow","expected_run_number","expected_attempt",
          "source_actual","source_repair_actual","root_review","native_acceptance","remote_ref_writes",
          "early_source_precheck","previous_failed_run8","run8_Root_input","required_native8_closed_request_counts","journal_barrier"}
    C.need(isinstance(value,dict) and set(value)==keys
           and value["schema"]=="p196.public-native.completed-run8-current7526-root-input.v1"
           and value["selection_status"]=="ROOT_SELECTED_TWO_RUN8_ARCHIVES_AND_CURRENT_NATIVE_CONTINUATION",
           "Genuine independently pinned Root selection of two run8 archives and current continuation")
    for key,want in (("configuration",configuration_pin),("controls_manifest",controls_pin),
                     ("current_snapshot",configuration["current"]),("run8_jobs",configuration["original"]["jobs"]),
                     ("run8_artifacts",configuration["original"]["artifacts"]),
                     ("source_actual",configuration["current_actual"]),("source_repair_actual",configuration["source_repair_actual"]),
                     ("previous_failed_run8",configuration["prior_run8"]),("run8_Root_input",B.ROOT_PIN),
                     ("early_source_precheck",configuration["early_precheck"]),("journal_barrier",configuration["journal_barrier"])):
        S.same(value[key],want,"Exact finite Root binding: "+key)
    S.same(value["run8_run"],{k:configuration["original"][k] for k in ("run","attempt","head")},
           "Exact failed whole run8 with only its successful prefix")
    S.same(value["run8_request_counts_before"],{str(a["id"]):0 for a in configuration["original"]["artifacts"]},
           "Both proposed run8 archives have no prior or uncertain acquisition")
    S.same(value["closed_older_request_counts"],configuration["journal_barrier"]["known_closed_historical_counts"],
           "Twenty historical counts are already closed; the other two await actual journal recovery")
    S.same(value["required_native8_closed_request_counts"],configuration["journal_barrier"]["required_native8_historical_counts"],
           "Required native8 counts are conditions, not observed receipts")
    C.need(all(type(v) is int and v==1 for v in value["closed_older_request_counts"].values())
           and all(type(v) is int and v==1 for v in value["required_native8_closed_request_counts"].values())
           and all(type(v) is int and v==0 for v in value["run8_request_counts_before"].values()),
           "Typed historical, required, and current-zero counters remain distinct")
    C.need(value["journal_barrier"]["observed_native8_historical_counts"] is None
           and value["journal_barrier"]["object_restore_before_barrier"] is False
           and value["journal_barrier"]["continuation_before_barrier"] is False,
           "Root authority requires the complete journal barrier before restore or continuation")
    for key,want in (("original_LOG_requests_authorized",0),("run8_ZIP_requests_per_artifact_authorized",1),
                     ("validated_prior_compilation_modules",1239),("fresh_suffix_compilations",6287),
                     ("fresh_same_object_replays",7526),("literal_audits",5),
                     ("expected_run_number",10),("expected_attempt",1)):
        C.need(type(value[key]) is int and value[key]==want,"Exact Root integer scope: "+key)
    C.need(value["repository"]==configuration["repository"] and value["branch"]==configuration["branch"]
           and value["expected_workflow"]==WORKFLOW and value["native_acceptance"] is None
           and value["remote_ref_writes"] is False,"No native acceptance or ref authority in this input")
    parents=value["expected_ci_parents"]
    C.need(isinstance(parents,list) and 1<=len(parents)<=2 and len(set(parents))==len(parents)
           and all(isinstance(x,str) and re.fullmatch("[0-9a-f]{40}",x) for x in parents)
           and (len(parents)==1 or parents[1]==configuration["current"]["commit"]),"Exact current CI parent list")
    for key in ("root_review","source_actual","source_repair_actual"):
        R.need_identity(value[key],"Whole separately selected "+key)
    return value

def read_controls(args):
    raw,manifest=B.regular_json(B.PACKAGE/"controls.json")
    C.need(C.pin(raw)["sha256"]==args.manifest_sha256
           and manifest.get("schema")=="p196.public-native.completed-run8-controls.v1"
           and set(manifest.get("files",{}))==FILES,"Whole exact current control set")
    for name,identity in manifest["files"].items():C.match(B.PACKAGE/name,identity,16777216)
    B.previous_manifest();A.antecedent_inputs()
    raw_cfg,cfg=B.regular_json(B.PACKAGE/"configuration.json")
    C.need(raw_cfg==C.encoded(cfg) and cfg.get("schema")=="p196.public-native.completed-run8-prefix7526.v1"
           and cfg.get("Root_acquisition_grant") is None and cfg.get("Root_native_acceptance") is None
           and type(cfg.get("prior_kernel_replay_credit")) is int and cfg["prior_kernel_replay_credit"]==0,
           "Source configuration grants no acquisition or replay authority")
    C.need(cfg.get("fixture_loader_retry",{}).get("helper")==CASE_HELPERS_PIN
           and cfg["fixture_loader_retry"]["antecedent_cases"]==314
           and cfg["fixture_loader_retry"]["current_cases"]==20,
           "Exact narrow loader retry without skipped antecedents")
    root_raw,root=B.regular_json(B.PACKAGE/"Root-INPUT.json",1048576)
    C.need(C.pin(root_raw)["sha256"]==args.root_sha256,"Exact genuine external current Root input")
    root_authority(root,cfg,C.pin(raw_cfg),C.pin(raw))
    return manifest,cfg,root,C.pin(root_raw)

class Runtime(N.Runtime):
    def __init__(self,args):
        manifest,cfg,root,root_pin=read_controls(args)
        original_args=copy.copy(args);original_args.manifest_sha256=A.B.OLD_PINS["control_manifest.json"]["sha256"]
        D.Runtime.__init__(self,original_args)
        self.resume_args=args;self.configuration=cfg;self.resume_manifest=manifest
        self.root_authority=root;self.root_pin=root_pin;self.held=R.data(cfg)
        self.config=copy.deepcopy(self.config)
        self.config["snapshot"]=copy.deepcopy(cfg["current"])
        self.config.update(expected_modules=7526,expected_registry_fragments=689,
                           expected_lean_files=8220,expected_input_files=8230)
        self.record.update(schema="p196.public-full.completed-run8-execution.v1",
            snapshot=cfg["current"],Root_input=root_pin,continuation_controls=C.file_pin(B.PACKAGE/"controls.json"),
            run8_scope=cfg["original"],validated_prior_compilation_prefix_selected=1239,
            fresh_compilation_suffix_required=6287,required_fresh_same_object_replays=7526,
            required_literal_audits=5,original_replay_credit=0,whole_run8_status="FAILED")
        C.need(self.provider["GITHUB_WORKFLOW"]==WORKFLOW
               and os.environ.get("GITHUB_RUN_NUMBER")==str(root["expected_run_number"])
               and self.provider["GITHUB_RUN_ATTEMPT"]==str(root["expected_attempt"]),"Single selected current execution")
        _,where=self.command(["git","--no-replace-objects","-c","core.hooksPath=/dev/null",
             "-C",str(B.PACKAGE.parents[1]),"cat-file","commit","HEAD"],self.workspace,60,"completed-control-parent")
        commit_raw=(where/"stdout.log").read_bytes()
        commit_id=hashlib.sha1(b"commit "+str(len(commit_raw)).encode()+b"\0"+commit_raw).hexdigest()
        parents=[line[7:].decode("ascii") for line in commit_raw.split(b"\n\n",1)[0].splitlines() if line.startswith(b"parent ")]
        C.need(commit_id==self.provider["GITHUB_SHA"] and parents==root["expected_ci_parents"],
               "Complete current CI commit and genuine selected parents")
        C.atomic(self.evidence/"execution.json",self.record)

    def fixtures(self):
        N.Runtime.fixtures(self)
        self.command([sys.executable,"-I","-B",str(B.PACKAGE/"test_existence.py"),
                      "--out",str(self.evidence/"existence-owned-cases.json")],
                     B.PACKAGE,600,"existence-owned-cases")
        row=B.regular_json(self.evidence/"existence-owned-cases.json")[1]
        C.need(row.get("schema")=="p196.public-native.existence-cases.v1"
               and row.get("status")=="PASSED" and type(row.get("ran")) is int
               and row["ran"]==row["expected"]==20
               and row["failures"]==row["errors"]==row["skipped"]==row["expected_failures"]==row["unexpected_successes"]==[]
               and len(row["methods"])==len(set(row["methods"]))==20
               and row["started"]==row["passed"]==row["methods"]
               and row["unchanged_inputs"] is True and row["cleanup"]=={"killed":[],"remaining":{}},
               "Every exact new real-file/refusal case with all314 antecedent cases retained")
        observation=CaseHelpers.validate_report(row["helper_projection"])
        C.atomic(self.evidence/"case-helper-loading.json",observation,initial=True)
        print(json.dumps({"native_fixture_helper_observation":observation,
                          "whole_report":C.file_pin(self.evidence/"case-helper-loading.json")},sort_keys=True),flush=True)

    def preflight(self):
        C.need(not (self.repo/"lean/.lake").exists(),"Fresh current checkout has no build or replay ledger")
        self.source=self.inputs()
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        self.selection,automatic,self.boundary,self.prior=R.source_boundary(self.configuration,self.held,self.source)
        C.atomic(self.evidence/"compilation-partitions.json",self.selection,initial=True)
        C.atomic(self.evidence/"current-automatic-plan-unselected.json",automatic,initial=True)
        C.atomic(self.evidence/"complete-source-boundary.json",self.boundary,initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],
                     self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
               and body["source_modules_sha256"]==self.source["modules_sha256"]
               and body["source_tree_sha256"]==self.source["source_tree_sha256"]
               and all(body["phases"][key]["status"]=="not-run" for key in ("build","kernel_replay","axioms")),
               "Literal source preflight grants no native credit")
        self.record["source_rules"]=C.file_pin(report);C.atomic(self.evidence/"execution.json",self.record)
        print("PUBLIC_COMPLETED_RUN8_PLAN "+json.dumps({"source":self.source_key(),
          "selection":C.pin(C.encoded(self.selection)),"validated_run8_compilation_prefix":1239,
          "fresh_suffix":6287,"required_fresh_official_replays":7526,"literal_audits":5,
          "automatic_membership_selected":False,"native_acceptance":False},sort_keys=True),flush=True)

    def runtime_unchanged(self):
        D.Runtime.runtime_unchanged(self)
        B.previous_manifest();A.antecedent_inputs()
        C.need({n:C.file_pin(B.PACKAGE/n,16777216) for n in self.resume_manifest["files"]}==self.resume_manifest["files"],
               "Every current source/data/control byte remains literal")
        C.match(B.PACKAGE/"Root-INPUT.json",self.root_pin,1048576)
        return True

    def early(self):
        C.need(self.args.mode=="early" and self.args.partition is None
               and self.provider["GITHUB_JOB"]=="early","Exact uncredited independent-source precheck job")
        complete=self.selection
        selected=R2.early_selection(self.configuration,complete)
        C.atomic(self.evidence/"independent-source-early-selection.json",selected,initial=True)
        original_mode,original_partition=self.args.mode,self.args.partition
        self.selection=selected;self.args.mode="compile";self.args.partition=3
        try:self.prepare(False)
        finally:self.args.mode,self.args.partition=original_mode,original_partition
        phase,_=self.command(S.command(selected,3),self.repo/"lean",
                             min(18480,self.remaining(900)),"independent-source-strict-precheck")
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Early compile creates no acceptance ledger")
        C.need(self.call_evidence()=={},"Early check grants no official replay credit")
        calls=self.current_compilation_calls()
        S.validate_calls(calls,self.runtime["context_body"],selected,3,self.source_key(),self.runtime_key,
                         S.module_pins(self.source["files"]))
        C.need(len(calls)==1 and calls[0]["metadata"]["compilation_module"]==self.configuration["independent_source"]["module"],
               "One actual strict current-source compilation only")
        self.check_after()
        report={"schema":"p196.public-native.independent-source-early-report.v1",
                "status":"PASSED_UNCREDITED_CURRENT_SOURCE_PRECHECK","source":self.source_key(),
                "source_identity":self.configuration["independent_source"]["identity"],
                "full_selection":C.pin(C.encoded(complete)),"early_selection":C.pin(C.encoded(selected)),
                "runtime_key":self.runtime_key,"command":phase,"compile_calls":calls,
                "continuation_compilation_credit":0,"kernel_replay_credit":0,"products_reused":False,
                "current_module_requires_validated_completed_common03_product":True,"Root_native_acceptance":None}
        C.atomic(self.evidence/"independent-source-early-report.json",report,initial=True)
        self.record.update(status=report["status"],early_report=C.file_pin(self.evidence/"independent-source-early-report.json"),
                           fresh_compiled_modules=1,continuation_compilation_credit=0,
                           kernel_replay_acceptance=False,full_native_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)


    def admit(self):
        C.need(self.args.mode=="prefix" and self.args.partition is None
               and self.provider["GITHUB_JOB"]=="prefix","Only the exact completed-run8 prefix admission job")
        self.prepare(False)
        custody_root=self.workspace/"completed-run8-custody"
        acquisition=X.Acquisition(custody_root,self.configuration,self.root_pin,os.environ["P196_ORIGINAL_TOKEN"])
        stage="METADATA_PENDING";barrier=None;old_journal_path=None
        try:
            acquisition.providers()
            products=custody_root/"run8-products";products.mkdir()
            proof=custody_root/"proof";proof.mkdir();(proof/"diagnostics").mkdir();(proof/"inventories").mkdir()
            diagnostic,product=self.configuration["original"]["artifacts"]
            stage="DIAGNOSTIC_REQUEST"
            path,identity=acquisition.archive(diagnostic)
            inventory,first=acquisition.diagnostic_first(path,proof/"diagnostics/prefix",
                              self.held,self.prior,self.runtime_key)
            C.atomic(proof/"inventories"/(str(diagnostic["id"])+".json"),inventory,initial=True)
            C.atomic(proof/"diagnostic-first.json",first,initial=True)
            C.atomic(self.evidence/"run8-diagnostic-first.json",first,initial=True)
            stage="PRODUCT_QUARANTINE_REQUEST"
            path,identity=acquisition.archive(product)
            inventory=X.extract_archive(path,products/product["name"],"prefix-product",set(),self.configuration["artifact_limits"])
            C.atomic(proof/"inventories"/(str(product["id"])+".json"),inventory,initial=True)
            old_journal_path=products/product["name"]/"proof/completed-custody.json"
            custody=acquisition.finish()
            acquisition.token="";os.environ.pop("P196_ORIGINAL_TOKEN",None)
            shutil.copytree(custody_root/"providers",proof/"providers",symlinks=False)
            C.atomic(proof/"completed-custody.json",custody,initial=True)
            stage="COMPLETE_HISTORICAL_JOURNAL_CHECK"
            verified,checks,barrier=R.verify_run8_proof(proof,products,self.configuration,self.held,self.prior,self.runtime_key,X)
            S.same(verified["Root_input"],self.root_pin,"Actual two-run8 acquisition belongs to this genuine current Root grant")
            C.atomic(self.evidence/"run8-journal-closure.json",barrier,initial=True)
            stage="HISTORICAL_JOURNAL_CLOSED_BEFORE_RESTORE"
            prefix=R.restore_run8(products,self.repo/"lean/.lake/build",self.configuration,self.held,
                                 self.prior,self.runtime_key,self.evidence,X)
            C.need(len(prefix["modules"])==1239,"Exactly1239 validated prior compilation memberships")
            C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
            C.atomic(self.evidence/"run8-diagnostic-validation.json",{"jobs":checks,"Root_input":self.root_pin,
                     "validated_prior_compilation_memberships":1239,"inherited_official_replays":0},initial=True)
            C.need(self.call_evidence()=={} and self.current_compilation_calls()==[],
                   "Prefix admission performs no current P196 compile or replay")
            C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"No imported acceptance ledger")
            self.check_after()
            certificate=R.publish_bridge(products,self.workspace/"public-objects",
               self.configuration,self.held,self.source_key(),self.selection,self.runtime_key,self.provider,self.boundary,proof,prefix,barrier)
            stage="PREFIX_VALIDATED_NO_REPLAY_CREDIT"
            self.record.update(status="PASSED_VALIDATED_COMPLETED_RUN8_PREFIX_ONLY",
               run8_custody=C.file_pin(proof/"completed-custody.json"),
               run8_complete_journal_closure=C.file_pin(self.evidence/"run8-journal-closure.json"),
               current_prefix_certificate=C.pin(C.encoded(certificate)),fresh_compiled_modules=0,
               exact_validated_prior_compilation_modules=1239,kernel_replay_acceptance=False,full_native_acceptance=False)
            C.atomic(self.evidence/"execution.json",self.record)
        finally:
            acquisition.token="";os.environ.pop("P196_ORIGINAL_TOKEN",None)
            C.atomic(self.evidence/"run8-current-acquisition.json",copy.deepcopy(acquisition.state))
            retained_journal=None
            if old_journal_path is not None and old_journal_path.is_file() and not old_journal_path.is_symlink():
                body=B.raw(old_journal_path,16777216)
                destination=self.evidence/"run8-original-custody.json"
                with destination.open("xb") as stream:
                    stream.write(body);stream.flush();os.fsync(stream.fileno())
                retained_journal=C.file_pin(destination,16777216)
                S.same(retained_journal,C.pin(body),"Complete original journal exported with its exact bytes")
            C.atomic(self.evidence/"run8-barrier-state.json",
                {"schema":"p196.public-native.completed-run8-barrier-state.v1","stage":stage,
                 "whole_current_acquisition":copy.deepcopy(acquisition.state),
                 "whole_original_journal_export":retained_journal,
                 "historical_journal_closed":barrier is not None,
                 "closure":None if barrier is None else C.pin(C.encoded(barrier)),
                 "current_source":self.configuration["current"],"Root_input":self.root_pin,
                 "kernel_replay_credit":0,"native_acceptance":False})

    def artifact_delivery(self):
        path=Path(self.args.artifact_map).resolve()
        C.need(path.is_relative_to(self.temp) and path.is_file() and not path.is_symlink(),"Owned exact current continuation delivery")
        raw,value=B.regular_json(path,65536)
        value=R.current_delivery(value,self.selection,self.args.partition if self.args.mode=="compile" else S.BATCHES,self.provider)
        C.atomic(self.evidence/"artifact-delivery.json",value,initial=True)
        return value


    def restored_prefix(self,index):
        delivered=self.artifact_delivery();products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned current product staging")
        return R.restore_current(products,self.repo/"lean/.lake/build",self.configuration,self.held,
             self.source_key(),self.selection,index,self.runtime_key,self.provider,self.boundary,
             self.prior,self.evidence,delivered,S.module_pins(self.source["files"]),X,self.root_pin)


    def compile(self):
        index=self.args.partition
        C.need(type(index) is int and 6<=index<S.BATCHES and self.provider["GITHUB_JOB"]==S.job(index),
               "Exact fresh suffix producer only")
        self.prepare(False)
        prefix=self.restored_prefix(index)
        C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
        phase,_=self.command(S.command(self.selection,index),self.repo/"lean",
                              min(18480,self.remaining(900)),"public-shared-compile")
        self.build_phase=phase
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Compilation creates no replay acceptance")
        replays=self.call_evidence();C.need(replays=={},"Compilation jobs grant no P196 replay credit")
        calls=self.current_compilation_calls()
        self.check_after()
        envelope,literal=R.emit_fresh(self.repo/"lean/.lake/build",self.workspace/"public-objects",
            self.configuration,self.selection,index,self.source_key(),self.runtime_key,self.provider,phase,
            prefix,calls,self.runtime["context_body"],S.module_pins(self.source["files"]),prefix["completed_run6_bridge"])
        self.record.update(status="PASSED_PUBLIC_SHARED_BATCH_ONLY",
                           public_artifact_manifest=C.pin(C.encoded(envelope)),
                           literal_current_batch=C.pin(C.encoded(literal)),
                           fresh_compiled_modules=len(self.selection["parts"][index]["targets"]),
                           exact_reused_prerequisites=len(prefix["modules"]),
                           exact_validated_prior_compilation_modules=1239,kernel_replay_acceptance=False,
                           duplicated_current_compilation=0,full_native_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)


    def verify(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="verify","Exact public full verifier job")
        self.prepare(True)
        union=self.restored_prefix(S.BATCHES)
        C.need(set(union["modules"])==set(self.source["modules_sha256"]),"Every current module has one exact original-prefix or fresh-suffix compilation owner")
        C.atomic(self.evidence/"public-object-union.json",union,initial=True)
        ledger=self.repo/"lean/.lake/kernel-replay-ok.json"
        C.need(not ledger.exists() and not ledger.is_symlink(),"No initial replay ledger; every module must be replayed")
        native=self.evidence/"native";native.mkdir(mode=0o700)
        report_path=native/"final-verification.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--report-json",str(report_path)],
                     self.repo,min(18480,self.remaining(1500)),"literal-full-verifier")
        original=C.strict(report_path.read_bytes())
        literals=[];shared_started=None
        for index,audit in enumerate(self.config["audits"]):
            start=time.monotonic()
            if index==3:shared_started=start
            seconds=min(audit["timeout_seconds"],self.remaining(600))
            if index>=3:seconds=min(seconds,300-(start-shared_started))
            C.need(seconds>0,"Exact shared literal-audit step exhausted")
            caller=[s.replace("$ROOT",str(self.repo)) for s in audit["command"][3:]]
            phase,directory=self.command(["lake","env",str(self.audit_entries[audit["name"]]),*caller],
                                         self.repo/"lean",seconds,audit["phase"])
            raw=(directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes()
            observed=C.observe_axioms(raw,audit["endpoints"])
            literals.append({"name":audit["name"],"source":audit["identity"],
                             "original_command":[s.replace("$ROOT",str(self.repo)) for s in audit["command"]],
                             "effective_native_arguments":C.audit_arguments(audit,self.repo,caller),
                             "command":phase,"observed_axioms":observed,"started_monotonic":start,
                             "finished_monotonic":time.monotonic(),"mathematical_scope":audit.get("scope",audit.get("conditional_scope"))})
            C.atomic(self.evidence/"literal-audits.json",{"audits":literals},initial=index==0)
        replay_rows=self.call_evidence()
        C.need(self.current_compilation_calls()==[],"Final full verification recompiles no P196 prerequisite")
        accepted=V.accept(original,self.source,self.config,replay_rows,self.runtime)
        complete_literals=V.literals(literals,self.config["audits"])
        ledger_body=C.strict(ledger.read_bytes())
        C.need(ledger_body==original["phases"]["kernel_replay"]["accepted_module_keys"]
               and len(ledger_body)==self.config["expected_modules"],"Complete fresh replay ledger equals current report")
        build_streams=original["phases"]["build"]["complete_streams"]
        C.need(build_streams["complete"] is True and build_streams["overflow"] is False,"Original build capture complete")
        captured=C.strict((native/"native-build-capture.json").read_bytes())
        C.need(captured==build_streams and captured["argv_exact"] is True
               and captured["cwd"]==str(self.repo/"lean"),"Whole original capture and embedded report agree")
        stream_total=0
        for name in ("stdout","stderr"):
            row=captured["streams"][name]
            C.need(row["path"]=="native-build."+name,"Exact original build-stream path")
            identity={k:row[k] for k in ("bytes","sha256","git_blob")}
            C.match(native/row["path"],identity,16777216)
            stream_total+=identity["bytes"]
        C.need(type(captured["retained_bytes"]) is int and captured["retained_bytes"]==stream_total
               and stream_total<=16777216 and captured["maximum_combined_bytes"]==16777216,
               "Complete original build streams independently rehashed")
        self.check_after()
        self.record.update(status="PASSED_FIXED_PUBLIC_FULL_NATIVE_GATE",
                           full_verifier=C.file_pin(report_path),fresh_replay_ledger=C.file_pin(ledger),
                           accepted_full_scope=accepted,literal_audits=complete_literals,
                           exact_current_workflow_suffix_artifacts_only=True,
                           validated_prior_compilation_modules=1239,
                           fresh_current_compilation_modules=6287,
                           inherited_kernel_replay_credit=0,
                           final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)


    def finish(self,error=None):
        result=D.Runtime.finish(self,error)
        if self.record.get("status") in ("PASSED_VALIDATED_COMPLETED_RUN8_PREFIX_ONLY","PASSED_UNCREDITED_CURRENT_SOURCE_PRECHECK"):
            C.need(error is None and self.record.get("final_cleanup")=={"killed":[],"remaining":{}}
                   and self.record.get("elapsed_seconds",20881)<=20880
                   and self.record.get("full_native_acceptance") is False,"Complete bounded prefix/precheck only")
            return 0
        return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--mode",choices=("early","prefix","compile","verify"),required=True)
    parser.add_argument("--partition",type=int)
    parser.add_argument("--repo",required=True)
    parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    parser.add_argument("--root-sha256",required=True)
    parser.add_argument("--products")
    parser.add_argument("--artifact-map")
    args=parser.parse_args()
    for value in (args.manifest_sha256,args.root_sha256):
        C.need(isinstance(value,str) and re.fullmatch("[0-9a-f]{64}",value),"Externally pinned exact caller identity")
    if args.mode in ("early","prefix"):
        C.need(args.partition is None and args.products is None and args.artifact_map is None,"Exact original prefix CLI")
    elif args.mode=="compile":
        C.need(args.partition in range(6,36) and args.products is not None and args.artifact_map is not None,"Exact fresh suffix CLI")
    else:
        C.need(args.partition is None and args.products is not None and args.artifact_map is not None,"Exact current final verifier CLI")
    runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole literal 20880-second public native budget")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight()
        if args.mode=="early":runtime.early()
        elif args.mode=="prefix":runtime.admit()
        elif args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result

if __name__=="__main__":raise SystemExit(main())
