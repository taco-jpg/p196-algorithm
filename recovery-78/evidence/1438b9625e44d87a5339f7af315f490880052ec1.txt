#!/usr/bin/env python3
"""Explicit all-current clean compilation and fresh official replay; no old restoration."""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import signal
import sys
import time
import traceback

PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={'bytes': 3141, 'sha256': 'ede0f3e5d344f1e27611235fcdf36cda3a888b933843c76635dbf9e793168721', 'git_blob': '852e5014bcff4f8496aed3ed5ff92fbaba4084c3'}
CORE_PIN={'bytes': 30738, 'sha256': '6354a766f3ccf3d127f1d7a653ccc1a427104ee50c6e8d95e6b7a6957c003c6b', 'git_blob': 'eef12f6e044cfec0d4e547ca33c65df39ccb1cf4'}
def bootstrap():
    path=PACKAGE/"clean_bootstrap.py";raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=BOOTSTRAP_PIN or path.is_symlink():raise ValueError("Whole clean bootstrap")
    spec=importlib.util.spec_from_file_location("clean_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,V,D=B.C,B.P,B.S,B.V,B.D
K=B.local_module("clean_core.py",CORE_PIN)

class Runtime(D.Runtime):
    def __init__(self,args):
        original_args=copy.copy(args);original_args.manifest_sha256=B.MANIFEST_PIN["sha256"]
        D.Runtime.__init__(self,original_args);self.args=args
        raw=B.raw_file(PACKAGE/"controls.json")
        C.need(hashlib.sha256(raw).hexdigest()==args.manifest_sha256,"Independently selected clean controls")
        self.clean_manifest=C.strict(raw);self.clean_manifest_pin=C.pin(raw)
        expected={"clean_bootstrap.py","clean_core.py","clean_native.py","clean_delivery.py","test_clean.py",
                  "configuration.json","current-inventory.json","queries.json"}
        C.need(self.clean_manifest["schema"]=="p196.clean7768.control-files.v1"
               and set(self.clean_manifest["files"])==expected,"Complete clean source controls")
        self.clean_before={n:C.file_pin(PACKAGE/n,16777216) for n in expected}
        K.same(self.clean_before,self.clean_manifest["files"],"Every clean current control byte")
        self.clean_config=C.strict((PACKAGE/"configuration.json").read_bytes())
        self.current_inventory=C.strict((PACKAGE/"current-inventory.json").read_bytes())
        self.queries=C.strict((PACKAGE/"queries.json").read_bytes())
        self.selection_scope=K.source_selection(self.clean_config,self.current_inventory,self.queries,self.config)
        K.same(self.clean_config["literal_shared_manifest"],B.MANIFEST_PIN,"Literal public compiler controls")
        K.same(self.clean_config["original_public_input"],D.PINS["public_input.json"],"Literal original toolchain and limits")
        root_raw=B.raw_file(PACKAGE/"Root-INPUT.json",1048576)
        C.need(hashlib.sha256(root_raw).hexdigest()==args.root_sha256,"Independently selected genuine Root input")
        self.Root_pin=C.pin(root_raw);self.Root=C.strict(root_raw)
        K.root_authority(self.Root,self.clean_config,self.clean_manifest_pin,self.clean_before["configuration.json"],self.provider)
        self.config["snapshot"]={k:self.clean_config["source"][k] for k in ("commit","tree","lean_tree")}
        self.config.update(expected_modules=7768,expected_registry_fragments=694,expected_lean_files=8467,expected_input_files=8477)
        self.record.update(schema="p196.clean7768.execution.v1",snapshot=self.config["snapshot"],
          clean_mode="CLEAN_ALL_CURRENT_MODULES",clean_controls=self.clean_manifest_pin,Root_input=self.Root_pin,
          historical_endpoint_requests=0,historical_object_reuse=0,inherited_replay_credit=0)
        C.atomic(self.evidence/"execution.json",self.record)
        self.observe_controls("before")
        _,observed=self.command(["git","--no-replace-objects","-C",str(PACKAGE.parent.parent),"cat-file","-p",self.provider["GITHUB_SHA"]],
                                self.workspace,60,"clean-ci-parents")
        parents=K.commit_parents((observed/"stdout.log").read_bytes())
        C.need(parents==[self.Root["ci_parent"],self.Root["source"]["commit"]],"Exact genuine clean CI and canonical-source parents")
        self.owned_objects=None;self.clean_barrier=None

    def observe_controls(self,when):
        B.shared_manifest()
        got={n:C.file_pin(PACKAGE/n,16777216) for n in self.clean_manifest["files"]}
        K.same(got,self.clean_before,"All current clean controls remain literal")
        C.match(PACKAGE/"Root-INPUT.json",self.Root_pin,1048576)
        return C.atomic(self.evidence/("clean-controls-"+when+".json"),
          {"controls":self.clean_manifest_pin,"Root_input":self.Root_pin,"files":got},initial=True)

    def runtime_unchanged(self):
        D.Runtime.runtime_unchanged(self)
        B.shared_manifest()
        K.same({n:C.file_pin(PACKAGE/n,16777216) for n in self.clean_manifest["files"]},self.clean_before,
               "Whole clean controls unchanged across native work")
        C.match(PACKAGE/"Root-INPUT.json",self.Root_pin,1048576)
        return True

    def fixtures(self):
        D.Runtime.fixtures(self)
        self.command([sys.executable,"-I","-B",str(PACKAGE/"test_clean.py"),"--out",str(self.evidence/"clean-owned-cases.json")],
                     PACKAGE,180,"clean-owned-cases")
        row=C.strict((self.evidence/"clean-owned-cases.json").read_bytes())
        C.need(row["schema"]=="p196.clean7768.owned-cases.v1" and row["status"]=="PASSED"
               and type(row["ran"]) is int and row["ran"]==row["expected"]==40
               and len(set(row["methods"]))==40 and not row["errors"] and not row["failures"] and not row["skipped"],
               "All40 clean boundary fixtures without filters or inherited fixture imports")

    def preflight(self):
        C.need(not (self.repo/"lean/.lake").exists() and not (self.repo/"lean/.lake").is_symlink(),"Clean source has no prior objects or replay ledger")
        self.source=self.inputs();K.same(self.source["files"],self.current_inventory,"Every exact current native input")
        C.need(self.git("rev-parse","HEAD:lean/P196").decode().strip()==self.clean_config["source"]["P196_tree"],"Exact complete current P196 tree")
        self.selection=S.plan(set(self.source["modules_sha256"]),self.source["graph"],self.source["weights"])
        C.need(self.selection["module_count"]==self.selection["scheduled_compilation_memberships"]==7768
               and self.selection["duplicated_compilation_memberships"]==0 and len(self.selection["parts"])==36,
               "All7768 freshly scheduled exactly once")
        C.atomic(self.evidence/"compilation-partitions.json",self.selection,initial=True)
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
               and body["source_modules_sha256"]==self.source["modules_sha256"] and body["source_tree_sha256"]==self.source["source_tree_sha256"]
               and all(body["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),"Literal complete current source preflight")
        self.record.update(source=self.source_key(),source_rules=C.file_pin(report),schedule=C.pin(C.encoded(self.selection)))
        C.atomic(self.evidence/"execution.json",self.record)

    def check_after(self):
        D.Runtime.check_after(self);self.observe_controls("after")

    def clean_restore(self,index):
        delivered=self.artifact_delivery();products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned same-run staging only")
        prefix,barrier=K.restore(products,self.repo/"lean/.lake/build",self.workspace/"validated-products",self.selection,index,
          self.source_key(),self.runtime_key,self.provider,self.config["public_handoff"],self.evidence,delivered,
          self.Root_pin,self.clean_manifest_pin,self.clean_before["configuration.json"],self.source["files"],self.queries,self.config["toolchain"])
        self.clean_barrier=barrier
        return prefix

    def compile(self):
        index=self.args.partition
        C.need(type(index) is int and 0<=index<S.BATCHES and self.provider["GITHUB_JOB"]==S.job(index),"Exact clean producer job")
        self.prepare(False);prefix=self.clean_restore(index)
        C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
        phase,_=self.command(S.command(self.selection,index),self.repo/"lean",min(18480,self.remaining(900)),"public-shared-compile")
        self.build_phase=phase;own=S.part(self.selection,index)["targets"]
        objects=K.object_rows(self.repo,own,self.config["toolchain"])
        querydir=self.workspace/"current-types";querydir.mkdir(mode=0o700)
        retained=self.evidence/"query-sources";retained.mkdir(mode=0o700);records=[]
        for ordinal,row in K.query_rows(self.queries,self.selection,index):
            raw=K.type_audit(row);path=querydir/("Types%03d.lean"%ordinal)
            path.write_bytes(raw);(retained/path.name).write_bytes(raw)
            observed,directory=self.command(["lake","env","lean",str(path)],self.repo/"lean",min(1205,self.remaining(600)),"public-types-%03d"%ordinal)
            C.need(path.read_bytes()==raw,"Whole query source unchanged")
            axioms=C.observe_axioms((directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes(),row["public_declarations"])
            records.append({"index":ordinal,"module":row["module"],"source":row["source"],"query":C.pin(raw),
                            "public_names":row["public_declarations"],"phase":observed,"observed_axioms":axioms})
        queryproof={"schema":"p196.clean7768.public-queries.v1","partition":index,"records":records,
                    "modules":len(records),"public_queries":sum(len(r["public_names"]) for r in records)}
        querypin=C.atomic(self.evidence/"public-types-and-axioms.json",queryproof,initial=True)
        K.same(K.object_rows(self.repo,own,self.config["toolchain"]),objects,"Current fresh objects/traces/keys unchanged across queries")
        self.owned_objects=objects;C.atomic(self.evidence/"current-owned-objects.json",objects,initial=True)
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Compiling/querying grants no replay ledger")
        C.need(self.call_evidence()=={},"No compilation or query is promoted to official replay")
        calls=self.current_compilation_calls();self.check_after()
        result=S.emit(self.repo/"lean/.lake/build",self.workspace/"public-objects",self.selection,index,self.source_key(),self.runtime_key,
                      self.provider,phase,self.config["public_handoff"],prefix,calls,self.runtime["context_body"],S.module_pins(self.source["files"]))
        self.record.update(status="PASSED_CLEAN_BATCH_ONLY",public_artifact_manifest=C.pin(C.encoded(result)),
                           public_type_and_axiom_queries=querypin,fresh_compiled_modules=len(own),
                           exact_same_run_prerequisites=len(prefix["modules"]),kernel_replay_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)

    def verify(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="verify","Exact clean final verifier")
        self.prepare(True);union=self.clean_restore(S.BATCHES)
        C.need(set(union["modules"])==set(self.source["modules_sha256"]),"Complete fresh current object family")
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
        K.same(K.object_rows(self.repo,self.source["modules_sha256"],self.config["toolchain"]),self.clean_barrier["objects"],
               "All7768 objects/traces/replay keys equal their fresh producers after every replay and audit")
        self.record.update(status="PASSED_CLEAN_CURRENT_7768_NATIVE_GATE",full_verifier=C.file_pin(report_path),
          fresh_replay_ledger=C.file_pin(ledger),accepted_full_scope=accepted,literal_audits=complete_literals,
          fresh_compilations=7768,fresh_replays=7768,public_queries=1031,current_object_family=7768,
          inherited_replay_credit=0,final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)

    def finish(self,error=None):
        D.Runtime.finish(self,error)
        if self.record["status"]=="PASSED_CLEAN_BATCH_ONLY":
            try:
                manifest=K.seal_product(self.workspace/"public-objects",self.evidence,self.Root_pin,
                  self.clean_manifest_pin,self.clean_before["configuration.json"],self.owned_objects)
                print("CLEAN_CURRENT_PRODUCT "+json.dumps({"manifest":manifest,"partition":self.args.partition,"native_acceptance":False},sort_keys=True),flush=True)
            except BaseException as failure:
                self.record.update(status="FAILED_OR_INCOMPLETE",seal_error={"type":type(failure).__name__,"message":str(failure)})
                C.atomic(self.evidence/"execution.json",self.record)
                C.atomic(self.workspace/"diagnostic-census.json",self.diagnostics())
        print("PUBLIC_P196_CLEAN7768_RESULT "+json.dumps({"status":self.record["status"],"mode":self.args.mode,
          "partition":self.args.partition,"source":self.clean_config["source"],"execution":C.file_pin(self.evidence/"execution.json"),
          "historical_endpoint_requests":0,"Root_acceptance":None},sort_keys=True),flush=True)
        return 0 if self.record["status"] in ("PASSED_CLEAN_BATCH_ONLY","PASSED_CLEAN_CURRENT_7768_NATIVE_GATE") else 1

def main():
    p=argparse.ArgumentParser();p.add_argument("--mode",choices=("compile","verify"),required=True)
    p.add_argument("--clean-all-current",action="store_true",required=True);p.add_argument("--partition",type=int)
    for name in ("repo","evidence","manifest-sha256","root-sha256","products","artifact-map"):
        p.add_argument("--"+name,required=True)
    args=p.parse_args()
    C.need((args.mode=="compile" and type(args.partition) is int and args.partition in range(36))
           or (args.mode=="verify" and args.partition is None),"Exact clean stage domain")
    for value in (args.manifest_sha256,args.root_sha256):C.need(re.fullmatch(r"[0-9a-f]{64}",value),"Independent whole source authority")
    runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole unchanged20880-second clean bound")
    signal.signal(signal.SIGALRM,deadline);signal.signal(signal.SIGTERM,deadline);signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight()
        if args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result
if __name__=="__main__":raise SystemExit(main())
