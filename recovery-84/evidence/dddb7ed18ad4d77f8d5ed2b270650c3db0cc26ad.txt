#!/usr/bin/env python3
"""Validate four completed original products, compile the remaining current32 batches, replay all7768."""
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
BOOTSTRAP_PIN={"bytes":4832,"sha256":"bdd73231017c7e879e5cab1747dfb79440348cac5380606ca753d4f29aeddbae","git_blob":"4f8f3f21d69ddaebb4d2145b91b1d27ffd8d9913"}
CORE_PIN={"bytes":46304,"sha256":"cd625da28084fc6be6c5d3665350ace83bbcc0a092ede41cfcb9878a67ee4eb0","git_blob":"92c4a486a275112103f3ac4684ae5e460c7c7c4e"}
def bootstrap():
    p=PACKAGE/"resume_bootstrap.py";raw=p.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if p.is_symlink() or actual!=BOOTSTRAP_PIN:raise ValueError("Whole resumed bootstrap")
    spec=importlib.util.spec_from_file_location("resume_native_bootstrap",p);value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,V,D,K=B.C,B.P,B.S,B.V,B.D,B.K
R=B.local_module("resume_core.py",CORE_PIN)
class Runtime(D.Runtime):
    def __init__(self,args):
        original_args=copy.copy(args);original_args.manifest_sha256=B.CURRENT_MANIFEST_PIN["sha256"]
        D.Runtime.__init__(self,original_args);self.args=args
        raw=B.B.raw_file(PACKAGE/"controls.json")
        C.need(hashlib.sha256(raw).hexdigest()==args.manifest_sha256,"Independently selected complete resumed controls")
        self.resume_manifest=C.strict(raw);self.resume_manifest_pin=C.pin(raw)
        expected={"antecedents/public-p196-clean7768/Root-INPUT.json","antecedents/public-p196-clean7768/clean_bootstrap.py","antecedents/public-p196-clean7768/clean_core.py","antecedents/public-p196-clean7768/clean_delivery.py","antecedents/public-p196-clean7768/clean_native.py","antecedents/public-p196-clean7768/configuration.json","antecedents/public-p196-clean7768/controls.json","antecedents/public-p196-clean7768/current-inventory.json","antecedents/public-p196-clean7768/queries.json","antecedents/public-p196-clean7768/test_clean.py","antecedents/public-p196-shared/control_manifest.json","antecedents/public-p196-shared/public_common.py","antecedents/public-p196-shared/public_full_verify.py","antecedents/public-p196-shared/public_input.json","antecedents/public-p196-shared/public_native_call.py","antecedents/public-p196-shared/public_products.py","antecedents/public-p196-shared/public_report.py","antecedents/public-p196-shared/public_schedule.py","antecedents/public-p196-shared/public_shared_delivery.py","antecedents/public-p196-shared/test_public_full.py","antecedents/public-p196-shared/test_public_schedule.py","configuration.json","current-inventory.json","public_common.py","recover_common04.py","resume_bootstrap.py","resume_core.py","resume_delivery.py","resume_native.py","resume_transport.py","retained-selection.json","runtime/control_manifest.json","runtime/public_common.py","runtime/public_full_verify.py","runtime/public_input.json","runtime/public_native_call.py","runtime/public_products.py","runtime/public_report.py","runtime/public_schedule.py","runtime/public_shared_delivery.py","runtime/test_public_full.py","runtime/test_public_schedule.py","test_resume.py"}
        C.need(self.resume_manifest["schema"]=="p196.resume7768.control-files.v1" and set(self.resume_manifest["files"])==expected,"Complete resumed source control domain")
        self.resume_before={n:C.file_pin(PACKAGE/n,16777216) for n in expected}
        R.same(self.resume_before,self.resume_manifest["files"],"Every whole resumed control")
        self.resume_config=C.strict((PACKAGE/"configuration.json").read_bytes())
        self.current_inventory=C.strict((PACKAGE/"current-inventory.json").read_bytes())
        self.retained_selection=C.strict((PACKAGE/"retained-selection.json").read_bytes())
        C.match(B.CLEAN/"controls.json",self.retained_selection["controls"],1048576)
        self.old_manifest=C.strict((B.CLEAN/"controls.json").read_bytes())
        C.need(self.old_manifest["schema"]=="p196.clean7768.control-files.v1","Exact unchanged clean antecedent schema")
        self.old_before={n:C.file_pin(B.CLEAN/n,16777216) for n in self.old_manifest["files"]}
        R.same(self.old_before,self.old_manifest["files"],"Every unchanged clean antecedent body")
        self.old_config=C.strict((B.CLEAN/"configuration.json").read_bytes())
        self.old_inventory=C.strict((B.CLEAN/"current-inventory.json").read_bytes())
        self.queries=C.strict((B.CLEAN/"queries.json").read_bytes())
        C.match(B.CLEAN/"Root-INPUT.json",self.retained_selection["Root_input"],1048576)
        self.old_Root=C.strict((B.CLEAN/"Root-INPUT.json").read_bytes())
        self.selection_scope=R.source_selection(self.resume_config,self.current_inventory,self.queries,self.old_config,self.old_inventory,
                                                self.old_Root,self.retained_selection,self.config)
        root_raw=B.B.raw_file(PACKAGE/"Root-INPUT.json",1048576)
        C.need(hashlib.sha256(root_raw).hexdigest()==args.root_sha256,"Independently selected genuine current Root")
        self.Root=C.strict(root_raw);self.Root_pin=C.pin(root_raw)
        R.root_authority(self.Root,self.resume_config,self.resume_manifest_pin,self.resume_before["configuration.json"],self.provider,self.retained_selection)
        self.config["snapshot"]={k:self.resume_config["source"][k] for k in ("commit","tree","lean_tree")}
        self.config.update(expected_modules=7768,expected_registry_fragments=694,expected_lean_files=8467,expected_input_files=8477)
        self.record.update(schema="p196.resume7768.execution.v1",snapshot=self.config["snapshot"],resume_mode=R.SOURCE_MODE,
          resume_controls=self.resume_manifest_pin,Root_input=self.Root_pin,current_runtime=self.resume_config["current_runtime"],historical_endpoint_requests=0,
          historical_object_reuse=0,inherited_replay_credit=0,full_scope_acceptance=False)
        self.owned_objects=None;self.resume_barrier=None;self.retained_bridge_pin=None
        self.prefix_original_barrier=None;self.prefix_custody=None
        C.atomic(self.evidence/"execution.json",self.record);self.observe_controls("before")
        _,observed=self.command(["git","--no-replace-objects","-C",str(PACKAGE.parent.parent),"cat-file","-p",self.provider["GITHUB_SHA"]],
                                self.workspace,60,"resume-ci-parents")
        C.need(K.commit_parents((observed/"stdout.log").read_bytes())==[self.Root["ci_parent"],self.Root["source"]["commit"]],
               "Exact current CI basis and isolated source parents")
    def observe_controls(self,when):
        B.B.shared_manifest();B.current_shared_manifest()
        got={n:C.file_pin(PACKAGE/n,16777216) for n in self.resume_manifest["files"]}
        R.same(got,self.resume_before,"All resumed controls remain literal")
        R.same({n:C.file_pin(B.CLEAN/n,16777216) for n in self.old_manifest["files"]},self.old_before,"All clean antecedents remain literal")
        C.match(B.CLEAN/"controls.json",self.retained_selection["controls"],1048576)
        C.match(B.CLEAN/"Root-INPUT.json",self.retained_selection["Root_input"],1048576)
        C.match(PACKAGE/"Root-INPUT.json",self.Root_pin,1048576)
        C.atomic(self.evidence/("antecedent-controls-"+when+".json"),
          {"controls":self.retained_selection["controls"],"Root_input":self.retained_selection["Root_input"],"files":self.old_before},initial=True)
        return C.atomic(self.evidence/("resume-controls-"+when+".json"),
          {"controls":self.resume_manifest_pin,"Root_input":self.Root_pin,"files":got},initial=True)
    def runtime_unchanged(self):
        D.Runtime.runtime_unchanged(self);B.B.shared_manifest();B.current_shared_manifest()
        R.same({n:C.file_pin(PACKAGE/n,16777216) for n in self.resume_manifest["files"]},self.resume_before,"Whole resumed source unchanged")
        R.same({n:C.file_pin(B.CLEAN/n,16777216) for n in self.old_manifest["files"]},self.old_before,"Whole original clean source unchanged")
        C.match(B.CLEAN/"controls.json",self.retained_selection["controls"],1048576)
        C.match(B.CLEAN/"Root-INPUT.json",self.retained_selection["Root_input"],1048576)
        C.match(PACKAGE/"Root-INPUT.json",self.Root_pin,1048576)
        return True
    def fixtures(self):
        D.Runtime.fixtures(self)
        for path,output,schema,count,name in (
          (B.CLEAN/"test_clean.py","clean-owned-cases.json","p196.clean7768.owned-cases.v1",40,"clean-owned-cases"),
          (PACKAGE/"test_resume.py","resume-owned-cases.json","p196.resume7768.owned-cases.v1",40,"resume-owned-cases")):
            self.command([sys.executable,"-I","-B",str(path),"--out",str(self.evidence/output)],path.parent,180,name)
            row=C.strict((self.evidence/output).read_bytes())
            C.need(row["schema"]==schema and row["status"]=="PASSED" and type(row["ran"]) is int
               and row["ran"]==row["expected"]==count and len(set(row["methods"]))==count
               and not row["errors"] and not row["failures"] and not row["skipped"],"All original105 and new40 unfiltered cases before any original request")
    def preflight(self):
        C.need(not (self.repo/"lean/.lake").exists() and not (self.repo/"lean/.lake").is_symlink(),"No unselected initial objects or replay ledger")
        self.source=self.inputs();R.same(self.source["files"],self.current_inventory,"Every exact current native input")
        C.need(self.git("rev-parse","HEAD:lean/P196").decode().strip()==self.resume_config["source"]["P196_tree"],"Whole exact current P196 subtree")
        C.need(K.commit_parents(self.git("cat-file","-p","HEAD"))==[self.retained_selection["source"]["commit"]],"Sole original104 parent of the isolated source")
        self.selection=S.plan(set(self.source["modules_sha256"]),self.source["graph"],self.source["weights"])
        self.source_correspondence=R.source_bridge(self.source,self.selection,self.resume_config,self.retained_selection,self.old_inventory)
        C.atomic(self.evidence/"source-correspondence.json",self.source_correspondence,initial=True)
        C.atomic(self.evidence/"compilation-partitions.json",self.selection,initial=True)
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
           and body["source_modules_sha256"]==self.source["modules_sha256"] and body["source_tree_sha256"]==self.source["source_tree_sha256"]
           and all(body["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),"Literal complete current source preflight")
        self.record.update(source=self.source_key(),source_rules=C.file_pin(report),schedule=C.pin(C.encoded(self.selection)),
                           source_correspondence=C.pin(C.encoded(self.source_correspondence)))
        C.atomic(self.evidence/"execution.json",self.record)
    def check_after(self):
        D.Runtime.check_after(self);self.observe_controls("after")
    def artifact_delivery(self):
        path=Path(self.args.artifact_map).resolve()
        C.need(path.is_relative_to(self.temp) and path.is_file() and not path.is_symlink(),"Owned exact current artifact delivery")
        value=R.current_delivery(path.read_bytes(),self.selection,self.args.partition if self.args.mode=="compile" else S.BATCHES,self.provider)
        C.atomic(self.evidence/"artifact-delivery.json",value,initial=True);return value
    def resume_restore(self,index):
        delivered=self.artifact_delivery();products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned current-product staging")
        prefix,barrier=R.restore(products,self.repo/"lean/.lake/build",self.selection,index,self.source_key(),self.source_correspondence,
          self.runtime_key,self.provider,self.config["public_handoff"],self.evidence,delivered,self.Root,self.Root_pin,
          self.resume_manifest_pin,self.resume_before["configuration.json"],self.source["files"],self.old_inventory,
          self.queries,self.config["toolchain"],self.retained_selection)
        self.resume_barrier=barrier;self.retained_bridge_pin=barrier["retained_bridge"]
        self.record.update(retained_bridge=self.retained_bridge_pin,
           prerequisite_barrier=C.file_pin(self.evidence/"resume-prerequisite-barrier.json",16777216),
           historical_object_reuse=871,historical_endpoint_requests=0)
        C.atomic(self.evidence/"execution.json",self.record);return prefix


    def run_queries(self,rows,retained=False,index=None):
        querydir=self.workspace/"current-types";querydir.mkdir(mode=0o700)
        copies=self.evidence/"query-sources";copies.mkdir(mode=0o700);records=[]
        for ordinal,row in rows:
            raw=K.type_audit(row);path=querydir/("Types%03d.lean"%ordinal)
            path.write_bytes(raw);(copies/path.name).write_bytes(raw)
            observed,directory=self.command(["lake","env","lean",str(path)],self.repo/"lean",min(1205,self.remaining(600)),"public-types-%03d"%ordinal)
            C.need(path.read_bytes()==raw,"Whole query source unchanged")
            axioms=C.observe_axioms((directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes(),row["public_declarations"])
            records.append({"index":ordinal,"module":row["module"],"source":row["source"],"query":C.pin(raw),
                            "public_names":row["public_declarations"],"phase":observed,"observed_axioms":axioms})
        body={"schema":"p196.resume7768.retained-public-queries.v1" if retained else "p196.clean7768.public-queries.v1",
              "records":records,"modules":len(records),"public_queries":sum(len(r["public_names"]) for r in records)}
        if retained:body["partitions"]=[0,1,2,3]
        else:body["partition"]=index
        if retained:C.need(body["modules"]==3 and body["public_queries"]==9,"Freshly rerun all retained prefix queries")
        return C.atomic(self.evidence/"public-types-and-axioms.json",body,initial=True)
    def retained(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="retained","Exact new original-prefix consumer job")
        self.prepare(False);R.same(self.runtime_key,self.retained_selection["runtime_key"],"Identical official runtime before any original acquisition")
        bridge=self.workspace/"retained-bridge";bridge.mkdir(mode=0o700)
        token=os.environ.pop("P196_RESUME_ARCHIVE_TOKEN","")
        self.prefix_custody=R.T.acquire_four(bridge/"acquisition",bridge/"products",self.retained_selection,self.Root,token);token=""
        custody_pin=C.atomic(self.evidence/"closed-original-custody.json",self.prefix_custody,initial=True)
        C.atomic(bridge/"source-bridge.json",self.source_correspondence,initial=True)
        old,custody=R.validate_retained_products(bridge/"products",bridge/"acquisition",self.retained_selection,self.Root,self.selection,
           self.runtime_key,self.old_inventory,self.queries,self.config["toolchain"],self.config["public_handoff"])
        R.same(custody,self.prefix_custody,"Complete closed original journals repeated before restoration")
        self.prefix_original_barrier=old;C.atomic(bridge/"old-prefix-barrier.json",old,initial=True)
        directories={i:bridge/"products"/self.retained_selection["parts"][i]["artifact"]["name"] for i in range(4)}
        rows={i:K.bounded_json(directories[i]/"manifest.json",S.MANIFEST_CAP)[1]["files"] for i in range(4)}
        R.install_payloads(self.repo/"lean/.lake/build",directories,S.prefix_rows(rows,range(4)),old["modules"],old["objects"],
                           self.config["public_handoff"],self.config["toolchain"])
        self.record.update(historical_endpoint_requests=4,historical_object_reuse=871,closed_original_custody=custody_pin)
        C.atomic(self.evidence/"execution.json",self.record)
        querypin=self.run_queries([(i,row) for i,row in enumerate(self.queries) if self.selection["module_owners"][row["module"]]<4],retained=True)
        R.same(K.object_rows(self.repo,old["modules"],self.config["toolchain"]),old["objects"],"All original objects/traces/keys literal after current queries")
        self.owned_objects=old["objects"];C.atomic(self.evidence/"current-owned-objects.json",self.owned_objects,initial=True)
        C.need(self.current_compilation_calls()==[] and self.call_evidence()=={},"Prefix query refresh grants no compilation or replay credit")
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"No inherited or query-created replay ledger")
        self.check_after()
        self.record.update(status="PASSED_REVALIDATED_PREFIX_ONLY",fresh_compiled_modules=0,fresh_public_queries=9,
          public_type_and_axiom_queries=querypin,retained_compilations=871,kernel_replay_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)
    def compile(self):
        index=self.args.partition
        C.need(type(index) is int and 4<=index<S.BATCHES and self.provider["GITHUB_JOB"]==S.job(index),"Exact remaining current producer job")
        self.prepare(False);prefix=self.resume_restore(index)
        C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
        phase,_=self.command(S.command(self.selection,index),self.repo/"lean",min(18480,self.remaining(900)),"public-shared-compile")
        self.build_phase=phase;own=S.part(self.selection,index)["targets"]
        objects=K.object_rows(self.repo,own,self.config["toolchain"])
        querypin=self.run_queries(K.query_rows(self.queries,self.selection,index),index=index)
        R.same(K.object_rows(self.repo,own,self.config["toolchain"]),objects,"Fresh current objects/traces/keys unchanged across queries")
        self.owned_objects=objects;C.atomic(self.evidence/"current-owned-objects.json",objects,initial=True)
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Compiling/querying grants no replay ledger")
        C.need(self.call_evidence()=={},"No compilation or query is promoted to official replay")
        calls=self.current_compilation_calls();self.check_after()
        result=S.emit(self.repo/"lean/.lake/build",self.workspace/"public-objects",self.selection,index,self.source_key(),self.runtime_key,
                      self.provider,phase,self.config["public_handoff"],prefix,calls,self.runtime["context_body"],S.module_pins(self.source["files"]))
        self.record.update(status="PASSED_CURRENT_SUFFIX_BATCH_ONLY",public_artifact_manifest=C.pin(C.encoded(result)),
          public_type_and_axiom_queries=querypin,fresh_compiled_modules=len(own),
          exact_prerequisite_objects=len(prefix["modules"]),retained_prefix_compilations=871,kernel_replay_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)

    def verify(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="verify","Exact resumed final verifier")
        self.prepare(True);union=self.resume_restore(S.BATCHES)
        C.need(set(union["modules"])==set(self.source["modules_sha256"]),"Complete current family from871 validated and6897 fresh compilations")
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
        K.same(K.object_rows(self.repo,self.source["modules_sha256"],self.config["toolchain"]),self.resume_barrier["objects"],
               "All7768 objects/traces/replay keys equal their explicitly validated producers after every replay and audit")
        self.record.update(status="PASSED_RESUMED_CURRENT_7768_NATIVE_GATE",full_verifier=C.file_pin(report_path),
          fresh_replay_ledger=C.file_pin(ledger),accepted_full_scope=accepted,literal_audits=complete_literals,
          retained_compilations=871,fresh_compilations=6897,fresh_replays=7768,fresh_public_queries=1031,current_object_family=7768,
          inherited_replay_credit=0,final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)


    def capture_acquisition_state(self):
        folder=self.workspace/"retained-bridge/acquisition";rows={}
        if folder.exists():
            C.need(folder.is_dir() and not folder.is_symlink(),"Ordinary retained acquisition observation")
            for i in range(4):
                path=folder/("part%02d"%i)/"acquisition.json"
                if path.exists():
                    raw,value=K.bounded_json(path,1048576)
                    rows[str(i)]={"identity":C.pin(raw),"complete_journal":value}
        return C.atomic(self.evidence/"current-original-acquisition-observation.json",
          {"schema":"p196.resume7768.original-acquisition-observation.v1","mode":self.args.mode,"journals":rows,
           "retry_authorized":False,"original_LOG_requests":0,"full_scope_acceptance":False},initial=True)
    def finish(self,error=None):
        os.environ.pop("P196_RESUME_ARCHIVE_TOKEN",None)
        try:self.record["complete_original_journal_observation"]=self.capture_acquisition_state()
        except BaseException as failure:
            error=error or failure
            self.record["original_journal_observation_error"]={"type":type(failure).__name__,"message":str(failure)}
        D.Runtime.finish(self,error)
        try:
            if self.record["status"]=="PASSED_REVALIDATED_PREFIX_ONLY":
                manifest=R.seal_bridge(self.workspace/"retained-bridge",self.evidence,self.retained_selection,
                   self.source_correspondence,self.provider,self.Root_pin,self.resume_manifest_pin,
                   self.resume_before["configuration.json"],self.prefix_original_barrier,self.prefix_custody)
                print("RESUME_CURRENT_PREFIX "+json.dumps({"manifest":manifest,"retained_compilations":871,
                  "fresh_compilations":0,"fresh_public_queries":9,"inherited_replay_credit":0,"native_acceptance":False},sort_keys=True),flush=True)
            elif self.record["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY":
                manifest=R.seal_product(self.workspace/"public-objects",self.evidence,self.Root_pin,self.resume_manifest_pin,
                   self.resume_before["configuration.json"],self.owned_objects,self.retained_bridge_pin)
                print("RESUME_CURRENT_PRODUCT "+json.dumps({"manifest":manifest,"partition":self.args.partition,"native_acceptance":False},sort_keys=True),flush=True)
        except BaseException as failure:
            self.record.update(status="FAILED_OR_INCOMPLETE",seal_error={"type":type(failure).__name__,"message":str(failure)})
            C.atomic(self.evidence/"execution.json",self.record)
            path=self.workspace/"diagnostic-census.json";C.atomic(path,self.diagnostics(),initial=not path.exists())
        print("PUBLIC_P196_RESUME7768_RESULT "+json.dumps({"status":self.record["status"],"mode":self.args.mode,
          "partition":self.args.partition,"source":self.resume_config["source"],"execution":C.file_pin(self.evidence/"execution.json"),
          "inherited_replay_credit":0,"Root_acceptance":None,"final_repository_acceptance":False},sort_keys=True),flush=True)
        return 0 if self.record["status"] in ("PASSED_REVALIDATED_PREFIX_ONLY","PASSED_CURRENT_SUFFIX_BATCH_ONLY","PASSED_RESUMED_CURRENT_7768_NATIVE_GATE") else 1
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--mode",choices=("retained","compile","verify"),required=True)
    parser.add_argument("--resume-exact-prefix",action="store_true",required=True);parser.add_argument("--partition",type=int)
    for name in ("repo","evidence","manifest-sha256","root-sha256","products","artifact-map"):parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    C.need((args.mode=="compile" and type(args.partition) is int and 4<=args.partition<S.BATCHES)
       or (args.mode in ("retained","verify") and args.partition is None),"Exact prefix32suffix/final stage domain")
    for value in (args.manifest_sha256,args.root_sha256):C.need(re.fullmatch(r"[0-9a-f]{64}",value),"Independent whole runtime authority")
    runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole unchanged20880-second resumed bound")
    signal.signal(signal.SIGALRM,deadline);signal.signal(signal.SIGTERM,deadline);signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight()
        if args.mode=="retained":runtime.retained()
        elif args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    os.environ.pop("P196_RESUME_ARCHIVE_TOKEN",None)
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result
if __name__=="__main__":raise SystemExit(main())
