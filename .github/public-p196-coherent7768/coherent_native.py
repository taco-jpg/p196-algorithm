#!/usr/bin/env python3
"""Two same-run stages, one unchanged old object family, and every current official replay."""
from pathlib import Path
import argparse
import copy
import gzip
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import signal
import stat
import sys
import tarfile
import time
import traceback

PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={'bytes': 3771, 'sha256': '7683374de9ac4995a81d7a76b72fe40a8c7c08ba43e54476a330789047830646', 'git_blob': '3f6430b792b2969e1cf359b02f1b7b2b211045d0'}
CORE_PIN={'bytes': 43658, 'sha256': 'b61c128aaa518a5c315cb320650d8125f322ccec79085fb0a12f45a29342d556', 'git_blob': '3c419fd0822d761a8a3e7c2a2441251a6e54cb88'}
def bootstrap():
    p=PACKAGE/"coherent_bootstrap.py"
    if p.is_symlink() or not p.is_file() or p.stat().st_size>1048576:raise ValueError("Ordinary current bootstrap")
    raw=p.read_bytes()
    got={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if got!=BOOTSTRAP_PIN:raise ValueError("Exact current bootstrap")
    spec=importlib.util.spec_from_file_location("coherent_bootstrap",p)
    b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
    if p.read_bytes()!=raw:raise ValueError("Bootstrap changed during import")
    return b
B=bootstrap();N,C,P,S,V,D,R,X=B.N,B.C,B.P,B.S,B.V,B.D,B.R,B.X
K=B.local_module("coherent_core.py",CORE_PIN)
PINS=D.PINS
WORKFLOW=N.WORKFLOW
FILES={"coherent_bootstrap.py","coherent_core.py","coherent_native.py","coherent_delivery.py",
       "test_coherent.py","configuration.json","selection.json","current-inventory.json","old-inventory.json"}

def root_authority(root,configuration,manifest_pin,old_root,old_root_pin):
    keys={"schema","status","repository","branch","current","selection","configuration","controls",
          "old_Root_input","old_controls","expected_ci_parents","expected_workflow","expected_run_number","expected_attempt",
          "compile_job","verify_job","fresh_compilations","fresh_official_replays","public_queries","literal_audits",
          "old_source_runtime_scope_unchanged","strict_object_trace_key_equality","original_endpoint_requests_authorized",
          "Root_acceptance","ref_writes","root_review"}
    C.need(isinstance(root,dict) and set(root)==keys and root["schema"]=="p196.coherent7768.Root-input.v1"
           and root["status"]=="ROOT_SELECTED_SAME_RUN_CURRENT7768_CONTINUATION","Genuine externally pinned exact current Root input")
    for key,want in (("repository",configuration["repository"]),("branch",configuration["branch"]),
                     ("current",configuration["current"]),("selection",configuration["selection"]),
                     ("configuration",C.pin(C.encoded(configuration))),("controls",manifest_pin),
                     ("old_Root_input",old_root_pin),("old_controls",B.MANIFEST_PIN),
                     ("expected_ci_parents",old_root["expected_ci_parents"]),("expected_workflow",WORKFLOW),
                     ("compile_job","coherent_compile"),("verify_job","coherent_verify")):
        K.same(root[key],want,"Exact shared-parent Root selection "+key)
    for key,want in (("expected_run_number",11),("expected_attempt",1),("fresh_compilations",242),
                     ("fresh_official_replays",7768),("public_queries",1031),("literal_audits",5),
                     ("original_endpoint_requests_authorized",0)):
        C.need(type(root[key]) is int and root[key]==want,"Exact typed current Root scope "+key)
    C.need(root["old_source_runtime_scope_unchanged"] is True and root["strict_object_trace_key_equality"] is True
           and root["Root_acceptance"] is None and root["ref_writes"] is False,"No weakened or inferred current acceptance")
    K.identity(root["root_review"],"Whole independently selected review")
    return root

def read_controls(args):
    manifest_raw,manifest=K.bounded_json(PACKAGE/"controls.json",1048576)
    C.need(C.pin(manifest_raw)["sha256"]==args.manifest_sha256 and manifest_raw==C.encoded(manifest)
           and manifest.get("schema")=="p196.coherent7768.controls.v1" and set(manifest.get("files",{}))==FILES,
           "Whole exact current controls")
    for name,want in manifest["files"].items():C.match(PACKAGE/name,want,16777216)
    cfg_raw,cfg=K.bounded_json(PACKAGE/"configuration.json",1048576)
    C.need(cfg_raw==C.encoded(cfg) and cfg.get("schema")=="p196.coherent7768.configuration.v1"
           and cfg.get("Root_grant") is None and cfg.get("native_acceptance") is False,"Inert source configuration")
    for key,want in (("counts",K.COUNTS),("resource_policy",K.RESOURCE),("object_bounds",K.CAPS),
                     ("old_controls",B.MANIFEST_PIN)):
        K.same(cfg[key],want,"Literal current bound "+key)
    old_args=copy.copy(args);old_args.manifest_sha256=B.MANIFEST_PIN["sha256"];old_args.root_sha256=args.old_root_sha256
    old_manifest,old_cfg,old_root,old_pin=N.read_controls(old_args)
    K.same(old_pin,cfg["old_Root_input"],"Exact genuine Native11 Root input")
    raw,root=K.bounded_json(PACKAGE/"Root-INPUT.json",1048576)
    C.need(C.pin(raw)["sha256"]==args.root_sha256,"Separate actual current Root pin")
    root_authority(root,cfg,C.pin(manifest_raw),old_root,old_pin)
    return manifest,cfg,root,C.pin(raw),old_manifest,old_cfg,old_root,old_pin

class Runtime(D.Runtime):
    def __init__(self,args):
        manifest,cfg,root,root_pin,old_manifest,old_cfg,old_root,old_pin=read_controls(args)
        original_args=copy.copy(args);original_args.manifest_sha256=N.A.B.OLD_PINS["control_manifest.json"]["sha256"]
        D.Runtime.__init__(self,original_args)
        self.args=args;self.coherent_configuration=cfg;self.coherent_manifest=manifest;self.coherent_Root=root;self.coherent_Root_pin=root_pin
        self.old_configuration=old_cfg;self.old_manifest=old_manifest;self.old_Root=old_root;self.old_Root_pin=old_pin
        self.old_config=copy.deepcopy(self.config);self.old_config["snapshot"]=copy.deepcopy(old_cfg["current"])
        self.old_config.update(expected_modules=7526,expected_registry_fragments=689,expected_lean_files=8220,expected_input_files=8230)
        self.config=copy.deepcopy(self.config);self.config["snapshot"]={k:cfg["current"][k] for k in ("commit","tree","lean_tree")}
        self.config.update(expected_modules=7768,expected_registry_fragments=694,expected_lean_files=8467,expected_input_files=8477)
        self.selection_raw,self.selection=K.bounded_json(PACKAGE/"selection.json")
        self.current_files=K.bounded_json(PACKAGE/"current-inventory.json")[1]
        self.old_files=K.bounded_json(PACKAGE/"old-inventory.json")[1]
        K.same(C.pin(self.selection_raw),cfg["selection"],"Whole selected current source domain")
        K.same(self.selection["current"],cfg["current"],"Whole Lean and distinct P196 child source descriptor")
        K.selection_check(self.selection,self.current_files,self.old_files)
        self.held=R.data(old_cfg)
        self.record.update(schema="p196.coherent7768.execution.v1",snapshot=self.config["snapshot"],
          source_descriptor=cfg["current"],Root_input=root_pin,coherent_controls=C.file_pin(PACKAGE/"controls.json"),
          old_Root_input=old_pin,old_controls=B.MANIFEST_PIN,original_endpoint_requests=0,
          required_fresh_compilations=242,required_fresh_official_replays=7768,required_public_queries=1031,
          required_literal_audits=5,inherited_replay_credit=0)
        C.need(self.provider["GITHUB_WORKFLOW"]==WORKFLOW and os.environ.get("GITHUB_RUN_NUMBER")=="11"
               and self.provider["GITHUB_RUN_ATTEMPT"]=="1"
               and self.provider["GITHUB_JOB"]==("coherent_compile" if args.mode=="compile" else "coherent_verify"),
               "Exact two same-run current jobs")
        _,where=self.command(["git","--no-replace-objects","-c","core.hooksPath=/dev/null","-C",str(PACKAGE.parents[1]),
                              "cat-file","commit","HEAD"],self.workspace,60,"coherent-control-parent")
        commit=(where/"stdout.log").read_bytes();got=hashlib.sha1(b"commit "+str(len(commit)).encode()+b"\0"+commit).hexdigest()
        parents=[line[7:].decode("ascii") for line in commit.split(b"\n\n",1)[0].splitlines() if line.startswith(b"parent ")]
        C.need(got==self.provider["GITHUB_SHA"] and parents==root["expected_ci_parents"]==old_root["expected_ci_parents"],
               "One genuine active-parent contract; detached content basis is not relabeled as parent")
        C.atomic(self.evidence/"execution.json",self.record)

    def preflight(self):
        C.need(not (self.repo/"lean/.lake").exists(),"Fresh current checkout without inherited objects or ledger")
        self.source=self.inputs();K.same(self.source["files"],self.current_files,"Every8477 actual current source input")
        self.old_source=K.project_old(self.source,self.selection,self.old_files,self.config["toolchain"])
        self.old_selection,automatic,self.old_boundary,self.prior=R.source_boundary(self.old_configuration,self.held,self.old_source)
        self.old_key=R.source_key(self.old_configuration,self.old_source)
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        C.atomic(self.evidence/"old-source-projection.json",{"source":self.old_key,"selection":C.pin(C.encoded(self.old_selection)),
          "boundary":self.old_boundary,"exact247_addition_inverse":True,"unchanged_old_inputs":8230,"inherited_replay_credit":0},initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
               and body["source_modules_sha256"]==self.source["modules_sha256"]
               and body["source_tree_sha256"]==self.source["source_tree_sha256"]
               and all(body["phases"][key]["status"]=="not-run" for key in ("build","kernel_replay","axioms")),
               "Literal complete7768 current registry/import/reference preflight")
        self.record.update(source_rules=C.file_pin(report),source=self.source_key())
        C.atomic(self.evidence/"execution.json",self.record)

    def runtime_unchanged(self):
        D.Runtime.runtime_unchanged(self)
        B.previous_manifest()
        for name,pin in self.coherent_manifest["files"].items():C.match(PACKAGE/name,pin,16777216)
        C.match(PACKAGE/"Root-INPUT.json",self.coherent_Root_pin,1048576)
        C.match(B.PREVIOUS/"Root-INPUT.json",self.old_Root_pin,1048576)
        return True

    def prepare(self,with_checker):
        started=time.monotonic();deadline=started+900
        def setup(argv,cwd,name,seconds=600,env=None):
            left=min(seconds,deadline-time.monotonic())
            C.need(left>0,"Public tool preparation budget exhausted")
            return self.command(argv,cwd,left,name,env)
        cfg=self.config;archive=self.workspace/"elan.tar.gz"
        setup(["curl","--fail","--location","--proto","=https","--proto-redir","=https","--retry","0",
               "--max-time","300","--max-filesize",str(cfg["installer"]["cap"]),
               "--output",str(archive),cfg["installer"]["url"]],self.workspace,"public-elan-download",330)
        installer_download=C.file_pin(archive,cfg["installer"]["cap"])
        C.need(installer_download["bytes"]==cfg["installer"]["bytes"],"Exact public installer asset size")
        tar_path=self.workspace/"elan.tar";total=0
        with gzip.open(archive,"rb") as original,tar_path.open("xb") as target:
            while True:
                block=original.read(1048576)
                if not block:break
                total+=len(block);C.need(total<=cfg["installer"]["expanded_cap"],"Bounded installer expansion")
                target.write(block)
            target.flush();os.fsync(target.fileno())
        with tarfile.open(tar_path,"r:") as reader:
            members=reader.getmembers()
            C.need(len(members)==1 and members[0].name=="elan-init" and members[0].isfile()
                   and 0<members[0].size<=cfg["installer"]["expanded_cap"],"Exact ordinary public installer")
            installer=self.workspace/"elan-init"
            with reader.extractfile(members[0]) as source,installer.open("xb") as target:
                shutil.copyfileobj(source,target,1048576);target.flush();os.fsync(target.fileno())
        os.chmod(installer,0o755)
        setup([str(installer),"-y","--no-modify-path","--default-toolchain","none"],self.workspace,"public-elan-install",180)
        _,version_dir=setup(["elan","--version"],self.workspace,"elan-version",30)
        C.need((version_dir/"stdout.log").read_text().strip().startswith(cfg["installer"]["version"]),"Exact version-selected public Elan")
        setup(["elan","toolchain","install",cfg["toolchain"]],self.repo/"lean","public-toolchain-install",600)
        self.env["ELAN_TOOLCHAIN"]=cfg["toolchain"]
        _,selected=setup(["elan","which","lean"],self.repo/"lean","compiler-path",30)
        lean=Path((selected/"stdout.log").read_text().strip())
        C.need(lean.is_absolute() and not lean.is_symlink() and lean.is_relative_to(self.workspace/"elan/toolchains"),
               "New job-local official Lean only")
        original=C.file_pin(lean)
        C.need(original["sha256"]==cfg["lean_native_sha256"],"Exact selected official Linux compiler bytes")
        _,v=setup([str(lean),"--version"],self.repo/"lean","compiler-version",30)
        _,g=setup([str(lean),"--githash"],self.repo/"lean","compiler-commit",30)
        version=(v/"stdout.log").read_text().strip()
        C.need("version 4.19.0," in version and (g/"stdout.log").read_text().strip()==cfg["lean_commit"],"Official Lean version and Git commit")
        toolchain=lean.parent.parent;lake=toolchain/"bin/lake"
        library=toolchain/"lib/lean/libleanshared.so";libraries={}
        for path in sorted((toolchain/"lib/lean").rglob("*")):
            if path.is_dir() and not path.is_symlink():continue
            relative=path.relative_to(toolchain).as_posix()
            if path.is_symlink():
                C.need(path.resolve().is_relative_to(toolchain),"Official library link remains within this toolchain")
                libraries[relative]={"mode":"120000","identity":C.pin(os.readlink(path).encode())}
            else:
                libraries[relative]={"mode":"100644","identity":C.file_pin(path)}
        C.need(len(libraries)<=65536,"Finite complete public library inventory")
        library_inventory=C.atomic(self.evidence/"official-library-inventory.json",libraries,initial=True)
        native=lean.with_name("lean.public-native-v419")
        with lean.open("rb") as source,native.open("xb") as target:
            shutil.copyfileobj(source,target,1048576);target.flush();os.fsync(target.fileno())
        os.chmod(native,0o755);C.match(native,original)
        compiler_wrapper=self.workspace/"compiler-bounded"
        compiler_wrapper_pin=self.write_executable(compiler_wrapper,C.compiler_wrapper_bytes(native))
        audit_wrapper=self.workspace/"audit-bounded"
        audit_wrapper_pin=self.write_executable(audit_wrapper,C.wrapper_bytes(native))
        base={"schema":"p196.public-full.native-context.v1","repo":str(self.repo),"evidence":str(self.evidence),
              "runner_temp":str(self.temp),"toolchain":cfg["toolchain"],"private_restore":False,"inherited_replay_credit":0,
              "native_call_source":PINS["public_native_call.py"],"audits":cfg["audits"],
              "lean":{"native_path":str(native),"native_identity":original,"bounded_path":str(compiler_wrapper),"bounded_identity":compiler_wrapper_pin},
              "audit":{"native_path":str(native),"native_identity":original,"bounded_path":str(audit_wrapper),"bounded_identity":audit_wrapper_pin},
              "checker":None,"allowed_working_directories":[str(self.repo/"lean")]}
        self.runtime_key={"toolchain":cfg["toolchain"],"lean_commit":cfg["lean_commit"],"compiler_native":original,
                          "shared_library":C.file_pin(library),"lake":C.file_pin(lake),"official_libraries":library_inventory,
                          "compiler_flags":C.FIXED_FLAGS,"per_file_cpu":1200,"per_file_wall":1200,"address_space":8589934592}
        checker_native=None
        if with_checker:
            checker=self.workspace/"lean4checker"
            setup(["git","-c","core.hooksPath=/dev/null","clone","--depth","1","--branch",cfg["checker"]["tag"],
                   cfg["checker"]["url"],str(checker)],self.workspace,"official-checker-source",180)
            _,head=setup(["git","-C",str(checker),"rev-parse","HEAD^{commit}","HEAD^{tree}"],self.workspace,"checker-source-identity",30)
            C.need((head/"stdout.log").read_text().splitlines()==[cfg["checker"]["commit"],cfg["checker"]["tree"]],
                   "Exact official checker commit and tree")
            C.need((checker/"lean-toolchain").read_text().strip()==cfg["toolchain"],"Same official checker toolchain")
            initial={**base,"allowed_working_directories":[str(checker)]}
            setup_context=self.workspace/"checker-setup-context.json"
            setup_pin=C.atomic(setup_context,initial,initial=True)
            self.shim(lean,"lean",setup_context,setup_pin,replace=True)
            checker_before=self.checker_source(checker)
            setup(["lake","build","Lean4Checker"],checker,"build-official-checker-library",600)
            setup(["lake","build","lean4checker"],checker,"build-official-checker-executable",600)
            C.need(self.checker_source(checker)==checker_before,"Official checker source unchanged across build")
            checker_native=checker/".lake/build/bin/lean4checker"
            checker_identity=C.file_pin(checker_native)
            checker_wrapper=self.workspace/"checker-bounded"
            wrapper_pin=self.write_executable(checker_wrapper,C.wrapper_bytes(checker_native))
            base["checker"]={"native_path":str(checker_native),"native_identity":checker_identity,
                             "bounded_path":str(checker_wrapper),"bounded_identity":wrapper_pin}
            C.atomic(self.evidence/"official-checker-source.json",checker_before,initial=True)
        base["compilation_domain"]=K.compilation_domain(self.selection,self.source_key(),self.args.mode)
        context_path=self.workspace/"public-native-context.json"
        context_pin=C.atomic(context_path,base,initial=True)
        compiler_entry_pin=self.shim(lean,"lean",context_path,context_pin,replace=True)
        checker_entry=None
        if with_checker:
            checker_entry=self.workspace/"official-checker-entry"
            self.shim(checker_entry,"checker",context_path,context_pin)
            self.env.update(LEAN4CHECKER=str(checker_entry),KERNEL_REPLAY_JOBS="1",
                            KERNEL_REPLAY_BATCH_SIZE="1",KERNEL_REPLAY_CHUNK_SIZE="1")
        self.audit_entries={}
        for audit in cfg["audits"]:
            entry=self.workspace/("literal-"+audit["name"])
            self.shim(entry,"audit:"+audit["name"],context_path,context_pin)
            self.audit_entries[audit["name"]]=entry
        self.runtime={"compiler_version":version,"context":context_pin,
                      "checker_native":None if base["checker"] is None else base["checker"]["native_identity"],
                      "runtime_key":self.runtime_key,"context_body":base,
                      "compiler_entry":{"path":str(lean),"identity":compiler_entry_pin},
                      "native_compiler_path":str(native),"library_path":str(library),"lake_path":str(lake),
                      "toolchain_root":str(toolchain),"official_libraries":library_inventory,
                      "installer_archive":installer_download,"installer_binary":C.file_pin(installer),
                      "official_installer_public_url":cfg["installer"]["url"],
                      "protected_cache":False,"native_acceptance":False}
        C.atomic(self.evidence/"runtime-preparation.json",self.runtime,initial=True)
        _,wrapped=setup(["lake","env","lean","--version"],self.repo/"lean","wrapped-compiler-version",60)
        C.need((wrapped/"stdout.log").read_text().strip()==version,"Wrapped compiler preserves official version")
        if with_checker:
            setup(["lake","env",str(checker_entry),"Init.Prelude"],self.repo/"lean","official-checker-smoke",120)
        C.need(time.monotonic()-started<=900,"Bounded complete public preparation")

    def delivery(self):
        _,row=K.bounded_json(Path(self.args.artifact_map),1048576)
        K.delivery_check(row,self.provider,self.args.mode,self.coherent_Root_pin,self.old_Root_pin)
        roots=[Path(self.args.products),Path(self.args.old_evidence)]
        if self.args.compile_evidence:roots.append(Path(self.args.compile_evidence))
        for path in roots:
            C.need(path.is_absolute() and path.resolve()==path and path.is_relative_to(self.temp)
                   and path.is_dir() and not path.is_symlink() and path!=self.temp
                   and not path.is_relative_to(self.evidence),"Exact external ordinary artifact input")
        C.need(len(set(roots))==len(roots) and all(not a.is_relative_to(b) for a in roots for b in roots if a!=b),
               "Disjoint complete artifact domains")
        K.same(Path(self.args.old_evidence).name,row["old_evidence"]["artifact_name"],"Original verifier artifact name")
        if self.args.mode=="verify":
            K.same(Path(self.args.products).name,row["coherent_products"]["artifact_name"],"Current product artifact name")
            K.same(Path(self.args.compile_evidence).name,row["compile_evidence"]["artifact_name"],"Current proof artifact name")
        return row

    def compile(self):
        self.prepare(False)
        delivery=self.delivery()
        old_delivery=R.current_delivery(delivery["old_products"],self.old_selection,36,self.provider)
        journal=K.retain_journal_copy(self.args.products,old_delivery,self.evidence,self.old_configuration)
        build=self.repo/"lean/.lake/build"
        union=R.restore_current(self.args.products,build,self.old_configuration,self.held,self.old_key,self.old_selection,36,
           self.runtime_key,self.provider,self.old_boundary,self.prior,self.evidence,old_delivery,
           S.module_pins(self.old_source["files"]),X,self.old_Root_pin)
        K.same(set(union["modules"]),set(self.selection["old_modules"]),"Exactly7526 genuine old compilation owners")
        K.same(P.census(build,set(self.selection["old_modules"]),K.CAPS),union["files"],"Complete unchanged restored old products")
        old_admission=K.validate_old_success(self.args.old_evidence,self.old_source,self.old_key,self.old_config,
          B.MANIFEST_PIN,self.old_Root_pin,self.provider,self.runtime_key,self.repo,union)
        barrier=K.bounded_json(self.evidence/"completed-run8-admission.json")[1]["complete_runtime_journal_barrier"]
        journal_result=K.validate_journal_copy(journal,self.old_configuration,self.held,R,barrier,self.old_Root_pin)
        C.atomic(self.evidence/"complete-runtime-journal-closure.json",journal_result,initial=True)
        C.atomic(self.evidence/"literal-old7526-admission.json",old_admission,initial=True)
        C.atomic(self.evidence/"original-old-object-union.json",union,initial=True)
        old_objects={m:C.replay_object(self.repo,m,self.config["toolchain"]) for m in self.selection["old_modules"]}
        phase,_=self.command(K.compile_command(self.selection),self.repo/"lean",min(18480,self.remaining(1500)),"fresh-current242-build")
        calls=self.current_compilation_calls()
        K.validate_calls(calls,self.runtime["context_body"],self.selection,self.source_key(),self.runtime_key,
                         {r["module"]:r["source"] for r in self.selection["new_sources"]})
        K.retain_old_unchanged(union["files"],P.census(build,set(self.source["modules_sha256"]),K.CAPS),self.selection)
        K.same({m:C.replay_object(self.repo,m,self.config["toolchain"]) for m in self.selection["old_modules"]},old_objects,
               "No old object, trace, or replay key is changed by rebuilding dependents")
        objects=K.object_rows(self.repo,self.selection,self.config["toolchain"])
        type_dir=self.workspace/"public-type-queries";type_dir.mkdir(mode=0o700);type_records=[]
        for index,row in enumerate(self.selection["new_sources"]):
            body=K.type_audit(row);path=type_dir/("Types%03d.lean"%index)
            with path.open("xb") as stream:stream.write(body);stream.flush();os.fsync(stream.fileno())
            query=C.pin(body)
            item,directory=self.command(["lake","env","lean",str(path)],self.repo/"lean",1205,"public-types-%03d"%index)
            C.match(path,query,1048576)
            raw=(directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes()
            observed=C.observe_axioms(raw,row["public_declarations"])
            type_records.append({"module":row["module"],"source":row["source"],"query":query,
              "query_complete_utf8":body.decode("utf-8"),"public_names":row["public_declarations"],"phase":item,
              "observed_axioms":observed,"qualification":"Complete current #check @ and allowed-axiom queries; no inherited type credit."})
            C.atomic(self.evidence/"public-types-and-axioms.json",{"records":type_records},initial=index==0)
        C.need(len(type_records)==242 and sum(len(r["public_names"]) for r in type_records)==1031,"Every1031 current public query")
        replay_rows=self.call_evidence();C.need(replay_rows=={},"Compile stage grants no inherited kernel replay")
        K.same(K.object_rows(self.repo,self.selection,self.config["toolchain"]),objects,"All7768 object/trace/key identities unchanged by type queries")
        K.same(self.current_compilation_calls(),calls,"Only242 owned source compilations")
        self.check_after()
        old_admission["complete_runtime_journal_barrier"]=barrier
        manifest=K.emit_product(build,self.temp/"p196-coherent-products",self.selection,self.source_key(),self.runtime,self.provider,
          phase,calls,objects,union["files"],old_admission,self.coherent_Root_pin,C.file_pin(PACKAGE/"controls.json"),K.ordinary_census(self.evidence))
        self.record.update(status="PASSED_COHERENT_242_COMPILE_ONLY",coherent_product_manifest=manifest,
          public_type_and_axiom_queries=C.file_pin(self.evidence/"public-types-and-axioms.json"),
          compiled_current_modules=242,old_compilation_members=7526,current_object_family=7768,
          inherited_replay_credit=0,final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)

    def verify(self):
        self.prepare(True);delivery=self.delivery()
        preflight_raw,preflight_manifest=K.bounded_json(Path(self.args.products)/"manifest.json")
        K.same(preflight_raw,C.encoded(preflight_manifest),"Canonical complete manifest before restoration")
        preflight_producer,preflight_types=K.validate_compile_evidence(
          self.args.compile_evidence,preflight_manifest,self.selection,self.source_key(),
          self.provider,self.coherent_Root_pin,C.file_pin(PACKAGE/"controls.json"))
        preflight_prior=Path(self.args.compile_evidence)/"p196-public-evidence"
        preflight_barrier=preflight_manifest["old_admission"]["complete_runtime_journal_barrier"]
        preflight_journal=K.validate_journal_copy(preflight_prior/"original-prefix-journal",
          self.old_configuration,self.held,R,preflight_barrier,self.old_Root_pin)
        manifest,files,objects=K.restore_product(self.args.products,self.repo/"lean/.lake/build",self.repo,self.selection,
          self.source_key(),self.runtime_key,self.provider,self.coherent_Root_pin,C.file_pin(PACKAGE/"controls.json"),self.evidence)
        K.same(manifest,preflight_manifest,"Restored manifest equals the complete journal-preflight manifest")
        producer,type_scope=K.validate_compile_evidence(self.args.compile_evidence,manifest,self.selection,self.source_key(),
          self.provider,self.coherent_Root_pin,C.file_pin(PACKAGE/"controls.json"))
        K.same((producer,type_scope),(preflight_producer,preflight_types),"Complete producer and query proof remains exact after restoration")
        prior=Path(self.args.compile_evidence)/"p196-public-evidence"
        _,old_union=K.bounded_json(prior/"original-old-object-union.json",1073741824)
        K.same(old_union["files"],K.retained_old_files(files,self.selection),"Old verified family is the literal subset of the current family")
        K.same(set(old_union["modules"]),set(self.selection["old_modules"]),"Every old7526 owner present once")
        old_admission=K.validate_old_success(self.args.old_evidence,self.old_source,self.old_key,self.old_config,
          B.MANIFEST_PIN,self.old_Root_pin,self.provider,self.runtime_key,self.repo,old_union)
        barrier=manifest["old_admission"]["complete_runtime_journal_barrier"]
        journal=K.validate_journal_copy(prior/"original-prefix-journal",self.old_configuration,self.held,R,barrier,self.old_Root_pin)
        K.same(journal,preflight_journal,"Complete original journal and counters remain exact after restoration")
        old_admission["complete_runtime_journal_barrier"]=barrier
        K.same(old_admission,manifest["old_admission"],"Whole old source/runtime/journal correspondence without relabeling")
        producer_runtime=K.bounded_json(prior/"runtime-preparation.json")[1]
        K.same(producer_runtime["runtime_key"],self.runtime_key,"One exact compiler and complete official library family")
        replays,compilations=K.read_call_evidence(prior,producer_runtime,self.repo,self.config["toolchain"],self.selection["mandatory_fresh_modules"])
        C.need(replays=={},"No inherited dependent replay credit")
        K.validate_calls(compilations,producer_runtime["context_body"],self.selection,self.source_key(),self.runtime_key,
                         {r["module"]:r["source"] for r in self.selection["new_sources"]})
        K.same(compilations,manifest["compiled_calls"],"Complete actual current242 compilation receipts")
        C.atomic(self.evidence/"same-run-source-object-correspondence.json",{"old_admission":old_admission,
          "type_scope":type_scope,"journal":journal,"producer_execution":C.file_pin(prior/"execution.json"),
          "one_current_object_family":7768,"fresh_same_object_replays_required":7768,"inherited_replay_credit":0},initial=True)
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
        K.same(K.object_rows(self.repo,self.selection,self.config["toolchain"]),objects,"All7768 original delivered objects, traces and keys remain exact after replay")
        self.record.update(status="PASSED_COHERENT_CURRENT_7768_NATIVE_GATE",full_verifier=C.file_pin(report_path),
          fresh_replay_ledger=C.file_pin(ledger),accepted_full_scope=accepted,literal_audits=complete_literals,
          public_query_scope=type_scope,current_object_family=7768,fresh_current_compilation_modules=242,
          unchanged_old_compilation_modules=7526,inherited_replay_credit=0,final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)

    def finish(self,error=None):
        cleanup=C.cleanup_owned();self.record["final_cleanup"]=cleanup
        if cleanup!={"killed":[],"remaining":{}}:error=error or RuntimeError("Unfinished owned process")
        if error is not None:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["error"]={"type":type(error).__name__,"message":str(error)}
        self.record.update(finished_at=C.now(),elapsed_seconds=round(time.monotonic()-self.started,6))
        if self.record["elapsed_seconds"]>20880:self.record["status"]="FAILED_OR_INCOMPLETE";self.record["whole_job_bound_exceeded"]=True
        C.atomic(self.evidence/"execution.json",self.record)
        try:C.atomic(self.workspace/"diagnostic-census.json",self.diagnostics(),initial=True)
        except BaseException as failure:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["diagnostic_error"]={"type":type(failure).__name__,"message":str(failure)}
            C.atomic(self.evidence/"execution.json",self.record)
        if self.record["status"]=="FAILED_OR_INCOMPLETE":
            try:self.failure_display()
            except BaseException as failure:print("COHERENT_FAILURE_DISPLAY_ERROR "+str(failure),flush=True)
        print("PUBLIC_P196_COHERENT7768_RESULT "+json.dumps({"status":self.record["status"],"mode":self.args.mode,
          "execution":C.file_pin(self.evidence/"execution.json"),"source":self.config["snapshot"],"Root_acceptance":None},sort_keys=True),flush=True)
        return 0 if self.record["status"] in ("PASSED_COHERENT_242_COMPILE_ONLY","PASSED_COHERENT_CURRENT_7768_NATIVE_GATE") else 1

def main():
    p=argparse.ArgumentParser();p.add_argument("--mode",choices=("compile","verify"),required=True)
    for name in ("repo","evidence","manifest-sha256","root-sha256","old-root-sha256","products","artifact-map","old-evidence"):
        p.add_argument("--"+name,required=True)
    p.add_argument("--compile-evidence");args=p.parse_args();args.partition=None
    C.need((args.mode=="verify")==bool(args.compile_evidence),"Exact stage-specific input roles")
    for value in (args.manifest_sha256,args.root_sha256,args.old_root_sha256):
        C.need(isinstance(value,str) and re.fullmatch("[0-9a-f]{64}",value),"Independent external whole control pins")
    runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole unchanged20880-second coherent native bound")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(20880);C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.preflight()
        if args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result
if __name__=="__main__":raise SystemExit(main())
