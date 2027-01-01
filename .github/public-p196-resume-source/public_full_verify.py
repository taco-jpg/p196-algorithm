#!/usr/bin/env python3
"""Explicit selected prior compilation prefix plus fresh complete current official replay."""
from pathlib import Path
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import math
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback

PACKAGE=Path(__file__).resolve().parent
PINS={"public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"public_report.py":{"bytes":6718,"sha256":"5807557e384cf7783830a2be629f6591e0720617cf8b3cc8efb1503060e10a96","git_blob":"45b0a1654722ff8edaa3aa7e568f8402997fceaf"},"public_native_call.py":{"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"},"public_input.json":{"bytes":25273,"sha256":"81860bf6b1e3bcbd863db30d5dcd555c46a6d66fa73250f0a5d1c5dea0ca14d5","git_blob":"6fdd203a3dc567943a951ca3960e56b374fc0981"},"test_public_full.py":{"bytes":13566,"sha256":"f7a7ce1481a0b0a9c19d99eb936af246696b4d3a0f48fb2ac2e96387c9efc306","git_blob":"fdb5b902e3651a1b1eb87575b1710eebd64424d4"},"public_schedule.py":{"bytes":19988,"sha256":"68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6","git_blob":"6a19215153583de096230e270489ca82c6d2795b"},"test_public_schedule.py":{"bytes":22879,"sha256":"3156a6d3657011d991d979456248097e9a5fc993d2f99a8fcead8c56056ac394","git_blob":"7cae6f23e4ee8d5513b1a174d9c09a6c24497efd"},"public_shared_delivery.py":{"bytes":3155,"sha256":"35bce0cf8a6f728eb0824b12f2ba84663f12eff63178c86d74c59a092d6957ca","git_blob":"a0b91f6d79659a54f6452b18f8e9b3f528143cd7"},"resume_binding.json":{"bytes":2765,"sha256":"bcb809e77e7d027b4f38fc4bb72c9eaca07c6d759c8dbbd3200100e4dfb1debf","git_blob":"6d2bf8d4205a47e1cc6912a6489493eb72513e69"},"public_resume.py":{"bytes":30682,"sha256":"0d3b412a627479fb51539881b24522494e98ab5aab799c18aaec47e3837ea80f","git_blob":"248fa72d92cedf97ed78db60d7afe023ef4744e3"},"test_public_resume.py":{"bytes":24638,"sha256":"614504f0e43376c87aa3ca3872d354f0817c3300225ab38fd36c5db9a632d5a1","git_blob":"cb413bd691b6f074da051fcab39f16a480d7554b"},"public_resume_delivery.py":{"bytes":3179,"sha256":"d6cc19e3387b498928c3216ed3c57a2bb515bf131208bae1bfe6525e3a8d88c0","git_blob":"5342d3fd1d3c9d00db3c6b1e60c59fbb0c4da13d"},"old_public_input.json":{"bytes":26620,"sha256":"869e8e68f87cecc4cf8011faec3185ba6ce658024bae80b4fb69bf41f6747fa1","git_blob":"1a5fbb86859b36defbf10537174bec1f959b157e"}}

def load(name):
    path=PACKAGE/name;raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=PINS[name]:raise ValueError("Current public control differs: "+name)
    spec=importlib.util.spec_from_file_location(name[:-3],path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
C=load("public_common.py");P=load("public_products.py");V=load("public_report.py");S=load("public_schedule.py");R=load("public_resume.py")

def source_module(path,name,expected):
    C.match(path,expected)
    spec=importlib.util.spec_from_file_location(name,path);mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod);return mod

class Runtime:
    def __init__(self,args):
        self.args=args;self.started=time.monotonic();self.sequence=0
        self.repo=Path(args.repo).resolve();self.evidence=Path(args.evidence).resolve()
        self.temp=Path(os.environ["RUNNER_TEMP"]).resolve()
        C.need(os.environ.get("GITHUB_ACTIONS")=="true" and
               self.repo.is_relative_to(Path(os.environ["GITHUB_WORKSPACE"]).resolve()),"Explicit public Actions checkout")
        C.need(self.evidence.is_relative_to(self.temp) and not self.evidence.is_relative_to(self.repo),"External owned evidence")
        self.evidence.mkdir(mode=0o700,parents=False,exist_ok=False)
        self.workspace=self.temp/"p196-public-runtime"
        self.workspace.mkdir(mode=0o700,parents=False,exist_ok=False)
        for name in ("home","tmp","phases","calls"):
            (self.workspace/name if name in ("home","tmp") else self.evidence/name).mkdir(mode=0o700)
        self.env=C.clean_environment(self.workspace/"home",self.workspace/"tmp","/usr/local/bin:/usr/bin:/bin")
        self.env["ELAN_HOME"]=str(self.workspace/"elan")
        self.env["PATH"]=self.env["ELAN_HOME"]+"/bin:"+self.env["PATH"]
        self.provider={k:os.environ.get(k) for k in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF","GITHUB_RUN_ID",
                        "GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_JOB","GITHUB_EVENT_NAME")}
        C.need(self.provider["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
               and self.provider["GITHUB_REF"]=="refs/heads/organization/synthetic-migration-fixtures-01"
               and self.provider["GITHUB_EVENT_NAME"]=="push"
               and re.fullmatch("[0-9a-f]{40}",self.provider["GITHUB_SHA"] or "")
               and all(re.fullmatch("[1-9][0-9]*",self.provider[k] or "") for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")),
               "Exact public CI provider domain")
        C.enable_reaping()
        self.config=C.strict((PACKAGE/"public_input.json").read_bytes())
        C.match(PACKAGE/"public_input.json",PINS["public_input.json"],1048576)
        C.need(self.config["schema"]=="p196.public-full.fixed-source-input.v1"
               and self.config["private_restore"] is False and self.config["Serotine_ownership_granted"] is False,
               "Public-only exact source selection")
        raw=(PACKAGE/"control_manifest.json").read_bytes()
        C.need(hashlib.sha256(raw).hexdigest()==args.manifest_sha256,"Whole current control manifest")
        self.manifest=C.strict(raw);C.need(self.manifest["schema"]=="p196.public-full.control-files.v1","Control schema")
        C.need(set(self.manifest["files"])==set(PINS)|{"public_full_verify.py"},"Complete exact control set")
        self.control_before={n:C.file_pin(PACKAGE/n,1048576) for n in self.manifest["files"]}
        C.need(self.control_before==self.manifest["files"],"All current control bytes")
        C.atomic(self.evidence/"controls-before.json",{"manifest":C.pin(raw),"files":self.control_before},initial=True)
        C.atomic(self.evidence/"calls.json",{"count":0,"bytes":0,"reserved":0},initial=True)
        (self.evidence/"calls.lock").write_bytes(b"")
        self.record={"schema":"p196.public-full.execution.v1","status":"FAILED_OR_INCOMPLETE","mode":args.mode,
                     "partition":args.partition,"provider":self.provider,"snapshot":self.config["snapshot"],
                     "started_at":C.now(),"private_restore":False,"protected_cache_selected":False,
                     "Serotine_ownership_granted":False,"remote_ref_writes":False,"Root_acceptance":None,
                     "final_repository_acceptance":False,"phases":[]}
        C.atomic(self.evidence/"execution.json",self.record,initial=True)
        self.build_phase=None;self.source=None;self.runtime=None;self.selection=None

    def remaining(self,reserve=0):
        value=20880-(time.monotonic()-self.started)-reserve
        C.need(value>0,"Whole public-job budget exhausted")
        return value

    def command(self,argv,cwd,seconds,name,env=None,cap=67108864):
        self.sequence+=1
        directory=self.evidence/"phases"/("%03d-%s"%(self.sequence,name))
        value=C.run(argv,cwd,self.env if env is None else env,directory,min(seconds,self.remaining()),
                    cpu=max(1200,math.ceil(seconds)),log_cap=cap)
        self.record["phases"].append({"name":name,"receipt":str(directory.relative_to(self.evidence))+"/receipt.json",
                                     "identity":C.file_pin(directory/"receipt.json",1048576),"status":value["status"]})
        C.atomic(self.evidence/"execution.json",self.record)
        C.successful(value)
        return value,directory

    def git(self,*arguments):
        _,directory=self.command(["git","--no-replace-objects","-c","core.fsmonitor=false","-c","core.hooksPath=/dev/null",
                                  "-C",str(self.repo),*arguments],self.workspace,90,"git")
        return (directory/"stdout.log").read_bytes()

    def inputs(self):
        cfg=self.config
        C.need(self.git("rev-parse","HEAD^{commit}").decode().strip()==cfg["snapshot"]["commit"]
               and self.git("rev-parse","HEAD^{tree}").decode().strip()==cfg["snapshot"]["tree"]
               and self.git("rev-parse","HEAD:lean").decode().strip()==cfg["snapshot"]["lean_tree"],"Exact public commit/root/Lean tree")
        selected=["lean","tools/verify.py","tools/lean_source.py","tools/registry_fragments.py",".gitattributes","AGENTS.md",
                  *[a["path"] for a in cfg["audits"]]]
        tree=self.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--",*selected)
        files={}
        for item in tree.split(b"\0"):
            if not item:continue
            metadata,name=item.split(b"\t",1);mode,kind,sha,size=metadata.decode().split()
            name=name.decode("utf-8");path=self.repo/name
            C.need(kind=="blob" and mode=="100644" and name not in files,"Ordinary exact native input")
            C.need(not any(p.is_symlink() for p in path.parents if p.is_relative_to(self.repo)),"No symlink input ancestor")
            value=C.file_pin(path)
            C.need(value["git_blob"]==sha and value["bytes"]==int(size),"Complete native input bytes")
            files[name]={"mode":mode,"identity":value}
        C.need(len(files)==cfg["expected_input_files"],"All selected input files")
        for name,expected in cfg["native_files"].items():C.need(files[name]["identity"]==expected,"Selected native control pin")
        for audit in cfg["audits"]:C.need(files[audit["path"]]["identity"]==audit["identity"],"Current complete literal audit")
        modules={n[5:-5].replace("/","."):r["identity"]["sha256"] for n,r in files.items()
                 if n.startswith("lean/P196/") and n.endswith(".lean")}
        actual_lean={p.relative_to(self.repo).as_posix() for p in (self.repo/"lean/P196").rglob("*.lean")}
        C.need(actual_lean=={n for n in files if n.startswith("lean/P196/") and n.endswith(".lean")}
               and len(modules)==cfg["expected_modules"],"Complete current Lean module universe")
        registry=source_module(self.repo/"tools/registry_fragments.py","public_registry",cfg["native_files"]["tools/registry_fragments.py"])
        reg=registry.decode_registry((self.repo/"lean/registry.json").read_text("utf-8"),"registry.json")
        fragments=registry.fragment_paths(self.repo/"lean/registry.d")
        C.need(len(fragments)==cfg["expected_registry_fragments"] and
               {p.relative_to(self.repo).as_posix() for p in fragments}==
               {n for n in files if n.startswith("lean/registry.d/") and n.endswith(".json")},"Complete registry domain")
        for path in fragments:
            name,row=registry.parse_fragment(path.read_text("utf-8"),str(path))
            C.need(name not in reg["projects"],"No duplicate project");reg["projects"][name]=row
        C.need({m for p in reg["projects"].values() for m in p["modules"]}==set(modules)
               and set(reg["allowed_axioms"])==C.ALLOWED_AXIOMS,"Exact registry module and axiom domain")
        toolchain=(self.repo/"lean/lean-toolchain").read_text().strip()
        C.need(toolchain==cfg["toolchain"] and C.strict((self.repo/"lean/lake-manifest.json").read_bytes())["packages"]==[],
               "Pinned Lean 4.19 without Mathlib")
        registry_hash=hashlib.sha256(json.dumps(reg,sort_keys=True).encode()).hexdigest()
        tree_hash=hashlib.sha256(json.dumps({"modules":dict(sorted(modules.items())),"registry":registry_hash,"toolchain":toolchain},sort_keys=True).encode()).hexdigest()
        lexical=source_module(self.repo/"tools/lean_source.py","public_lexical",cfg["native_files"]["tools/lean_source.py"])
        graph={};weights={}
        for module in sorted(modules):
            name="lean/"+module.replace(".","/")+".lean"
            deps=lexical.imports((self.repo/name).read_text("utf-8"))
            graph[module]=sorted(set(d for d in deps if d=="P196" or d.startswith("P196.")))
            weights[module]=files[name]["identity"]["bytes"]
        state={"files":files,"modules_sha256":dict(sorted(modules.items())),"registry":reg,
               "registry_sha256":registry_hash,"source_tree_sha256":tree_hash,"graph":graph,"weights":weights}
        return state

    def source_key(self):
        return {"snapshot":self.config["snapshot"],"input_inventory":C.pin(C.encoded(self.source["files"])),
                "source_tree_sha256":self.source["source_tree_sha256"],"module_count":len(self.source["modules_sha256"])}

    def write_executable(self,path,body,replace=False):
        path=Path(path)
        C.need(path.is_relative_to(self.workspace),"Only new job-local executable paths")
        if replace:C.regular(path)
        with path.open("wb" if replace else "xb") as stream:
            stream.write(body);stream.flush();os.fsync(stream.fileno())
        os.chmod(path,0o755)
        return C.file_pin(path,1048576)

    def shim(self,path,kind,context_path,context_pin,replace=False):
        import shlex
        command=[sys.executable,"-I","-B",str(PACKAGE/"public_native_call.py"),"--context",str(context_path),
                 "--sha256",context_pin["sha256"],"--kind",kind,"--"]
        body=("#!/usr/bin/env bash\nset -euo pipefail\nexec "+" ".join(shlex.quote(a) for a in command)+' "$@"\n').encode()
        return self.write_executable(path,body,replace)

    def fixtures(self):
        _,directory=self.command([sys.executable,"-I","-B",str(PACKAGE/"test_public_full.py"),"--out",str(self.evidence/"owned-cases.json")],
                                 PACKAGE,120,"owned-cases")
        row=C.strict((self.evidence/"owned-cases.json").read_bytes())
        C.need(row["schema"]=="p196.public-full.owned-fixtures.v1" and row["status"]=="PASSED"
               and type(row["ran"]) is int and row["ran"]==row["expected"]==25
               and not row["failures"] and not row["errors"] and not row["skipped"] and len(set(row["methods"]))==25,
               "All25 current owned fixtures before any public native execution")
        self.command([sys.executable,"-I","-B",str(PACKAGE/"test_public_schedule.py"),"--out",str(self.evidence/"shared-owned-cases.json")],
                     PACKAGE,180,"shared-owned-cases")
        shared=C.strict((self.evidence/"shared-owned-cases.json").read_bytes())
        C.need(shared["schema"]=="p196.public-full.shared-owned-fixtures.v1" and shared["status"]=="PASSED"
               and type(shared["ran"]) is int and shared["ran"]==shared["expected"]==40
               and not shared["failures"] and not shared["errors"] and not shared["skipped"]
               and len(set(shared["methods"]))==40,"All40 shared-product fixtures before native execution")
        self.command([sys.executable,"-I","-B",str(PACKAGE/"test_public_resume.py"),"--out",str(self.evidence/"resume-owned-cases.json")],
                     PACKAGE,300,"resume-owned-cases")
        resumed=C.strict((self.evidence/"resume-owned-cases.json").read_bytes())
        C.need(resumed["schema"]=="p196.public-resume.owned-fixtures.v1" and resumed["status"]=="PASSED"
               and type(resumed["ran"]) is int and resumed["ran"]==resumed["expected"]==40
               and not resumed["failures"] and not resumed["errors"] and not resumed["skipped"]
               and len(set(resumed["methods"]))==40,"All40 resumed-prefix fixtures before native execution")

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
        base["compilation_domain"]=S.domain(self.selection,self.args.partition if self.args.mode=="compile" else S.BATCHES,self.source_key())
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

    def checker_source(self,directory):
        _,out=self.command(["git","-C",str(directory),"ls-tree","-r","-z","HEAD"],self.workspace,60,"checker-tree")
        rows={}
        for item in (out/"stdout.log").read_bytes().split(b"\0"):
            if not item:continue
            meta,name=item.split(b"\t",1);mode,kind,sha=meta.decode().split();name=name.decode()
            C.need(kind=="blob" and mode in ("100644","100755"),"Ordinary official checker source")
            p=C.file_pin(directory/name);C.need(p["git_blob"]==sha,"Every official checker source byte")
            rows[name]={"mode":mode,"identity":p}
        return rows

    def runtime_unchanged(self):
        runtime=self.runtime;root=Path(runtime["toolchain_root"])
        C.match(runtime["native_compiler_path"],self.runtime_key["compiler_native"])
        C.match(runtime["library_path"],self.runtime_key["shared_library"])
        C.match(runtime["lake_path"],self.runtime_key["lake"])
        C.match(runtime["compiler_entry"]["path"],runtime["compiler_entry"]["identity"],1048576)
        libraries={}
        for path in sorted((root/"lib/lean").rglob("*")):
            if path.is_dir() and not path.is_symlink():continue
            name=path.relative_to(root).as_posix()
            if path.is_symlink():
                C.need(path.resolve().is_relative_to(root),"Official library links remain within public toolchain")
                libraries[name]={"mode":"120000","identity":C.pin(os.readlink(path).encode())}
            else:libraries[name]={"mode":"100644","identity":C.file_pin(path)}
        C.need(C.pin(C.encoded(libraries))==runtime["official_libraries"],"Complete official tool libraries unchanged")
        for item in ("lean","audit","checker"):
            value=runtime["context_body"][item]
            if value is not None:
                C.match(value["native_path"],value["native_identity"])
                C.match(value["bounded_path"],value["bounded_identity"],1048576)
        C.match(self.workspace/"public-native-context.json",runtime["context"],262144)
        C.need({n:C.file_pin(PACKAGE/n,1048576) for n in self.manifest["files"]}==self.control_before,"All public source controls unchanged")
        return True

    def call_evidence(self):
        state=C.strict((self.evidence/"calls.json").read_bytes())
        rows=[];replays={};total=0
        folders=sorted((self.evidence/"calls").iterdir())
        C.need(type(state["count"]) is int and state["count"]==len(folders)
               and state["reserved"]==0 and len(folders)<=32768,"Complete bounded native-call census")
        for directory in folders:
            C.need(directory.is_dir() and not directory.is_symlink() and
                   set(p.name for p in directory.iterdir())=={"receipt.json","stdout.log","stderr.log"},"Complete native-call files")
            row=C.strict((directory/"receipt.json").read_bytes());C.successful(row)
            for name in ("stdout","stderr"):
                identity={k:row["streams"][name][k] for k in ("bytes","sha256","git_blob")}
                C.match(directory/(name+".log"),identity,16777216)
                total+=identity["bytes"]
            m=row["metadata"]
            C.need(m["native"]==(self.runtime["checker_native"] if m["kind"]=="checker" else self.runtime_key["compiler_native"]),
                   "Every call uses the selected fresh native binary")
            if m["kind"]=="checker" and m["original_arguments"][0].startswith("P196."):
                module=m["original_arguments"][0]
                C.need(m["object_after"]==C.replay_object(self.repo,module,self.config["toolchain"]),"Same replay object retained after full run")
                replays.setdefault(module,[]).append(row)
            rows.append({"path":str(directory.relative_to(self.evidence))+"/receipt.json",
                         "identity":C.file_pin(directory/"receipt.json",1048576),
                         "kind":m["kind"],"returncode":row["returncode"]})
        C.need(total==state["bytes"] and total<=1073741824,"Complete native diagnostic byte accounting")
        C.atomic(self.evidence/"native-call-index.json",{"calls":rows,"count":len(rows),"stream_bytes":total},initial=True)
        return replays

    def check_after(self):
        after=self.inputs()
        C.need(after==self.source,"Every exact public input and registry unchanged across work")
        C.atomic(self.evidence/"inputs-after.json",{"source":self.source_key(),"files":after["files"],"unchanged":True},initial=True)
        self.runtime_unchanged()

    def preflight(self):
        C.need(not (self.repo/"lean/.lake").exists(),"Fresh public checkout has no build or replay ledger")
        self.source=self.inputs()
        self.resume_boundary=R.prepare_boundary(self.source,self.config)
        raw_binding=(PACKAGE/"resume_binding.json").read_bytes()
        self.resume_selected=R.binding(raw_binding,PINS["resume_binding.json"],self.resume_boundary,self.provider)
        C.atomic(self.evidence/"resume-source-boundary.json",self.resume_boundary,initial=True)
        C.atomic(self.evidence/"resume-selection.json",self.resume_selected,initial=True)
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        self.selection=self.resume_boundary["current_selection"]
        selected=self.config["closed_prefix_schedule"]
        S.same(self.selection["literal_four_plan"],selected["literal_four_plan"],"Exact measured four-way graph and weights")
        C.need(selected["graph_binding_complete"] is True
               and type(selected["expected_common_modules"]) is int
               and type(selected["expected_exclusive_modules"]) is int,
               "Complete typed current graph binding")
        S.same(C.pin(C.encoded(self.selection)),selected["literal_shared_plan"],
               "Exact whole current measured shared plan")
        C.need(self.selection["graph_sha256"]==selected["measured_graph_sha256"],
               "Exact whole current measured import graph")
        C.need(self.selection["common_modules"]==selected["expected_common_modules"]
               and self.selection["exclusive_modules"]==selected["expected_exclusive_modules"]
               and self.selection["common_modules"]+self.selection["exclusive_modules"]==7492
               and self.selection["module_count"]==self.config["expected_modules"]==7492
               and selected["common_batches"]==S.COMMON_BATCHES==32
               and selected["total_batches"]==S.BATCHES==36
               and selected["required_fresh_same_object_replays"]==7492
               and selected["required_literal_audits"]==5,"Exact current shared schedule domain")
        print("PUBLIC_SHARED_SCHEDULE "+json.dumps({"snapshot":self.config["snapshot"],
              "selection":C.pin(C.encoded(self.selection)),"common_modules":self.selection["common_modules"],
              "exclusive_modules":self.selection["exclusive_modules"],
              "scheduled_compilation_memberships":self.selection["scheduled_compilation_memberships"],
               "fresh_compilation_memberships":self.selection["scheduled_compilation_memberships"]-417,
               "selected_prior_compilation_memberships":417,
              "duplicated_compilation_memberships":0,"largest_common_batch":self.selection["largest_common_new_modules"],
              "largest_downstream_batch":self.selection["largest_downstream_new_modules"],
              "parts":[{"index":p["index"],"job":p["job"],"new_modules":0 if p["index"]<2 else len(p["targets"]),
                         "selected_prior_modules":len(p["targets"]) if p["index"]<2 else 0,
                        "new_source_bytes":p["new_source_bytes"]} for p in self.selection["parts"]],
              "fresh_replays_still_required":7492,"audits_still_required":5,
              "elapsed_success":None,"native_acceptance":False},sort_keys=True),flush=True)
        C.atomic(self.evidence/"compilation-partitions.json",self.selection,initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],
                     self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
               and body["source_modules_sha256"]==self.source["modules_sha256"]
               and body["source_tree_sha256"]==self.source["source_tree_sha256"]
               and all(body["phases"][key]["status"]=="not-run" for key in ("build","kernel_replay","axioms")),
               "Literal source preflight grants no native credit")
        self.record["source_rules"]=C.file_pin(report)
        C.atomic(self.evidence/"execution.json",self.record)

    def current_compilation_calls(self):
        calls=[]
        for directory in sorted((self.evidence/"calls").iterdir()):
            value=C.strict((directory/"receipt.json").read_bytes())
            if value["metadata"].get("compilation_module") is not None:calls.append(value)
        return calls

    def compile(self):
        index=self.args.partition
        C.need(type(index) is int and 2<=index<S.BATCHES and self.provider["GITHUB_JOB"]==S.job(index),
               "Exact public shared producer job")
        self.prepare(False)
        delivered=self.artifact_delivery()
        products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned same-run product staging")
        originals=Path(self.args.original_products).resolve()
        C.need(originals.is_relative_to(self.temp) and not originals.is_relative_to(self.repo),"Owned retained original prefix staging")
        prefix=R.restore(products,originals,self.repo/"lean/.lake/build",self.resume_boundary,index,self.runtime_key,
                         self.provider,self.config["public_handoff"],self.evidence,delivered,self.resume_selected)
        C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
        phase,_=self.command(S.command(self.selection,index),self.repo/"lean",
                              min(18480,self.remaining(900)),"public-shared-compile")
        self.build_phase=phase
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Compilation creates no replay acceptance")
        replays=self.call_evidence();C.need(replays=={},"Compilation jobs grant no P196 replay credit")
        calls=self.current_compilation_calls()
        self.check_after()
        result=R.emit(self.repo/"lean/.lake/build",self.workspace/"public-objects",self.resume_boundary,index,
                      self.runtime_key,self.provider,phase,self.config["public_handoff"],
                      prefix,calls,self.runtime["context_body"])
        self.record.update(status="PASSED_PUBLIC_SHARED_BATCH_ONLY",public_artifact_manifest=C.pin(C.encoded(result)),
                           fresh_compiled_modules=len(self.selection["parts"][index]["targets"]),
                           exact_reused_prerequisites=len(prefix["modules"]),kernel_replay_acceptance=False,
                           duplicated_current_compilation=0,full_native_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)

    def artifact_delivery(self):
        path=Path(self.args.artifact_map).resolve()
        C.need(path.is_relative_to(self.temp) and path.is_file() and not path.is_symlink(),"Owned exact artifact selection")
        raw=path.read_bytes()
        value=R.delivery(raw,self.args.partition if self.args.mode=="compile" else S.BATCHES,self.provider)
        C.atomic(self.evidence/"artifact-delivery.json",value,initial=True)
        return value

    def verify(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="verify","Exact public full verifier job")
        self.prepare(True)
        delivered=self.artifact_delivery()
        products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned public download staging")
        originals=Path(self.args.original_products).resolve()
        C.need(originals.is_relative_to(self.temp) and not originals.is_relative_to(self.repo),"Owned retained original prefix staging")
        union=R.restore(products,originals,self.repo/"lean/.lake/build",self.resume_boundary,S.BATCHES,self.runtime_key,
                         self.provider,self.config["public_handoff"],self.evidence,delivered,self.resume_selected)
        C.need(set(union["modules"])==set(self.source["modules_sha256"]),"Every current module has one explicit original or complete current compilation owner")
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
        replay_join=R.replay_union(union,replay_rows,self.repo/"lean/.lake/build",self.config["public_handoff"])
        C.atomic(self.evidence/"current-object-replay-join.json",replay_join,initial=True)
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
                           exact_same_workflow_artifacts_only=False,
                           explicit_prior_compilation_only=True,prior_compilation_modules=417,
                           current_object_replay_join=C.pin(C.encoded(replay_join)),
                           inherited_native_or_replay_credit=0,
                           final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)

    def diagnostics(self):
        C.need(not C.owned_children(),"No owned process remains before evidence census")
        result={};total=0
        for path in sorted(self.evidence.rglob("*")):
            st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No diagnostic symlinks")
            if stat.S_ISDIR(st.st_mode):continue
            C.need(stat.S_ISREG(st.st_mode),"Only ordinary diagnostic files")
            name=path.relative_to(self.evidence).as_posix()
            identity=C.file_pin(path,1073741824);total+=identity["bytes"]
            C.need(total<=1073741824 and len(result)<100000,"Complete finite diagnostic census")
            result[name]=identity
        return {"schema":"p196.public-full.complete-diagnostics.v1","files":result,"file_count":len(result),
                "total_bytes":total,"native_scope":self.record["status"],"Root_acceptance":None}

    def failure_display(self):
        """Bounded failure-only display; the original evidence remains authoritative."""
        if self.record.get("status") != "FAILED_OR_INCOMPLETE":
            return
        paths=["driver-error.txt"]
        phases=self.record.get("phases",[])
        if phases:
            receipt=phases[-1].get("receipt","")
            C.need(isinstance(receipt,str) and re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",receipt),
                   "Exact last failure-display phase")
            paths.extend([receipt,receipt.rsplit("/",1)[0]+"/stdout.log",receipt.rsplit("/",1)[0]+"/stderr.log"])
        remaining=262144
        for name in paths:
            path=self.evidence/name
            if not path.exists():
                continue
            C.need(path.resolve().is_relative_to(self.evidence) and not path.is_symlink(),
                   "Owned bounded failure-display body")
            whole=C.file_pin(path,1073741824)
            with path.open("rb") as stream:
                value=stream.read(min(65536,remaining))
            remaining-=len(value)
            print("PUBLIC_NATIVE_FAILURE_BODY "+json.dumps({"path":name,"whole":whole,
                  "displayed_bytes":len(value),"complete_display":len(value)==whole["bytes"],
                  "utf8":value.decode("utf-8","replace"),
                  "qualification":"Bounded display only; whole original bytes and identities remain in complete diagnostics."},
                  sort_keys=True),flush=True)

    def finish(self,error=None):
        cleanup=C.cleanup_owned()
        self.record["final_cleanup"]=cleanup
        if cleanup!={"killed":[],"remaining":{}}:
            error=error or RuntimeError("Unfinished owned public process")
        if error is not None:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["error"]={"type":type(error).__name__,"message":str(error)}
            if self.args.mode=="compile" and self.source is not None and self.runtime is not None:
                build=self.repo/"lean/.lake/build"
                if build.is_dir():
                    try:
                        partial=S.preserve_partial(build,self.workspace/"partial-public-objects",self.selection,
                            self.args.partition,self.source_key(),self.runtime_key,self.provider,self.config["public_handoff"])
                        self.record["partial_data_only"]=C.pin(C.encoded(partial))
                    except BaseException as partial_error:
                        self.record["partial_preservation_error"]={"type":type(partial_error).__name__,"message":str(partial_error)}
        self.record.update(finished_at=C.now(),elapsed_seconds=round(time.monotonic()-self.started,6))
        if self.record["elapsed_seconds"]>20880:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["whole_job_bound_exceeded"]=True
        C.atomic(self.evidence/"execution.json",self.record)
        try:
            census=self.diagnostics()
            C.atomic(self.workspace/"diagnostic-census.json",census,initial=True)
        except BaseException as diagnostic_error:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["diagnostic_error"]={"type":type(diagnostic_error).__name__,"message":str(diagnostic_error)}
            C.atomic(self.evidence/"execution.json",self.record)
        if self.record["status"]=="FAILED_OR_INCOMPLETE":
            try:
                self.failure_display()
            except BaseException as display_error:
                self.record["failure_display_error"]={"type":type(display_error).__name__,"message":str(display_error)[:1024]}
                C.atomic(self.evidence/"execution.json",self.record)
                print("PUBLIC_NATIVE_FAILURE_DISPLAY_ERROR "+json.dumps(self.record["failure_display_error"],sort_keys=True),flush=True)
        print("PUBLIC_P196_FULL_RESULT "+json.dumps({"status":self.record["status"],"mode":self.args.mode,
              "partition":self.args.partition,"execution":C.file_pin(self.evidence/"execution.json"),
              "snapshot":self.config["snapshot"],"Root_acceptance":None,"final_repository_acceptance":False},sort_keys=True),flush=True)
        return 0 if self.record["status"] in ("PASSED_PUBLIC_SHARED_BATCH_ONLY","PASSED_FIXED_PUBLIC_FULL_NATIVE_GATE") else 1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--mode",choices=("compile","verify"),required=True)
    parser.add_argument("--partition",type=int)
    parser.add_argument("--repo",required=True)
    parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    parser.add_argument("--products")
    parser.add_argument("--artifact-map")
    parser.add_argument("--original-products",required=True)
    args=parser.parse_args()
    if args.mode=="compile" and (args.partition not in range(2,S.BATCHES) or args.products is None or args.artifact_map is None):
        raise ValueError("Exact compile CLI")
    if args.mode=="verify" and (args.partition is not None or args.products is None or args.artifact_map is None):
        raise ValueError("Exact full verifier CLI")
    runtime=None;error=None
    def whole_deadline(signum,frame):raise TimeoutError("Whole public driver wall limit")
    signal.signal(signal.SIGALRM,whole_deadline);signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight()
        if args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:
            text=traceback.format_exc()
            (runtime.evidence/"driver-error.txt").write_text(text,encoding="utf-8")
        else:
            traceback.print_exc()
    if runtime is None:return 1
    result=runtime.finish(error)
    signal.alarm(0)
    return result

if __name__=="__main__":
    raise SystemExit(main())
