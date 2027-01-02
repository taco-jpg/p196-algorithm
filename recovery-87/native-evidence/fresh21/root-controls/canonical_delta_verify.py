#!/usr/bin/env python3
"""Fresh eight canonical additions and their exact thirteen current dependencies."""
from pathlib import Path
import argparse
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
import subprocess
import sys
import tarfile
import time
import traceback

PACKAGE=Path(__file__).resolve().parent
PINS={'public_common.py': {'bytes': 19386, 'sha256': 'bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67', 'git_blob': '4706b97c3dd3f1820903c7a45e57986ae0b3f7f9'}, 'public_products.py': {'bytes': 12038, 'sha256': '72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a', 'git_blob': '207950cdae8129a5ef8e5e6d2ca7dca24f953a1e'}, 'public_native_call.py': {'bytes': 8752, 'sha256': '1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579', 'git_blob': 'c76f7d9f8a2179b2f32b7c829447b1892487c65a'}, 'canonical_delta_contract.py': {'bytes': 32099, 'sha256': '1740d6702fbe28ab48fd8e8ef296e1287ac9376b9b5264daab7ad853848c5869', 'git_blob': 'f981573d251feede9add41751a20d05cce17a750'}, 'selection.json': {'bytes': 163019, 'sha256': '90b3961a8f0933b9603f376082af016898a8875069ead14e415f1c0ec4de7a4a', 'git_blob': '27ad95613d934259c90b7fb7ca72a03a747b5055'}, 'test_canonical_delta.py': {'bytes': 25904, 'sha256': '2282ffe2d35b38fce4c39113ccc82cadbbd19ca69090dd24db3da78b33051322', 'git_blob': 'a277196b9ada8de7c9eb19a0f4974aa25c6d2a95'}, 'antecedent-latest-thirteen/canonical_delta_contract.py': {'bytes': 24826, 'sha256': '43878019301150e43db92f2f5274d6ccd1c35efb4c639afd4948b0e9331d2200', 'git_blob': '281a958fdca01b1bcad24beaa240292244ad703b'}, 'antecedent-latest-thirteen/canonical_delta_verify.py': {'bytes': 47319, 'sha256': '1323fa0371105c88600c268bc5c2d75a21801f7b433f8f936315f558119b7206', 'git_blob': '60fb024af511a057e474390ea3e1b431eac881e5'}, 'antecedent-latest-thirteen/control_manifest.json': {'bytes': 1710, 'sha256': '210e364813257aa9043a8cf3de6f44119b79eb949cbe4db27b8385e0b94c00cc', 'git_blob': '427823dfe21f39aca7a8f88930f6f7f7a68e9794'}, 'antecedent-latest-thirteen/public_common.py': {'bytes': 19386, 'sha256': 'bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67', 'git_blob': '4706b97c3dd3f1820903c7a45e57986ae0b3f7f9'}, 'antecedent-latest-thirteen/public_native_call.py': {'bytes': 8752, 'sha256': '1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579', 'git_blob': 'c76f7d9f8a2179b2f32b7c829447b1892487c65a'}, 'antecedent-latest-thirteen/public_products.py': {'bytes': 12038, 'sha256': '72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a', 'git_blob': '207950cdae8129a5ef8e5e6d2ca7dca24f953a1e'}, 'antecedent-latest-thirteen/root_binding.json': {'bytes': 1982, 'sha256': 'd7e6b363375af44902c57d04121cdf08e288a1ba1ea811448b2dafddf9695f43', 'git_blob': '88aa09483e0c8dc503843d21365d5d82277bfe98'}, 'antecedent-latest-thirteen/selection.json': {'bytes': 93377, 'sha256': '1bd3994e86071fbeb11138b6c559f98bd584b9af22bd83d7e93127add66db2f7', 'git_blob': '334c68bae74ce51e7df576946574c040c46ea497'}, 'antecedent-latest-thirteen/test_canonical_delta.py': {'bytes': 22631, 'sha256': '7abc44cfb07f85ecbb052a13797100ae4fc0297c2473986c0166b71a369f68d5', 'git_blob': 'e4c48d3cef74435d11209a61894bd933f1d2c1f6'}, 'antecedent-latest-thirteen/verify-public-p196-latest-twelve-delta.yml': {'bytes': 14176, 'sha256': '4eb6b2be59990061a1d6d617315246683ecc6ac2a69eeaa93955bebc29e604ba', 'git_blob': '6ba9dd5263ae67efba53e142bb41f5eab4f2d2f5'}}

def load(name):
    path=PACKAGE/name;raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=PINS[name]:raise ValueError("Current public control differs: "+name)
    spec=importlib.util.spec_from_file_location(name[:-3],path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
C=load("public_common.py");P=load("public_products.py");D=load("canonical_delta_contract.py")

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
        self.workspace=self.temp/"p196-later-eight-delta-runtime"
        self.workspace.mkdir(mode=0o700,parents=False,exist_ok=False)
        for name in ("home","tmp","phases","calls"):
            (self.workspace/name if name in ("home","tmp") else self.evidence/name).mkdir(mode=0o700)
        self.env=C.clean_environment(self.workspace/"home",self.workspace/"tmp","/usr/local/bin:/usr/bin:/bin")
        self.env["ELAN_HOME"]=str(self.workspace/"elan")
        self.env["PATH"]=self.env["ELAN_HOME"]+"/bin:"+self.env["PATH"]
        self.provider={k:os.environ.get(k) for k in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF","GITHUB_RUN_ID",
                        "GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_JOB","GITHUB_EVENT_NAME")}
        C.need(self.provider["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
               and self.provider["GITHUB_EVENT_NAME"]=="push" and self.provider["GITHUB_JOB"]=="delta"
               and re.fullmatch("[0-9a-f]{40}",self.provider["GITHUB_SHA"] or "")
               and all(re.fullmatch("[1-9][0-9]*",self.provider[k] or "") for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")),
               "Exact public additive CI provider domain")
        C.enable_reaping()
        manifest_raw=(PACKAGE/"control_manifest.json").read_bytes()
        C.need(len(manifest_raw)<=1048576 and hashlib.sha256(manifest_raw).hexdigest()==args.manifest_sha256,
               "Whole current additive control manifest")
        self.manifest=C.strict(manifest_raw)
        C.need(self.manifest["schema"]=="p196.public-later-eight-delta.controls.v1"
               and set(self.manifest["files"])==set(PINS)|{"canonical_delta_verify.py","root_binding.json"},
               "Complete exact additive controls")
        self.control_before={n:C.file_pin(PACKAGE/n,1048576) for n in self.manifest["files"]}
        C.need(self.control_before==self.manifest["files"]
               and all(self.control_before[n]==pin for n,pin in PINS.items()),"All exact current control bytes")
        selection_raw=(PACKAGE/"selection.json").read_bytes()
        C.match(PACKAGE/"selection.json",PINS["selection.json"],1048576)
        self.selection=C.strict(selection_raw);D.validate_selection(self.selection)
        binding_raw=(PACKAGE/"root_binding.json").read_bytes()
        C.need(hashlib.sha256(binding_raw).hexdigest()==args.root_sha256,
               "Exact separately selected Root binding bytes")
        self.binding=C.strict(binding_raw)
        D.validate_binding(self.binding,self.selection)
        C.need(self.provider["GITHUB_REF"]==self.binding["expected_ci_ref"]
               and self.provider["GITHUB_WORKFLOW"]==self.binding["workflow_name"]
               and os.environ.get("GITHUB_RUN_NUMBER")==str(self.binding["expected_run_number"])
               and self.provider["GITHUB_RUN_ATTEMPT"]==str(self.binding["expected_attempt"]),
               "Single selected fresh additive workflow execution")
        C.need(self.binding["selection"]==C.pin(selection_raw),"Root binds this exact selected version/dependency profile")
        selected=self.selection
        self.config={k:selected[k] for k in ("toolchain","lean_commit","lean_native_sha256","checker","installer","resource_policy")}
        self.config.update(snapshot=self.binding["target"],expected_modules=7788,expected_registry_fragments=703,
                           expected_input_files=8506,native_files=selected["fixed_native_inputs"],audits=[])
        C.atomic(self.evidence/"controls-before.json",{"manifest":C.pin(manifest_raw),"files":self.control_before},initial=True)
        C.atomic(self.evidence/"calls.json",{"count":0,"bytes":0,"reserved":0},initial=True)
        (self.evidence/"calls.lock").write_bytes(b"")
        self.record={"schema":"p196.public-later-eight-delta.execution.v1","status":"FAILED_OR_INCOMPLETE",
                     "provider":self.provider,"snapshot":self.binding["target"],"baseline":self.binding["baseline"],
                     "selection":C.pin(selection_raw),"binding":C.file_pin(PACKAGE/"root_binding.json",1048576),
                     "started_at":C.now(),"private_restore":False,"protected_cache_selected":False,
                     "Serotine_ownership_granted":False,"remote_ref_writes":False,"Root_acceptance":None,
                     "full_current_native_acceptance":False,"baseline7780_evidence_join":None,
                     "final_repository_acceptance":False,"phases":[]}
        C.atomic(self.evidence/"execution.json",self.record,initial=True)
        self.source=None;self.runtime=None;self.build_phase=None
        _,control_dir=self.command(["git","--no-replace-objects","-c","core.hooksPath=/dev/null",
            "-C",str(PACKAGE.parents[1]),"cat-file","commit","HEAD"],self.workspace,60,"additive-control-parent")
        control_raw=(control_dir/"stdout.log").read_bytes()
        control_id=hashlib.sha1(b"commit "+str(len(control_raw)).encode()+b"\0"+control_raw).hexdigest()
        parents=[line[7:].decode("ascii") for line in control_raw.split(b"\n\n",1)[0].splitlines()
                 if line.startswith(b"parent ")]
        C.need(control_id==self.provider["GITHUB_SHA"] and parents==self.binding["expected_ci_parents"],
               "Exact actual verification commit and selected ordered parents")
        self.record["Root_binding"]=C.pin(binding_raw)
        self.record["preserved_old_literal_audits"]=self.selection["preserved_literal_audit_paths"]
        C.atomic(self.evidence/"execution.json",self.record)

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
                  *self.selection["preserved_literal_audit_paths"]]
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
        scopes=[("antecedent",PACKAGE/"antecedent-latest-thirteen"/"test_canonical_delta.py",
                 "p196.public-latest-twelve-delta.owned-cases.v1",40),
                ("current",PACKAGE/"test_canonical_delta.py",
                 "p196.public-later-eight-delta.owned-cases.v1",44)]
        for scope,module,schema,expected in scopes:
            output=self.evidence/("antecedent-owned-cases.json" if scope=="antecedent" else "owned-cases.json")
            self.command([sys.executable,"-I","-B",str(module),"--out",str(output)],
                         module.parent,180,scope+"-owned-cases")
            result=C.strict(output.read_bytes())
            names=sorted(re.findall(r"^    def (test[0-9]+_[A-Za-z0-9_]+)\(",module.read_text(),re.M))
            C.need(result["schema"]==schema
                   and result["status"]=="PASSED" and all(type(result[k]) is int for k in ("expected","ran","failures","errors","skipped"))
                   and result["expected"]==result["ran"]==len(names)==expected
                   and result["failures"]==result["errors"]==result["skipped"]==0
                   and result["methods"]==names and result["cases"]==[{"name":n,"status":"PASS"} for n in names]
                   and result["native_execution"] is False and result["production_authority"] is False
                   and type(result["original_endpoint_requests"]) is int and result["original_endpoint_requests"]==0,
                   "All exact antecedent/current real-file and refusal cases before native execution")
            self.record["antecedent_owned_cases" if scope=="antecedent" else "owned_cases"]=C.file_pin(output)
            C.atomic(self.evidence/"execution.json",self.record)

    def compilation_domain(self):
        return {"schema":"p196.public-full.fresh-compilation-domain.v1",
                "selection":PINS["selection.json"],"source":self.source_key(),"partition":0,
                "modules":sorted(D.sources(self.selection))}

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
        base["compilation_domain"]=self.compilation_domain()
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
        baseline=self.binding["baseline"];target=self.binding["target"]
        C.need(self.git("rev-list","--parents","-n","1","HEAD").decode().strip().split()==
               [target["commit"],*self.binding["expected_source_parents"]],"Exact additive canonical child and sole physical parent")
        C.need(self.git("rev-parse",baseline["commit"]+"^{tree}",baseline["commit"]+":lean").decode().splitlines()==
               [baseline["tree"],baseline["lean_tree"]],"Exact actual predecessor root and unchanged native subtree")
        paths=["lean","tools/verify.py","tools/lean_source.py","tools/registry_fragments.py",".gitattributes","AGENTS.md",
               *self.selection["preserved_literal_audit_paths"]]
        before=D.tree_rows(self.git("ls-tree","-r","-l","-z","--full-tree",baseline["commit"],"--",*paths))
        after=D.tree_rows(self.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--",*paths))
        boundary=D.check_transition(before,after,self.selection)
        parent=D.SOURCE_PARENT
        C.need(self.git("rev-list","--parents","-n","1",parent["commit"]).decode().strip().split()==
               [parent["commit"],*D.SOURCE_PARENT_PARENTS],"Exact selected122 native parent preserves its closed baseline lineage")
        C.need(self.git("rev-parse",parent["commit"]+"^{tree}",parent["commit"]+":lean").decode().splitlines()==
               [parent["tree"],baseline["lean_tree"]],"Exact current122 baseline root and native subtree")
        changed=self.git("diff","--name-only","--no-renames","-z",parent["commit"],"HEAD","--")
        C.need(set(x.decode("utf-8") for x in changed.split(b"\0") if x)==
               {row["path"] for row in self.selection["physical_operations"]},"Only the exact20 selected physical additions")
        physical_paths=[row["path"] for row in self.selection["physical_operations"]]
        physical_before=D.tree_rows(self.git("ls-tree","-r","-l","-z","--full-tree",parent["commit"],"--",*physical_paths))
        physical_after=D.tree_rows(self.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--",*physical_paths))
        physical_boundary=D.check_physical_transition(physical_before,physical_after,self.selection)
        C.need(self.git("status","--porcelain=v1","-z","--untracked-files=all")==b"","Fresh clean exact source checkout")
        self.source=self.inputs()
        baseline_identity=D.check_baseline_files(self.source["files"],before,self.selection)
        C.need(self.source["files"][".gitattributes"]["identity"]==self.selection["gitattributes"],
               "Literal source checkout attribute rules")
        self.closure=D.check_graph(self.source,self.selection)
        C.atomic(self.evidence/"native-source-boundary.json",{"baseline":baseline,"target":target,
                 "before":before,"after":after,"boundary":boundary,"closure":self.closure,
                 "baseline_complete_identity":baseline_identity,"physical_boundary":physical_boundary,
                 "physical_before":physical_before,"physical_after":physical_after},initial=True)
        C.atomic(self.evidence/"inputs-before.json",{"source":self.source_key(),"files":self.source["files"]},initial=True)
        report=self.evidence/"source-rules.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--rules-only","--report-json",str(report)],
                     self.repo,300,"literal-source-rules")
        body=C.strict(report.read_bytes())
        C.need(body["status"]=="passed" and body["mode"]=="rules-only" and body["errors"]==[]
               and body["source_modules_sha256"]==self.source["modules_sha256"]
               and body["source_tree_sha256"]==self.source["source_tree_sha256"]
               and all(body["phases"][key]["status"]=="not-run" for key in ("build","kernel_replay","axioms")),
               "Complete current source preflight grants no native credit")
        self.record["source_rules"]=C.file_pin(report);C.atomic(self.evidence/"execution.json",self.record)

    def current_compilation_calls(self):
        calls=[]
        for directory in sorted((self.evidence/"calls").iterdir()):
            value=C.strict((directory/"receipt.json").read_bytes())
            if value["metadata"].get("compilation_module") is not None:calls.append(value)
        return calls

    def verify_build_capture(self,report,native):
        captured=C.strict((native/"native-build-capture.json").read_bytes())
        expected=report["phases"]["build"]["complete_streams"]
        C.need(captured==expected and captured["complete"] is True and captured["overflow"] is False
               and captured["argv_exact"] is True and captured["cwd"]==str(self.repo/"lean"),
               "Complete literal changed-verifier build capture")
        total=0
        for name in ("stdout","stderr"):
            row=captured["streams"][name]
            C.need(row["path"]=="native-build."+name,"Exact original build-stream path")
            identity={k:row[k] for k in ("bytes","sha256","git_blob")}
            C.match(native/row["path"],identity,16777216);total+=identity["bytes"]
        C.need(type(captured["retained_bytes"]) is int and captured["retained_bytes"]==total
               and total<=16777216 and captured["maximum_combined_bytes"]==16777216,
               "Complete original build streams and literal16MiB limit")
        return C.file_pin(native/"native-build-capture.json")

    def preserve_objects(self,objects):
        build=self.repo/"lean/.lake/build";caps=self.selection["object_bounds"]
        rows=P.census(build,set(objects),caps)
        destination=self.workspace/"canonical-objects";destination.mkdir(mode=0o700)
        payload=destination/"payload";payload.mkdir(mode=0o700)
        for name,row in rows.items():
            target=payload/name;target.parent.mkdir(parents=True,exist_ok=True)
            try:os.link(build/name,target)
            except OSError:shutil.copyfile(build/name,target)
            C.match(target,row["identity"],caps["max_file_bytes"])
        C.need(P.census(payload,set(objects),caps)==rows,"Complete same-job object-copy readback")
        manifest={"schema":"p196.public-later-eight-delta.objects.v1","status":"COMPLETE_CURRENT_21_SOURCE_CLOSURE",
                  "provider":self.provider,"source":self.source_key(),"selection":PINS["selection.json"],
                  "runtime_key":self.runtime_key,"objects":objects,"files":rows,"file_count":len(rows),
                  "total_bytes":sum(row["identity"]["bytes"] for row in rows.values()),
                  "new_modules":D.new_modules(self.selection),"dependency_modules":D.dependency_modules(self.selection),
                  "no_inherited_replay_credit":True,"baseline7780_evidence_join":None,
                  "whole_repository_native_acceptance":False,"Root_acceptance":None}
        C.atomic(destination/"manifest.json",manifest,initial=True)
        return C.file_pin(destination/"manifest.json",16777216)

    def verify(self):
        self.prepare(True)
        ledger=self.repo/"lean/.lake/kernel-replay-ok.json"
        C.need(not ledger.exists() and not ledger.is_symlink() and self.current_compilation_calls()==[],
               "No selected module compiled or accepted before the fresh verifier")
        generated=self.repo/"lean/.lake/build/lib/lean/P196"
        C.need(not generated.exists() or not any(generated.rglob("*.olean")),"No imported P196 object cache")
        native=self.evidence/"native";native.mkdir(mode=0o700)
        report_path=native/"delta-verification.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--changed",
                      self.binding["baseline"]["commit"],"--report-json",str(report_path)],
                     self.repo,min(18480,self.remaining(1800)),"literal-changed-verifier")
        report=C.strict(report_path.read_bytes())
        accepted=D.accept_report(report,self.source,self.selection,self.binding)
        build_capture=self.verify_build_capture(report,native)
        objects={m:C.replay_object(self.repo,m,self.config["toolchain"]) for m in sorted(D.sources(self.selection))}
        C.need(C.strict(ledger.read_bytes())==accepted
               and all(accepted[m]==objects[m]["replay_key"] for m in D.new_modules(self.selection)),
               "The unchanged verifier ledger contains exactly8 fresh same-object keys")
        checker=self.workspace/"official-checker-entry"
        for index,module in enumerate(D.dependency_modules(self.selection)):
            self.command(["lake","env",str(checker),module],self.repo/"lean",1205,"dependency-replay-%02d"%index)
        type_dir=self.workspace/"public-type-queries";type_dir.mkdir(mode=0o700)
        type_records=[]
        for index,row in enumerate(self.selection["new_sources"]):
            body=D.type_audit(row);path=type_dir/("Types%02d.lean"%index)
            with path.open("xb") as stream:stream.write(body);stream.flush();os.fsync(stream.fileno())
            query_pin=C.pin(body)
            phase,directory=self.command(["lake","env","lean",str(path)],self.repo/"lean",1205,"public-types-%02d"%index)
            C.match(path,query_pin,1048576)
            output=(directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes()
            observed=C.observe_axioms(output,row["public_declarations"])
            type_records.append({"module":row["module"],"source":row["source"],"query":query_pin,
                                 "query_complete_utf8":body.decode("utf-8"),"public_names":row["public_declarations"],
                                 "phase":phase,"observed_axioms":observed,
                                 "qualification":"Complete current #check @ queries with pp.all and current axiom prints; no historical type acceptance transfer."})
            C.atomic(self.evidence/"public-types-and-axioms.json",{"records":type_records},initial=index==0)
        C.need(len(type_records)==8 and sum(len(row["public_names"]) for row in type_records)==330,
               "All8 current modules and330 explicit public type queries")
        replays=self.call_evidence()
        final_objects={m:C.replay_object(self.repo,m,self.config["toolchain"]) for m in objects}
        C.need(final_objects==objects and C.strict(ledger.read_bytes())==accepted,
               "Every21 object and trace remains literal; no manufactured dependency replay ledger")
        call_scope=D.accept_calls(self.current_compilation_calls(),replays,objects,self.selection,
                                 {"compiler_native":self.runtime_key["compiler_native"],
                                  "checker_native":self.runtime["checker_native"]})
        self.check_after()
        object_manifest=self.preserve_objects(objects)
        self.record.update(status="PASSED_NEW_CANONICAL_8_AND_DEPENDENCY_13_ONLY",
                           native_verifier=C.file_pin(report_path),build_capture=build_capture,
                           exact8_fresh_verifier_ledger=C.file_pin(ledger),native_calls=call_scope,
                           public_type_and_axiom_queries=C.file_pin(self.evidence/"public-types-and-axioms.json"),
                           retained21_object_manifest=object_manifest,objects=objects,
                           baseline7780_evidence_join=None,inherited_native_or_replay_credit=0,
                           full_current_native_acceptance=False,Root_acceptance=None)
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
        cleanup=C.cleanup_owned();self.record["final_cleanup"]=cleanup
        if cleanup!={"killed":[],"remaining":{}}:error=error or RuntimeError("Unfinished owned public process")
        if error is not None:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["error"]={"type":type(error).__name__,"message":str(error)}
        self.record.update(finished_at=C.now(),elapsed_seconds=round(time.monotonic()-self.started,6))
        if self.record["elapsed_seconds"]>20880:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["whole_job_bound_exceeded"]=True
        C.atomic(self.evidence/"execution.json",self.record)
        try:
            C.atomic(self.workspace/"diagnostic-census.json",self.diagnostics(),initial=True)
        except BaseException as failure:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["diagnostic_error"]={"type":type(failure).__name__,"message":str(failure)}
            C.atomic(self.evidence/"execution.json",self.record)
        if self.record["status"]=="FAILED_OR_INCOMPLETE":
            try:self.failure_display()
            except BaseException as failure:
                self.record["failure_display_error"]={"type":type(failure).__name__,"message":str(failure)[:1024]}
                C.atomic(self.evidence/"execution.json",self.record)
        print("PUBLIC_CANONICAL_DELTA_RESULT "+json.dumps({
            "status":self.record["status"],"execution":C.file_pin(self.evidence/"execution.json"),
            "snapshot":self.binding["target"],"new_modules":8,"dependency_modules":13,
            "baseline7780_evidence_join":None,"Root_acceptance":None,"full_current_native_acceptance":False},sort_keys=True),flush=True)
        return 0 if self.record["status"]=="PASSED_NEW_CANONICAL_8_AND_DEPENDENCY_13_ONLY" else 1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",required=True);parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True);parser.add_argument("--root-sha256",required=True)
    args=parser.parse_args();runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole public additive driver wall limit")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(20880);C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight();runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result
if __name__=="__main__":raise SystemExit(main())
