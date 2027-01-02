#!/usr/bin/env python3
"""Fresh54-source Common06 compilation and same-object official replay only."""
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
PINS={"antecedent-width-one/canonical_delta_contract.py":{"bytes":22467,"sha256":"d01f023c664321c89b7bf2aa8db62856383a7b6abd2c501e0a94babf7c74adfc","git_blob":"95ad9c0477ff27e17a5e5ab31672e407aad8770d"},"antecedent-width-one/export_diagnostics.py":{"bytes":10961,"sha256":"aac14372808f08e5829f324eb5a1ab17aafc403af502b28d7d01ec3da812ee3c","git_blob":"8b9f9d8097e07115c80a05df92ea230ea3900d55"},"antecedent-width-one/lean_source.py":{"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"},"antecedent-width-one/public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"antecedent-width-one/public_native_call.py":{"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"},"antecedent-width-one/public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"antecedent-width-one/selection.json":{"bytes":32606,"sha256":"bd54f277d1b339022eb81a8de1282b3ae23d6711a171a0bb4730a5a455d82800","git_blob":"0d6891c1a457eb78a99186a9cb70c0973bbcc797"},"antecedent-width-one/test_canonical_delta.py":{"bytes":21117,"sha256":"bced5729fc13ed3740de348c5d7e15917b9725be584919cdd9d0ca8fa0cc487e","git_blob":"f58347597a21a6dc9afe611e5a38523c9b450cc9"},"antecedent-width-one/test_width_one.py":{"bytes":16093,"sha256":"78acb8f6159597144f07598bae7897293b45fb044a7b247bd3d14c163f3f786a","git_blob":"6f792d4060a88f3dab077d4e0ede40745e1c91bc"},"antecedent-width-one/width_one_contract.py":{"bytes":13546,"sha256":"37ed5d69eb2eab2df0a2ad25f0d8a4127faeb9f0e00f04e5a5fdd7a01934094f","git_blob":"ffbe243af27da16463acec5be7b50617b0c568f4"},"antecedent-width-one/width_one_native.py":{"bytes":43350,"sha256":"a8dc533453fed686473a49b69482ccf14bd7fc5eac5f7f7d07770c32f54c731f","git_blob":"88ef358e3775d1061d4e51dedacb018aaa7e3898"},"antecedent-width-one/width_one_selection.json":{"bytes":9667,"sha256":"dbf2b541d7298bc6584205995445e23c0e0929f945d890335a0d9d99eca73b2d","git_blob":"5f5ce32f2f6a06611d8aa9f93bcd67bccbc5a69c"},"antecedent-width-one-source/lean/P196/Automata/BoundaryTransducers/ScalarClock/ScalarClock.lean":{"bytes":2462,"sha256":"e9e89c4245247dad196d8af0279c85adbbfe3f53a32db8746173397aef688c83","git_blob":"380794336bfc106f92e83143ac03c8e2b5d95db0"},"antecedent-width-one-source/lean/P196/Boundaries/SevenStep/ScalarHierarchy/ScalarOrbit.lean":{"bytes":7501,"sha256":"b5171a6f9ea41be7a41a9c1f0c9b3e9248cf458dd933073d194fd07d464fd589","git_blob":"d4912ce01856a13b96d67721085285d5f8f76df0"},"antecedent-width-one-source/lean/P196/Boundaries/SevenStep/ScalarHierarchy/WidthOne.lean":{"bytes":3753,"sha256":"729227b718d050320b77bf50ed92532dd62016f9c9671e934630d2010e3e46da","git_blob":"ca69ca8e2425c06312257b057a84fadf1d9f67dc"},"antecedent-width-one-source/lean/P196/Boundaries/SevenStep/ScalarWholeWord/ActualScalar.lean":{"bytes":3548,"sha256":"68bb5dc0dba75c0081dc294b626822cb06502b2a8f05d476d65cbf3cfb98ee74","git_blob":"0041b390253b345da89fe2ea79787cb3d7271b7f"},"antecedent-width-one-source/lean/P196/Foundations/LychrelDigitSums.lean":{"bytes":218869,"sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889","git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53"},"antecedent-width-one-source/lean/lake-manifest.json":{"bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"antecedent-width-one-source/lean/lakefile.toml":{"bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"antecedent-width-one-source/lean/lean-toolchain":{"bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"},"common06_contract.py":{"bytes":17028,"sha256":"4486ebb0f04de52ae9dee19bfb7aea807e2bc63f54e59641ce5278a4d5377a81","git_blob":"e0bdfa6b6765d5109fe37cd4af0890b8f44cd979"},"common06_selection.json":{"bytes":41612,"sha256":"e00943ce7c4a24e035613c28a74cb916903b0371beb6fb4e042ecdb8f6a5e65f","git_blob":"65142f94b755df10a9159242efa6f132f324278b"},"export_diagnostics.py":{"bytes":20335,"sha256":"b20e6a2159a296377f5330d4e92345b4751cf5784c6769062f57eb24e2c40df5","git_blob":"0568be8d799c76f59dc829980ed12a187a577755"},"lean_source.py":{"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"},"public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"public_native_call.py":{"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"},"public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"test_common06.py":{"bytes":24333,"sha256":"f55328d1d8f2e0b625e22bda47092c4d0d835e3a95941d29d7a2acded4d6ae25","git_blob":"c52f8002e89dc8c890d378f8f4a220422eb05950"}}

def load(name):
    path=PACKAGE/name;raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=PINS[name]:raise ValueError("Current public control differs: "+name)
    spec=importlib.util.spec_from_file_location(name[:-3],path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
C=load("public_common.py");P=load("public_products.py");D=load("common06_contract.py");L=load("lean_source.py")

def source_module(path,name,expected):
    C.match(path,expected)
    spec=importlib.util.spec_from_file_location(name,path);mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod);return mod

class Runtime:
    def __init__(self,args):
        self.args=args;self.started=time.monotonic();self.sequence=0
        self.repo=Path(args.repo).resolve();self.evidence=Path(args.evidence).resolve()
        self.temp=Path(os.environ["RUNNER_TEMP"]).resolve()
        C.need(os.environ.get("GITHUB_ACTIONS")=="true"
               and self.repo.is_relative_to(Path(os.environ["GITHUB_WORKSPACE"]).resolve()),
               "Explicit immutable public Actions source checkout")
        C.need(self.evidence.is_relative_to(self.temp) and not self.evidence.is_relative_to(self.repo),
               "External owned complete evidence")
        self.evidence.mkdir(mode=0o700,parents=False,exist_ok=False)
        self.workspace=self.temp/"p196-common06-runtime"
        self.workspace.mkdir(mode=0o700,parents=False,exist_ok=False)
        for name in ("home","tmp","phases","calls"):
            (self.workspace/name if name in ("home","tmp") else self.evidence/name).mkdir(mode=0o700)
        self.env=C.clean_environment(self.workspace/"home",self.workspace/"tmp","/usr/local/bin:/usr/bin:/bin")
        self.env["ELAN_HOME"]=str(self.workspace/"elan")
        self.env["PATH"]=self.env["ELAN_HOME"]+"/bin:"+self.env["PATH"]
        self.provider={key:os.environ.get(key) for key in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF",
                       "GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_RUN_NUMBER","GITHUB_WORKFLOW","GITHUB_JOB","GITHUB_EVENT_NAME")}
        C.need(self.provider["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
               and self.provider["GITHUB_REF"]=="refs/heads/organization/physical-reorganization-checkpoint-35"
               and self.provider["GITHUB_EVENT_NAME"]=="push" and self.provider["GITHUB_JOB"]=="common06"
               and re.fullmatch("[0-9a-f]{40}",self.provider["GITHUB_SHA"] or "")
               and all(re.fullmatch("[1-9][0-9]*",self.provider[key] or "") for key in
                       ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_RUN_NUMBER")),
               "Exact current checkpoint job and actual provider")
        C.enable_reaping()
        manifest_raw=(PACKAGE/"control_manifest.json").read_bytes()
        C.need(len(manifest_raw)<=1048576 and hashlib.sha256(manifest_raw).hexdigest()==args.manifest_sha256,
               "Whole selected Common06 control manifest")
        self.manifest=C.strict(manifest_raw)
        C.need(set(self.manifest)=={"schema","files"} and self.manifest["schema"]=="p196.common06.controls.v1"
               and set(self.manifest["files"])==set(PINS)|{"common06_native.py","root_binding.json"},
               "Complete exact Common06 control files")
        self.control_before={name:C.file_pin(PACKAGE/name,1048576) for name in self.manifest["files"]}
        C.need(self.control_before==self.manifest["files"]
               and all(self.control_before[name]==pin for name,pin in PINS.items()),
               "Every selected whole control identity")
        selection_raw=(PACKAGE/"common06_selection.json").read_bytes()
        self.selection=C.strict(selection_raw);D.validate_selection(self.selection)
        binding_raw=(PACKAGE/"root_binding.json").read_bytes()
        C.need(hashlib.sha256(binding_raw).hexdigest()==args.root_sha256,"Whole externally selected Root binding")
        self.binding=C.strict(binding_raw)
        self.issued,self.expires=D.validate_binding(self.binding,self.selection)
        C.need(self.issued<=time.time()<self.expires,"Current unexpired external Root authority")
        C.need(self.provider["GITHUB_WORKFLOW"]==self.binding["workflow_name"]
               and self.provider["GITHUB_RUN_NUMBER"]==str(self.binding["expected_run_number"])
               and self.provider["GITHUB_RUN_ATTEMPT"]==str(self.binding["expected_attempt"]),
               "Exact observed workflow counter and attempt")
        self.config={key:self.selection[key] for key in
                     ("toolchain","lean_commit","lean_native_sha256","checker","installer","resource_policy")}
        self.config.update(snapshot=self.binding["source"],audits=[])
        C.atomic(self.evidence/"controls-before.json",{"manifest":C.pin(manifest_raw),"files":self.control_before},initial=True)
        C.atomic(self.evidence/"calls.json",{"count":0,"bytes":0,"reserved":0},initial=True)
        (self.evidence/"calls.lock").write_bytes(b"")
        self.record={"schema":"p196.common06.fresh-native-execution.v1","status":"FAILED_OR_INCOMPLETE",
                     "provider":self.provider,"snapshot":self.binding["source"],"selection":C.pin(selection_raw),
                     "Root_binding":C.pin(binding_raw),"started_at":C.now(),"phases":[],
                     "historical_endpoint_requests":0,"historical_object_reuse":0,"inherited_replay_credit":0,
                     "failed_common06_product_reuse":False,"private_restore":False,"remote_ref_writes":False,
                     "whole_repository_native_acceptance":False,"Root_acceptance":None}
        C.atomic(self.evidence/"execution.json",self.record,initial=True)
        self.source=None;self.runtime=None;self.build_phase=None
        _,directory=self.command(["git","--no-replace-objects","-c","core.hooksPath=/dev/null",
                                  "-C",str(PACKAGE.parents[1]),"cat-file","commit","HEAD"],
                                 self.workspace,60,"actual-control-commit")
        raw=(directory/"stdout.log").read_bytes()
        actual=hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        parents=[line[7:].decode("ascii") for line in raw.split(b"\n\n",1)[0].splitlines()
                 if line.startswith(b"parent ")]
        C.need(actual==self.provider["GITHUB_SHA"] and parents==self.binding["expected_ci_parents"],
               "Actual CI commit and exact ordered external parents")
        self.record["actual_control_commit"]=C.pin(raw)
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

    def current_compilation_calls(self):
        calls=[]
        for directory in sorted((self.evidence/"calls").iterdir()):
            value=C.strict((directory/"receipt.json").read_bytes())
            if value["metadata"].get("compilation_module") is not None:calls.append(value)
        return calls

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

    def inputs(self):
        cfg=self.config;source=cfg["snapshot"]
        C.need(self.git("rev-parse","HEAD^{commit}").decode().strip()==source["commit"]
               and self.git("rev-parse","HEAD^{tree}").decode().strip()==source["tree"]
               and self.git("rev-parse","HEAD:lean").decode().strip()==source["lean_tree"]
               and self.git("rev-parse","HEAD:lean/P196").decode().strip()==source["p196_tree"],
               "Exact canonical commit/root/whole Lean/P196 identities")
        selected=[row["path"] for row in self.selection["modules"]]+list(self.selection["fixed_inputs"])
        tree=self.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--",*selected)
        expected={row["path"]:row["source"] for row in self.selection["modules"]}
        expected.update(self.selection["fixed_inputs"])
        inventory={}
        for item in tree.split(b"\0"):
            if not item:continue
            metadata,name=item.split(b"\t",1);mode,kind,sha,size=metadata.decode("ascii").split()
            name=name.decode("utf-8")
            C.need(name in expected and name not in inventory and mode=="100644" and kind=="blob"
                   and sha==expected[name]["git_blob"] and int(size)==expected[name]["bytes"],
                   "Complete ordinary selected native tree leaf")
            inventory[name]={"mode":mode,"identity":expected[name]}
        files,graph=D.validate_source_files(self.repo,self.selection,L)
        C.need(inventory==files and len(files)==57,"All54 project modules and three fixed project inputs")
        modules={row["module"]:row["source"]["sha256"] for row in self.selection["modules"]}
        return {"files":files,"modules_sha256":dict(sorted(modules.items())),
                "graph":graph,"weights":{row["module"]:row["source"]["bytes"] for row in self.selection["modules"]},
                "source_tree_sha256":hashlib.sha256(C.encoded({"source":source,"files":files,"graph":graph})).hexdigest()}

    def fixtures(self):
        domains=[("antecedent-width-one/test_canonical_delta.py","antecedent-cases.json",36,
                  "p196.public-moving-cuts-periodic-forcing.owned-cases.v1","antecedent-cases",[],"antecedent_cases"),
                 ("antecedent-width-one/test_width_one.py","width-one-cases.json",28,
                  "p196.width-one.owned-cases.v1","width-one-cases",["--source-root",str(PACKAGE/"antecedent-width-one-source")],"width_one_cases"),
                 ("test_common06.py","owned-cases.json",32,
                  "p196.common06.owned-cases.v1","owned-cases",["--source-root",str(self.repo)],"owned_cases")]
        for source,filename,count,schema,phase,extra,key in domains:
            output=self.evidence/filename
            self.command([sys.executable,"-I","-B",str(PACKAGE/source),"--out",str(output),*extra],
                         (PACKAGE/source).parent,180,phase)
            result=C.strict(output.read_bytes())
            names=sorted(re.findall(r"^    def (test[0-9]+_[A-Za-z0-9_]+)\(",
                                   (PACKAGE/source).read_text("utf-8"),re.M))
            C.need(result["schema"]==schema and result["status"]=="PASSED"
                   and all(type(result[k]) is int for k in ("expected","ran","failures","errors","skipped"))
                   and result["expected"]==result["ran"]==len(names)==count
                   and result["failures"]==result["errors"]==result["skipped"]==0
                   and result["methods"]==names and result["cases"]==[{"name":n,"status":"PASS"} for n in names]
                   and result["native_execution"] is False and result["production_authority"] is False
                   and type(result["original_endpoint_requests"]) is int and result["original_endpoint_requests"]==0,
                   "Every literal36, literal28 and separate32 case before native execution")
            self.record[key]=C.file_pin(output)
            C.atomic(self.evidence/"execution.json",self.record)

    def compilation_domain(self):
        return {"schema":"p196.public-full.fresh-compilation-domain.v1",
                "selection":PINS["common06_selection.json"],"source":self.source_key(),"partition":0,
                "modules":sorted(D.sources(self.selection))}

    def preflight(self):
        self.source=self.inputs()
        raw=self.git("cat-file","commit","HEAD")
        identity=hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        parents=[line[7:].decode("ascii") for line in raw.split(b"\n\n",1)[0].splitlines()
                 if line.startswith(b"parent ")]
        C.need(identity==self.binding["source"]["commit"] and parents==self.binding["expected_source_parents"],
               "Complete repaired source commit and sole actual predecessor")
        delta=self.git("diff-tree","--no-commit-id","--raw","--no-abbrev","-r","-z","--no-renames",
                       parents[0],self.binding["source"]["commit"])
        D.validate_source_transition(delta,self.selection,self.binding)
        D.require_empty_native_cache(self.repo)
        self.source_before_pin=C.atomic(self.evidence/"source-before.json",self.source,initial=True)
        self.record.update(source_before=self.source_before_pin,source_commit=C.pin(raw),
                           exact_source_transition=C.pin(delta),selected_modules=54,selected_public_queries=23)
        C.atomic(self.evidence/"execution.json",self.record)

    def check_after(self):
        after=self.inputs()
        C.need(after==self.source,"All selected current source bytes/imports unchanged after compilation/replay")
        self.runtime_unchanged()
        C.need(hashlib.sha256((PACKAGE/"control_manifest.json").read_bytes()).hexdigest()==self.args.manifest_sha256,
               "Control manifest remains literal")
        C.need(self.issued<=time.time()<self.expires,"Whole verification remains within genuine Root interval")
        self.record["source_after"]=C.atomic(self.evidence/"source-after.json",after,initial=True)

    def complete_phase_evidence(self):
        total=0;rows=[]
        for row in self.record["phases"]:
            path=self.evidence/row["receipt"]
            C.match(path,row["identity"],1048576)
            receipt=C.strict(path.read_bytes())
            D.verify_phase_streams(path.parent,receipt)
            total+=sum(receipt["streams"][name]["bytes"] for name in ("stdout","stderr"))
            rows.append({"name":row["name"],"receipt":row["receipt"],"identity":row["identity"]})
        C.need(total<=1073741824,"Original complete aggregate evidence bound")
        return {"phases":rows,"complete_stream_bytes":total,"all_complete":True}

    def verify(self):
        self.prepare(True)
        D.require_empty_native_cache(self.repo)
        C.need(self.current_compilation_calls()==[],"No selected project module compiled before the fresh build")
        deadline=time.monotonic()+18480
        def phase(argv,name,seconds=1205,cap=67108864):
            left=min(seconds,deadline-time.monotonic(),self.remaining(1200))
            C.need(left>0,"Original complete native verification wall bound")
            return self.command(argv,self.repo/"lean",left,name,cap=cap)
        build,directory=phase(["lake","build",*["+"+module for module in self.selection["target_modules"]]],
                              "fresh-54-build",18480,16777216)
        D.verify_phase_streams(directory,build)
        self.build_phase={"receipt":str(directory.relative_to(self.evidence))+"/receipt.json",
                          "identity":C.file_pin(directory/"receipt.json",1048576),
                          "stdout":C.file_pin(directory/"stdout.log",16777216),
                          "stderr":C.file_pin(directory/"stderr.log",16777216)}
        compilation=self.current_compilation_calls()
        C.need(len(compilation)==54 and {c["metadata"]["compilation_module"] for c in compilation}==
               set(D.sources(self.selection)),"Fresh exactly-once complete54-module compilation")
        for call in compilation:C.successful(call)
        objects={module:C.replay_object(self.repo,module,self.config["toolchain"])
                 for module in self.selection["topological_order"]}
        C.need(all(row["trace"] is not None for row in objects.values()),"Every fresh object has its exact trace")
        generated_before=P.census(self.repo/"lean/.lake/build",set(objects),self.selection["object_bounds"])
        checker=self.workspace/"official-checker-entry"
        for index,module in enumerate(self.selection["topological_order"]):
            phase(["lake","env",str(checker),module],"fresh-replay-%02d"%index)
        type_dir=self.workspace/"public-type-queries";type_dir.mkdir(mode=0o700)
        type_records=[];all_names=[]
        for index,module in enumerate(self.selection["target_modules"]):
            row=D.sources(self.selection)[module]
            body=D.type_audit(row);path=type_dir/("Common06Types%02d.lean"%index)
            with path.open("xb") as stream:stream.write(body);stream.flush();os.fsync(stream.fileno())
            query_pin=C.pin(body)
            query,query_dir=phase(["lake","env","lean",str(path)],"public-types-%02d"%index)
            C.match(path,query_pin,1048576)
            output=(query_dir/"stdout.log").read_bytes()+(query_dir/"stderr.log").read_bytes()
            observed=C.observe_axioms(output,row["public_declarations"])
            C.need(len(observed)==len(row["public_declarations"]),"All exact current public axiom queries")
            all_names+=row["public_declarations"]
            type_records.append({"module":module,"source":row["source"],"query":query_pin,
                "query_complete_utf8":body.decode("utf-8"),"public_names":row["public_declarations"],
                "phase":query,"observed_axioms":observed,
                "qualification":"Complete current #check @ with pp.all and axioms; no old type or object evidence transfer."})
        C.need(len(all_names)==len(set(all_names))==23,"All23 public declarations across both repaired roots")
        types_pin=C.atomic(self.evidence/"public-types-and-axioms.json",{"records":type_records},initial=True)
        replays=self.call_evidence()
        final_objects={module:C.replay_object(self.repo,module,self.config["toolchain"]) for module in objects}
        C.need(final_objects==objects and
               P.census(self.repo/"lean/.lake/build",set(objects),self.selection["object_bounds"])==generated_before,
               "All generated object and trace bytes remain identical through official replay and queries")
        call_scope=D.accept_calls(self.current_compilation_calls(),replays,objects,self.selection,
                                 {"compiler_native":self.runtime_key["compiler_native"],
                                  "checker_native":self.runtime["checker_native"]})
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"No external or inherited acceptance ledger")
        self.check_after()
        phases=self.complete_phase_evidence()
        replay_bundle=D.replay_phase_bundle(self.evidence,self.record["phases"],self.selection)
        replay_bundle_pin=C.atomic(self.evidence/"official-replay-phases.json",replay_bundle,initial=True)
        ledger={"schema":"p196.common06.fresh-same-object-replay-ledger.v1",
                "source":self.source_key(),"runtime_key":self.runtime_key,
                "keys":{module:objects[module]["replay_key"] for module in sorted(objects)},
                "all_54_fresh_compilations":True,"all_54_fresh_official_replays":True,
                "inherited_replay_credit":0,"Root_acceptance":None}
        ledger_pin=C.atomic(self.evidence/"fresh-replay-ledger.json",ledger,initial=True)
        object_manifest=self.preserve_objects(objects)
        proof={"schema":"p196.common06.fresh-native-proof.v1","status":"PASSED_TWO_SOURCE_REPAIR_54_ONLY",
               "provider":self.provider,"source":self.source_key(),"binding":self.record["Root_binding"],
               "source_before":self.record["source_before"],"source_after":self.record["source_after"],
               "selection":PINS["common06_selection.json"],"native_calls":call_scope,"objects":objects,
               "build":self.build_phase,"phases":phases,"runtime_key":self.runtime_key,
               "public_type_and_axiom_queries":types_pin,"complete_official_replay_phase_bundle":replay_bundle_pin,
               "fresh_replay_ledger":ledger_pin,"retained_object_manifest":object_manifest,
               "historical_endpoint_requests":0,"historical_object_reuse":0,"inherited_replay_credit":0,
               "failed_common06_product_reuse":False,"whole_repository_native_acceptance":False,"Root_acceptance":None}
        proof_pin=C.atomic(self.evidence/"common06-native-proof.json",proof,initial=True)
        C.need(time.monotonic()<=deadline,"Whole original verifier budget including evidence preservation")
        self.record.update(status="PASSED_FRESH_COMMON06_54_MODULE_CHECK_ONLY",native_proof=proof_pin,
                           native_calls=call_scope,public_queries=23,objects=objects,build=self.build_phase,
                           public_type_and_axiom_queries=types_pin,fresh_replay_ledger=ledger_pin,
                           complete_official_replay_phase_bundle=replay_bundle_pin,retained_object_manifest=object_manifest)
        C.atomic(self.evidence/"execution.json",self.record)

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
        manifest={"schema":"p196.common06.objects.v1","status":"COMPLETE_CURRENT_54_SOURCE_CLOSURE",
                  "provider":self.provider,"source":self.source_key(),"selection":PINS["common06_selection.json"],
                  "runtime_key":self.runtime_key,"objects":objects,"files":rows,"file_count":len(rows),
                  "total_bytes":sum(row["identity"]["bytes"] for row in rows.values()),
                  "changed_modules":D.new_modules(self.selection),"dependency_modules":D.dependency_modules(self.selection),
                  "no_inherited_replay_credit":True,"historical_endpoint_requests":0,
                  "whole_repository_native_acceptance":False,"Root_acceptance":None}
        C.atomic(destination/"manifest.json",manifest,initial=True)
        return C.file_pin(destination/"manifest.json",16777216)

    def finish(self,error=None):
        cleanup=C.cleanup_owned();self.record["final_cleanup"]=cleanup
        if cleanup!={"killed":[],"remaining":{}}:error=error or RuntimeError("Unfinished owned public process")
        if error is not None:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["error"]={"type":type(error).__name__,"message":str(error)}
        self.record.update(finished_at=C.now(),elapsed_seconds=round(time.monotonic()-self.started,6))
        if self.record["elapsed_seconds"]>20880 or not self.issued<=time.time()<self.expires:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["whole_job_or_Root_interval_exceeded"]=True
        C.atomic(self.evidence/"execution.json",self.record)
        try:
            C.atomic(self.workspace/"diagnostic-census.json",self.diagnostics(),initial=True)
        except BaseException as failure:
            self.record["status"]="FAILED_OR_INCOMPLETE"
            self.record["diagnostic_error"]={"type":type(failure).__name__,"message":str(failure)}
            C.atomic(self.evidence/"execution.json",self.record)
        print("PUBLIC_COMMON06_RESULT "+json.dumps({
            "status":self.record["status"],"execution":C.file_pin(self.evidence/"execution.json"),
            "source":self.binding["source"],"fresh_modules":54,"changed_modules":2,"public_queries":23,
            "historical_endpoint_requests":0,"inherited_replay_credit":0,
            "Root_acceptance":None,"whole_repository_native_acceptance":False},sort_keys=True),flush=True)
        return 0 if self.record["status"]=="PASSED_FRESH_COMMON06_54_MODULE_CHECK_ONLY" else 1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",required=True);parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True);parser.add_argument("--root-sha256",required=True)
    args=parser.parse_args();runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole bounded Common06 native driver wall limit")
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
