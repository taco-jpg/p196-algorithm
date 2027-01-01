#!/usr/bin/env python3
"""Focused strict build of one repaired module and its exact fresh dependencies."""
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
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "public-p196-shared"
DRIVER_PIN = {"bytes":47310,"sha256":"d6023576116a126357a9ca4e19447d7a283cdd30eff02467071c630a07dbf332","git_blob":"c82f286996a8c3159afed21c41abbcae73b66c83"}
MANIFEST_PIN = {"bytes":2100,"sha256":"5e5c8bbe85c092682241e62605d0967b08377793baf04d8c53d47f0ad4fdc136","git_blob":"83a0acdefbcad1650b70458b5884286e5c60769a"}
TARGET = "P196.DigitCarry.RunDynamics.BandBudgets.Cores"

def initial_pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def load_driver():
    if HERE.name != "public-p196-focused-cores" or SHARED.resolve() != SHARED or SHARED.is_symlink():
        raise ValueError("Exact adjacent public control directories")
    driver = SHARED / "public_full_verify.py"
    manifest = SHARED / "control_manifest.json"
    if initial_pin(driver.read_bytes()) != DRIVER_PIN or initial_pin(manifest.read_bytes()) != MANIFEST_PIN:
        raise ValueError("Exact literal shared driver and manifest")
    spec = importlib.util.spec_from_file_location("focused_literal_public_full_verify",driver)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

D = load_driver()
C = D.C
PINS = D.PINS
PACKAGE = D.PACKAGE

def closed_modules(graph, target):
    C.need(isinstance(graph,dict) and 0 < len(graph) <= 7525 and target in graph,
           "Finite actual source graph")
    done, active = set(), set()
    def visit(module):
        C.need(isinstance(module,str) and C.MODULE.fullmatch(module) and module in graph,
               "Exact existing P196 dependency")
        if module in done:
            return
        C.need(module not in active,"No dependency cycle")
        deps = graph[module]
        C.need(isinstance(deps,list) and all(isinstance(x,str) for x in deps)
               and deps == sorted(set(deps)), "Exact dependency list")
        active.add(module)
        for dependency in deps:
            visit(dependency)
        active.remove(module)
        done.add(module)
    visit(target)
    return sorted(done)

def verify_projection(state, projection):
    modules = closed_modules(state["graph"],projection["target"])
    C.need(modules == projection["modules"] and len(modules) == projection["closure_count"],
           "Complete exact focused closure")
    C.need(set(projection["graph"]) == set(projection["sources"]) == set(modules),
           "Complete focused graph and source pin domains")
    total = 0
    for module in modules:
        row = projection["sources"][module]
        path = "lean/"+module.replace(".","/")+".lean"
        C.need(row["path"] == path and row["identity"] == state["files"][path]["identity"]
               and state["files"][path]["mode"] == "100644"
               and projection["graph"][module] == state["graph"][module],
               "Every focused source and import edge is literal")
        total += row["identity"]["bytes"]
    C.need(type(projection["raw_source_bytes"]) is int and total == projection["raw_source_bytes"],
           "Complete focused source byte total")
    return modules

def verify_compilation(calls, projection, context_pin, native_pin):
    expected = projection["sources"]
    C.need(len(calls) == len(expected), "One fresh compilation per focused source")
    seen = set()
    for row in calls:
        C.successful(row)
        metadata = row["metadata"]
        module = metadata["compilation_module"]
        C.need(module in expected and module not in seen, "No duplicate or unselected compilation")
        seen.add(module)
        C.need(metadata["kind"] == "lean" and metadata["context"] == context_pin
               and metadata["native"] == native_pin
               and metadata["compilation_source_before"] == expected[module]["identity"]
               and metadata["compilation_source_after"] == expected[module]["identity"]
               and metadata["per_module_wall_seconds"] == 1200
               and metadata["per_module_address_space"] == 8589934592,
               "Exact strict same-source compiler call")
    C.need(seen == set(expected), "No omitted focused compilation")
    return sorted(seen)

def target_axioms(raw, expected):
    text = raw.decode("utf-8",errors="strict")
    pattern = r"^info: [^\n]*P196/DigitCarry/RunDynamics/BandBudgets/Cores\.lean:\d+:\d+: (.+)$"
    selected = re.findall(pattern,text,re.M)
    C.need(len(selected) == len(expected), "Complete five target axiom messages")
    return C.observe_axioms(("\n".join(selected)+"\n").encode("utf-8"),expected)

class FocusedRuntime(D.Runtime):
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
        base["compilation_domain"]=self.focused_domain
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


    def focused(self, cfg):
        C.need(self.provider["GITHUB_JOB"] == "focused_cores", "Exact focused job")
        C.need(cfg["schema"] == "p196.public-focused.bandbudgets-cores.v1"
               and cfg["target_module"] == TARGET
               and cfg["exact_build_argv"] == ["lake","build",TARGET]
               and cfg["private_restore"] is False and cfg["product_restore"] is False
               and type(cfg["old_native_replay_credit"]) is int and cfg["old_native_replay_credit"] == 0,
               "Explicit focused-only source domain")
        C.need(self.config["snapshot"] == cfg["prior_snapshot"]
               and C.pin((PACKAGE/"public_input.json").read_bytes()) == cfg["prior_input"]
               and self.config["resource_policy"] == cfg["resource_policy"]
               and self.manifest["files"] == cfg["shared_controls"]
               and cfg["shared_manifest"] == MANIFEST_PIN, "Literal prior configuration and controls")
        old_config = copy.deepcopy(self.config)
        self.config = copy.deepcopy(self.config)
        self.config["snapshot"] = cfg["snapshot"]
        C.need({k:v for k,v in self.config.items() if k != "snapshot"} ==
               {k:v for k,v in old_config.items() if k != "snapshot"},
               "Only source snapshot changes in effective setup input")
        self.record.update(snapshot=cfg["snapshot"],focused_config=C.pin((HERE/"config.json").read_bytes()),
                           full_native_acceptance=False,kernel_replay_acceptance=False,
                           source_snapshot_override_only=True,prior_config=C.pin(C.encoded(old_config)))
        C.atomic(self.evidence/"effective-config.json",self.config,initial=True)
        C.atomic(self.evidence/"execution.json",self.record)
        self.fixtures()
        self.command([sys.executable,"-I","-B",str(HERE/"test_focused.py"),"--out",
                      str(self.evidence/"focused-owned-cases.json")],HERE,120,"focused-owned-cases")
        owned = C.strict((self.evidence/"focused-owned-cases.json").read_bytes())
        expected = ["test_%02d_%s"%(i,name) for i,name in enumerate(
            ["exact_closure","missing_dependency","cycle","source_and_edge_binding",
             "compiled_domain","source_identity_and_limits","complete_command","target_axioms"],1)]
        C.need(owned["schema"] == "p196.focused-cores.owned-cases.v1"
               and owned["status"] == "PASSED" and type(owned["ran"]) is int and owned["ran"] == 8
               and owned["expected"] == owned["started"] == owned["passed"] == expected
               and all(owned[k] == [] for k in ("errors","failures","skipped","expected_failures","unexpected_successes")),
               "All eight focused cases complete before any native work")
        C.need(not (self.repo/"lean/.lake").exists(), "Fresh focused source has no prior products")
        self.source = self.inputs()
        projection = cfg["projection"]
        C.need(projection["target"] == TARGET and projection["closure_count"] == 23
               and projection["raw_source_bytes"] == 395287, "Exact selected focused count and bytes")
        modules = verify_projection(self.source,projection)
        target_path = projection["sources"][TARGET]["path"]
        prior_files = copy.deepcopy(self.source["files"])
        C.need(prior_files[target_path]["identity"] == projection["target_after"],
               "Exact repaired target body")
        prior_files[target_path]["identity"] = projection["target_before"]
        C.need(C.pin(C.encoded(prior_files)) == projection["prior_input_inventory"],
               "Every other native input literal to the complete retained inventory")
        C.atomic(self.evidence/"inputs-before.json",
                 {"source":self.source_key(),"files":self.source["files"]},initial=True)
        self.selection = {"schema":"p196.public-focused.closure.v1","target":TARGET,
                          "modules":modules,"graph":projection["graph"],"sources":projection["sources"],
                          "source":self.source_key(),"old_product_admission":False,
                          "inherited_replay_credit":0,"full_native_acceptance":False}
        C.atomic(self.evidence/"focused-selection.json",self.selection,initial=True)
        self.focused_domain = {"schema":"p196.public-full.fresh-compilation-domain.v1",
                               "selection":C.pin(C.encoded(self.selection)),"source":self.source_key(),
                               "partition":None,"modules":modules}
        self.prepare(False)
        C.need(self.current_compilation_calls() == [],"Preparation compiles no P196 source")
        phase, directory = self.command(cfg["exact_build_argv"],self.repo/"lean",
                                         min(18480,self.remaining(900)),"focused-cores-build")
        self.build_phase = phase
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),
               "Focused compilation creates no replay ledger")
        C.need(self.call_evidence() == {}, "Focused build grants no official replay credit")
        calls = self.current_compilation_calls()
        compiled = verify_compilation(calls,projection,self.runtime["context"],self.runtime_key["compiler_native"])
        axioms = target_axioms((directory/"stdout.log").read_bytes(),cfg["target_axiom_queries"])
        C.need(not re.search(rb"\b(?:warning|error):",(directory/"stderr.log").read_bytes(),re.I),
               "No strict build warning or error on stderr")
        self.check_after()
        C.need(self.runtime["checker_native"] is None and self.runtime["context_body"]["checker"] is None,
               "No official checker invoked in focused compilation")
        objects = {}
        for module in compiled:
            path = self.repo/"lean/.lake/build/lib/lean"/Path(*module.split("."))
            objects[module] = {"olean":C.file_pin(path.with_suffix(".olean")),
                               "trace":C.file_pin(path.with_suffix(".trace"))}
        C.atomic(self.evidence/"focused-objects.json",
                 {"objects":objects,"official_replay_invoked":False,"replay_acceptance":False},initial=True)
        self.record.update(status="PASSED_FOCUSED_STRICT_COMPILATION_ONLY",compiled_modules=compiled,
                           compiled_count=len(compiled),focused_axioms=axioms,
                           inherited_replay_credit=0,full_native_acceptance=False,
                           kernel_replay_acceptance=False,Root_acceptance=None,
                           final_repository_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)

def finish(runtime, error, own_before):
    cleanup = C.cleanup_owned()
    runtime.record["final_cleanup"] = cleanup
    if cleanup != {"killed":[],"remaining":{}}:
        error = error or RuntimeError("Unfinished owned focused process")
    try:
        C.need({name:C.file_pin(HERE/name,1048576) for name in own_before} == own_before,
               "Every focused control unchanged")
    except BaseException as after_error:
        error = error or after_error
    if error is not None:
        runtime.record.update(status="FAILED_OR_INCOMPLETE",
                              error={"type":type(error).__name__,"message":str(error)})
    runtime.record.update(finished_at=C.now(),elapsed_seconds=round(time.monotonic()-runtime.started,6))
    if runtime.record["elapsed_seconds"] > 20880:
        runtime.record.update(status="FAILED_OR_INCOMPLETE",whole_job_bound_exceeded=True)
    C.atomic(runtime.evidence/"execution.json",runtime.record)
    try:
        C.atomic(runtime.workspace/"diagnostic-census.json",runtime.diagnostics(),initial=True)
    except BaseException as census_error:
        runtime.record.update(status="FAILED_OR_INCOMPLETE",
                              diagnostic_error={"type":type(census_error).__name__,"message":str(census_error)})
        C.atomic(runtime.evidence/"execution.json",runtime.record)
    if runtime.record["status"] == "FAILED_OR_INCOMPLETE":
        runtime.failure_display()
    cases = {}
    for name in ("owned-cases.json","shared-owned-cases.json","focused-owned-cases.json"):
        path = runtime.evidence/name
        if path.is_file() and not path.is_symlink():
            cases[name] = {"identity":C.file_pin(path,1048576),"report":C.strict(path.read_bytes())}
    summary = {"schema":"p196.focused-cores.summary.v1","status":runtime.record["status"],
               "snapshot":runtime.config["snapshot"],"execution":C.file_pin(runtime.evidence/"execution.json"),
               "compiled_count":runtime.record.get("compiled_count"),"compiled_modules":runtime.record.get("compiled_modules"),
               "focused_axioms":runtime.record.get("focused_axioms"),"cases":cases,
               "full_native_acceptance":False,"kernel_replay_acceptance":False,"final_repository_acceptance":False,
               "Root_acceptance":None}
    raw = C.encoded(summary)
    C.need(len(raw) <= 32768, "Bounded complete focused summary")
    C.atomic(runtime.evidence/"focused-summary.json",summary,initial=True)
    print("PUBLIC_FOCUSED_CORES_RESULT "+json.dumps(summary,sort_keys=True),flush=True)
    return 0 if runtime.record["status"] == "PASSED_FOCUSED_STRICT_COMPILATION_ONLY" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo",required=True)
    parser.add_argument("--evidence",required=True)
    parser.add_argument("--config-sha256",required=True)
    args = parser.parse_args()
    config_raw = (HERE/"config.json").read_bytes()
    C.need(len(config_raw) <= 1048576 and hashlib.sha256(config_raw).hexdigest() == args.config_sha256,
           "Exact complete focused configuration")
    cfg = C.strict(config_raw)
    own_before = {name:C.file_pin(HERE/name,1048576) for name in ("run.py","config.json","test_focused.py")}
    runtime = None
    error = None
    def deadline(signum,frame):
        raise TimeoutError("Whole unchanged focused job wall limit")
    signal.signal(signal.SIGALRM,deadline)
    signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        actual_args = SimpleNamespace(repo=args.repo,evidence=args.evidence,mode="focused",partition=None,
                                      manifest_sha256=MANIFEST_PIN["sha256"],products=None,artifact_map=None)
        runtime = FocusedRuntime(actual_args)
        runtime.focused(cfg)
    except BaseException as failure:
        error = failure
        text = traceback.format_exc()
        if runtime is None:
            print(text,file=sys.stderr,flush=True)
        else:
            (runtime.evidence/"driver-error.txt").write_text(text,encoding="utf-8")
    try:
        return 1 if runtime is None else finish(runtime,error,own_before)
    finally:
        signal.alarm(0)

if __name__ == "__main__":
    raise SystemExit(main())
