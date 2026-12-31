#!/usr/bin/env python3
"""Reviewed local singleton envelope; original CI/private-task gates stay disabled."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import types
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
SELECTED = {
 "646137": {"module":"P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth",
  "original_module":"P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn",
  "source":"646137d668645465989a23a11863737669216e09","original_source":"3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
  "runner":"a0c243df19181b5181d8979930b752c1b494b375",
  "manifest":"32e5fe91eaa259edf169c6c6b7dd7469aa8bfdce","providers":124,"plan":"SELECTED124_DEPENDENCY_PLAN.json"}}
LOCAL_PROVIDER_MODULE="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"
LOCAL_PROVIDER_HELPER="97daa513609e74205d1f35362bf9b84b3ff582ef"
FINALIZER_125="1c58c518fd979c11e486bbb1a95a56703ae1eaf4"
STAGES = ["compile","default_replay","imported_axiom_audit","full_literal_audit"]
CURRENT = {
 "reservation": "ec7522f63009a4a92189063cea8c507259baabe8",
 "registry": "6d8c7a26a398814bc7a44013688b59583fd61bf7",
 "global_consumption": "158850b76bffd6fe59bd920059f896f363f5940b",
 "consumed": "55042b614aa8fa91eb1ebc89669c9fefc7cfdc19",
 "active_selection": "75bda4123105e97ac395a6dfccfe081f3d71ab56",
 "owner_snapshot": "40b87ab46ac07befcc9f2c98bea4bd7c59112fae"
}
CONSUMPTION = Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,"stack_bytes":67108864,
          "output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}
class LocalError(RuntimeError):
    pass
def need(ok,message):
    if not ok: raise LocalError(message)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def exact(path,expected=None):
    path=Path(path); before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and not path.is_symlink(),"Missing regular input: "+str(path))
    h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0"); n=0
    with path.open("rb") as stream:
        for b in iter(lambda:stream.read(1048576),b""): n+=len(b);h.update(b);g.update(b)
    after=path.lstat()
    need((before.st_size,before.st_mtime_ns,before.st_ino)==(after.st_size,after.st_mtime_ns,after.st_ino),
         "Input changed during read")
    got={"bytes":n,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    if expected is not None:
        need(got=={k:expected[k] for k in got},"Exact input differs: "+str(path))
        if "permissions" in expected:
            need(stat.S_IMODE(after.st_mode)==expected["permissions"],"Input mode differs")
    return {**got,"permissions":stat.S_IMODE(after.st_mode)}
def safe(root,relative):
    p=PurePosixPath(relative)
    need(not p.is_absolute() and p.parts and all(x not in ("",".","..") for x in p.parts),"Unsafe path")
    q=Path(root)
    for part in p.parts:
        q=q/part;need(not q.is_symlink(),"Symlink path")
    return q
def unique(raw):
    def hook(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate JSON key");out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=hook)
def read(path): return unique(Path(path).read_bytes())
def encoded(value): return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
def new(path,raw,mode=0o644):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream: stream.write(raw);stream.flush();os.fsync(stream.fileno())
    path.chmod(mode)
def selection(name):
    need(name in SELECTED,"Unselected target");return SELECTED[name]
def reservation(raw,target):
    need(isinstance(raw,bytes),"No public reservation")
    need(pin(raw)["git_blob"]==CURRENT["reservation"],"Unapproved public reservation")
    text=raw.decode()
    need(("Root972 reserves one original local attempt for exact source `"+target["source"]+"`, module "+target["module"]+",") in text,
         "No exact unentered local reservation")
def unconsumed(target,ids,registry):
    need(target["source"] not in ids,"Selected source is consumed")
    for r in registry:
        need(r.get("module")!=target["module"] and r.get("source",{}).get("git_blob")!=target["source"],
             "Selected module/source is accepted")
def consume_once(directory,target,record):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    need(directory.resolve()==directory.absolute(),"Symlink consumption directory")
    destination=directory/(target["source"]+".json");raw=encoded(record)
    new(destination,raw,0o444)
    fd=os.open(directory,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)
    return destination,pin(raw)
def configuration(expected_sha):
    path=ROOT/"CONFIG.local.json";raw=path.read_bytes()
    need(hashlib.sha256(raw).hexdigest()==expected_sha,"Unreviewed local configuration")
    C=unique(raw)
    need(C["schema"]=="p196.root972.local-firstentry.v1" and
         C["authority_kind"]=="EXACT_PUBLIC_GITHUB_RESERVATION","Wrong local authority")
    need(set(C["targets"])==set(SELECTED) and C["consumption_root"]==str(CONSUMPTION),"Changed selection")
    need(C["limits"]==LIMITS and C["runner_budget_seconds"]==750 and
         C["finalization_reserve_seconds"]==30,"Changed resource policy")
    exact(__file__,C["adapter_pin"])
    need({k:v["pin"]["git_blob"] for k,v in C["current"].items()}==CURRENT,"Changed fresh overlay")
    repair_files(C)
    return C,pin(raw)
def repair_files(C):
    helper=ROOT/"controls/source_successor.py"
    need(C["source_repair"]["helper_pin"]["git_blob"]=="75a02e697ca5e69570289290821bcac51ae119ac",
         "Unreviewed source-successor helper")
    exact(helper,C["source_repair"]["helper_pin"])
    for d in C["source_repair"]["files"].values():exact(safe(ROOT,d["path"]),d["pin"])
    D=C["targets"]["646137"]
    need(D["local_provider"]["helper_pin"]["git_blob"]==LOCAL_PROVIDER_HELPER,
         "Unreviewed local provider helper")
    exact(ROOT/"controls/local_provider.py",D["local_provider"]["helper_pin"])
    F=C["provider_finalizer"]
    need(F["path"]=="controls/original_finalize_125.py" and F["pin"]["git_blob"]==FINALIZER_125,
         "Unreviewed effective-provider finalizer")
    exact(safe(ROOT,F["path"]),F["pin"])
def authority(C,target,providers):
    values={}
    for k,d in C["current"].items():
        p=safe(ROOT,d["path"]);exact(p,d["pin"]);values[k]=p.read_bytes()
    reservation(values["reservation"],target)
    registry=unique(values["registry"]);global_consumed=unique(values["global_consumption"])
    consumed=unique(values["consumed"]);active=unique(values["active_selection"])
    owner=unique(values["owner_snapshot"])
    global_ids=global_consumed["consumed_source_ids"];ids=consumed["consumed_source_ids"]
    local_ids={r["source"] for r in consumed["local_actual_entries"]}
    need(len(registry)==1073 and len(global_ids)==len(set(global_ids))==global_consumed["count"]==756 and
         global_consumed["automatic_reentry_allowed"] is False,"Wrong observed global snapshot")
    need(local_ids=={"bef9e986b1492d774274e3febf196b1e97e9e4a7",
                    "3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
                    "5a810e0f284330b9b08299990785dd83349735ea",
                    "e1b0000cbe677da2b3cf47d6563ce20d5a7b899b",
                    "d7906c60f590e3eb9247b76359cfa139627065ed",
                    "f894740007f227d4f45507d8b9ca9620a8dc8d90",
                    "c72dc4a1317d498e92f56ef2c9d38afb3dba59ae",
                    "825cab035cbdd7334df26f53b1114b67c90806dc"} and
         len(consumed["local_actual_entries"])==8 and
         len(ids)==len(set(ids))==consumed["count"]==764 and
         set(ids)==set(global_ids)|local_ids and consumed["automatic_reentry_allowed"] is False and
         consumed["native_entries"]==0,"Wrong exact global/local consumption union")
    need(consumed["schema"]=="p196-root972-f894-consumers-current-consumption-overlay-v1" and
         consumed["status"]=="CURRENT_PUBLISHED_GLOBAL_PLUS_EIGHT_AUTHENTIC_LOCAL_OUTCOMES_TWO_CONSUMERS_UNENTERED" and
         consumed["owner"]=="Root972" and
         consumed["sources"]==["646137d668645465989a23a11863737669216e09","41e3348add1a9bfc76ee81b444dab6dc41980c83"] and
         target["source"] in consumed["sources"] and
         consumed["global_registry"]==C["current"]["registry"]["pin"] and
         consumed["global_consumption"]==C["current"]["global_consumption"]["pin"] and
         consumed["active_native62_selection"]==C["current"]["active_selection"]["pin"] and
         consumed["current_owner_snapshot"]==C["current"]["owner_snapshot"]["pin"],
         "Fresh observed authority join differs")
    need(owner["id"]==8219860240 and owner["updated_at"]==consumed["current_owner_updated_at"] and
         active["schema"]=="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1" and
         active["execution_performed"] is False and
         active["accepted_provider_count"]==1073 and
         active["accepted_provider_registry"]==C["current"]["registry"]["pin"] and
         active["cumulative_consumption"]==C["current"]["global_consumption"]["pin"] and
         active["counts"]["subjects"]==len(active["subjects"])==71,
         "Observed external owner/selection differs")
    additions={"55c1c4ec26ac5132f59f92802de7f4d65ae7df4a",
               "22aa7f13f75f2542a229fad7c89746ea63ddc647"}
    need(consumed["checks"]["union764"] is True and consumed["checks"]["global756"] is True and
         consumed["checks"]["local8"] is True and consumed["checks"]["owner_native64_active"] is True and
         consumed["checks"]["unreported_external_outcome_not_zero"] is True and
         set(consumed["external_native64_additions"])==additions and
         len(consumed["external_native64_additions"])==2 and
         all(g in owner["body"] for g in additions) and
         "CP520 published; Native64 original run64 active" in owner["body"] and
         "run52899638109 / job163771010839 / run_number64 / attempt1** is active" in owner["body"] and
         "73 sources /559 ordered audits /1155557 source bytes" in owner["body"],
         "Current exact active Native64 reservation differs")
    unconsumed(target,ids,registry);unconsumed(target,ids,active["subjects"])
    need(target["source"] not in additions,"Selected source is externally reserved")
    for suffix in ("absent_union","absent_registry","absent_external73"):
        need(consumed["checks"][target["source"]+"_"+suffix] is True,"Missing exact source exclusion")
    modules={r["module"] for r in registry}
    source_ids={r["source"].get("git_blob") for r in registry};source_sha={r["source"].get("sha256") for r in registry}
    object_ids={r["object"].get("git_blob") for r in registry};object_sha={r["object"].get("sha256") for r in registry}
    for r in providers.values():
        need(r["module"] not in modules and r["raw_source"]["git_blob"] not in source_ids and
             r["raw_source"]["sha256"] not in source_sha and r["raw_object"]["git_blob"] not in object_ids and
             r["raw_object"]["sha256"] not in object_sha,"Unexpected current provider overlap")
    return {"reservation":C["current"]["reservation"]["pin"],"registry":C["current"]["registry"]["pin"],
            "consumption":C["current"]["consumed"]["pin"],"global_consumption":C["current"]["global_consumption"]["pin"],
            "active_selection":C["current"]["active_selection"]["pin"],"owner_snapshot":C["current"]["owner_snapshot"]["pin"],
            "join":C["current"]["consumed"]["pin"],"target_unconsumed":True,"provider_overlap":0,
            "observed_global_counts":[1073,756],"local_consumption_union":764,
            "canonical_registry_adoption_by_this_run":False,"private_task_or_ci_identity_claimed":False,
            "external_original_outcomes":"OWNER_CP520_REPORTS_NATIVE64_ACTIVE_OUTCOMES_UNKNOWN",
            "active_selection_record_role":"HISTORICAL71_PLUS_TWO_EXACT_R14EARLY_EXTERNAL_RESERVATIONS",
            "externally_reserved_count":73,"canonical_global_snapshot_mutated":False}

def original(C,name):
    T=selection(name);D=C["targets"][name];P=Path(D["packet_root"])
    need(P.is_absolute() and P.resolve()==P,"Unreviewed packet location")
    exact(P/"MANIFEST.json",D["manifest_pin"])
    need(D["manifest_pin"]["git_blob"]==T["manifest"],"Wrong original manifest")
    M=read(P/"MANIFEST.json")
    need(M["provider_count"]==T["providers"] and M["target_count"]==1,"Changed original scope")
    for r in M["files"]: exact(safe(P,r["name"]),r["pin"])
    runner=P/"HOSTED_RUNNER.py"
    need(exact(runner)["git_blob"]==T["runner"],"Wrong original support module")
    S=importlib.util.spec_from_file_location("original_receiver_"+name,runner)
    O=importlib.util.module_from_spec(S);S.loader.exec_module(O)
    need(O.LIMITS==LIMITS and O.RUNNER_BUDGET_NS==750*10**9 and O.FINAL_RESERVE_NS==30*10**9,
         "Original resource policy differs")
    need(O.TARGETS==read(P/"TARGETS.json") and len(O.TARGETS)==1,"Original target differs")
    spec=O.TARGETS[0]
    need(spec["module"]==T["original_module"] and spec["source_git_sha1"]==T["original_source"] and
         spec["required_leaf_stage_order"]==STAGES,"Original selection differs")
    old=read(P/"CONFIG.unactivated.json")
    need(old["enabled"] is False and old["task"] is None,"Original CI controls enabled")
    providers=O.validate_closed_manifest(read(P/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),read(P/T["plan"]))
    need(len(providers)==T["providers"],"Wrong provider count")
    repair_files(C)
    HS=importlib.util.spec_from_file_location("a0_exact_source_successor",ROOT/"controls/source_successor.py")
    H=importlib.util.module_from_spec(HS);HS.loader.exec_module(H)
    spec=H.select(C,ROOT,P,spec,need,pin,exact,safe,read,CONSUMPTION)
    # Explicit effective-target view only; original frozen packet and manifest remain untouched.
    O.TARGETS=[spec]
    added,_=local_provider_join(D,providers)
    need(added["module"]==LOCAL_PROVIDER_MODULE and LOCAL_PROVIDER_MODULE not in providers,
         "Unexpected local provider addition")
    providers={**providers,LOCAL_PROVIDER_MODULE:added}
    need(len(providers)==125,"Wrong effective provider count")
    FS=importlib.util.spec_from_file_location("original_finalize_exact_125",
                                            safe(ROOT,C["provider_finalizer"]["path"]))
    F=importlib.util.module_from_spec(FS);FS.loader.exec_module(F)
    need(F.finalize_125.__code__.co_freevars==(),"Unexpected finalizer closure")
    O.LOCAL_FINALIZE_125=types.FunctionType(F.finalize_125.__code__,O.__dict__,"finalize_125")
    return D,P,O,spec,providers,old
def runtime(C):
    d=C["runtime_readiness"];exact(d["path"],d["pin"]);R=read(d["path"])
    need(R["status"]=="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE" and not R["failures"] and
         R["expected_standard_inputs"]==1471 and R["runtime_identity_inputs"]==5 and
         R["official_checker_revision"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f" and
         R["toolchain"]==C["toolchain"] and R["checker_root"]==C["checker_root"],"Wrong runtime readiness")
    need(len(R["records"])==1476 and len(R["official_checker_source_records"])==21,"Incomplete runtime inventory")
    observed=[]
    for r in R["records"]+R["official_checker_source_records"]:
        need(r["pass"] is True,"Failed runtime row");p=r["actual"]
        observed.append({"path":p["path"],**exact(p["path"],p)})
    return observed
def historical_pairs(D,providers):
    d=D["restoration"];exact(d["path"],d["pin"]);R=read(d["path"])
    need(R["required"]==R["complete"]==len(providers) and
         R["native_actions"]==R["provider_builds"]==R["provider_replays"]==0,"Wrong restoration receipt")
    indexed={r["module"]:r for r in R["rows"]}
    need(set(indexed)==set(providers),"Restoration scope differs")
    cache=Path(D["provider_cache"])
    need(R["destination"]==str(cache) and cache.resolve()==cache,"Restoration location differs")
    out=[]
    for module in sorted(providers):
        r=providers[module]
        for kind,base,suffix in (("source","sources",".lean"),("object","lib",".olean")):
            relative=str(Path(*module.split(".")).with_suffix(suffix))
            p=safe(cache,base+"/"+relative);expected=r["raw_"+kind];old=indexed[module]["files"][kind]
            need(indexed[module]["complete"] is True and old["status"]=="EXACT_WHOLE_READBACK" and
                 old["pin"]==expected and old["destination"]==str(p),"Copy provenance differs")
            out.append({"module":module,"kind":kind,"path":str(p),"relative":relative,
                        "pin":expected,"actual":exact(p,expected)})
    return out
def local_provider_join(D,providers):
    meta=D["local_provider"]
    need(meta["helper_pin"]["git_blob"]==LOCAL_PROVIDER_HELPER,"Unreviewed local provider helper")
    helper=ROOT/"controls/local_provider.py";exact(helper,meta["helper_pin"])
    I=Path(meta["intake_root"])
    need(I.is_absolute() and I.resolve()==I and
         str(I)=="/workspace/scratch/5c8c105226cc/f894_consumers_intake",
         "Unreviewed local-provider intake location")
    S=importlib.util.spec_from_file_location("exact_local_f894_provider",helper)
    H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
    P=Path(D["packet_root"])
    return H.verify_local_provider(I,providers,read(P/"SELECTED124_DEPENDENCY_PLAN.json"),
                                   need,pin,exact,safe,read)
def pairs(D,providers):
    need(LOCAL_PROVIDER_MODULE in providers and len(providers)==125,"Wrong qualified125 context")
    old={m:r for m,r in providers.items() if m!=LOCAL_PROVIDER_MODULE}
    added,rows=local_provider_join(D,old)
    need(providers[LOCAL_PROVIDER_MODULE]==added and len(rows)==2 and
         {r["kind"] for r in rows}=={"source","object"} and
         all(r["module"]==LOCAL_PROVIDER_MODULE for r in rows),"Changed exact local provider pair")
    out=historical_pairs(D,old)
    for r in rows:
        need(set(r)=={"module","kind","path","relative","pin"},"Unexpected local pair descriptor")
        out.append({**r,"actual":exact(r["path"],{**r["pin"],"permissions":0o444})})
    return out
def pure_tests(D,P,W):
    E=W/"evidence/original_pure";reuse=D.get("original_pure_evidence")
    if reuse is not None:
        for key,name in (("report","PREPARATION.json"),("log","PREPARATION_TESTS.log")):
            r=reuse[key];exact(r["path"],r["pin"]);new(E/name,Path(r["path"]).read_bytes())
    else:
        output=W/"evidence/original_pure_producer.log";output.parent.mkdir(parents=True,exist_ok=True)
        command=[sys.executable,"-B",str(P/"prepare_receiver.py"),"--packet",str(P),
                 "--manifest-sha256",D["manifest_pin"]["sha256"],"--stage-root",str(W/"original_pure_stage")]
        record={"command":command,"started_unix_ns":time.time_ns(),"returncode":None,"native_actions":0}
        try:
            with output.open("xb") as stream:
                r=subprocess.run(command,cwd=P,stdout=stream,stderr=subprocess.STDOUT,timeout=75,check=False)
                stream.flush();os.fsync(stream.fileno())
            record["returncode"]=r.returncode
            need(r.returncode==0,"Original nine tests failed")
        finally:
            new(W/"evidence/ORIGINAL_PURE_CALL.json",encoded(record))
            for filename in ("PREPARATION.json","PREPARATION_TESTS.log"):
                p=W/"original_pure_stage/evidence"/filename
                if p.is_file():new(E/filename,p.read_bytes())
    report=read(E/"PREPARATION.json");log=(E/"PREPARATION_TESTS.log").read_bytes()
    need(report["status"]=="PASS_PURE_PREPARATION_UNACTIVATED" and report["test_exit_code"]==0 and
         report["manifest_sha256"]==D["manifest_pin"]["sha256"] and report["test_output_pin"]==pin(log) and
         report["native_actions"]==report["provider_downloads"]==report["provider_builds"]==report["provider_replays"]==0 and
         re.search(rb"Ran 9 tests\b",log) and re.search(rb"(?m)^OK$",log),"No exact original nine-test PASS")
    return {"report":pin((E/"PREPARATION.json").read_bytes()),"log":pin(log),"tests":9,
            "status":"PASS_ACTUAL_ORIGINAL_NINE_TESTS","reused_existing_actual_evidence":reuse is not None}
def prepare(C,CP,name):
    T=selection(name);D,P,O,spec,providers,old=original(C,name);A=authority(C,T,providers)
    need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Original source already entered")
    W=ROOT/"contexts"/name;W.mkdir(parents=True,exist_ok=False)
    new(W/"PREPARATION_STARTED.json",encoded({"target":name,"status":"PURE_PREPARATION_STARTED_NATIVE_NOT_RUN",
                                            "config":CP,"unix_ns":time.time_ns()}))
    tests=pure_tests(D,P,W);rt=runtime(C);copies=pairs(D,providers)
    S=W/"work/source";L=W/"work/objects";S.mkdir(parents=True);L.mkdir()
    indexed={m:{} for m in providers};files=[]
    for row in copies:
        dest=safe(S if row["kind"]=="source" else L,row["relative"]);raw=Path(row["path"]).read_bytes()
        need(pin(raw)==row["pin"],"Provider changed before copy");new(dest,raw,0o444)
        got=exact(dest,{**row["pin"],"permissions":0o444})
        indexed[row["module"]][row["kind"]]={"path":str(dest),**got}
        files.append({"path":str(dest.relative_to(W)),**got})
    records=[]
    for module,pair in indexed.items():
        records.append({"module":module,"object_path":pair["object"]["path"],"source_path":pair["source"]["path"],
                        **{k:pair["object"][k] for k in ("bytes","sha256","permissions")},
                        "source_identity":{k:pair["source"][k] for k in ("bytes","sha256","permissions")},
                        "source_git_blob":pair["source"]["git_blob"],"object_git_blob":pair["object"]["git_blob"],
                        "provider_compilation_or_replay":False})
    source_paths=[]
    for kind in ("source","imported_axiom","audit"):
        relative=spec[kind+"_path"]
        raw=safe(ROOT,C["source_repair"]["files"][kind]["path"]).read_bytes()
        O.bind_raw(raw,tuple(spec[kind+"_pin"]),kind)
        need(pin(raw)["git_blob"]==spec[kind+"_git_sha1"],"Source identity differs")
        text=raw.decode()
        need([line for line in text.splitlines() if line.lstrip().startswith("#")]==spec[kind+"_commands"],
             "Changed exact query-command inventory")
        need(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)==spec[kind+"_imports"],"Changed source imports")
        if kind=="audit":
            need(len(re.findall(r"(?m)^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?",text))==
                 spec["literal_declarations"],"Changed full literal declaration count")
        dest=safe(S,relative);new(dest,raw,0o444);new(safe(W/"evidence/source",relative),raw)
        files.append({"path":str(dest.relative_to(W)),**exact(dest)});source_paths.append(str(dest))
    ready={"schema":"p196.root972.local-singleton-readiness.v1","status":"PASS_PURE_PREPARATION_UNENTERED",
           "target":name,"module":T["module"],"source":T["source"],"config":CP,"adapter":C["adapter_pin"],
           "context":str(W),"original_manifest":D["manifest_pin"],"original_runner":T["runner"],
           "provider_count":len(providers),"original_pure_tests":tests,"public_authority":A,
           "runtime_records":rt,"context_files":files,"source_paths":source_paths,
           "restored_accepted_objects":records,"selected_target":spec,"prior_accounting":old["prior_accounting"],
           "source_repair":C["source_repair"],
           "native_actions":0,"provider_builds":0,"provider_replays":0}
    new(W/"READY.json",encoded(ready))
    return {"target":name,"ready":pin((W/"READY.json").read_bytes()),"context":str(W),"native_actions":0}

class LocalRun:
    def __init__(self,C,CP,name,R,O,providers,start_ns):
        self.config,self.config_pin,self.name=C,CP,name
        self.target,self.ready,self.support,self.providers=selection(name),R,O,providers
        self.root=Path(R["context"]);self.work=self.root/"work";self.evidence=self.root/"evidence"
        self.start_ns,self.active_pid=start_ns,None
        self.source_paths=[Path(p) for p in R["source_paths"]]
        self.provider_paths=[Path(r[k]) for r in R["restored_accepted_objects"] for k in ("source_path","object_path")]
        self.runtime_records=[{k:r[k] for k in ("path","bytes","sha256","permissions")} for r in R["runtime_records"]]
        allowed=sorted(os.sched_getaffinity(0));need(allowed,"No allowed CPU");self.cpu=allowed[0]
        self.stage=types.MethodType(O.Run.stage,self)
        self.stop_group=types.MethodType(O.Run.stop_group,self)
        self.native_environment=types.MethodType(O.Run.native_environment,self)
        self.remaining=types.MethodType(O.Run.remaining,self)
        spec=R["selected_target"]
        self.report={"schema":"p196.root972.local-four-stage-result.v1","status":"RUNNING",
            "execution_route":"ACTUAL_LOCAL_PUBLIC_RESERVATION","private_task_or_github_actions_identity_claimed":False,
            "target_order":[self.target["module"]],
            "modules":[{"module":self.target["module"],"status":"UNRUN","accepted":False,
                        "source_query_count":len(spec["source_queries"]),
                        "full_audit_query_count":len(spec["audit_queries"]),
                        "imported_axiom_query_count":len(spec["imported_axiom_queries"]),
                        "full_literal_declarations":spec["literal_declarations"]}],
            "component_verified_prefix":[],"accepted_modules":[],"canonical_pool_admission":False,
            "stages":[],"restored_accepted_objects":R["restored_accepted_objects"],
            "runtime_inputs":len(self.runtime_records),"public_authority":R["public_authority"],
            "limits":O.LIMITS,"runner_budget_seconds":750,"finalization_reserve_seconds":30,
            "allowed_cpu_list_before":allowed,"selected_cpu":self.cpu,
            "provider_mode":"COPY_ONLY_EXISTING_ACCEPTED_EXACT_BYTES","provider_reconstruction_attempts":0,
            "provider_mathematical_credit":0,"prior_accounting":R["prior_accounting"],
            "prior_consumed_seconds":None,"all_research_seconds":None,"unknown_historical_remainder":"UNQUANTIFIED",
            "runner_started_unix_ns":time.time_ns(),"source_consumption":None,
            "original_pure_tests":R["original_pure_tests"],"required_stages":STAGES}
    def save(self):
        rows=self.report["stages"]
        self.report["controlled_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"]=sum(bool(r.get("started")) for r in rows)
        self.report["accepted_provider_stage_reruns_started"]=0
        self.report["accepted_source_recompilations_started"]=0
        self.report["accepted_provider_replays_started"]=0
        elapsed=time.monotonic_ns()-self.start_ns
        self.report["current_runner_charge_ns"]=elapsed
        self.report["current_runner_charge_seconds"]=self.support.seconds(elapsed)
        self.report["charge_scope"]="This actual local run including revalidation; prior preparation reported separately"
        self.support.atomic_json(self.evidence/"LEAN_VERIFICATION.json",self.report)
    def check_lease(self):
        # The unchanged stage hook now checks actual local authority, not a private lease.
        authority(self.config,self.target,self.providers)
        need(self.report["source_consumption"] is not None,"No durable local entry")
        exact(self.consumption_path,self.consumption_pin)
        exact(ROOT/"CONFIG.local.json",self.config_pin)
        exact(__file__,self.config["adapter_pin"])
        repair_files(self.config)
    def execute(self):
        O=self.support
        require,fingerprint=O.require,O.fingerprint
        module_path,exact_write=O.module_path,O.exact_write
        TARGETS=O.TARGETS
        source_root,objects=self.work/"source",self.work/"objects"
        toolchain=Path(self.config["toolchain"]);lean=toolchain/"bin/lean"
        checker=Path(self.config["checker_root"])/".lake/build/bin/lean4checker"
        env=self.native_environment(toolchain,objects)
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), spec["source_path"]] ,
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_imported_axiom_audit", "leaf", "imported_axiom_audit",
                           [*strict, spec["imported_axiom_path"]], source_root, env,
                           spec["imported_axiom_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after imported axiom audit")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, spec["audit_path"]], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "FOURPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                component["imported_axiom_query_outputs"] = len(spec["imported_axiom_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

    def finalize(self):
        errors=[]
        try:
            for r in self.ready["runtime_records"]:exact(r["path"],r)
            for r in self.ready["context_files"]:exact(safe(self.root,r["path"]),r)
            authority(self.config,self.target,self.providers)
            exact(__file__,self.config["adapter_pin"]);exact(ROOT/"CONFIG.local.json",self.config_pin)
            exact(self.consumption_path,self.consumption_pin)
            repair_files(self.config)
            expected={str(self.support.module_path(m,".olean")) for m in self.providers}
            t=str(self.support.module_path(self.target["module"],".olean"))
            found={str(p.relative_to(self.work/"objects")) for p in (self.work/"objects").rglob("*.olean")}
            need(expected<=found<=expected|{t},"Unexpected final project object scope")
        except BaseException as error:errors.append(type(error).__name__+": "+str(error))
        if errors:
            self.report["four_pass_prefix_before_local_integrity_rejection"]=list(self.report["component_verified_prefix"])
            self.report["component_verified_prefix"]=[]
        # Exact count-only successor preserves every original final integrity condition.
        original_ok=self.support.LOCAL_FINALIZE_125(self)
        rows=self.report["stages"]
        ordered=(len(rows)==4 and [r["kind"] for r in rows]==STAGES and
                 all(r["status"]=="PASS" and r["role"]=="leaf" for r in rows))
        ok=original_ok and not errors and ordered
        self.report["local_final_integrity_errors"]=errors
        if not ok:
            self.report["accepted_modules"]=[]
            for component in self.report["modules"]:component["accepted"]=False
        self.report["status"]="PASS_LOCAL_ALL_FOUR_GATES" if ok else "FAILED_OR_INCOMPLETE_PRESERVED"
        self.report["not_run_required_stages"]=[s for s in STAGES if s not in
            [r["kind"] for r in rows if r.get("started")]]
        for r in self.report.get("generated_objects_preserved",[]):
            r["logical_git_blob"]=exact(safe(self.evidence,r["path"]))["git_blob"];r["component_accepted"]=ok
        self.save()
        self.support.atomic_json(self.evidence/"COMPLETION.json",{
            "status":self.report["status"],"module":self.target["module"],"source":self.target["source"],
            "accepted":ok,"actual_stages":len(rows),"started_stages":sum(bool(r.get("started")) for r in rows),
            "not_run_stages":self.report["not_run_required_stages"],
            "result":pin((self.evidence/"LEAN_VERIFICATION.json").read_bytes()),
            "source_consumption":self.consumption_pin,"provider_executions":0})
        return ok

def run(C,CP,name,ready_sha,start_ns):
    T=selection(name);D,P,O,spec,providers,old=original(C,name);W=ROOT/"contexts"/name
    raw=(W/"READY.json").read_bytes();need(hashlib.sha256(raw).hexdigest()==ready_sha,"Unreviewed readiness")
    R=unique(raw)
    need(R["status"]=="PASS_PURE_PREPARATION_UNENTERED" and R["config"]==CP and R["adapter"]==C["adapter_pin"] and
         R["target"]==name and R["context"]==str(W) and R["selected_target"]==spec and
         R["provider_count"]==len(providers),"Prepared singleton differs")
    authority(C,T,providers)
    for r in R["context_files"]:exact(safe(W,r["path"]),r)
    for r in R["runtime_records"]:exact(r["path"],r)
    need(len(R["runtime_records"])==1497 and len(R["restored_accepted_objects"])==len(providers),
         "Incomplete ready inventory")
    pairs(D,providers)
    for filename,key in (("PREPARATION.json","report"),("PREPARATION_TESTS.log","log")):
        exact(W/"evidence/original_pure"/filename,R["original_pure_tests"][key])
    target=W/"work/objects"/O.module_path(T["module"],".olean")
    need(not target.exists() and not (W/"evidence/LEAN_VERIFICATION.json").exists(),"Context already entered")
    CONSUMPTION.mkdir(parents=True,exist_ok=True)
    with (CONSUMPTION/"native_lane.lock").open("a+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        need(not (CONSUMPTION/(T["source"]+".json")).exists(),"Source already entered locally")
        authority(C,T,providers)
        obj=LocalRun(C,CP,name,R,O,providers,start_ns)
        entry={"schema":"p196.root972.local-source-entry.v1","status":"ENTERED_RESULT_NOT_YET_KNOWN",
               "source":T["source"],"module":T["module"],"reservation":C["current"]["reservation"]["pin"],
               "current_consumption":C["current"]["consumed"]["pin"],"ready":pin(raw),
               "adapter":C["adapter_pin"],"config":CP,"entered_unix_ns":time.time_ns(),
               "entered_monotonic_ns":time.monotonic_ns(),"pid":os.getpid(),"context":str(W),
               "automatic_reentry_allowed":False,
               "qualification":"Actual local durable first entry; no Serotine task or GitHub event claimed"}
        obj.consumption_path,obj.consumption_pin=consume_once(CONSUMPTION,T,entry)
        obj.report["source_consumption"]={"path":str(obj.consumption_path),"pin":obj.consumption_pin};obj.save()
        previous={}
        def interrupted(signum,frame):raise LocalError("Observed local signal "+str(signum))
        for sig in (signal.SIGTERM,signal.SIGINT):previous[sig]=signal.signal(sig,interrupted)
        try:obj.execute()
        except BaseException as error:
            obj.report["exception_type"],obj.report["exception"]=type(error).__name__,str(error)
            new(obj.evidence/"LOCAL_EXCEPTION.txt",traceback.format_exc().encode());obj.save()
        finally:
            for sig,handler in previous.items():signal.signal(sig,handler)
            ok=obj.finalize()
        return {"target":name,"status":obj.report["status"],"accepted":ok,
                "result":str(obj.evidence/"LEAN_VERIFICATION.json")}
def main():
    start=time.monotonic_ns();p=argparse.ArgumentParser()
    p.add_argument("action",choices=("prepare","run"))
    p.add_argument("--target",required=True,choices=tuple(SELECTED));p.add_argument("--config-sha256",required=True)
    p.add_argument("--ready-sha256");args=p.parse_args();C,CP=configuration(args.config_sha256)
    if args.action=="prepare":
        need(args.ready_sha256 is None,"Preparation takes no execution readiness")
        result=prepare(C,CP,args.target)
    else:
        need(args.ready_sha256 is not None,"Explicit reviewed readiness required")
        result=run(C,CP,args.target,args.ready_sha256,start)
    print(json.dumps(result,sort_keys=True),flush=True)
    return 0 if args.action=="prepare" or result["accepted"] else 1
if __name__=="__main__":raise SystemExit(main())
