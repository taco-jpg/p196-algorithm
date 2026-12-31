#!/usr/bin/env python3
"""Call the unchanged Root972 copy-only preparation function under a no-native boundary."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys
import traceback
sys.dont_write_bytecode=True
BASE=Path("/workspace/scratch/5c8c105226cc")
LOCAL=BASE/"local_firstentry_646137_v2"
CONSUMPTION=BASE/"local_first_entry_consumption"
CONTEXT=LOCAL/"contexts/646137"
EVENTS=[]

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def need(ok,message):
    if not ok: raise RuntimeError(message)

def core(p):
    return {k:p[k] for k in ("git_blob","bytes","sha256")}

def exact_file(path,pin,permissions=None):
    p=Path(path)
    need(p.is_file() and not p.is_symlink(),"Missing exact preparation input")
    need(identity(p.read_bytes())==core(pin),"Changed exact preparation input")
    if permissions is not None:
        need(stat.S_IMODE(p.stat().st_mode)==permissions,"Changed exact preparation input mode")
    return {"path":str(p),"pin":core(pin),"permissions":stat.S_IMODE(p.stat().st_mode)}

def reject(event,detail):
    EVENTS.append({"event":event,"detail":detail})
    raise RuntimeError("Copy-only boundary rejected "+event)

def resolved(value):
    return None if isinstance(value,int) else Path(os.fsdecode(value)).resolve()

def inside(path,root):
    return path==root or root in path.parents

def install_boundary(protected,report):
    allowed_root=CONTEXT.resolve()
    def allowed(path):
        return path==report or inside(path,allowed_root) or path==allowed_root.parent
    def audit(event,args):
        if event=="subprocess.Popen" or event=="os.system" or event.startswith("os.exec") or event.startswith("os.spawn") or event.startswith("os.posix_spawn") or event=="pty.spawn":
            reject(event,"No subprocess is permitted inside the preparation worker")
        if event.startswith("socket.") and event!="socket.__new__":
            reject(event,"No network is permitted inside the preparation worker")
        if event=="open":
            path,mode,flags=args
            p=resolved(path)
            if p is not None and (flags or 0)&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):
                if p in protected or inside(p,CONSUMPTION) or not allowed(p):
                    reject(event,"Write outside the selected fresh context or to immutable input")
        if event in ("os.remove","os.rmdir","os.rename","os.replace","os.chmod","os.mkdir","os.link","os.symlink"):
            values=args[:2] if event in ("os.rename","os.replace","os.link","os.symlink") else args[:1]
            for value in values:
                p=resolved(value)
                if p is not None and (p in protected or inside(p,CONSUMPTION) or not allowed(p)):
                    reject(event,"Mutation outside the selected fresh context or of immutable input")
    sys.addaudithook(audit)

def write_report(path,value):
    Path(path).write_text(json.dumps(value,indent=2,sort_keys=True)+"\n",encoding="utf-8")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--plan",required=True);p.add_argument("--fixture-plan",required=True)
    p.add_argument("--restoration",required=True);p.add_argument("--report",required=True)
    args=p.parse_args()
    plan=json.loads(Path(args.plan).read_bytes())
    fixture=json.loads(Path(args.fixture_plan).read_bytes())
    restoration=json.loads(Path(args.restoration).read_bytes())
    need(plan["schema"]=="P196_ROOT972_COPY125_PREPARATION_PLAN_V1","Wrong exact copy-only plan")
    need(plan["native_entry_authorized"] is False and restoration["status"]=="EXACT_COPY125_AND_RUNTIME_RESTORED",
         "Preparation was not supplied exact complete restored inputs")
    need(not CONSUMPTION.exists() and not CONTEXT.exists(),"Real source consumption or previous context exists")
    protected={};observed=[]
    for row in fixture["files"]:
        path=Path(fixture["roots"][row["root"]])/row["path"]
        got=exact_file(path,row["pin"],row["permissions"]);protected[path.resolve()]=got;observed.append(got)
    for row in restoration["files"]:
        path=Path(row["path"])
        got=exact_file(path,row["pin"],row["permissions"]);protected[path.resolve()]=got;observed.append(got)
    need(len(restoration["provider_modules"])==125 and len(set(restoration["provider_modules"]))==125,
         "Wrong exact copied provider count")
    need(restoration["source_compiler_calls"]==restoration["provider_compiler_calls"]==restoration["checker_calls"]==0,
         "A native action was claimed by data-only restoration")
    report=Path(args.report).resolve()
    install_boundary(protected,report)
    adapter=LOCAL/"controls/local_adapter.py"
    exact_file(adapter,plan["adapter"])
    spec=importlib.util.spec_from_file_location("unchanged_root972_copy_only_adapter",adapter)
    A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
    C,CP=A.configuration(plan["historical_config"]["sha256"])
    need(CP==plan["historical_config"] and C["source_repair"]["target_id"]=="646137",
         "Unexpected original target or configuration")
    # Only this reviewed data-copy preparation function is called.
    result=A.prepare(C,CP,"646137")
    ready_path=CONTEXT/"READY.json";ready_raw=ready_path.read_bytes();ready=json.loads(ready_raw)
    need(identity(ready_raw)==result["ready"] and ready["status"]=="PASS_PURE_PREPARATION_UNENTERED",
         "No exact actual copy-only READY")
    need(ready["provider_count"]==len(ready["restored_accepted_objects"])==125 and
         ready["native_actions"]==ready["provider_builds"]==ready["provider_replays"]==0 and
         result["native_actions"]==0,"Preparation crossed the native boundary")
    need(len(ready["context_files"])==253 and len(ready["source_paths"])==3,
         "Unexpected exact prepared context")
    unchanged=[]
    for path,row in protected.items():
        unchanged.append(exact_file(path,row["pin"],row["permissions"]))
    for row in ready["context_files"]:
        exact_file(CONTEXT/row["path"],row,row["permissions"])
    need(not EVENTS and not CONSUMPTION.exists(),"Native entry or protected boundary mutation")
    summary={"schema":"P196_ROOT972_ACTUAL_COPY_ONLY_PREPARATION_RECEIPT_V1",
        "status":"PASS_ACTUAL_COPY_ONLY_PREPARATION_UNENTERED",
        "original_adapter":plan["adapter"],"original_configuration":plan["historical_config"],
        "original_recipe":plan["pure_preparation_recipe"],"result":result,"ready":identity(ready_raw),
        "provider_count":125,"prepared_context_files":253,"verified_immutable_inputs":len(unchanged),
        "actual_original_nine_test_evidence":ready["original_pure_tests"],
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"target_entries":[],
        "boundary_rejections":EVENTS,"canonical_pool_admission":False,
        "original_helper_bytes_changed":False,"target_execution_authorized":False,
        "historical_authority_qualification":plan["historical_authority_qualification"],
        "qualification":"The reviewed preparation function actually copied and verified the exact context. Its historical snapshot stays literal. This result authorizes no target compiler or checker entry."}
    write_report(report,summary)
    print(json.dumps({"status":summary["status"],"ready":summary["ready"],"provider_count":125,
                      "source_compiler_calls":0,"checker_calls":0}),flush=True)
    return 0

if __name__=="__main__":
    try:
        sys.exit(main())
    except BaseException as error:
        if isinstance(error,SystemExit): raise
        if "--report" in sys.argv:
            write_report(sys.argv[sys.argv.index("--report")+1],{
                "schema":"P196_ROOT972_ACTUAL_COPY_ONLY_PREPARATION_RECEIPT_V1",
                "status":"FAILED_COPY_ONLY_PREPARATION_UNENTERED",
                "error_type":type(error).__name__,"error":str(error),"traceback":traceback.format_exc(),
                "boundary_rejections":EVENTS,"source_compiler_calls":0,"provider_compiler_calls":0,
                "checker_calls":0,"target_entries":[],"target_execution_authorized":False})
        raise
