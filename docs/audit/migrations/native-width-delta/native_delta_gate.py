#!/usr/bin/env python3
"""Check exact source correspondence and the genuine changed-module native report."""
import argparse, hashlib, json, os, stat, subprocess, sys
from pathlib import Path

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def regular(path):
    path=Path(path)
    for part in (path, *path.parents):
        need(not part.is_symlink(), "Redirected source or runtime path")
    info=path.stat()
    need(stat.S_ISREG(info.st_mode), "Regular file required")
    raw=path.read_bytes()
    need((info.st_ino,info.st_size,info.st_mtime_ns)==
         (path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns),
         "Source changed during read")
    return raw, "100755" if info.st_mode & stat.S_IXUSR else "100644"

def git(repo,*args):
    return subprocess.run(["git","-C",str(repo),*args],check=True,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180).stdout

def native(name):
    return (name.startswith("lean/") and name!="lean/README.md") or name in {
        "tools/verify.py","tools/lean_source.py","tools/registry_fragments.py"}

def census(repo,commit):
    entries={}
    for row in git(repo,"ls-tree","-r","-z",commit).split(b"\0"):
        if not row: continue
        meta,name=row.split(b"\t",1)
        mode,kind,oid=meta.decode().split()
        name=name.decode()
        if native(name):
            need(kind=="blob" and mode in ("100644","100755"),"Unsupported native entry")
            entries[name]={"mode":mode,"git_blob":oid}
    return entries

def source_check(repo,binding):
    need(git(repo,"rev-parse","HEAD").decode().strip()==binding["candidate"]["commit"],"Wrong candidate commit")
    need(git(repo,"rev-parse","HEAD^{tree}").decode().strip()==binding["candidate"]["tree"],"Wrong candidate tree")
    need(git(repo,"rev-parse",binding["base"]["commit"]+"^{tree}").decode().strip()==binding["base"]["tree"],"Wrong base tree")
    need(not git(repo,"diff","--name-only","HEAD","--").strip(),"Tracked working source differs")
    need(not git(repo,"diff","--cached","--name-only","--").strip(),"Index differs")
    untracked=git(repo,"ls-files","--others","--exclude-standard","-z").decode().split("\0")
    need(not any(name and native(name) for name in untracked),"Untracked native input")
    before=census(repo,binding["base"]["commit"])
    after=census(repo,binding["candidate"]["commit"])
    expected={x["path"]:{"mode":x["mode"],"git_blob":x["git_blob"]} for x in binding["changes"]}
    need(not set(expected)&set(before),"Delta paths already present in base")
    need(after==dict(before,**expected),"Native source delta differs")
    bodies={}
    for name,want in after.items():
        raw,mode=regular(repo/name)
        got=identity(raw)
        need(mode==want["mode"] and got["git_blob"]==want["git_blob"],"Native body differs: "+name)
        bodies[name]={"mode":mode,**got}
    need(bodies["tools/verify.py"]["sha256"]==binding["verifier"]["sha256"],"Verifier changed")
    modules={name[len("lean/"):-5].replace("/","."):got["sha256"] for name,got in bodies.items()
             if name.startswith("lean/P196/") and name.endswith(".lean")}
    need(len(modules)==binding["source_counts"]["modules"],"Module census differs")
    return {"native_files":bodies,"source_modules_sha256":modules,
            "base_native_entries":len(before),"new_native_entries":expected}

def runtime_check(repo,evidence):
    raw,_=regular(evidence/"runtime/runtime-preparation.json")
    runtime=json.loads(raw)
    need(runtime.get("status")=="tools-prepared","Official runtime was not prepared")
    need(runtime.get("toolchain")=="leanprover/lean4:v4.19.0" and
         runtime.get("lean_commit")=="6caaee842e9495688c1567e78c0e68dbb96942aa" and
         runtime.get("checker_commit")=="e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "Official runtime identity differs")
    for item in (runtime["lean"]["native"],runtime["lean"]["wrapper"],
                 runtime["checker_native"],runtime["checker_wrapper"]):
        body,mode=regular(item["path"])
        need(identity(body)["sha256"]==item["sha256"] and len(body)==item["bytes"] and mode=="100755",
             "Runtime executable differs")
    need(runtime["checker_source"]["clean_before_and_after_build"] is True,"Checker source not clean")
    for name,value in runtime["exports"].items():
        need(os.environ.get(name)==value,"Runtime environment differs: "+name)
    for name in ("LAKE_OVERRIDE_LEAN","LEAN_SYSROOT","LEAN","LEAN_PATH","LEAN_SRC_PATH",
                 "PYTHONPATH","PYTHONHOME","PYTHONINSPECT","PYTHONSTARTUP","KERNEL_REPLAY_BUDGET_MIN"):
        need(name not in os.environ,"Unreviewed runtime override: "+name)
    return {"receipt":identity(raw),"native":runtime["lean"]["native"],
            "checker":runtime["checker_native"],"exports":runtime["exports"]}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("before","after"))
    p.add_argument("--binding",type=Path,required=True)
    p.add_argument("--binding-sha256",required=True)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    a=p.parse_args()
    raw,_=regular(a.binding)
    need(identity(raw)["sha256"]==a.binding_sha256,"Binding changed")
    b=json.loads(raw)
    need(b["schema"]=="p196.migrated-native-delta.binding.v1","Wrong binding")
    control=Path(__file__).resolve().parent
    for name,pin in b["control_files"].items():
        need(identity(regular(control/name)[0])==pin,"Control source differs: "+name)
    need(identity(regular(__file__)[0])==b["guard"],"Guard source differs")
    repo=a.repo.resolve()
    evidence=a.evidence.resolve()
    need(not evidence.is_relative_to(repo),"Evidence must be external")
    evidence.mkdir(parents=True,exist_ok=True)
    source=source_check(repo,b)
    runtime=runtime_check(repo,evidence)
    receipt={"schema":"p196.migrated-native-delta.check.v1","action":a.action,
             "candidate":b["candidate"],"base":b["base"],"binding":identity(raw),
             "source":source,"runtime":runtime,"main_updated":False,
             "run":{k:os.environ.get(k) for k in ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB")},
             "status":"source-and-runtime-passed","full_union_acceptance":False}
    if a.action=="before":
        ledger=repo/"lean/.lake/kernel-replay-ok.json"
        need(not ledger.exists(),"This delta requires fresh official replay, without a restored ledger")
        receipt["native_acceptance"]="not-run"
    else:
        start=json.loads(regular(evidence/"delta-source-before.json")[0])
        need(start["source"]==source and start["runtime"]==runtime,"Native source or runtime changed during execution")
        original,_=regular(evidence/"delta-verification.json")
        report=json.loads(original)
        need(report["status"]=="passed" and report["mode"]=="changed" and report["base"]==b["base"]["commit"],
             "Changed native report did not pass")
        need(report["source_commit"]==b["candidate"]["commit"] and
             report["source_modules_sha256"]==source["source_modules_sha256"] and
             report["verification_script_sha256"]==b["verifier"]["sha256"],
             "Report source differs")
        need(report["requested_build_modules"]==[b["module"]] and report["requested_audit_projects"]==[b["project"]],
             "Changed selection differs")
        need(report["registered_projects"]==b["source_counts"]["projects"] and
             report["registered_endpoint_entries"]==b["source_counts"]["endpoints"],"Registry counts differ")
        need(not report["errors"] and all(report["phases"][x]["status"]=="passed"
             for x in ("rules","build","kernel_replay","axioms")),"A native phase did not pass")
        replay=report["phases"]["kernel_replay"]
        need(replay["module_count"]==1 and replay["requested_replay_count"]==1 and
             replay["accepted_unchanged_count"]==0 and replay["incomplete_count"]==0 and
             set(replay["accepted_module_keys"])=={b["module"]},"Fresh official replay is incomplete")
        audit=report["endpoint_audits"]
        need(set(audit)=={b["project"]} and audit[b["project"]]["requested"]==b["endpoints"] and
             set(audit[b["project"]]["observed_axioms"])==set(b["endpoints"]) and
             report["phases"]["axioms"]["endpoint_entries_checked"]==4,"Endpoint coverage differs")
        need(set(report["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"} and
             all(set(v)<={"propext","Classical.choice","Quot.sound"}
                 for v in audit[b["project"]]["observed_axioms"].values()),"Axiom audit differs")
        receipt.update(status="changed-native-passed",native_acceptance="exact one-module delta only",
                       report=identity(original),phases=report["phases"],
                       independent_full_base_run=b["independent_full_base_run"])
    dest=evidence/("delta-source-"+a.action+".json")
    with dest.open("x") as stream:
        json.dump(receipt,stream,sort_keys=True,indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    print(json.dumps({"status":receipt["status"],"action":a.action,"module":b["module"],
                      "full_union_acceptance":False,"main_updated":False},sort_keys=True))

if __name__=="__main__":
    main()
