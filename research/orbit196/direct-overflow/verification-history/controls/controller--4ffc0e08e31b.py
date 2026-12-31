#!/usr/bin/env python3
"""Draft: one exact archived-context hydration and one reviewed646137 entry."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode=True
REPOSITORY="taco-jpg/p196-algorithm"
PACKET="research/checkpoints/root972-hosted646137-reader-repair1"
WORKFLOW=".github/workflows/research-root972-hosted646137-reader-repair1.yml"
BASE=Path("/workspace/scratch/5c8c105226cc")
ROOT=BASE/"local_firstentry_646137_v2"
CONTEXT=ROOT/"contexts/646137"
CONSUMPTION=BASE/"local_first_entry_consumption"
SOURCE="646137d668645465989a23a11863737669216e09"
MODULE="P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth"
READY_REL="local_firstentry_646137_v2/contexts/646137/READY.json"
PLAN_PIN={"bytes":80879,"sha256":"d2e40e4e3e582ac2f321632ccdf81992266705ec806bea726005892dc6bca656","git_blob":"1ba236ea20a6268b6859988539a3cc177f3d94ab"}
TRANSPORT_PIN={"bytes":50153,"sha256":"81fac4a9f79aea4315cf1677aa6284766f91739208b5d828012163a6ceaa1718","git_blob":"05ee6d1231171132d042c7c80af0aafbec7e3cdb"}
MAX_ENTRIES=12000
MAX_TOTAL_BYTES=4294967296
MAX_MEMBER_BYTES=536870912
EXPORTS=("need","identity","checked","saved","SafeRedirect","api","blob","content",
         "core_pin","exact_path","download_exact","original_artifact")

class EnvelopeError(RuntimeError):
    pass

def need(ok,message):
    if not ok:
        raise EnvelopeError(message)

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def pin3(p):
    need(isinstance(p,dict) and set(p)>={"git_blob","bytes","sha256"},"Missing exact pin")
    need(isinstance(p["bytes"],int) and not isinstance(p["bytes"],bool) and 0<=p["bytes"]<=MAX_MEMBER_BYTES,
         "Invalid bounded pin length")
    need(isinstance(p["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",p["git_blob"]) and
         isinstance(p["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",p["sha256"]),"Invalid exact hash")
    return {k:p[k] for k in ("git_blob","bytes","sha256")}

def unique(raw):
    def hook(items):
        out={}
        for k,v in items:
            need(k not in out,"Duplicate JSON key")
            out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=hook)

def save(path,value):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("x",encoding="utf-8") as stream:
        json.dump(value,stream,indent=2,sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())

def new_bytes(path,raw,mode=0o644):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def child_environment(source):
    out={k:v for k,v in source.items()
         if not any(word in k.upper() for word in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))}
    out["PYTHONDONTWRITEBYTECODE"]="1"
    out["PYTHONHASHSEED"]="0"
    return out

def components(name,directory=False):
    need(isinstance(name,str) and name and "\0" not in name and "\\" not in name and
         not name.startswith("/") and ":" not in name,"Unsafe ZIP member path")
    value=name[:-1] if directory and name.endswith("/") else name
    parts=value.split("/")
    need(parts and all(x not in ("",".","..") for x in parts),"Noncanonical ZIP member path")
    return tuple(parts)

def select_zip(infos):
    need(0<len(infos)<=MAX_ENTRIES,"ZIP entry count outside bound")
    indexed={}
    total=0
    for info in infos:
        need(info.orig_filename==info.filename,"Truncated ZIP filename")
        parts=components(info.filename,info.is_dir())
        name="/".join(parts)
        need(name not in indexed,"Repeated ZIP member")
        mode=info.external_attr>>16
        kind=stat.S_IFMT(mode)
        need(kind in (0,stat.S_IFREG,stat.S_IFDIR) and not stat.S_ISLNK(mode),
             "ZIP symlink or special file")
        need(not info.flag_bits&1,"Encrypted ZIP member")
        need(0<=info.file_size<=MAX_MEMBER_BYTES,"ZIP member size outside bound")
        need((not info.is_dir() or info.file_size==0) and
             (kind!=stat.S_IFDIR or info.is_dir()),"Inconsistent ZIP file type")
        total+=info.file_size
        need(total<=MAX_TOTAL_BYTES,"ZIP uncompressed bytes outside bound")
        indexed[name]=info
    for name,info in indexed.items():
        parts=name.split("/")
        for i in range(1,len(parts)):
            parent=indexed.get("/".join(parts[:i]))
            need(parent is None or parent.is_dir(),"ZIP file shadows a parent directory")
    anchors=[name for name,info in indexed.items()
             if not info.is_dir() and (name==READY_REL or name.endswith("/"+READY_REL))]
    need(len(anchors)==1,"Missing or ambiguous exact READY suffix")
    prefix=anchors[0][:-len(READY_REL)]
    rows={name[len(prefix):]:info for name,info in indexed.items()
          if name.startswith(prefix) and name[len(prefix):] and not info.is_dir()}
    need(READY_REL in rows,"READY lies outside selected subtree")
    need(not any(name=="local_first_entry_consumption" or
                 name.startswith("local_first_entry_consumption/") for name in rows),
         "Archive already contains source-consumption state")
    forbidden=("local_firstentry_646137_v2/contexts/646137/evidence/LEAN_VERIFICATION.json",
               "local_firstentry_646137_v2/contexts/646137/AUTHORITY_REBIND.json",
               "local_firstentry_646137_v2/contexts/646137/work/objects/"+
               MODULE.replace(".","/")+".olean")
    need(not any(name in rows for name in forbidden),"Archive context already entered or rebound")
    return prefix,rows

def destination(relative):
    parts=components(relative)
    path=BASE
    for part in parts:
        path=path/part
        need(not path.is_symlink(),"Hydration path contains a symlink")
    need(path.is_relative_to(BASE),"Hydration path escaped BASE")
    return path

def base_relative(path):
    p=PurePosixPath(path)
    need(str(p)==path and p.is_absolute() and p.is_relative_to(PurePosixPath(str(BASE))),
         "Original path lies outside exact BASE")
    relative=str(p.relative_to(PurePosixPath(str(BASE))))
    components(relative)
    return relative

def expected_original(P,ready,restoration,fixtures):
    need(ready["schema"]=="p196.root972.local-singleton-readiness.v1" and
         ready["status"]=="PASS_PURE_PREPARATION_UNENTERED" and
         ready["target"]=="646137" and ready["source"]==SOURCE and ready["module"]==MODULE and
         ready["context"]==str(CONTEXT) and ready["provider_count"]==125 and
         ready["native_actions"]==ready["provider_builds"]==ready["provider_replays"]==0,
         "Original READY scope differs")
    need(ready["adapter"]==P["original"]["adapter"] and ready["config"]==P["original"]["config"],
         "Original READY adapter/config binding differs")
    need(len(ready["runtime_records"])==1497 and len(ready["context_files"])==253 and
         len(ready["restored_accepted_objects"])==125,"Original READY count differs")
    need(restoration["status"]=="EXACT_COPY125_AND_RUNTIME_RESTORED" and
         len(restoration["files"])==1747 and restoration["source_compiler_calls"]==
         restoration["provider_compiler_calls"]==restoration["checker_calls"]==0,
         "Original copy-only receipt differs")
    need(fixtures["roots"]=={"local":str(ROOT),"intake":str(BASE/"f894_consumers_intake")} and
         len(fixtures["files"])==114,"Original text-input scope differs")
    rows={}
    def add(path,pin,mode):
        relative=base_relative(path)
        need(mode in (0o444,0o644,0o755),"Unapproved original file mode")
        row={"pin":pin3(pin),"permissions":mode}
        need(relative not in rows or rows[relative]==row,"Conflicting original path identity")
        rows[relative]=row
    for r in restoration["files"]:
        add(r["path"],r["pin"],r["permissions"])
    restored=dict(rows)
    for r in ready["runtime_records"]:
        relative=base_relative(r["path"])
        need(restored.get(relative)=={"pin":pin3(r),"permissions":r["permissions"]},
             "READY runtime not in original restored inventory")
        add(r["path"],r,r["permissions"])
    for r in fixtures["files"]:
        add(fixtures["roots"][r["root"]]+"/"+r["path"],r["pin"],r["permissions"])
    for r in ready["context_files"]:
        components(r["path"])
        add(str(CONTEXT)+"/"+r["path"],r,r["permissions"])
    add(str(CONTEXT/"READY.json"),P["original"]["ready"],0o644)
    need(len(rows)==2115 and sum(r["pin"]["bytes"] for r in rows.values())==1588361849,
         "Exact original hydration scope differs")
    executable={relative for relative,r in rows.items() if r["permissions"]&0o111}
    need(executable=={
        "fresh_restore/runtime/lean-4.19.0-linux/bin/lean",
        "fresh_restore/runtime/checker_git/.lake/build/bin/lean4checker",
        "fresh_restore/runtime/checker_git/test.sh"},"Original executable-mode set differs")
    return rows

def hydrate(archive,P,ready,restoration,fixtures,H,out):
    expected=expected_original(P,ready,restoration,fixtures)
    need(BASE.is_dir() and not BASE.is_symlink() and BASE.resolve()==BASE and not any(BASE.iterdir()),
         "Hosted BASE must be empty before one hydration")
    copied=[]
    with zipfile.ZipFile(archive) as z:
        prefix,selected=select_zip(z.infolist())
        need(set(expected)<=set(selected),"Archive omits a bound original path")
        for relative,row in expected.items():
            need(selected[relative].file_size==row["pin"]["bytes"],"Original member length differs")
        anchor=selected[READY_REL]
        with z.open(anchor) as stream:
            raw=stream.read(P["original"]["ready"]["bytes"]+1)
        need(identity(raw)==P["original"]["ready"],"Archive READY bytes differ")
        save(out/"ZIP_SELECTION.json",{"prefix":prefix,"selected_files":len(selected),
             "archive_entries":len(z.infolist()),"selected_uncompressed_bytes":
             sum(x.file_size for x in selected.values()),"bound_original_files":len(expected),
             "selection_rule":"Unique exact READY relative suffix; only its containing BASE subtree"})
        for relative,info in sorted(selected.items()):
            dest=destination(relative)
            need(not dest.exists(),"Hydration destination already exists")
            dest.parent.mkdir(parents=True,exist_ok=True)
            h=hashlib.sha256()
            g=hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0")
            count=0
            with z.open(info) as src,dest.open("xb") as dst:
                for block in iter(lambda:src.read(1048576),b""):
                    count+=len(block)
                    need(count<=info.file_size,"Expanded ZIP member exceeds declared length")
                    h.update(block);g.update(block);dst.write(block)
                dst.flush();os.fsync(dst.fileno())
            need(count==info.file_size,"Truncated ZIP member")
            got={"bytes":count,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
            mode=expected.get(relative,{}).get("permissions",0o644)
            dest.chmod(mode)
            if relative in expected:
                need(got==expected[relative]["pin"],"Hydrated original member identity differs")
            copied.append({"path":relative,"pin":got,"permissions":mode})
    checked=[]
    for relative,row in sorted(expected.items()):
        checked.append(H["exact_path"](destination(relative),row["pin"],row["permissions"]))
    need(not CONSUMPTION.exists(),"Hydration created consumption state")
    save(out/"HYDRATION.json",{"status":"PASS_EXACT_ARCHIVE_HYDRATION_NO_SOURCE_ENTRY",
        "original_artifact":P["original_artifact"],"original_ready":P["original"]["ready"],
        "runtime_files":1497,"context_files":253,"bound_original_files":2115,
        "copied_files":copied,"complete_readback":checked,
        "provider_compilations":0,"provider_replays":0,"checker_rebuilds":0,"restoration_reruns":0})
    return expected

def literal_transport(path,out):
    raw=Path(path).read_bytes()
    need(identity(raw)==TRANSPORT_PIN,"Original transport helper differs")
    tree=ast.parse(raw.decode("utf-8"),filename=str(path))
    nodes=[]
    for name in EXPORTS:
        found=[x for x in tree.body if isinstance(x,(ast.FunctionDef,ast.ClassDef)) and x.name==name]
        need(len(found)==1,"Original transport export is not unique")
        nodes.append(found[0])
    namespace={"__builtins__":__builtins__,"base64":base64,"hashlib":hashlib,"json":json,"os":os,
       "Path":Path,"stat":stat,"urllib":urllib,"REPOSITORY":REPOSITORY,"OUT":out,"TRANSPORT":[]}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),"exec"),namespace)
    namespace["OPENER"]=urllib.request.build_opener(namespace["SafeRedirect"]())
    return namespace

def check_activation_identity(expected,a,env,event,commit,run):
    need(env["GITHUB_REPOSITORY"]==REPOSITORY and env["GITHUB_EVENT_NAME"]=="push" and
         env["GITHUB_REF"]=="refs/heads/main" and env["GITHUB_RUN_NUMBER"]=="1" and
         env["GITHUB_RUN_ATTEMPT"]=="1","Wrong first hosted workflow invocation")
    head=env["GITHUB_SHA"]
    stage=a.get("stage_commit")
    need(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage) and
         re.fullmatch(r"[0-9a-f]{40}",head),"Invalid actual commit identity")
    need(a=={**expected,"stage_commit":stage},"Exact activation contract differs")
    need(event.get("before")==stage and event.get("after")==head and
         event.get("ref")=="refs/heads/main" and event.get("deleted") is False and
         event.get("forced") is False and event["repository"]["full_name"]==REPOSITORY,
         "Push event does not bind exact parent/head")
    need(commit["sha"]==head and [p["sha"] for p in commit["parents"]]==[stage],
         "Activation is not the exact sole child")
    files=commit["files"]
    need(len(files)==1 and files[0]["filename"]==PACKET+"/ACTIVATE.json" and
         files[0]["status"]=="added" and files[0]["sha"]==env["ACTIVATION_GIT_BLOB"],
         "Activation changes more than its one new file")
    need(run["id"]==int(env["GITHUB_RUN_ID"]) and run["head_sha"]==head and
         run["run_attempt"]==run["run_number"]==1 and run["event"]=="push" and
         run["path"]==WORKFLOW and run["repository"]["full_name"]==REPOSITORY,
         "Workflow run identity differs")

def validate_plan(P):
    need(P["schema"]=="p196.root972.hosted-singleton-hydration-plan.v1" and
         P["status"]=="ROOT_FROZEN_HOSTED646137" and P["repository"]==REPOSITORY,
         "Draft or unfrozen hydration plan")
    need(P["target"]=="646137" and P["source_git_blob"]==SOURCE and P["module"]==MODULE,
         "Changed singleton target")
    need(P["execution"]["authorized"] is True and P["execution"]["targets"]==["646137"] and
         P["execution"]["owner"]=="Root972" and P["execution"]["automatic_retry"] is False and
         P["execution"]["automatic_target_iteration"] is False,"Entry not explicitly authorized")
    need(P["fresh"]["status"]=="SELECTED_GUARD8_CLOSED" and P["fresh"]["authority_guard8"] is not None,
         "Guard8/fresh authority remains unselected")
    for item in ("adapter","config","expected_rebind","authority_guard8","independent_adapter_peer"):
        pin3(P["fresh"][item])
    need(P["independent_control_review"]=={
        "selection":"ONLY_IN_ACTIVATE_AFTER_FROZEN_FILE_REVIEW",
        "required_report_status":"PASS_HOSTED646137_ENVELOPE_REVIEW"},
        "Control review must be selected by ACTIVATE, without a hash cycle")
    need(P["original"]["transport_controller"]==TRANSPORT_PIN,"Changed original helper")
    need(P["preflight"]["test_count"]==14 and P["preflight"]["required_before_artifact_acquisition"] is True,
         "Missing mandatory pure preflight")
    need(P["roots"]=={"base":str(BASE),"adapter_root":str(ROOT),"context":str(CONTEXT),
         "consumption":str(CONSUMPTION)},"Changed exact roots")
    need(P["hydration_limits"]=={"max_zip_entries":MAX_ENTRIES,
         "max_total_uncompressed_bytes":MAX_TOTAL_BYTES,"max_member_bytes":MAX_MEMBER_BYTES,
         "archive_downloads":1,"automatic_retry":False},"Changed hydration limits")
    need(P["execution"]["limits"]=={"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,
         "stack_bytes":67108864,"output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1}
         and P["execution"]["runner_budget_seconds"]==750 and
         P["execution"]["finalization_reserve_seconds"]==30,"Changed native resource contract")

def process_limits():
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))

def one_process(name,argv,cwd,timeout,out):
    folder=out/name
    folder.mkdir(exist_ok=False)
    save(folder/"DISPATCH.json",{"argv":argv,"working_directory":str(cwd),
         "automatic_retry":False,"tokenless_environment":True,"started":False})
    started=time.monotonic()
    timed_out=False
    process=None
    code=None
    cause=None
    cleanup_errors=[]
    receipt_error=None
    previous={}
    def interrupted(signum,frame):
        raise EnvelopeError("Hosted child interrupted by signal "+str(signum))
    for sig in (signal.SIGTERM,signal.SIGINT):
        previous[sig]=signal.getsignal(sig)
        signal.signal(sig,interrupted)
    try:
        with (folder/"STDOUT.txt").open("xb") as stdout,(folder/"STDERR.txt").open("xb") as stderr:
            try:
                process=subprocess.Popen(argv,cwd=cwd,stdout=stdout,stderr=stderr,
                    env=child_environment(os.environ),preexec_fn=process_limits,start_new_session=True)
                save(folder/"PROCESS_STARTED.json",{"pid":process.pid,"argv":argv,"automatic_retry":False})
                try:
                    code=process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    timed_out=True
            except BaseException as error:
                cause=error
            finally:
                old_mask=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGTERM,signal.SIGINT})
                try:
                    if process is not None:
                        try:
                            if process.poll() is None:
                                try:os.killpg(process.pid,signal.SIGTERM)
                                except ProcessLookupError:pass
                                try:code=process.wait(timeout=30)
                                except subprocess.TimeoutExpired:
                                    try:os.killpg(process.pid,signal.SIGKILL)
                                    except ProcessLookupError:pass
                                    code=process.wait(timeout=30)
                            else:
                                code=process.wait(timeout=0)
                        except BaseException as error:
                            cleanup_errors.append(type(error).__name__)
                        finally:
                            if process.poll() is None:
                                try:
                                    os.killpg(process.pid,signal.SIGKILL)
                                except ProcessLookupError:
                                    pass
                                except BaseException as error:
                                    cleanup_errors.append(type(error).__name__)
                                try:code=process.wait(timeout=30)
                                except BaseException as error:
                                    cleanup_errors.append(type(error).__name__)
                    receipt={"exit_code":code,"timed_out":timed_out,
                        "elapsed_seconds":time.monotonic()-started,"automatic_retry":False,
                        "processes_started":int(process is not None),
                        "interrupted_or_failed":cause is not None,
                        "exception_type":None if cause is None else type(cause).__name__,
                        "cleanup_errors":cleanup_errors,
                        "reaped":process is None or process.poll() is not None}
                    try:
                        save(folder/"PROCESS_RESULT.json",receipt)
                    except BaseException as error:
                        receipt_error=error
                        print("P196_HOSTED_PROCESS_RESULT_FALLBACK "+json.dumps(receipt,sort_keys=True),
                              file=sys.stderr,flush=True)
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK,old_mask)
    finally:
        for sig,handler in previous.items():
            signal.signal(sig,handler)
    if cause is not None:
        raise cause
    if receipt_error is not None:
        raise receipt_error
    need(not cleanup_errors and receipt["reaped"],"Child cleanup/reap did not complete")
    return receipt

def stage_fresh(P,H,out,expected):
    F=P["fresh"]
    backup=ROOT/"inputs/authority_rebind"
    preserve={
      "inputs/authority_rebind/ORIGINAL_CONFIG.local.json":
        (ROOT/"CONFIG.local.json",P["original"]["config"]),
      "inputs/authority_rebind/ORIGINAL_ADAPTER.py":
        (ROOT/"controls/local_adapter.py",P["original"]["adapter"])}
    need(not backup.exists(),"Authority-rebind backup directory already exists")
    for relative,(path,pin) in preserve.items():
        H["exact_path"](path,pin,0o644)
        new_bytes(ROOT/relative,path.read_bytes(),0o444)
        H["exact_path"](ROOT/relative,pin,0o444)
    rows=F["files"]
    need(isinstance(rows,list) and 0<len(rows)<=128,"Fresh metadata file count outside bound")
    seen=set()
    copied=[]
    for row in sorted(rows,key=lambda r:r["operation"]=="REPLACE_CONFIG_ONLY"):
        parts=components(row["path"])
        relative="/".join(parts)
        need(relative not in seen,"Repeated fresh metadata path")
        seen.add(relative)
        path=destination(str(ROOT.relative_to(BASE))+"/"+relative)
        original=expected.get(str(path.relative_to(BASE)))
        operation=row["operation"]
        if operation=="REUSE_UNCHANGED_ORIGINAL":
            need(original=={"pin":pin3(row["pin"]),"permissions":row["permissions"]},
                 "Unchanged original row differs")
            got=H["exact_path"](path,row["pin"],row["permissions"])
            copied.append({**got,"operation":operation})
            continue
        if operation=="PRESERVE_ORIGINAL_COPY":
            need(relative in preserve and pin3(row["pin"])==preserve[relative][1] and
                 row["permissions"]==0o444,"Original backup descriptor differs")
            got=H["exact_path"](path,row["pin"],0o444)
            copied.append({**got,"operation":operation})
            continue
        need(row["permissions"]==0o644,"Fresh metadata must be nonexecutable")
        if operation=="REPLACE_CONFIG_ONLY":
            need(relative=="CONFIG.local.json" and pin3(row["pin"])==F["config"],
                 "Only the selected CONFIG replacement is allowed")
            H["exact_path"](path,P["original"]["config"],0o644)
        else:
            need(operation=="ADD_NEW_METADATA" and original is None and not path.exists() and
                 relative not in preserve and
                 (relative.startswith("inputs/authority_rebind/") or
                  relative=="controls/local_singleton_fresh.py"),
                 "Unexpected fresh metadata write")
        raw=H["blob"](pin3(row["pin"]))
        if operation=="REPLACE_CONFIG_ONLY":
            temp=ROOT/"CONFIG.fresh.staged.json"
            new_bytes(temp,raw)
            os.replace(temp,path)
        else:
            new_bytes(path,raw)
        copied.append({**H["exact_path"](path,row["pin"],0o644),"operation":operation})
        exported=out/"fresh_metadata"/(row["pin"]["git_blob"]+".txt")
        if exported.exists():
            need(identity(exported.read_bytes())==pin3(row["pin"]),"Fresh metadata alias differs")
        else:
            new_bytes(exported,raw)
    need({"CONFIG.local.json","controls/local_singleton_fresh.py",*preserve}<=seen,
         "Fresh adapter/config/original backups not completely bound")
    H["exact_path"](ROOT/"CONFIG.local.json",F["config"],0o644)
    H["exact_path"](ROOT/"controls/local_singleton_fresh.py",F["adapter"],0o644)
    need(unique((ROOT/"CONFIG.local.json").read_bytes())["adapter_pin"]==F["adapter"],
         "Fresh config does not bind selected adapter")
    H["exact_path"](CONTEXT/"READY.json",P["original"]["ready"],0o644)
    save(out/"FRESH_METADATA_STAGING.json",{"status":"STAGED_REVIEWED_METADATA_ONLY",
         "files":copied,"original_config_backup":str(backup/"ORIGINAL_CONFIG.local.json"),
         "original_adapter_backup":str(backup/"ORIGINAL_ADAPTER.py"),
         "original_ready_unchanged":P["original"]["ready"]})


def receipt_schema_preflight(P,H,out):
    binding=P["receipt_schema_preflight"]
    need(binding["schema"]=="P196_RECEIPT_SCHEMA_PREFLIGHT_BINDING_V1" and
         binding["check_count"]==359 and binding["actual_receipts"]==44 and binding["fixtures"]==19 and
         binding["timeout_seconds"]==60 and binding["required_before_artifact_acquisition"] is True,
         "Incomplete exact receipt-schema regression contract")
    folder=out/"receipt_schema_inputs"
    folder.mkdir(exist_ok=False)
    tests=folder/"receipt_source_regression.py"
    new_bytes(tests,H["blob"](pin3(binding["pin"])))
    required=[("exact_patch.json","--patch"),("original_guard_receipts.json","--receipts"),
              ("original646.py","--original646"),("successor646.py","--successor646"),
              ("original_scalar.py","--original-scalar"),("successor_scalar.py","--successor-scalar")]
    need([(r["name"],r["argument"]) for r in binding["files"]]==required,
         "Receipt regression file/argument inventory differs")
    need(pin3(binding["files"][3]["pin"])==P["fresh"]["adapter"],
         "Regression successor is not the selected native adapter")
    argv=[sys.executable,"-B",str(tests)]
    for row in binding["files"]:
        path=folder/row["name"]
        new_bytes(path,H["blob"](pin3(row["pin"])))
        argv.extend([row["argument"],str(path)])
    report_path=out/"receipt_schema_preflight/REGRESSION.json"
    argv.extend(["--report",str(report_path)])
    process=one_process("receipt_schema_preflight",argv,out,60,out)
    need(process["exit_code"]==0 and not process["timed_out"],"Mandatory receipt-schema regression failed")
    report=unique(report_path.read_bytes())
    need(report["schema"]=="P196_PURE_RECEIPT_REPAIR_REGRESSION_V1" and
         report["status"]=="PASS" and report["check_count"]==359 and report["failure_count"]==0 and
         len(report["checks"])==359 and all(r["ok"] is True for r in report["checks"]) and
         report["native_processes"]==report["provider_entries"]==report["network_actions"]==0,
         "Complete359 receipt-schema checks did not pass")
    save(out/"RECEIPT_SCHEMA_PREFLIGHT.json",{"status":"PASS_EXACT44_ORIGINAL_RECEIPTS_AND19_FIXTURES",
         "script":binding["pin"],"inputs":binding["files"],"report":identity(report_path.read_bytes()),
         "process":process,"check_count":359,"failure_count":0,
         "before_archive_acquisition":True,"native_processes":0,"provider_entries":0})


def bounded_terminal_diagnostics(out):
    limit=65536
    used=0
    names=[("ENVELOPE_FAILURE.json",out/"ENVELOPE_FAILURE.json"),
           ("NATIVE_OBSERVATION.json",out/"NATIVE_OBSERVATION.json"),
           ("NATIVE_DISPATCH_ONCE.json",out/"NATIVE_DISPATCH_ONCE.json"),
           ("SOURCE_CONSUMPTION.json",CONSUMPTION/(SOURCE+".json")),
           ("LEAN_VERIFICATION.json",CONTEXT/"evidence/LEAN_VERIFICATION.json"),
           ("COMPLETION.json",CONTEXT/"evidence/COMPLETION.json")]
    for phase in ("authority_rebind","native_entry","receipt_schema_preflight","pure_preflight"):
        for name in ("PROCESS_RESULT.json","STDERR.txt","STDOUT.txt","PROCESS_STARTED.json"):
            names.append((phase+"/"+name,out/phase/name))
    names.extend([("RECEIPT_SCHEMA_PREFLIGHT.json",out/"RECEIPT_SCHEMA_PREFLIGHT.json"),
                  ("receipt_schema_preflight/REGRESSION.json",out/"receipt_schema_preflight/REGRESSION.json"),
                  ("TRANSPORT.json",out/"TRANSPORT.json")])
    inventory=[]
    def emit(record):
        nonlocal used
        line="P196_HOSTED646_DIAGNOSTIC "+json.dumps(record,ensure_ascii=True,separators=(",",":"))
        size=len(line.encode("utf-8"))+1
        if used+size>limit-4096:
            return False
        used+=size
        print(line,flush=True)
        return True
    for label,path in names:
        record={"path":label,"present":path.is_file() and not path.is_symlink()}
        if not record["present"]:
            inventory.append(record)
            continue
        try:
            length=path.stat().st_size
            if not 0<=length<=67108864:
                record.update({"bytes":length,"scope":"SIZE_BOUND_IDENTITY_NOT_READ"})
                inventory.append(record)
                continue
            sha=hashlib.sha256()
            git=hashlib.sha1(b"blob "+str(length).encode()+b"\0")
            head=b""
            tail=b""
            count=0
            with path.open("rb") as stream:
                while True:
                    block=stream.read(65536)
                    if not block:
                        break
                    count+=len(block)
                    need(count<=length,"Diagnostic file grew during read")
                    sha.update(block);git.update(block)
                    if len(head)<2048:
                        head+=block[:2048-len(head)]
                    tail=(tail+block)[-4096:]
            need(count==length,"Diagnostic file changed during read")
            original={"bytes":count,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            record.update(original)
            tail_start=max(2048,length-len(tail))
            pieces=[(0,head,"full")] if length<=2048 else [
                (0,head,"head"),(tail_start,tail[tail_start-(length-len(tail)):],"tail")]
            fragments=[]
            for offset,raw,kind in pieces:
                fragment={"offset":offset,"kind":kind,**identity(raw),
                          "base64":base64.b64encode(raw).decode("ascii")}
                try:fragment["utf8"]=raw.decode("utf-8",errors="strict")
                except UnicodeDecodeError:pass
                fragments.append(fragment)
            projected={"schema":"P196_HOSTED646_BOUNDED_ORIGINAL_DIAGNOSTIC_V1",
                "path":label,"original":original,"complete":length<=2048,"fragments":fragments,
                "native_outcome_inferred":False}
            record["terminal_projection_emitted"]=emit(projected)
            record["projection_complete"]=length<=2048
        except BaseException as error:
            record.update({"read_error_type":type(error).__name__,"scope":"DIAGNOSTIC_READ_FAILED_NO_OUTCOME_INFERENCE"})
        inventory.append(record)
    summary={"schema":"P196_HOSTED646_DIAGNOSTIC_INVENTORY_V1","files":inventory,
             "controlled_log_bytes_before_summary":used,"limit":limit,
             "absence_scope":"Exact current filesystem observation only; not a source-entry or native-result conclusion.",
             "original_evidence_preserved_in_artifact":True}
    save(out/"TERMINAL_DIAGNOSTIC_INVENTORY.json",summary)
    raw=json.dumps(summary,ensure_ascii=True,separators=(",",":"))
    line="P196_HOSTED646_DIAGNOSTIC_INVENTORY "+raw
    if used+len(line.encode("utf-8"))+1<=limit:
        print(line,flush=True)
    else:
        print('P196_HOSTED646_DIAGNOSTIC_INVENTORY {"status":"INVENTORY_LOG_BUDGET_EXCEEDED","full_artifact_preserved":true}',flush=True)

def main(out):
    H=literal_transport(Path(os.environ["RUNNER_TEMP"])/"root972-hosted646137-TRANSPORT.py",out)
    try:
        plan_raw=H["blob"](PLAN_PIN)
        new_bytes(out/"PLAN.json",plan_raw)
        P=unique(plan_raw)
        validate_plan(P)
        raw=(Path(os.environ["RUNNER_TEMP"])/"root972-hosted646137-ACTIVATE.json").read_bytes()
        need(raw==H["content"](PACKET+"/ACTIVATE.json",os.environ["GITHUB_SHA"]),
             "Actual activation bytes differ")
        a=unique(raw)
        expected={"schema":"P196_ROOT972_HOSTED646137_ACTIVATION_V1","status":"ROOT_ACTIVATED",
          "controller":identity(Path(__file__).read_bytes()),"workflow":pin3(a["workflow"]),
          "plan":PLAN_PIN,"independent_control_review":pin3(a["independent_control_review"]),
          "target":"646137","source":SOURCE,"entry_owner":"Root972",
          "execution_scope":"ONE_ARCHIVE_HYDRATION_ONE_REBIND_ONE_SOURCE_ENTRY_NO_RETRY"}
        env=dict(os.environ);env["ACTIVATION_GIT_BLOB"]=identity(raw)["git_blob"]
        event=unique(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        commit=H["api"]("commits/"+env["GITHUB_SHA"],2097152)
        run=H["api"]("actions/runs/"+env["GITHUB_RUN_ID"],262144)
        check_activation_identity(expected,a,env,event,commit,run)
        control_review_raw=H["blob"](a["independent_control_review"])
        control_review=unique(control_review_raw)
        need(control_review["status"]=="PASS_HOSTED646137_ENVELOPE_REVIEW" and
             control_review["failed"]==0 and control_review["controller"]==expected["controller"] and
             control_review["plan"]==PLAN_PIN and control_review["workflow"]==a["workflow"] and
             control_review["tests"]==P["preflight"]["pin"],"Exact control PASS does not bind frozen files")
        new_bytes(out/"INDEPENDENT_CONTROL_REVIEW.json",control_review_raw)
        stage=a["stage_commit"]
        stage_files=[(PACKET+"/CONTROLLER.py",expected["controller"]),
                     (PACKET+"/PLAN.json",PLAN_PIN),(PACKET+"/TRANSPORT_ORIGINAL.py",TRANSPORT_PIN),
                     (PACKET+"/PREFLIGHT.py",P["preflight"]["pin"]),(WORKFLOW,a["workflow"]),
                     (PACKET+"/RECEIPT_SOURCE_PREFLIGHT.py",P["receipt_schema_preflight"]["pin"])]
        stage_files.extend((PACKET+"/receipt_schema/"+row["name"],row["pin"])
                           for row in P["receipt_schema_preflight"]["files"])
        for path,pin in stage_files:
            H["checked"](H["content"](path,stage),pin3(pin))
        new_bytes(out/"ACTIVATE.json",raw)
        save(out/"ACTIVATION_CUSTODY.json",{"commit":commit,"run":run,"event":event,
             "stage_files":[{"path":p,"pin":v} for p,v in stage_files]})
        tests=out/"PREFLIGHT.py"
        new_bytes(tests,H["blob"](P["preflight"]["pin"]))
        preflight=one_process("pure_preflight",[sys.executable,"-B",str(tests),
                             "--controller",str(Path(__file__).resolve())],out,60,out)
        need(preflight["exit_code"]==0 and not preflight["timed_out"],"Mandatory pure preflight failed")
        test_log=(out/"pure_preflight/STDERR.txt").read_text()
        need(re.search(r"Ran 14 tests in ",test_log) and test_log.rstrip().endswith("OK"),
             "Mandatory preflight did not run its complete14 tests")
        receipt_schema_preflight(P,H,out)
        originals={}
        for name in ("ready","restoration","fixture_plan","adapter","config","owner_inventory"):
            data=H["blob"](P["original"][name])
            new_bytes(out/"original_metadata"/(name+".txt"),data)
            if name in ("ready","restoration","fixture_plan"):
                originals[name]=unique(data)
        expected_original(P,originals["ready"],originals["restoration"],originals["fixture_plan"])
        artifact_run=H["api"]("actions/runs/"+str(P["original_artifact"]["run_id"]),262144)
        need(artifact_run["head_sha"]==P["original_artifact"]["head"] and
             artifact_run["status"]=="completed" and artifact_run["conclusion"]=="success",
             "Original preparation run is not the exact successful run")
        save(out/"ORIGINAL_RUN.json",artifact_run)
        archives=Path(os.environ["RUNNER_TEMP"])/("root972-hosted646137-archive-"+env["GITHUB_RUN_ID"])
        archives.mkdir(exist_ok=False)
        archive=H["original_artifact"](P["original_artifact"],archives,"PREPARATION2")
        bound=hydrate(archive,P,originals["ready"],originals["restoration"],originals["fixture_plan"],H,out)
        stage_fresh(P,H,out,bound)
        F=P["fresh"]
        adapter=ROOT/"controls/local_singleton_fresh.py"
        common=["--target","646137","--config-sha256",F["config"]["sha256"],
                "--ready-sha256",P["original"]["ready"]["sha256"]]
        rebound=one_process("authority_rebind",[sys.executable,"-B",str(adapter),"rebind",*common],
                            ROOT,P["execution"]["rebind_timeout_seconds"],out)
        need(rebound["exit_code"]==0 and not rebound["timed_out"],"Fresh authority rebind failed")
        H["exact_path"](CONTEXT/"AUTHORITY_REBIND.json",F["expected_rebind"])
        H["exact_path"](CONTEXT/"READY.json",P["original"]["ready"],0o644)
        need(not (CONSUMPTION/(SOURCE+".json")).exists(),"Source already consumed before dispatch")
        save(out/"NATIVE_DISPATCH_ONCE.json",{"source":SOURCE,"module":MODULE,
             "adapter":F["adapter"],"config":F["config"],"original_ready":P["original"]["ready"],
             "rebind":F["expected_rebind"],"entry_owner":"Root972","automatic_retry":False})
        result=one_process("native_entry",[sys.executable,"-B",str(adapter),"run",*common,
                           "--rebind-sha256",F["expected_rebind"]["sha256"]],
                           ROOT,P["execution"]["envelope_run_timeout_seconds"],out)
        report_path=CONTEXT/"evidence/LEAN_VERIFICATION.json"
        completion_path=CONTEXT/"evidence/COMPLETION.json"
        report=unique(report_path.read_bytes()) if report_path.is_file() else None
        completion=unique(completion_path.read_bytes()) if completion_path.is_file() else None
        sentinel=CONSUMPTION/(SOURCE+".json")
        ok=(result["exit_code"]==0 and not result["timed_out"] and report is not None and
            report.get("status")=="PASS_LOCAL_ALL_FOUR_GATES" and completion is not None and
            completion.get("accepted") is True and completion.get("source")==SOURCE and
            completion.get("module")==MODULE and sentinel.is_file())
        save(out/"NATIVE_OBSERVATION.json",{"status":"PASS_NATIVE_RECEIPTS" if ok else "FAILED_OR_INCOMPLETE_NATIVE_PRESERVED",
             "source":SOURCE,"process":result,"report":identity(report_path.read_bytes()) if report is not None else None,
             "completion":identity(completion_path.read_bytes()) if completion is not None else None,
             "source_consumption":identity(sentinel.read_bytes()) if sentinel.is_file() else None,
             "actual_native_status":None if report is None else report.get("status"),
             "automatic_retry":False,"provider_rebuilds":0,"canonical_pool_admission":False})
        need(ok,"Selected native attempt failed or remains incomplete")
        return 0
    finally:
        save(out/"TRANSPORT.json",H["TRANSPORT"])

if __name__=="__main__":
    out=Path(os.environ["RUNNER_TEMP"])/("p196-root972-hosted646137-"+os.environ["GITHUB_RUN_ID"])
    out.mkdir(parents=True,exist_ok=False)
    result=1
    try:
        result=main(out)
    except BaseException as error:
        message=str(error)[:500] if isinstance(error,(EnvelopeError,RuntimeError)) else None
        save(out/"ENVELOPE_FAILURE.json",{"status":"FAILED_OR_BLOCKED_PRESERVED",
             "error_type":type(error).__name__,"owned_validation_message":message,
             "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
             "source_consumption_exists":(CONSUMPTION/(SOURCE+".json")).is_file(),
             "native_report_exists":(CONTEXT/"evidence/LEAN_VERIFICATION.json").is_file(),
             "automatic_retry":False,"native_result_inferred":False})
    finally:
        try:
            bounded_terminal_diagnostics(out)
        except BaseException as diagnostic_error:
            print("P196_HOSTED646_DIAGNOSTIC_FAILURE "+json.dumps({
                "error_type":type(diagnostic_error).__name__,
                "original_evidence_preserved_in_artifact":True},sort_keys=True),flush=True)
    raise SystemExit(result)
