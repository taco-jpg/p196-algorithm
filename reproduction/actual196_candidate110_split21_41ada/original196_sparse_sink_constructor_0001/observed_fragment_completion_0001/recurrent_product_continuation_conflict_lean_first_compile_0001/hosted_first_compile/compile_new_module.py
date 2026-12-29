#!/usr/bin/env python3
"""Compile one new owned Lean module; durable staging prevents ENOSPC from losing the verdict."""
import argparse, ctypes, hashlib, importlib.util, json, os, pathlib, resource, shutil, signal, subprocess, time
ROOT = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile")
BASE = ROOT / "project/lean"
LEAN = ROOT / "toolchain/lean-4.19.0-linux/bin/lean"
STAGING = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile_staging")
PACKAGE = None
GATE_HELPER_SHA = "bdabae5371d6a48e90e11c63a13695c72becde5d20b34e6d8a972afbb58067cf"
def require_dependency_gate(stage):
    if PACKAGE is None:raise RuntimeError("Frozen package argument required")
    p=PACKAGE/"require_dependency_FULL.py"
    if not p.is_file() or p.is_symlink() or sha(p)!=GATE_HELPER_SHA:raise RuntimeError("Frozen dependency gate helper")
    spec=importlib.util.spec_from_file_location("sparse_dependency_gate",p)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod.verify(PACKAGE,stage)

def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f, "sha256").hexdigest()
def atomic_bytes(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_name(path.name+".tmp")
    with temp.open("wb")as f:f.write(data);f.flush();os.fsync(f.fileno())
    os.replace(temp,path)
def mirror_file(source,target):
    tmp=target.with_name(target.name+".tmp")
    try:
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,tmp)
        if sha(tmp)!=sha(source):raise RuntimeError("mirror hash mismatch")
        os.replace(tmp,target);return {"status":"MATCH","path":str(target)}
    except OSError as e:
        return {"status":"PENDING","path":str(target),"errno":e.errno,"message":str(e)}
def protected_snapshot(target):
    require_dependency_gate("before_compile")
    rp=ROOT/"first_compile/compile_inputs/imports.json"
    if sha(rp)!="9c1744145894778e7bbfdc61f5947a9e4b5b2dc9ebec666a5ef9dbb394150a2d":raise RuntimeError("accepted import receipt pin")
    data=json.loads(rp.read_bytes())
    if data["schema"]!="p196.original196_recurrent_product_continuation_conflict0001.frozen_import_bytes.v1" or data["status"]!="FROZEN_EXACT_SOURCE_OBJECT_BYTES_ADMISSION_REQUIRED" or data["required_dependency_modules"]!=24 or data["target_closure_modules"]!=25:raise RuntimeError("accepted import receipt scope")
    if sha(LEAN)!="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023":raise RuntimeError("compiler pin")
    rows=data["protected_files"]
    if len(rows)!=48 or len({row["path"] for row in rows})!=48:raise RuntimeError("accepted import receipt count")
    checked={}
    for row in rows:
        p=pathlib.Path(row["path"])
        if p.is_symlink() or not p.is_file() or p.stat().st_size!=row["bytes"] or sha(p)!=row["sha256"]:raise RuntimeError("changed import: "+str(p))
        checked[str(p)]=row["sha256"]
    extra_path=ROOT/"first_compile/compile_inputs/execution_inputs.json"
    if sha(extra_path)!="c58ce4b2794220c51cb25dc4c38e37b5bb2cd59631e75519f16004e079bad765":raise RuntimeError("normalization execution input pin")
    extra=json.loads(extra_path.read_bytes())
    if extra["status"]!="FROZEN_REVIEWED_SOURCE_AND_IMPORT_BYTES" or extra["dependency_count"]!=24 or extra["complete_closure_count"]!=25:raise RuntimeError("normalization import scope")
    if sha(target)!=extra["source_sha256"]:raise RuntimeError("reviewed normalization source changed")
    rows=extra["protected_files"]
    if len(rows)!=52 or len({row["path"] for row in rows})!=52:raise RuntimeError("Sparse protection count")
    for row in rows:
        p=pathlib.Path(row["path"])
        if p.is_symlink() or not p.is_file() or p.stat().st_size!=row["bytes"] or sha(p)!=row["sha256"]:raise RuntimeError("normalization accepted input changed: "+str(p))
        checked[str(p)]=row["sha256"]
    checked[str(target)]=sha(target)
    return checked

def main():
    ap=argparse.ArgumentParser();ap.add_argument("module");ap.add_argument("--group",required=True);ap.add_argument("--package",type=pathlib.Path,required=True)
    ap.add_argument("--seconds",type=int,default=120);ap.add_argument("--stack-kib",type=int,default=65536)
    args=ap.parse_args()
    global PACKAGE
    PACKAGE=args.package.resolve()
    require_dependency_gate("before_compile")
    if args.seconds!=120:raise ValueError("Exact 120-second first compile bound")
    if args.stack_kib!=262144:raise ValueError("Exact stack bound")
    if args.module not in {"P196.FoldedDFAMonitor.Original196RecurrentProductContinuationConflict0001"}:raise ValueError("owned new module only")
    if args.group!="Original196RecurrentProductContinuationConflict0001":raise ValueError("One exact owned new group")
    src=BASE.joinpath(*args.module.split(".")).with_suffix(".lean")
    if not src.is_file():raise FileNotFoundError(src)
    history=ROOT/"first_compile"/"compile_history"/args.group
    existing=list(history.glob("attempt_[0-9][0-9][0-9][0-9]"))+list((STAGING/args.group).glob("attempt_[0-9][0-9][0-9][0-9]"))
    if existing:raise RuntimeError("Current first-compile scope already entered; no retry")
    for previous in existing:
        rp=previous/"receipt.json"
        if rp.is_file():
            prior=json.loads(rp.read_bytes())
            if prior.get("module")==args.module and prior.get("source_sha256")==sha(src) and prior.get("status")=="COMPILER_SUCCESS":raise RuntimeError("reuse successful object")
    protected_before=protected_snapshot(src)
    n=max([int(p.name[-4:])for p in existing],default=0)+1
    stage=STAGING/args.group/f"attempt_{n:04d}";stage.mkdir(parents=True,exist_ok=False)
    attempt=history/f"attempt_{n:04d}";attempt.mkdir(parents=True,exist_ok=False)
    atomic_bytes(stage/"source.lean.snapshot",src.read_bytes())
    output=stage/"module.olean";cmd=[str(LEAN),"-j1",f"-s{args.stack_kib}","-DwarningAsError=true","-o",str(output),str(src)]
    env=os.environ.copy();env["LEAN_PATH"]=str(BASE);env["LEAN_SYSROOT"]=str(LEAN.parent.parent)
    env["PATH"]=str(LEAN.parent)+os.pathsep+env.get("PATH","")
    env["LD_LIBRARY_PATH"]=str(LEAN.parent.parent/"lib/lean")
    parent_pid=os.getpid()
    def limits():
        libc=ctypes.CDLL(None,use_errno=True)
        if libc.prctl(1,signal.SIGKILL,0,0,0)!=0:os._exit(126)
        if os.getppid()!=parent_pid:os._exit(125)
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    record={"schema":"p196-owned-new-module-local-compile-v2","module":args.module,
      "source_sha256":sha(src),"command":cmd,"official_replay":False,"old_import_build":False,
      "virtual_memory_limit_bytes":8*1024**3,"timeout_seconds":args.seconds,
      "stage_path":str(stage),"workspace_attempt":str(attempt),
      "harness_sha256":sha(pathlib.Path(__file__)),"started_utc_unix":time.time(),"status":"RUNNING",
      "compiler_sha256":sha(LEAN),"protected_inputs_before":protected_before,
      "LEAN_SYSROOT":env["LEAN_SYSROOT"],"LEAN_PATH":env["LEAN_PATH"]}
    atomic_bytes(stage/"started.json",(json.dumps(record,indent=2)+"\n").encode())
    mirror_file(stage/"started.json",attempt/"started.json")
    start=time.monotonic()
    with(stage/"compiler.log").open("wb")as log:
        try:
            require_dependency_gate("before_compile")
            p=subprocess.run(cmd,cwd=BASE,env=env,stdout=log,stderr=subprocess.STDOUT,
              timeout=args.seconds,preexec_fn=limits)
            rc=p.returncode;status="COMPILER_SUCCESS"if rc==0 else"COMPILER_ERROR"
        except subprocess.TimeoutExpired:rc=None;status="TIMEOUT"
        log.flush();os.fsync(log.fileno())
    record.update(returncode=rc,wall_seconds=time.monotonic()-start,status=status,
      max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
      compiler_log_sha256=sha(stage/"compiler.log"))
    if rc==0:
        if not output.is_file() or output.stat().st_size < 64 or output.open("rb").read(5) != b"olean":record.update(status="INCOMPLETE_INVALID_OBJECT_EXPORT")
        else:record.update(object_sha256=sha(output),object_bytes=output.stat().st_size)
    protected_after=protected_snapshot(src)
    record["protected_inputs_after"]=protected_after
    record["protected_inputs_unchanged"]=protected_after==protected_before
    if protected_after!=protected_before:record["status"]="PROTECTED_INPUT_CHANGED"
    raw=(json.dumps(record,indent=2)+"\n").encode()
    atomic_bytes(stage/"receipt.json",raw)
    copies={name:mirror_file(stage/name,attempt/name)for name in["source.lean.snapshot","compiler.log","receipt.json"]}
    if record["status"]=="COMPILER_SUCCESS":
        copies["attempt_object"]=mirror_file(output,attempt/"module.olean")
        copies["installed_object"]=mirror_file(output,src.with_suffix(".olean"))
    transfer={"schema":"p196-local-compile-stage-mirror-v1","receipt_sha256":sha(stage/"receipt.json"),"mirrors":copies}
    atomic_bytes(stage/"mirrors.json",(json.dumps(transfer,indent=2)+"\n").encode())
    mirror_file(stage/"mirrors.json",attempt/"mirrors.json")
    print(json.dumps({"primary_receipt":str(stage/"receipt.json"),"workspace_receipt":str(attempt/"receipt.json"),**record,"mirrors":copies}))
    print((stage/"compiler.log").read_text())
if __name__=="__main__":main()
