from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,time
import argparse
def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Not a regular file: " + str(path))
    n = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1048576), b""):
            h.update(b); g.update(b)
    need(path.stat().st_size == n, "File changed during read")
    return {"bytes": n, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

def child_env(runtime):
    return {"PATH": str(Path(runtime["lean"]["path"]).parent) + ":/usr/bin:/bin",
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1",
            "LEAN_ABORT_ON_PANIC": "1",
            "LEAN_PATH": str(ROOT / "objects") + ":" +
                         str(Path(runtime["lean"]["path"]).parent.parent / "lib/lean")}

LIMITS = {"cpus": 1, "as_bytes": 8589934592, "cpu_seconds": 15, "wall_seconds": 18}
STAGE_LIMITS = {
    "strict-build": LIMITS,
    "official-same-object-replay": {"cpus": 1, "as_bytes": 8589934592, "cpu_seconds": 5, "wall_seconds": 6},
    "imported-full-type-axiom-audit": {"cpus": 1, "as_bytes": 8589934592, "cpu_seconds": 5, "wall_seconds": 6},
}
def before_exec(limits):
    os.setsid()
    os.sched_setaffinity(0, {sorted(os.sched_getaffinity(0))[0]})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_CPU, (limits["cpu_seconds"], limits["cpu_seconds"]))

def stage(folder, name, argv, env, deadline):
    need(name in STAGE_LIMITS, "Unknown original stage")
    limits = STAGE_LIMITS[name]
    wall = limits["wall_seconds"]
    need(deadline - time.monotonic() >= wall, "BUDGET_STOP_BEFORE_NEW_STAGE")
    log, receipt = folder / (name + ".log"), folder / (name + ".json")
    need(not log.exists() and not receipt.exists(), "Existing intent: no automatic re-entry")
    record = {"stage": name, "argv": argv, "cwd": str(ROOT / "sources"), "limits": limits,
              "environment": env, "credential_variables_forwarded": [],
              "status": "LAUNCH_INTENT_UNKNOWN_UNTIL_PID", "started": time.monotonic()}
    save(receipt, record)
    proc = None
    usage0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        with log.open("xb") as stream:
            proc = subprocess.Popen(argv, cwd=ROOT / "sources", env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, preexec_fn=lambda: before_exec(limits))
            record.update(status="RUNNING", pid=proc.pid)
            save(receipt, record)
            timed = False
            while True:
                elapsed = time.monotonic() - record["started"]
                if elapsed >= wall:
                    timed = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    code = proc.wait()
                    break
                try:
                    code = proc.wait(timeout=min(10, wall - elapsed))
                    break
                except subprocess.TimeoutExpired:
                    save(folder / (name + ".heartbeat.json"), {"pid": proc.pid, "seconds": elapsed})
        usage1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        record.update(status="PASS" if code == 0 and not timed else "FAILED",
                      exit_code=code, wall_timeout=timed, seconds=time.monotonic() - record["started"],
                      cpu_user_seconds=usage1.ru_utime - usage0.ru_utime,
                      cpu_system_seconds=usage1.ru_stime - usage0.ru_stime,
                      maxrss_kib=usage1.ru_maxrss, log=pin(log))
    except BaseException as error:
        if proc is not None:
            try: os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
        record.update(status="UNKNOWN_INTERRUPTED_NO_AUTOMATIC_REENTRY", error_type=type(error).__name__)
        if log.exists(): record["log"] = pin(log)
        save(receipt, record)
        raise
    save(receipt, record)
    print(json.dumps({"module": folder.name, "stage": name, "status": record["status"],
                      "exit_code": code, "seconds": record["seconds"]}), flush=True)
    return record

ROOT=Path("/workspace/scratch/e8e69f9d0f3e/p196-root197/local-variable-root01")
CACHE=Path("/workspace/scratch/e8e69f9d0f3e/p196-root197/provider-cache/math16-accepted89")
CUSTODY=ROOT.parent/"custody"
SOURCE=json.loads(r'''{"git_blob":"3a24e783c3fb24072b9bbf7347623c60b2c70cae","bytes":7386,"sha256":"3dd82a72bfdfc73644fdce4d6b065d2fa0057ed78b0598122496866301fa5b92"}''')
AUDIT=json.loads(r'''{"git_blob":"60121f833ce446e28aa7de58f1029b5d8320241a","bytes":1458,"sha256":"fcf26a26cada962046bce357c4166c562be133e760de64714c3b64d6377c6bd2"}''')
MODULE="CompactVariableRoot"

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--budget-receipt",required=True)
    ap.add_argument("--peer-receipt",required=True)
    args=ap.parse_args()
    start=time.monotonic()
    budget=json.loads(Path(args.budget_receipt).read_text())
    need(budget["next_remaining_seconds"]>=40,"Insufficient remaining original budget")
    need(budget["original_seconds"]==19800,"Wrong original budget")
    peer=json.loads(Path(args.peer_receipt).read_text())
    need(peer["status"]=="CLOSED" and peer["source"]==SOURCE and peer["audit"]==AUDIT,"Source peer binding")
    need(not (ROOT/"evidence/ENTRY_INTENT.json").exists(),"This source already consumed")
    need(pin(ROOT/"sources"/(MODULE+".lean"))==SOURCE,"Source bytes changed")
    need(pin(ROOT/"audits"/(MODULE+"FullTypeAudit01.lean"))==AUDIT,"Audit bytes changed")
    runtime_check=json.loads((CUSTODY/"local-toolchain-comparison.json").read_text())
    need(runtime_check["status"]=="PASS" and runtime_check["checked_regular_files"]==4605 and not runtime_check["missing"] and not runtime_check["mismatch"],"Original runtime file comparison incomplete")
    restore=json.loads((CUSTODY/"local-accepted89-restore.json").read_text())
    need(restore["status"]=="EXACT_ORIGINAL_BYTES_RESTORED_NO_NATIVE_ENTRY" and restore["provider_count"]==89,"Provider copy authority")
    for item in restore["providers"]:
        rel=item["module"].replace(".","/")+".olean"
        src=CACHE/"objects"/rel
        need(pin(src)==item["object"],"Accepted provider object changed")
        dest=ROOT/"objects"/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists(): need(pin(dest)==item["object"],"Existing provider object mismatch")
        else: os.link(src,dest)
    lean=Path(runtime_check["path"])/"bin/lean"
    need(pin(lean)["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","Original compiler identity")
    env=child_env({"lean":{"path":str(lean)}})
    intent={"schema":"p196.root197.local-variable-root-original01-intent.v1","source":SOURCE,"audit":AUDIT,"module":MODULE,"budget":budget,"peer":pin(Path(args.peer_receipt)),"provider_count":89,"provider_compile_calls":0,"provider_replay_calls":0,"runtime_comparison":pin(CUSTODY/"local-toolchain-comparison.json"),"archive_copy_authority":pin(CUSTODY/"local-accepted89-restore.json"),"status":"STRICT_COMPILATION_ONLY_ORIGINAL_ENTRY","official_replay":"PENDING_ORIGINAL_CHECKER_COPY","full_imported_audit":"PENDING_AFTER_SAME_OBJECT_REPLAY"}
    save(ROOT/"evidence/ENTRY_INTENT.json",intent)
    record=stage(ROOT/"evidence"/MODULE,"strict-build",
      [str(lean),"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-DElab.async=false","-o",str(ROOT/"objects"/(MODULE+".olean")),MODULE+".lean"],
      env,start+budget["next_remaining_seconds"])
    out={"schema":"p196.root197.local-variable-root-original01-result.v1","source":SOURCE,"audit":AUDIT,"module":MODULE,"strict_stage":record,"provider_count":89,"provider_compile_calls":0,"provider_replay_calls":0,"elapsed_from_setup_seconds":time.monotonic()-start,"budget_prior":budget,"official_replay":"PENDING","full_imported_audit":"PENDING","P196":"OPEN"}
    target=ROOT/"objects"/(MODULE+".olean")
    if record["status"]=="PASS":
        need(target.is_file(),"Missing new object")
        out["object"]=pin(target)
        out["status"]="STRICT_ONLY_PASS_PENDING_SAME_OBJECT_REPLAY_AND_FULL_AUDIT"
    else:out["status"]="ORIGINAL_STRICT_REJECTION_NOT_ACCEPTED"
    save(ROOT/"evidence/RESULT.json",out)
    print(json.dumps({"status":out["status"],"elapsed_from_setup_seconds":out["elapsed_from_setup_seconds"],"object":out.get("object")}),flush=True)

if __name__=="__main__":
    main()
