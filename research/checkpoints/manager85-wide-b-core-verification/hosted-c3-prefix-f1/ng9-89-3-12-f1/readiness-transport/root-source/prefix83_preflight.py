#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, copy, hashlib, importlib.util, json, os, signal, stat, subprocess, time
from pathlib import Path
COMMON_SHA = 'a03b1828310282b72619ecead5c529a5a498239a5b55f5fe42d816fe085bac06'
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

GUARD_SHA = 'dc5587bea8a048875a6677d5a5500babe65f9d7b72f1228b2f882a0af25ebfdf'

def main():
    c.need(isinstance(GUARD_SHA,str) and len(GUARD_SHA)==64 and all(x in "0123456789abcdef" for x in GUARD_SHA),"Actual guard source pin remains unbound")
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("config","materialization","guard-program","host-admission","host-adapter","execution-root","receipt"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--expected-config",required=True)
    args=p.parse_args()
    config=c.load_config(args.config,args.expected_config,require_ready=True)
    result={"schema":"manager231-hosted-ng9-remaining3-preflight-v1","status":"PREPARING",
            "native_calls":0,"original_engine_modified":False,"source_edits":False}
    material=c.json_file(args.materialization)
    c.need(material["status"]=="INACTIVE_EXACT_NG9_REMAINING3_PACKET_PREPARED"
           and material["native_calls"]==0 and material["activation_enabled"] is False
           and material["accepted_input_count"]==89 and material["source_allocation_bound"] is True
           and material["core_delta_sha256"]==c.CORE_PAYLOAD_SHA
           and material["controller_sha256"]==c.GATE_SHA,"Actual exact prefix83 materialization required")
    inactive=Path(material["inactive_packet"])
    pin=config["future"]["reviewed_inactive_manifest_sha256"]
    inactive_raw=c.read_file(inactive/"input-manifest.json",pin)
    manifest=c.decode_json(inactive_raw)
    c.need(material["inactive_manifest_sha256"]==pin and manifest["activation_enabled"] is False
           and manifest["accepted_input_count"]==89,"Wrong actual inactive packet")
    host_raw=c.read_file(args.host_admission)
    c.need(args.execution_root.is_absolute() and args.execution_root.resolve()==args.execution_root
           and not os.path.lexists(args.execution_root) and not os.path.lexists(args.receipt),
           "Fresh isolated execution root and receipt required")
    c.read_file(args.guard_program,GUARD_SHA)
    c.read_file(args.host_adapter,c.HOST_ADAPTER_SHA)
    c.need(config["future"]["preflight_guard_program_sha256"]==GUARD_SHA,"Guard program binding missing")
    args.execution_root.mkdir(mode=0o700)
    evidence=args.execution_root/"preflight"
    evidence.mkdir(mode=0o700)
    process=None
    start=time.monotonic()
    child={"kind":"DATA_ONLY_GUARD_PYTHON","native_calls":0,"started_unix_seconds":time.time(),
           "timeout":False,"cleanup":None}
    try:
        env=dict(os.environ)
        for key in ("GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN","ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
            env.pop(key,None)
        command=[sys.executable,"-I","-B",str(args.guard_program),
                 "--preparation",str(inactive.parent),"--config",str(args.config),
                 "--expected-config",args.expected_config,"--host-admission",str(args.host_admission),
                 "--host-adapter",str(args.host_adapter),"--output",str(evidence/"guard-result.json")]
        child["command"]=command
        with open(evidence/"guard.full.log","xb",buffering=0) as log:
            process=subprocess.Popen(command,stdin=subprocess.DEVNULL,stdout=log,
                                     stderr=subprocess.STDOUT,env=env,start_new_session=True)
            try:
                child["returncode"]=process.wait(timeout=180)
            except subprocess.TimeoutExpired:
                child["timeout"]=True
                raise
            finally:
                if process is not None:
                    try:os.killpg(process.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    try:
                        process.wait(timeout=5)
                        child["cleanup"]="KILLED_AND_REAPED"
                    except subprocess.TimeoutExpired:
                        child["cleanup"]="UNKNOWN_REAP_FAILED"
                    child["returncode"]=process.poll()
        c.need(child["returncode"]==0 and not child["timeout"]
               and child["cleanup"]=="KILLED_AND_REAPED","Actual DATA guards failed or cleanup unresolved")
        guard_raw=c.read_file(evidence/"guard-result.json")
        guard=c.decode_json(guard_raw)
        c.need(guard["schema"]=="manager231-ng9-remaining3-hosted-data-guards-v1"
               and guard["status"]=="PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET"
               and guard["failed_checks"]==0 and guard["check_count"]==41
               and guard["native_calls"]==0 and guard["native_methods_called"]==[]
               and guard["guard_program_sha256"]==GUARD_SHA
               and guard["manifest_sha256"]==pin
               and guard["config_sha256"]==args.expected_config
               and guard["host_admission_sha256"]==c.digest(host_raw),"Exact actual guard result changed")
        packet=args.execution_root/"packet";packet.mkdir(mode=0o700)
        paths=set()
        for row in manifest["files"]:
            name=row["path"]
            c.need(name and not name.startswith("/") and "\\" not in name
                   and all(p not in ("",".","..") for p in name.split("/"))
                   and name not in paths,"Unsafe or duplicated packet path")
            paths.add(name)
            raw=c.read_file(inactive/name,row["sha256"])
            c.need(len(raw)==row["bytes"],"Inactive member identity changed after guard")
            dest=packet/name;dest.parent.mkdir(parents=True,exist_ok=True)
            c.write_new(dest.parent,dest.name,raw)
        active=copy.deepcopy(manifest);active["activation_enabled"]=True
        active_raw=c.canonical(active)
        inverse=copy.deepcopy(active);inverse["activation_enabled"]=False
        c.need(c.canonical(inverse)==inactive_raw,"Active copy changed more than reviewed Boolean")
        c.need(c.digest(active_raw)==config["future"]["active_manifest_sha256"] and len(active_raw)==config["future"]["active_manifest_bytes"],"Exact active copy differs from source-bound config")
        c.write_new(packet,"input-manifest.json",active_raw)
        result.update(status="PASS_EXACT_INACTIVE_GUARDS_AND_BOOLEAN_ONLY_ACTIVE_COPY",
            inactive_packet=str(inactive),active_packet=str(packet),
            controller_sha256=c.GATE_SHA,inactive_manifest_sha256=pin,
            active_manifest_sha256=c.digest(active_raw),guard_program_sha256=GUARD_SHA,
            guard_result_sha256=c.digest(guard_raw),guard_result=guard,
            copied_files=len(paths)+1,activation_granted=False,
            actual_native_task=config["future"]["execution_authority"],
            accepted_input_count=89,new_module_count=3,endpoint_count=12,
            host_admission_sha256=c.digest(host_raw),
            new_native_stages_max=9,fresh_public_grant_still_required=True)
    except BaseException as exc:
        result.update(status="FAILED_NOT_NATIVE_READY",error_type=type(exc).__name__,error=str(exc)[:2048])
        raise
    finally:
        child["finished_unix_seconds"]=time.time()
        child["wall_seconds"]=time.monotonic()-start
        result["actual_data_guard_process"]=child
        c.write_new(args.receipt.parent,args.receipt.name,c.canonical(result))
    print(json.dumps(result,sort_keys=True))
    return 0

if __name__=="__main__":
    raise SystemExit(main())
