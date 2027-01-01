#!/usr/bin/env python3
"""Run the current publisher cases in their actual public-maintenance job."""
from __future__ import annotations
import argparse, hashlib, importlib.util, json, os, resource, signal, sys, time, traceback
from pathlib import Path

FILES = {"publish_public_outputs.py":{"bytes":55649,"sha256":"3c4bcb97d08646d68b72b441c16c0e0bffdbced4a27ffa4e2cd37bcd27ce5183","git_blob":"b0bca076d8350ba7f5c10827b945ae133b1b9c46"},"test_public_outputs.py":{"bytes":62246,"sha256":"4760075812defb85122d989e07ce110f654fffea3111369284598b33ca8d822f","git_blob":"efca2bb825e6ae1e5ec041ddf871da7130357e64"},"recover_public_inspection.py":{"bytes":64425,"sha256":"18d470a58343a481da8f606ae6ecbd8a0143b10b147ee72d89d2132f1a238ea4","git_blob":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a"},"process_runtime.py":{"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"},"catalog_source_payload.py":{"bytes":6597,"sha256":"a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550","git_blob":"338d71721058b3dbe1e14b8094afd42cbf9e864b"}}
LIMITS = {"cpu_seconds":1200,"wall_seconds":300,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":100663296,"cleanup_seconds":5,"max_descendants":128,
          "max_tracked_processes":1024,"max_proc_entries":65536}

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def publisher(controls):
    path = controls / "publish_public_outputs.py"
    raw = path.read_bytes()
    if identity(raw) != FILES[path.name]:
        raise ValueError("EXACT_CURRENT_PUBLISHER_SOURCE")
    spec = importlib.util.spec_from_file_location("same_job_public_publisher",path)
    if spec is None or spec.loader is None:
        raise ValueError("CURRENT_PUBLISHER_MODULE")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config",required=True,type=Path)
    parser.add_argument("--root-input",required=True,type=Path)
    parser.add_argument("--root-input-pin",required=True)
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    controls = Path(__file__).resolve(strict=True).parent
    P = publisher(controls)
    R = P.R
    repo = args.repo.resolve(strict=True)
    output = args.out.absolute()
    P.need(str(output) == str(output.resolve(strict=False)) and not output.exists()
           and not output.is_relative_to(repo) and not output.is_relative_to(controls),
           "NEW_EXTERNAL_CASE_EVIDENCE")
    output.mkdir(mode=0o700,parents=True)
    state = {"schema":P.SCHEMA+".same-job-case-gate","status":"INCOMPLETE",
             "actual_case_receipt":None,"expected":len(P.CASE_NAMES),"network_requests":0,
             "original_endpoint_requests":0,"ref_updates":0,"native_acceptance":False}
    try:
        for limit,value in ((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                            (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                            (resource.RLIMIT_FSIZE,100663296)):
            resource.setrlimit(limit,(value,value))
            P.need(resource.getrlimit(limit) == (value,value),"CASE_GATE_RLIMIT")
        def expire(signum,frame):
            raise ValueError("CASE_GATE_WALL")
        signal.signal(signal.SIGALRM,expire)
        signal.alarm(330)
        before = {name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        P.need(P.same(before,FILES),"EXACT_CURRENT_FIVE_CASE_FILES")
        state["source_files_before"] = before
        config_raw = R.read_path(str(args.config.resolve(strict=True)),P.REPORT_CAP,True)
        P.selected_paths(P.parsed(config_raw))
        root_raw = R.read_path(str(args.root_input.resolve(strict=True)),P.REPORT_CAP,True)
        event = P.parsed(R.read_path(str(Path(os.environ["GITHUB_EVENT_PATH"]).resolve(strict=True)),
                                     P.REPORT_CAP,True))
        control,context = P.control_scope(root_raw,P.parsed(args.root_input_pin.encode("utf-8")),
                                         config_raw,before,time.time(),dict(os.environ),event)
        state["root_input"] = P.pin(root_raw)
        state["producer"] = context
        phases = output/"phases"
        temporary = output/"temporary"
        R.mkdir(str(phases))
        R.mkdir(str(temporary))
        child_env = {"PATH":os.environ.get("PATH","/usr/bin:/bin"),"LANG":"C.UTF-8",
                     "LC_ALL":"C.UTF-8","TMPDIR":str(temporary),"PYTHONNOUSERSITE":"1",
                     "PYTHONDONTWRITEBYTECODE":"1","PYTHONUNBUFFERED":"1"}
        for name,key in (("GITHUB_RUN_ID","run_id"),("GITHUB_RUN_ATTEMPT","attempt"),
                         ("GITHUB_SHA","head"),("GITHUB_JOB","job")):
            P.need(type(context[key]) is str and context[key],"ACTUAL_CASE_PRODUCER_FIELD")
            child_env[name] = context[key]
        P.need(not ({"GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN"} & set(child_env)),
               "NO_CASE_CHILD_CREDENTIALS")
        R.enable_subreaper()
        phase = R.run_process("001-owned-public-publisher-cases",
                              [str(Path(sys.executable).resolve(strict=True)),"-I","-B",
                               str(controls/"test_public_outputs.py"),"--evidence",str(output/"cases")],
                              controls,child_env,phases,LIMITS,min(os.sched_getaffinity(0)),
                              time.monotonic()+310)
        state["phase"] = phase
        after = {name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        state["source_files_after"] = after
        P.need(P.same(after,before),"ALL_CASE_INPUT_BYTES_UNCHANGED")
        P.need(phase["status"] == "PASS" and type(phase["exit_code"]) is int
               and phase["exit_code"] == 0 and phase["stream_complete"] is True
               and phase["cleanup"]["complete"] is True and not phase["cleanup"]["survivors"]
               and not phase["cleanup"]["errors"],"COMPLETE_REAL_CASE_PROCESS_PASS")
        report = R.read_path(str(output/"cases"/"cases.json"),P.REPORT_CAP,True)
        state["actual_case_receipt"] = P.cases_scope(report,after,context)
        P.need(time.time() < P.C.timestamp(control["expires"]),"CASE_AUTHORIZATION_STILL_CURRENT")
        state["status"] = "PASS_CURRENT_SAME_JOB_CASES"
    except BaseException as error:
        state["status"] = "FAILED"
        state["error_type"] = type(error).__name__
        state["error"] = P.C.safe_error(error)
        P.C.fresh(output/"case-gate-exception.txt",traceback.format_exc().encode("utf-8"))
    finally:
        signal.alarm(0)
        result = P.C.fresh(output/"case-gate-result.json",P.encoded(state))
        print("P196_PUBLIC_OUTPUT_CASE_GATE "+json.dumps(
              {"status":state["status"],"expected":state["expected"],
               "receipt":state["actual_case_receipt"],"result":result,
               "network_requests":0,"native_acceptance":False},sort_keys=True),flush=True)
    return 0 if state["status"] == "PASS_CURRENT_SAME_JOB_CASES" else 1

if __name__ == "__main__":
    raise SystemExit(main())
