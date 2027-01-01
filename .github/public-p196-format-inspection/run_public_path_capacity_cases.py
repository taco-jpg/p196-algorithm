#!/usr/bin/env python3
"""Bounded real-Git tests of one exact adopted public path-count profile.

This runner has no network, artifact acquisition, native compiler or
publication command. Its only Git children use temporary synthetic objects.
The selected physical target is a source binding, not a runtime acceptance.
"""
from __future__ import annotations
import argparse, hashlib, importlib.util, json, os, resource, signal, sys, time, traceback
from pathlib import Path

FILES = {"public_manifest_binding_cli.py":{"bytes":40552,"sha256":"7bf7ab4743fd186af9f7049ed3a5f4e5186c4c0d91ac7faa28dd4f953d22146f","git_blob":"7ef3e1dc4e69cabb56e347d7e0244a8c63ee3a43"},"publish_public_outputs.py":{"bytes":55649,"sha256":"3c4bcb97d08646d68b72b441c16c0e0bffdbced4a27ffa4e2cd37bcd27ce5183","git_blob":"b0bca076d8350ba7f5c10827b945ae133b1b9c46"},"recover_public_inspection.py":{"bytes":64425,"sha256":"18d470a58343a481da8f606ae6ecbd8a0143b10b147ee72d89d2132f1a238ea4","git_blob":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a"},"process_runtime.py":{"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"},"catalog_source_payload.py":{"bytes":6597,"sha256":"a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550","git_blob":"338d71721058b3dbe1e14b8094afd42cbf9e864b"},"test_public_path_capacity.py":{"bytes":7670,"sha256":"3ab4e13d35a7e420c6ddf9d87657671c32c714f485daaf523306978826163b7c","git_blob":"ba0e484ee5b0ff52c581e26d973c54b1b19a4129"},"capacity_profile.json":{"bytes":2890,"sha256":"96777cd232bc0239d6fca4366742bacba4bf4a4575e746533f86c2f0f32a66a7","git_blob":"d5183669bbfb03757abf278a0525a802591fc003"}}
LIMITS = {"cpu_seconds":1200,"wall_seconds":300,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":100663296,"cleanup_seconds":5,"max_descendants":128,
          "max_tracked_processes":1024,"max_proc_entries":65536}
SCHEMA = "p196.exact-public-path-capacity.real-git-cases.v1"

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def publisher(controls):
    path = controls / "publish_public_outputs.py"
    raw = path.read_bytes()
    if identity(raw) != FILES[path.name]:
        raise ValueError("EXACT_CAPACITY_PUBLISHER_SOURCE")
    spec = importlib.util.spec_from_file_location("capacity_public_publisher",path)
    if spec is None or spec.loader is None:
        raise ValueError("CAPACITY_PUBLISHER_MODULE")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

CHILD = r"""
import json,sys,unittest
from pathlib import Path
controls=Path(sys.argv[1]).resolve(strict=True)
output=Path(sys.argv[2]).resolve(strict=True)
sys.path.insert(0,str(controls))
import test_public_path_capacity as t
import publish_public_outputs as P
profile=P.parsed(P.R.read_path(str(controls/"capacity_profile.json"),8388608,True))
names=unittest.defaultTestLoader.getTestCaseNames(t.RealFixed230CapacityTests)
P.need(names==profile["case_domain"] and len(names)==8,"EXACT_EIGHT_CASE_DOMAIN")
P.need(type(profile["tracked_paths"]) is int and t.SELECTED_COUNT==profile["tracked_paths"]
       and t.LEGACY_COUNT==120000 and t.EXCESS_COUNT==t.SELECTED_COUNT+1,
       "EXACT_ADOPTED_CAPACITY_CASE_COUNTS")
class Recorded(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.started=[]
        self.passed=[]
    def startTest(self,test):
        self.started.append(test._testMethodName)
        super().startTest(test)
    def addSuccess(self,test):
        self.passed.append(test._testMethodName)
        super().addSuccess(test)
suite=unittest.defaultTestLoader.loadTestsFromTestCase(t.RealFixed230CapacityTests)
result=unittest.TextTestRunner(verbosity=2,resultclass=Recorded).run(suite)
snapshots=[]
for count,row in sorted(getattr(t.RealFixed230CapacityTests,"snapshots",{}).items()):
    snapshots.append({"count":count,"selected":row["selected"],"inventory":P.pin(row["raw"])})
good=(result.wasSuccessful() and type(result.testsRun) is int and result.testsRun==8
      and result.started==names and result.passed==names and not result.skipped
      and not result.expectedFailures and not result.unexpectedSuccesses
      and [row["count"] for row in snapshots]==[120000,t.SELECTED_COUNT,t.SELECTED_COUNT+1])
report={"schema":"p196.exact-public-path-capacity.real-git-cases.v1.report",
        "status":"PASS" if good else "FAILED","case_names":names,"started":result.started,
        "passed":result.passed,"testsRun":result.testsRun,
        "failures":[x[0].id() for x in result.failures],
        "errors":[x[0].id() for x in result.errors],"skipped":result.skipped,
        "expectedFailures":[x[0].id() for x in result.expectedFailures],
        "unexpectedSuccesses":[x.id() for x in result.unexpectedSuccesses],
        "synthetic_snapshots":snapshots,"profile":P.pin((controls/"capacity_profile.json").read_bytes()),
        "scope":"REAL_SYNTHETIC_GIT_ONLY","physical_target_executed":False,
        "network_requests":0,"original_endpoint_requests":0,"ref_updates":0,"native_acceptance":False}
P.C.fresh(output/"cases.json",P.encoded(report))
raise SystemExit(0 if good else 1)
"""

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",required=True,type=Path)
    args=parser.parse_args()
    controls=Path(__file__).resolve(strict=True).parent
    P=publisher(controls)
    R=P.R
    output=args.out.absolute()
    P.need(str(output)==str(output.resolve(strict=False)) and not output.exists()
           and not output.is_relative_to(controls),"NEW_EXTERNAL_CAPACITY_EVIDENCE")
    output.mkdir(mode=0o700,parents=True)
    state={"schema":SCHEMA,"status":"INCOMPLETE","expected_cases":8,
           "profile":FILES["capacity_profile.json"],"case_report":None,
           "scope":"REAL_SYNTHETIC_GIT_ONLY","physical_target_executed":False,
           "network_requests":0,"original_endpoint_requests":0,"ref_updates":0,
           "native_acceptance":False,"main_publication":False}
    before=None
    try:
        for limit,value in ((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                            (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                            (resource.RLIMIT_FSIZE,100663296)):
            resource.setrlimit(limit,(value,value))
            P.need(resource.getrlimit(limit)==(value,value),"CAPACITY_GATE_RLIMIT")
        def expire(signum,frame):
            raise ValueError("CAPACITY_GATE_WALL")
        signal.signal(signal.SIGALRM,expire)
        signal.alarm(330)
        before={name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        P.need(P.same(before,FILES),"EXACT_SEVEN_CAPACITY_INPUTS")
        state["source_files_before"]=before
        profile=P.parsed(R.read_path(str(controls/"capacity_profile.json"),P.REPORT_CAP,True))
        P.need(profile["schema"]=="p196.exact-public-path-capacity.profile.v1"
               and profile["status"]=="PREPARED_RUNTIME_PENDING"
               and len(profile["case_domain"])==8 and len(set(profile["case_domain"]))==8,
               "EXACT_FINITE_CAPACITY_PROFILE")
        P.need(P.same(profile["controls"],{key:FILES[key] for key in
               ("public_manifest_binding_cli.py","publish_public_outputs.py","test_public_path_capacity.py")}),
               "PROFILE_COMPLETE_CONTROL_JOIN")
        state["source_target"]=profile["target"]
        phases=output/"phases"
        temporary=output/"temporary"
        R.mkdir(str(phases))
        R.mkdir(str(temporary))
        child_env={"PATH":os.defpath,"LANG":"C","LC_ALL":"C","TMPDIR":str(temporary),
                   "PYTHONNOUSERSITE":"1","PYTHONDONTWRITEBYTECODE":"1","PYTHONUNBUFFERED":"1"}
        P.need(not ({"GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN","GITHUB_EVENT_PATH"}
                    & set(child_env)),"NO_CAPACITY_CHILD_CREDENTIALS")
        R.enable_subreaper()
        phase=R.run_process("001-owned-real-git-capacity-cases",
                           [str(Path(sys.executable).resolve(strict=True)),"-I","-B","-c",
                            CHILD,str(controls),str(output)],
                           controls,child_env,phases,LIMITS,min(os.sched_getaffinity(0)),
                           time.monotonic()+310)
        state["phase"]=phase
        after={name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        state["source_files_after"]=after
        P.need(P.same(after,before),"ALL_CAPACITY_INPUT_BYTES_UNCHANGED")
        P.need(phase["status"]=="PASS" and type(phase["exit_code"]) is int
               and phase["exit_code"]==0 and phase["failure"] is None
               and phase["overflow"] is False and phase["stream_complete"] is True
               and phase["cleanup"]["complete"] is True and not phase["cleanup"]["survivors"]
               and not phase["cleanup"]["errors"],"COMPLETE_REAL_CAPACITY_PROCESS_PASS")
        report_raw=R.read_path(str(output/"cases.json"),P.REPORT_CAP,True)
        report=P.parsed(report_raw)
        P.need(report["schema"]==SCHEMA+".report" and report["status"]=="PASS"
               and type(report["testsRun"]) is int and report["testsRun"]==8
               and report["case_names"]==profile["case_domain"]
               and report["started"]==report["case_names"]==report["passed"]
               and all(report[key]==[] for key in
                       ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
               and report["profile"]==FILES["capacity_profile.json"],
               "EXACT_COMPLETE_EIGHT_CASE_RECEIPT")
        P.need([row["count"] for row in report["synthetic_snapshots"]]
               ==[120000,profile["tracked_paths"],profile["tracked_paths"]+1]
               and report["scope"]=="REAL_SYNTHETIC_GIT_ONLY"
               and report["physical_target_executed"] is False
               and report["native_acceptance"] is False
               and all(type(report[key]) is int and report[key]==0
                       for key in ("network_requests","original_endpoint_requests","ref_updates")),
               "SYNTHETIC_BOUNDARY_WITHOUT_AUTHORITY")
        state["case_report"]=P.pin(report_raw)
        state["status"]="PASS_REAL_GIT_CAPACITY_CASES"
    except BaseException as error:
        state["status"]="FAILED"
        state["error_type"]=type(error).__name__
        state["error"]=P.C.safe_error(error)
        P.C.fresh(output/"capacity-case-exception.txt",traceback.format_exc().encode("utf-8"))
    finally:
        signal.alarm(0)
        if before is not None and "source_files_after" not in state:
            try:
                state["source_files_after"]={name:R.file_pin(str(controls/name),P.REPORT_CAP,True)
                                             for name in FILES}
                state["inputs_unchanged"]=P.same(state["source_files_after"],before)
            except BaseException as error:
                state["inputs_unchanged"]=False
                state["input_check_error"]=type(error).__name__
        result=P.C.fresh(output/"capacity-case-result.json",P.encoded(state))
        print("P196_EXACT_CAPACITY_CASES "+json.dumps(
              {"status":state["status"],"expected_cases":8,"case_report":state["case_report"],
               "result":result,"physical_target_executed":False,"native_acceptance":False},
              sort_keys=True),flush=True)
    return 0 if state["status"]=="PASS_REAL_GIT_CAPACITY_CASES" else 1

if __name__=="__main__":
    raise SystemExit(main())
