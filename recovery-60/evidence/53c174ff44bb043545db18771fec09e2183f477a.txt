#!/usr/bin/env python3
"""Bounded real-Python cases for optional exact unchanged-row formatting.

This runner executes all 138 literal predecessor cases and 20 new owned cases.
Its Git children use temporary synthetic repositories; production selection,
network acquisition, publication and native acceptance are outside this scope.
"""
from __future__ import annotations
import argparse, hashlib, importlib.util, json, os, resource, signal, sys, time, traceback
from pathlib import Path

FILES = {"public_manifest_rebind_core.py":{"bytes":58251,"sha256":"6e384d20c4945a34c5ee9f23ac27fca18ab183de919cd44df55c4a0d8ab263ed","git_blob":"2952bc321b5785c087de1dc670eee30b10670e32"},"public_manifest_binding_cli.py":{"bytes":40552,"sha256":"7bf7ab4743fd186af9f7049ed3a5f4e5186c4c0d91ac7faa28dd4f953d22146f","git_blob":"7ef3e1dc4e69cabb56e347d7e0244a8c63ee3a43"},"maintenance_preservation_map.py":{"bytes":8473,"sha256":"7d6a0f1240ab0be21964a226bbe1824615708d9bdfab77cd19f1db70a530b9da","git_blob":"057a7f2af7706d6976e18b1e8ed83caa102fb576"},"maintenance_preservation_edits.py":{"bytes":9662,"sha256":"e1a118013e376e125211ba67c8e03902dcce1e34ac471bab3b17b4ecd503c139","git_blob":"8e70af9ab584a690c4db7f83d793d59d25fde22c"},"maintenance_history_accounting.py":{"bytes":64750,"sha256":"2ba6e6d15da59973e38d6e8b92e3f592a56618b32c188d7d5a13aaca2296f337","git_blob":"26149da58cf04eb4c1390bbe06f1058e177c3a05"},"physical_migration.py":{"bytes":21772,"sha256":"1c3e318b15868bdd7f7413b7eda8eacb25d0219372fd335abafb66987d88814c","git_blob":"4bcca5cfcc775e6c54c844cec361a03cc064e70e"},"checkpoint_history.py":{"bytes":13369,"sha256":"8d72aa59ffc3d48bdd1ecc688fe6de426acb18cfcd510d2e8db48ec04632ba9b","git_blob":"260dcfbd331ba5693d1df60c74f3f1531bf6b39a"},"public_generated_manifest_binding.py":{"bytes":16949,"sha256":"4c32f053e1e541964a030878fef070cce5fb33e58a22f38e0fd5cd5fa5a091ca","git_blob":"8a37f26847bcb174e1104c68549e3e8aca681815"},"test_public_manifest_rebinding.py":{"bytes":133951,"sha256":"ec450f3c2b15ed2c9e6f8d38a1826c82e96471dea93285c3ff2a3ce55c9cc4fd","git_blob":"bef6b6293ce222e399d88d7d8e143adaa8be6134"},"row_format_predecessor_core.py":{"bytes":44300,"sha256":"fc2531bee194142dfd7f1d9e4ee7426c0107511e8b34bb27ec64fcd952f96a6f","git_blob":"5949300ce6235a6aa1066cea57ef74105f402d8d"},"origin_predecessor_core.py":{"bytes":36299,"sha256":"7a62e9cc9e1aae1b8c6f3c1a0df9bd4d7bb0200001c2510f277adf83326a8714","git_blob":"990f570707cb050e0904678549d9e30b2bf1493f"},"origin24_predecessor_core.py":{"bytes":42793,"sha256":"6004515521d6c5cafe9af39bd217754539340eeaff32b19281144151b41e4287","git_blob":"f1036f23d82c21b2a37647b6dfe5811c24e6a304"},"catalog_source_payload.py":{"bytes":6597,"sha256":"a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550","git_blob":"338d71721058b3dbe1e14b8094afd42cbf9e864b"},"test_optional_row_formatting.py":{"bytes":20076,"sha256":"42ccd7f54e0546f15f484d9789f400803873f01a1abfc0795efc9458a64b2e8d","git_blob":"194f370f053e969b78e049d893dd1340b70abfc5"},"publish_public_outputs.py":{"bytes":55649,"sha256":"3c4bcb97d08646d68b72b441c16c0e0bffdbced4a27ffa4e2cd37bcd27ce5183","git_blob":"b0bca076d8350ba7f5c10827b945ae133b1b9c46"},"recover_public_inspection.py":{"bytes":64425,"sha256":"18d470a58343a481da8f606ae6ecbd8a0143b10b147ee72d89d2132f1a238ea4","git_blob":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a"},"process_runtime.py":{"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"},"row_format_case_profile.json":{"bytes":42532,"sha256":"12ea00503e567dc2f868fb0d12e21b1cd6ca244d1828e558b692955529170432","git_blob":"8113b8504d72181eb782cc5aac17a7d1d66b9d5a"}}
LIMITS = {"cpu_seconds":1200,"wall_seconds":300,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":100663296,"cleanup_seconds":5,"max_descendants":128,
          "max_tracked_processes":1024,"max_proc_entries":65536}
SCHEMA = "p196.public-map.optional-row-format.cases.v1"

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def publisher(controls):
    path = controls / "publish_public_outputs.py"
    raw = path.read_bytes()
    if identity(raw) != FILES[path.name]:
        raise ValueError("EXACT_ROW_FORMAT_PUBLISHER_SOURCE")
    spec = importlib.util.spec_from_file_location("row_format_public_publisher",path)
    if spec is None or spec.loader is None:
        raise ValueError("ROW_FORMAT_PUBLISHER_MODULE")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

CHILD = r"""
import json,sys,unittest
from pathlib import Path
controls=Path(sys.argv[1]).resolve(strict=True)
output=Path(sys.argv[2]).resolve(strict=True)
sys.path.insert(0,str(controls))
import test_public_manifest_rebinding as legacy
import test_optional_row_formatting as owned
import publish_public_outputs as P
profile=P.parsed(P.R.read_path(str(controls/"row_format_case_profile.json"),8388608,True))
def identities(suite):
    result=[]
    for item in suite:
        if isinstance(item,unittest.TestSuite):
            result.extend(identities(item))
        else:
            result.append(item.id())
    return result
old_names=sorted(identities(unittest.defaultTestLoader.loadTestsFromModule(legacy)))
new_names=sorted(identities(unittest.defaultTestLoader.loadTestsFromModule(owned)))
names=old_names+new_names
P.need(old_names==profile["legacy_case_domain"] and len(old_names)==138
       and new_names==profile["new_case_domain"] and len(new_names)==20
       and names==profile["case_domain"] and len(set(names))==158,
       "EXACT_138_PLUS_20_CASE_DOMAIN")
P.need(profile["counts"]=={"legacy":138,"new":20,"total":158}
       and profile["production_target"] is None and profile["formatting_selection"] is None
       and profile["Root_review"] is None and profile["native_acceptance"] is False,
       "UNSELECTED_SYNTHETIC_CASE_PROFILE")
class Recorded(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.started=[]
        self.passed=[]
    def startTest(self,test):
        self.started.append(test.id())
        super().startTest(test)
    def addSuccess(self,test):
        self.passed.append(test.id())
        super().addSuccess(test)
suite=unittest.defaultTestLoader.loadTestsFromNames(names)
P.need(identities(suite)==names,"EXACT_SELECTED_REAL_TEST_INSTANCES")
result=unittest.TextTestRunner(verbosity=2,resultclass=Recorded).run(suite)
good=(result.wasSuccessful() and type(result.testsRun) is int and result.testsRun==158
      and result.started==names and result.passed==names and not result.skipped
      and not result.expectedFailures and not result.unexpectedSuccesses)
report={"schema":"p196.public-map.optional-row-format.cases.v1.report",
        "status":"PASS" if good else "FAILED","case_names":names,"started":result.started,
        "passed":result.passed,"testsRun":result.testsRun,
        "failures":[x[0].id() for x in result.failures],
        "errors":[x[0].id() for x in result.errors],
        "skipped":[[x.id(),reason] for x,reason in result.skipped],
        "expectedFailures":[x[0].id() for x in result.expectedFailures],
        "unexpectedSuccesses":[x.id() for x in result.unexpectedSuccesses],
        "counts":{"legacy":138,"new":20,"total":158},
        "profile":P.pin((controls/"row_format_case_profile.json").read_bytes()),
        "scope":"REAL_PYTHON_PARSER_CORE_WRITERS_AND_SYNTHETIC_GIT_ONLY",
        "physical_target_executed":False,"formatting_selection":None,"Root_review":None,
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
           and not output.is_relative_to(controls),"NEW_EXTERNAL_ROW_FORMAT_EVIDENCE")
    output.mkdir(mode=0o700,parents=True)
    state={"schema":SCHEMA,"status":"INCOMPLETE","expected_cases":158,
           "profile":FILES["row_format_case_profile.json"],"case_report":None,
           "scope":"REAL_PYTHON_PARSER_CORE_WRITERS_AND_SYNTHETIC_GIT_ONLY","physical_target_executed":False,
           "network_requests":0,"original_endpoint_requests":0,"ref_updates":0,
           "native_acceptance":False,"main_publication":False}
    before=None
    try:
        for limit,value in ((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                            (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                            (resource.RLIMIT_FSIZE,100663296)):
            resource.setrlimit(limit,(value,value))
            P.need(resource.getrlimit(limit)==(value,value),"ROW_FORMAT_GATE_RLIMIT")
        def expire(signum,frame):
            raise ValueError("ROW_FORMAT_GATE_WALL")
        signal.signal(signal.SIGALRM,expire)
        signal.alarm(330)
        before={name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        P.need(P.same(before,FILES),"EXACT_EIGHTEEN_ROW_FORMAT_INPUTS")
        state["source_files_before"]=before
        profile=P.parsed(R.read_path(str(controls/"row_format_case_profile.json"),P.REPORT_CAP,True))
        P.need(profile["schema"]=="p196.public-map.optional-row-format.cases.v1.profile"
               and profile["status"]=="PREPARED_UNRUN_SYNTHETIC_CASES_ONLY"
               and profile["counts"]=={"legacy":138,"new":20,"total":158}
               and len(profile["case_domain"])==158 and len(set(profile["case_domain"]))==158
               and profile["case_domain"]==profile["legacy_case_domain"]+profile["new_case_domain"]
               and len(profile["legacy_case_domain"])==138 and len(profile["new_case_domain"])==20,
               "EXACT_FINITE_ROW_FORMAT_CASE_PROFILE")
        P.need(P.same(profile["controls"],{key:value for key,value in FILES.items()
                                          if key!="row_format_case_profile.json"}),
               "PROFILE_COMPLETE_CONTROL_JOIN")
        P.need(profile["production_target"] is None and profile["formatting_selection"] is None
               and profile["Root_review"] is None and profile["native_acceptance"] is False
               and profile["limits"]=={"manifest_bytes":100663296,"child_wall_seconds":300,
                    "whole_wall_seconds":330,"CPU_seconds":1200,"address_space_bytes":8589934592,
                    "stack_bytes":67108864,"stream_bytes":67108864},
               "UNSELECTED_EXACT_RESOURCE_PROFILE")
        state["production_target"]=None
        state["formatting_selection"]=None
        state["Root_review"]=None
        phases=output/"phases"
        temporary=output/"temporary"
        R.mkdir(str(phases))
        R.mkdir(str(temporary))
        child_env={"PATH":os.defpath,"LANG":"C","LC_ALL":"C","TMPDIR":str(temporary),
                   "PYTHONNOUSERSITE":"1","PYTHONDONTWRITEBYTECODE":"1","PYTHONUNBUFFERED":"1"}
        P.need(not ({"GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN","GITHUB_EVENT_PATH"}
                    & set(child_env)),"NO_ROW_FORMAT_CHILD_CREDENTIALS")
        R.enable_subreaper()
        phase=R.run_process("001-owned-row-format-cases",
                           [str(Path(sys.executable).resolve(strict=True)),"-I","-B","-c",
                            CHILD,str(controls),str(output)],
                           controls,child_env,phases,LIMITS,min(os.sched_getaffinity(0)),
                           time.monotonic()+310)
        state["phase"]=phase
        after={name:R.file_pin(str(controls/name),P.REPORT_CAP,True) for name in FILES}
        state["source_files_after"]=after
        P.need(P.same(after,before),"ALL_ROW_FORMAT_INPUT_BYTES_UNCHANGED")
        P.need(phase["status"]=="PASS" and type(phase["exit_code"]) is int
               and phase["exit_code"]==0 and phase["failure"] is None
               and phase["overflow"] is False and phase["stream_complete"] is True
               and phase["cleanup"]["complete"] is True and not phase["cleanup"]["survivors"]
               and not phase["cleanup"]["errors"],"COMPLETE_REAL_ROW_FORMAT_PROCESS_PASS")
        report_raw=R.read_path(str(output/"cases.json"),P.REPORT_CAP,True)
        report=P.parsed(report_raw)
        P.need(report["schema"]==SCHEMA+".report" and report["status"]=="PASS"
               and type(report["testsRun"]) is int and report["testsRun"]==158
               and report["case_names"]==profile["case_domain"]
               and report["started"]==report["case_names"]==report["passed"]
               and all(report[key]==[] for key in
                       ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
               and report["profile"]==FILES["row_format_case_profile.json"],
               "EXACT_COMPLETE_158_CASE_RECEIPT")
        P.need(report["counts"]=={"legacy":138,"new":20,"total":158}
               and report["scope"]=="REAL_PYTHON_PARSER_CORE_WRITERS_AND_SYNTHETIC_GIT_ONLY"
               and report["physical_target_executed"] is False
               and report["formatting_selection"] is None and report["Root_review"] is None
               and report["native_acceptance"] is False
               and all(type(report[key]) is int and report[key]==0
                       for key in ("network_requests","original_endpoint_requests","ref_updates")),
               "SYNTHETIC_FORMAT_CASES_WITHOUT_AUTHORITY")
        state["case_report"]=P.pin(report_raw)
        state["status"]="PASS_158_ROW_FORMAT_CASES"
    except BaseException as error:
        state["status"]="FAILED"
        state["error_type"]=type(error).__name__
        state["error"]=P.C.safe_error(error)
        P.C.fresh(output/"row-format-case-exception.txt",traceback.format_exc().encode("utf-8"))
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
        result=P.C.fresh(output/"row-format-case-result.json",P.encoded(state))
        print("P196_OPTIONAL_ROW_FORMAT_CASES "+json.dumps(
              {"status":state["status"],"expected_cases":158,"case_report":state["case_report"],
               "result":result,"physical_target_executed":False,"native_acceptance":False},
              sort_keys=True),flush=True)
    return 0 if state["status"]=="PASS_158_ROW_FORMAT_CASES" else 1

if __name__=="__main__":
    raise SystemExit(main())
