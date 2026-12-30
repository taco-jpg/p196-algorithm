#!/usr/bin/env python3
"""Fresh hosted admission around the literal, independently reviewed OuterCatalog library."""
import argparse, datetime as dt, hashlib, importlib.util, json, os, platform, re, resource
import signal, stat, sys, time
from pathlib import Path
POLICY = json.loads("{\"schema\":\"p196.hosted.outercatalog.v1.policy\",\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"actor_id\":128518157,\"owner_agent_id\":879,\"workflow_path\":\".github/workflows/verify-outercatalog-hosted-diagnostic.yml\",\"context\":\"github-actions-hosted-main-single-parent-one-path\",\"handoff\":{\"bytes\":819060,\"sha256\":\"1b9826c6f8a7b9c7b2c7aa76d4922e67ecb05ae5b8702b31fe65bfaf9c238efc\",\"git_blob\":\"05ce6c73c7b9e890174323d9bced1a3f403f8bff\"},\"local_plan\":{\"bytes\":15389,\"sha256\":\"3e15d692ae807a8286a52e355e8660df5cf7fbc38721cc2b6ce2e567bf784489\",\"git_blob\":\"a157da092be1a86008331616f2dcd433aa9f9003\"},\"driver\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"},\"prior_fixture_evidence\":{\"bytes\":92433,\"sha256\":\"f474b2235c60b31eb378656be3ce817fe74721cfec9608aeb5442910adad7905\",\"git_blob\":\"66c360660df8b5335ae6a97d41d87c26b21994c6\"},\"prior_fixture_source\":{\"bytes\":24128,\"sha256\":\"fadfafcd623dd64b97c77e0d0e80a235bedee92b6990aafa65e3bd17083ecf74\",\"git_blob\":\"1300672383e412e17a05754dd3dc1212fbec7c12\"},\"canonical_P196_tree\":\"1b7b0803d01913bb7edca002d9d91ccca668ee1b\",\"target\":\"P196.Periodic.PeriodFour.GraphModels.OuterCatalog\",\"module_count\":25,\"project_import_edges\":30,\"endpoint_count\":11,\"proof_commands\":{\"compiles\":25,\"official_same_object_replays\":25,\"imported_endpoint_audit_processes\":1,\"total\":51},\"flags\":[\"-j1\",\"-s65536\",\"-DElab.async=false\",\"-DwarningAsError=true\"],\"limits\":{\"aggregate_wall_seconds\":18480,\"preparation_seconds\":600,\"runtime_fetch_seconds\":900,\"fixture_wall_seconds\":120,\"finalization_seconds\":120,\"job_timeout_minutes\":360,\"execution_step_minutes\":312,\"bootstrap_step_minutes\":6,\"seal_step_minutes\":4,\"upload_step_minutes\":20,\"cpu_seconds\":1200,\"wall_seconds\":1200,\"address_space_bytes\":8589934592,\"stack_bytes\":67108864,\"affinity_count\":1,\"stream_bytes_combined\":16777216,\"total_log_bytes\":855638016,\"object_bytes\":67108864,\"cleanup_seconds\":5,\"output_files\":2048,\"output_bytes\":3221225472,\"output_manifest_bytes\":1048576,\"maximum_grant_seconds\":28800},\"runtime_artifact\":{\"artifact_id\":17786433755,\"run_id\":51633588102,\"artifact_name\":\"p196-native-runtime-51633588102-1\",\"archive\":{\"bytes\":563141676,\"sha256\":\"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8\"}},\"runtime_gets\":{\"metadata\":2,\"archive\":1,\"signed_delivery\":1,\"retries\":0},\"permissions\":{\"contents\":\"read\",\"actions\":\"read\"},\"repository_writes\":0,\"historical_shared_library_equality\":null,\"local_executor945_authority\":null,\"native_acceptance\":null}")
DRIVER = POLICY["driver"]
SCHEMA = "p196.hosted.outercatalog.v1"
D = None
class Refusal(Exception): pass
def need(value, code):
    if not value: raise Refusal(code)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def read(path, cap):
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC)
    try:
        before=os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_uid==os.getuid()
             and before.st_size<=cap,"CONTROL_FILE")
        pieces=[];size=0
        while True:
            block=os.read(fd,min(65536,cap+1-size))
            if not block:break
            size+=len(block);need(size<=cap,"CONTROL_CAP");pieces.append(block)
        after=os.fstat(fd)
        need(size==before.st_size and (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns),"CONTROL_CHANGED")
        return b"".join(pieces)
    finally:os.close(fd)
def parsed(raw):
    def pairs(items):
        out={}
        for key,value in items:
            need(key not in out,"DUPLICATE_JSON");out[key]=value
        return out
    return json.loads(raw.decode("utf-8"),object_pairs_hook=pairs,
                      parse_constant=lambda _:(_ for _ in ()).throw(Refusal("JSON_NONFINITE")))
def valid_pin(value):
    return isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"} and type(value["bytes"]) is int and value["bytes"]>=0 and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]) is not None and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None
def load_module(path, expected, module_name):
    raw=read(path,2097152);need(pin(raw)==expected,"PROGRAM_PIN")
    spec=importlib.util.spec_from_file_location(module_name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    need(pin(read(path,len(raw)))==expected,"PROGRAM_AFTER_IMPORT")
    return module
def utc(value):
    need(isinstance(value,str) and value.endswith("Z"),"UTC_TIME")
    return dt.datetime.fromisoformat(value[:-1]+"+00:00").timestamp()
def fail_code(exc):
    value=getattr(exc,"code",str(exc))
    return value if isinstance(value,str) and re.fullmatch("[A-Z0-9_]{1,128}",value) else "HOST_"+type(exc).__name__.upper()

def validate_controls(policy, inputs, selection, approval, grant, event, env, now):
    need(policy==POLICY and inputs["schema"]==SCHEMA+".inputs"
         and selection["schema"]==SCHEMA+".selection","CONTROL_SCHEMAS")
    need(inputs["policy"]==pin((json.dumps(POLICY,indent=2)+"\n").encode())
         and inputs["driver"]==DRIVER and inputs["handoff"]==POLICY["handoff"]
         and inputs["plan"]==POLICY["local_plan"],"INPUT_FIXED_SCOPE")
    need(selection["enabled"] is True and selection["execution"] is None
         and valid_pin(selection["source"]) and valid_pin(selection["source_review"])
         and valid_pin(selection["grant"]),"BOUND_HOSTED_SELECTION")
    need(approval.get("schema")==SCHEMA+".root-source-approval"
         and approval.get("decision")=="PASS_SOURCE_ONLY"
         and approval.get("source")==selection["source"]
         and approval.get("input")==selection["input"]
         and approval.get("owner_agent_id")==879
         and valid_pin(approval.get("independent_review"))
         and approval.get("native_acceptance") is None,"GENUINE_SOURCE_DECISION_JOIN")
    need(grant["schema"]==SCHEMA+".grant" and grant["enabled"] is True
         and grant["execution_kind"]=="github-actions-hosted"
         and grant["source"]==selection["source"] and grant["input"]==selection["input"]
         and grant["source_review"]==selection["source_review"]
         and grant["policy"]==inputs["policy"],"FRESH_HOSTED_GRANT")
    need(grant["owner_agent_id"]==879 and grant["local_executor945_authority"] is None
         and grant["runtime_artifact"]==POLICY["runtime_artifact"]
         and grant["runtime_gets"]==POLICY["runtime_gets"]
         and grant["proof_commands"]==POLICY["proof_commands"]
         and grant["limits"]==POLICY["limits"]
         and grant["permissions"]==POLICY["permissions"]
         and grant["repository_writes"]==0 and grant["activation_limit"]==1
         and grant["run_attempt"]==1 and grant["historical_object_credit"] is False
         and grant["native_acceptance"] is None,"GRANT_EXACT_SCOPE")
    ownership=grant["ownership_at_issue"]
    need(ownership["agent_id"]==879 and valid_pin(ownership["receipt"])
         and ownership["receipt"]==selection["ownership"]
         and set(ownership["fences"])=={"assembly","transport","organization"}
         and all(type(n) is int and n>0 for n in ownership["fences"].values()),"CURRENT_OWNERSHIP_BINDING")
    issued,not_before,expires=map(utc,(grant["issued_at"],grant["not_before"],grant["expires_at"]))
    need(issued<=not_before<=now and now+POLICY["limits"]["aggregate_wall_seconds"]+
         POLICY["limits"]["finalization_seconds"]<=expires
         and 0<expires-issued<=POLICY["limits"]["maximum_grant_seconds"],"GRANT_WINDOW")
    need(re.fullmatch("[0-9a-f]{32}",grant["nonce"]) is not None,"GRANT_NONCE")
    before=selection["main_before"]
    need(isinstance(before,dict) and set(before)=={"commit","tree"} and before==grant["main_before"]
         and all(isinstance(v,str) and re.fullmatch("[0-9a-f]{40}",v) and v!="0"*40
                 for v in before.values()),"EXACT_MAIN_BEFORE")
    head=env.get("GITHUB_SHA","")
    need(re.fullmatch("[0-9a-f]{40}",head) is not None and head not in (before["commit"],"0"*40),"EVENT_HEAD")
    fixed={"GITHUB_REPOSITORY":POLICY["repository"],"GITHUB_REPOSITORY_ID":str(POLICY["repository_id"]),
           "GITHUB_ACTOR_ID":str(POLICY["actor_id"]),"GITHUB_RUN_ATTEMPT":"1",
           "GITHUB_REF":"refs/heads/main","GITHUB_EVENT_NAME":"push",
           "GITHUB_WORKFLOW_SHA":head,
           "GITHUB_WORKFLOW_REF":POLICY["repository"]+"/"+POLICY["workflow_path"]+"@refs/heads/main"}
    need(all(env.get(k)==v for k,v in fixed.items()),"HOSTED_EVENT_ENVIRONMENT")
    run=env.get("GITHUB_RUN_ID","")
    need(run.isdigit() and int(run)>0 and int(run)!=POLICY["runtime_artifact"]["run_id"],"CURRENT_HOSTED_RUN")
    need(event.get("before")==before["commit"] and event.get("after")==head
         and event.get("created") is False and event.get("deleted") is False and event.get("forced") is False
         and event.get("ref")=="refs/heads/main"
         and event.get("repository",{}).get("id")==POLICY["repository_id"]
         and event.get("repository",{}).get("full_name")==POLICY["repository"]
         and event.get("sender",{}).get("id")==POLICY["actor_id"],"EXACT_MAIN_PUSH")
    return {"kind":"github-actions-hosted","repository":POLICY["repository"],"head":head,
            "run_id":int(run),"attempt":1,"workflow_path":POLICY["workflow_path"],
            "main_before":before,"grant":selection["grant"],"source_review":selection["source_review"],
            "ownership_at_issue":ownership,"local_executor945_authority":None}

def verify_prior_cases(raw):
    value=parsed(raw);records={r["path"]:r for r in value["records"]}
    for row in records.values():
        need(pin(row["complete_utf8"].encode("utf-8"))==row["identity"],"PRIOR_CASE_RECORD_HASH")
    receipt=parsed(records["phases/owned-fixtures.result.json"]["complete_utf8"].encode())
    report=parsed(records["phases/owned-fixtures.stdout"]["complete_utf8"].encode())
    whole=parsed(records["result.json"]["complete_utf8"].encode())
    need(receipt["status"]=="PASS" and receipt["exit_code"]==0 and receipt["stream_complete"] is True
         and receipt["cleanup"]["complete"] is True,"PRIOR_CASE_TRUE_OUTCOME")
    for name in ("stdout","stderr"):
        need(receipt["streams"][name]["identity"]==records["phases/owned-fixtures."+name]["identity"],
             "PRIOR_CASE_STREAM_JOIN")
    need(report["tests"]==16 and report["failures"]==report["errors"]==report["skips"]==0
         and report["native_execution"] is False and report["driver_sha256"]==DRIVER["sha256"],"PRIOR_CASE_SCOPE")
    expected={"outercatalog_driver.py":DRIVER,"plan.json":POLICY["local_plan"],
              "05ce-source.json":POLICY["handoff"],"test_outercatalog_driver.py":POLICY["prior_fixture_source"]}
    need(whole["fixture_inputs_after"]==expected and all(whole["inputs_before"][k]==v for k,v in expected.items()),
         "PRIOR_CASE_LITERAL_INPUTS")
    return {"evidence":POLICY["prior_fixture_evidence"],"tests":16,"status":"PASS_UNCHANGED_LIBRARY_ONLY",
            "complete_artifact_all_member_hashes":value["outcomes"]["all_member_hashes_pending"] is False,
            "native_acceptance":None}

def library_inventory(restorer, acquisition, deadline):
    manifest=D.parsed(D.read_path(restorer.OUT/"runtime-originals/runtime_manifest.json",16777216,True))
    compiler=(restorer.ROOT/manifest["lean_path"]).resolve(strict=True)
    checker=(restorer.ROOT/manifest["checker_path"]).resolve(strict=True)
    lib=compiler.parent.parent/"lib"/"lean"
    need(not lib.is_symlink() and not (lib/"P196").exists(),"RUNTIME_LIBRARY_SCOPE")
    names=D.tree_files(lib,D.LIMITS["runtime_files"])
    rows=[];total=0
    for name in names:
        need(time.monotonic()<deadline,"PREPARATION_DEADLINE")
        identity=D.file_pin(lib/name,D.LIMITS["runtime_file_bytes"],True)
        total+=identity["bytes"];need(total<=D.LIMITS["runtime_total_bytes"],"RUNTIME_LIBRARY_BYTES")
        rows.append({"relative":name,"identity":identity})
    shared_paths=set()
    for name in names:
        if ".so" in Path(name).name:
            shared_paths.add(str((lib/name).resolve(strict=True)))
    host_names=("ld-linux-x86-64.so.2","libc.so.6","libm.so.6","libdl.so.2","libpthread.so.0",
                "librt.so.1","libgcc_s.so.1","libstdc++.so.6","libgmp.so.10","libz.so.1","libffi.so.8")
    for name in host_names:
        path=Path("/lib/x86_64-linux-gnu")/name
        if path.exists():shared_paths.add(str(path.resolve(strict=True)))
    loader=Path("/lib64/ld-linux-x86-64.so.2")
    if loader.exists():shared_paths.add(str(loader.resolve(strict=True)))
    need(0<len(shared_paths)<=128,"CURRENT_SHARED_SCOPE")
    shared=[]
    for path in sorted(shared_paths):
        need(time.monotonic()<deadline,"PREPARATION_DEADLINE")
        shared.append({"path":path,"identity":D.file_pin(path,D.LIMITS["runtime_file_bytes"])})
    need(any("libleanshared" in Path(x["path"]).name for x in shared),"LEAN_SHARED_LIBRARY_REQUIRED")
    return {"schema":D.SCHEMA+".runtime","version":"Lean4.19.0",
            "compiler":{"path":str(compiler),"identity":D.file_pin(compiler,D.LIMITS["runtime_file_bytes"],True)},
            "checker":{"path":str(checker),"identity":D.file_pin(checker,D.LIMITS["runtime_file_bytes"],True)},
            "library_root":str(lib),"library_files":rows,"shared_libraries":shared,
            "historical_shared_library_equality":None,
            "provenance":{"kind":"FRESH_HOSTED_INVENTORY_AUTHENTICATED_TOOLS_ONLY_ZIP",
                "runtime_zip":acquisition["archive_identity"],"artifact":POLICY["runtime_artifact"],
                "export_receipt":D.file_pin(restorer.OUT/"runtime-originals/export_receipt.json",1048576,True),
                "manifest":D.file_pin(restorer.OUT/"runtime-originals/runtime_manifest.json",16777216,True),
                "host_library_policy":"Current finite candidate inventory; actual executable mappings must all be observed within this inventory; no substitution or historical equality",
                "host_library_names":list(host_names),"historical_equality":None}}

def deadline_alarm(_s,_f):
    raise Refusal("HOSTED_AGGREGATE_DEADLINE")

def fetch_alarm(_s,_f):
    raise Refusal("RUNTIME_FETCH_DEADLINE")

def run_fetch(fetch, aggregate_deadline):
    old_handler=signal.getsignal(signal.SIGALRM)
    old_timer=signal.getitimer(signal.ITIMER_REAL)
    old_deadline=time.monotonic()+old_timer[0] if old_timer[0] else None
    phase_deadline=min(fetch.deadline,aggregate_deadline)
    need(phase_deadline>time.monotonic(),"RUNTIME_FETCH_DEADLINE")
    signal.signal(signal.SIGALRM,fetch_alarm)
    signal.setitimer(signal.ITIMER_REAL,max(0.001,phase_deadline-time.monotonic()))
    try:return fetch.execute()
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,old_handler)
        if old_deadline is not None:
            signal.setitimer(signal.ITIMER_REAL,max(0.001,old_deadline-time.monotonic()))

def check_fixture_receipt(raw, expected_test):
    r=D.parsed(raw)
    need(r["schema"]==SCHEMA+".owned-tests" and r["status"]=="PASS" and r["tests"]==19
         and r["failures"]==r["errors"]==r["skips"]==0 and r["native_execution"] is False
         and r["adapter_tests"]==expected_test,"CURRENT_HOSTED_CASES")
    return r

def execute(bundle):
    global D
    need(sys.platform.startswith("linux") and platform.machine()=="x86_64","HOST_PLATFORM")
    os.umask(0o077)
    bundle=Path(bundle).resolve(strict=True)
    D=load_module(bundle/"outercatalog_driver.py",DRIVER,"reviewed_outercatalog_library")
    D.canonical_dir(str(bundle),True)
    selected_raw=read(bundle/"selection.json",131072)
    need(pin(selected_raw)["sha256"]==os.environ.get("P196_SELECTION_SHA256"),"CURRENT_SELECTION_PIN")
    selected=parsed(selected_raw);inputs_raw=read(bundle/"inputs.json",131072)
    need(pin(inputs_raw)==selected["input"],"CURRENT_INPUT_PIN")
    inputs=parsed(inputs_raw)
    needed=set(inputs["files"])|{"root-source-approval.json","execution-grant.json","ownership-at-issue.json"}
    need(all(re.fullmatch("[a-zA-Z0-9][a-zA-Z0-9_.-]*",n) for n in needed),"INPUT_FILENAMES")
    for name,expected in inputs["files"].items():need(pin(read(bundle/name,2097152))==expected,"INPUT_WHOLE_PIN")
    policy=parsed(read(bundle/"policy.json",131072))
    approval_raw=read(bundle/"root-source-approval.json",1048576)
    grant_raw=read(bundle/"execution-grant.json",131072)
    ownership_raw=read(bundle/"ownership-at-issue.json",1048576)
    need(pin(approval_raw)==selected["source_review"] and pin(grant_raw)==selected["grant"]
         and pin(ownership_raw)==selected["ownership"],"CURRENT_CONTROL_IDENTITIES")
    approval,grant=parsed(approval_raw),parsed(grant_raw)
    event=parsed(read(os.environ["GITHUB_EVENT_PATH"],8388608))
    context=validate_controls(policy,inputs,selected,approval,grant,event,dict(os.environ),time.time())
    plan_raw=read(bundle/"plan.json",2097152);handoff_raw=read(bundle/"05ce-source.json",2097152)
    plan,handoff=parsed(plan_raw),parsed(handoff_raw)
    rows=D.validate_plan(plan,handoff)
    prior=verify_prior_cases(read(bundle/"prior-fixture-evidence.json",2097152))
    temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    work=temp/"p196-hosted-outercatalog-output";download=temp/"p196-hosted-outercatalog-download"
    runtime_base=temp/"p196-hosted-outercatalog-runtime"
    need(all(not p.exists() and not p.is_symlink() for p in (work,download,runtime_base)),"HOSTED_FRESH_DIRECTORIES")
    D.mkdir(work)
    for name in ("sources","objects","stages","audit","home","tmp","controls","runtime-evidence","owned-tests"):
        D.mkdir(work/name)
    D.mkdir(download)
    start=time.monotonic();deadline=min(start+policy["limits"]["aggregate_wall_seconds"],
        start+utc(grant["expires_at"])-time.time()-policy["limits"]["finalization_seconds"])
    need(deadline>start,"HOSTED_REMAINING_WINDOW")
    cpu=min(os.sched_getaffinity(0))
    for which,cap in ((resource.RLIMIT_AS,8589934592),
                     (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_CORE,0),
                     (resource.RLIMIT_FSIZE,8589934592)):
        resource.setrlimit(which,(cap,cap));need(resource.getrlimit(which)==(cap,cap),"HOSTED_PARENT_LIMIT")
    state={"schema":SCHEMA+".result","status":"PREPARING","started_at":D.stamp(),"context":context,
        "plan":pin(plan_raw),"handoff":POLICY["handoff"],"driver":DRIVER,"prior_owned_cases":prior,
        "effective_aggregate_wall_seconds":18480,"retained_local_plan_ceiling_seconds":62055,
        "local_execution_decision":None,"native_acceptance":None,"root_acceptance":None,
        "historical_object_credit":False,"source_edits":False,
        "modules":[{"module":m,"compile":"NOT_ATTEMPTED","replay":"NOT_ATTEMPTED","object":None}
                   for m in plan["topological_order"]],
        "phases":[],"attempts":[],"official_replay_coverage":[],"target_audit":None,
        "total_log_bytes":0,"runtime_before":None,"runtime_after":None,
        "hosted_owned_cases":None,"runtime_acquisition":None,
        "host_observations":{"cpu":cpu,"available_affinity":sorted(os.sched_getaffinity(0)),
            "platform":platform.platform(),"python":sys.version,"pid":os.getpid(),"uid":os.getuid(),
            "peak_thread_observation":None,"shared_library_historical_equality":None},
        "mechanism_schema_qualification":"Literal local-library phase/runtime schema names identify reused code only; executor is this hosted context, never agent945"}
    for name,raw in (("plan.json",plan_raw),("source-handoff.json",handoff_raw),
                     ("execution-grant.json",grant_raw),("root-source-approval.json",approval_raw),
                     ("ownership-at-issue.json",ownership_raw),("selection.json",selected_raw),("inputs.json",inputs_raw)):
        D.write_new(work/"controls"/name,raw)
    claim={"schema":SCHEMA+".claim","disposition":"CONSUMED_FOR_ONE_FRESH_HOSTED_ATTEMPT",
           "context":context,"grant":pin(grant_raw),"at":D.stamp(),"nonce":grant["nonce"]}
    D.write_new(work/"controls"/"hosted-claim.json",D.encoded(claim));state["claim"]=claim
    for sig in (signal.SIGALRM,signal.SIGTERM,signal.SIGINT,signal.SIGHUP):signal.signal(sig,deadline_alarm)
    signal.setitimer(signal.ITIMER_REAL,max(0.001,deadline-time.monotonic()))
    failure=None;fetch=None
    try:
        D.enable_subreaper()
        test_env={"PATH":"/usr/bin:/bin","HOME":str(work/"home"),"TMPDIR":str(work/"tmp"),
                  "LANG":"C.UTF-8","LC_ALL":"C.UTF-8"}
        fixture_limits=dict(D.LIMITS)
        fixture_limits.update(wall_seconds=120,stream_bytes_combined=1048576,object_bytes=4194304)
        test_report=work/"owned-tests"/"report.json"
        phase=D.run_process("hosted-owned-tests",["/usr/bin/python3","-I","-B",
            str(bundle/"test_hosted_outercatalog.py"),"--bundle",str(bundle),"--out",str(test_report)],
            bundle,test_env,work/"owned-tests",fixture_limits,cpu,deadline,approved_paths=None)
        state["hosted_owned_case_phase"]=phase
        need(phase["status"]=="PASS" and phase["exit_code"]==0 and phase["stream_complete"]
             and phase["cleanup"]["complete"],"HOSTED_OWNED_CASE_PHASE")
        state["hosted_owned_cases"]=check_fixture_receipt(D.read_path(test_report,65536,True),
            inputs["files"]["test_hosted_outercatalog.py"])
        token=os.environ.pop("P196_RUNTIME_TOKEN")
        runtime_fetch=load_module(bundle/"fetch_runtime.py",inputs["files"]["fetch_runtime.py"],"hosted_runtime_fetch")
        fetch=runtime_fetch.RuntimeFetch(token,context,D,download,work/"runtime-evidence",deadline)
        token=""
        archive=run_fetch(fetch,deadline);state["runtime_acquisition"]=fetch.receipt()
        need(state["runtime_acquisition"]["complete"],"RUNTIME_ZIP_REQUIRED")
        os.environ["P196_RUNTIME_ZIP"]=str(archive)
        os.environ["P196_RUNTIME_DOWNLOAD"]=str(download/"members")
        prep_deadline=min(deadline,time.monotonic()+policy["limits"]["preparation_seconds"])
        signal.setitimer(signal.ITIMER_REAL,max(0.001,prep_deadline-time.monotonic()))
        restorer=load_module(bundle/"restore_runtime.py",inputs["files"]["restore_runtime.py"],"hosted_runtime_restore")
        restorer.main()
        restored=D.parsed(D.read_path(restorer.OUT/"runtime.json",1048576,True))
        need(restored["status"]=="PASSED" and restored["whole_zip_authenticated"] is True
             and restored["compiler_version_probe"] is None,"RUNTIME_RESTORATION")
        for name in ("runtime.json","runtime-originals/export_receipt.json","runtime-originals/runtime_manifest.json"):
            raw=D.read_path(restorer.OUT/name,16777216,True)
            D.write_new(work/"runtime-evidence"/Path(name).name,raw)
        runtime=library_inventory(restorer,fetch.receipt(),prep_deadline)
        runtime_raw=D.encoded(runtime);D.write_new(work/"controls"/"runtime.json",runtime_raw)
        state["runtime_manifest"]=pin(runtime_raw)
        state["runtime_before"]=D.runtime_snapshot(runtime,plan["limits"],prep_deadline)
        for module in plan["topological_order"]:
            row=rows[module];path=work/"sources"/row["path"][5:]
            path.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
            D.write_new(path,row["complete_utf8"].encode("utf-8"))
        need(time.monotonic()<prep_deadline,"PREPARATION_DEADLINE")
        signal.setitimer(signal.ITIMER_REAL,max(0.001,deadline-time.monotonic()))
        need(D.tree_files(work/"objects",25)==[],"FRESH_OBJECT_TREE")
        state["status"]="RUNNING";D.checkpoint(work/"CHECKPOINT.json",state)
        D.execute_work(plan,handoff,runtime,{"cpu":cpu},work,state,deadline)
        state["runtime_after"]=D.runtime_snapshot(runtime,plan["limits"],deadline)
        need(state["runtime_after"]==state["runtime_before"],"RUNTIME_CHANGED")
        need(time.monotonic()<=deadline and len(state["phases"])==51
             and len(state["official_replay_coverage"])==25 and state["target_audit"] is not None,"COMPLETE_HOSTED_SCOPE")
        state["inputs_after"]={name:D.file_pin(bundle/name,2097152,True) for name in inputs["files"]}
        need(state["inputs_after"]==inputs["files"],"INPUTS_CHANGED_DURING_NATIVE")
        state["status"]="PASS_HOSTED_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS"
    except BaseException as exc:
        failure=fail_code(exc);state["status"]="FAILED_NO_ACCEPTANCE";state["failure"]=failure
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,deadline_alarm)
        signal.setitimer(signal.ITIMER_REAL,policy["limits"]["finalization_seconds"])
        if fetch is not None:state["runtime_acquisition"]=fetch.receipt();fetch.token=""
        if D.ACTIVE is not None:
            proc,tracking,seconds=D.ACTIVE
            state["outer_cleanup"]=tracking.cleanup(proc,seconds,kill=True)
            D.ACTIVE=None
            if not state["outer_cleanup"]["complete"]:state["status"]="FAILED_NO_ACCEPTANCE"
        os.environ.pop("P196_RUNTIME_TOKEN",None)
        for row in state["modules"]:
            for key in ("compile","replay"):
                if row[key]=="STARTED":row[key]="FAILED_OR_INTERRUPTED_SEE_TRUE_PHASE"
        state["finished_at"]=D.stamp();state["elapsed_seconds"]=time.monotonic()-start
        state["known_native_processes_started"]=sum(a["native_process_started"] is True for a in state["attempts"])
        state["attempts_with_unknown_spawn_outcome"]=sum(a["native_process_started"] is None for a in state["attempts"])
        state["native_processes_started"]=(None if state["attempts_with_unknown_spawn_outcome"]
                                           else state["known_native_processes_started"])
        try:
            state["source_after"]=D.source_snapshot(work,rows)
            state["objects_after"]=[{"relative":n,"identity":D.file_pin(work/"objects"/n,67108864,True)}
                                    for n in D.tree_files(work/"objects",26)]
        except BaseException as exc:
            state["post_failure_inventory_error"]=fail_code(exc)
            state["status"]="FAILED_NO_ACCEPTANCE"
        D.checkpoint(work/"CHECKPOINT.json",state)
        result_raw=D.encoded(state);D.write_new(work/"RESULT.json",result_raw)
        print(D.encoded({"status":state["status"],"result":pin(result_raw),
              "proof_processes_started":state["native_processes_started"],
              "replay_count":len(state["official_replay_coverage"]),"native_acceptance":None}).decode(),end="",flush=True)
        signal.setitimer(signal.ITIMER_REAL,0)
    return 0 if state["status"]=="PASS_HOSTED_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS" else 1

def seal(bundle):
    global D
    bundle=Path(bundle).resolve(strict=True)
    D=load_module(bundle/"outercatalog_driver.py",DRIVER,"reviewed_outercatalog_seal_library")
    work=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)/"p196-hosted-outercatalog-output"
    D.canonical_dir(str(work),True)
    for which,cap in ((resource.RLIMIT_CPU,180),(resource.RLIMIT_AS,1073741824),
                     (resource.RLIMIT_FSIZE,67108864),(resource.RLIMIT_CORE,0)):
        resource.setrlimit(which,(cap,cap))
    signal.signal(signal.SIGALRM,deadline_alarm);signal.setitimer(signal.ITIMER_REAL,180)
    rows=[];total=0
    for name in D.tree_files(work,POLICY["limits"]["output_files"]):
        need(name not in ("OUTPUT-INVENTORY.json",),"INVENTORY_PREEXISTS")
        value=D.file_pin(work/name,67108864,True);total+=value["bytes"]
        need(total<=POLICY["limits"]["output_bytes"],"COMPLETE_OUTPUT_FIT")
        rows.append({"path":name,"identity":value})
    result_path=work/"RESULT.json"
    terminal=D.parsed(D.read_path(result_path,16777216,True)) if result_path.exists() else None
    status=terminal.get("status") if terminal else "NO_TERMINAL_RESULT"
    by_name={row["path"]:row["identity"] for row in rows};stream_joins=[]
    for phase in ([] if terminal is None else terminal.get("phases",[])):
        for stream in phase.get("streams",{}).values():
            path=Path(stream["path"]);relative=str(path.relative_to(work))
            need(relative in by_name and by_name[relative]==stream["identity"],"OUTPUT_STREAM_IDENTITY")
            stream_joins.append({"path":relative,"identity":stream["identity"]})
    manifest={"schema":SCHEMA+".output-inventory","complete_file_inventory":True,"result_status":status,
              "files":rows,"total_bytes":total,"authenticated_recorded_streams":stream_joins,
              "missing_receipts_do_not_imply_success":True,"native_acceptance":None}
    raw=D.encoded(manifest);need(len(raw)<=POLICY["limits"]["output_manifest_bytes"],"OUTPUT_MANIFEST_FIT")
    D.write_new(work/"OUTPUT-INVENTORY.json",raw)
    print("P196_HOSTED_OUTERCATALOG_INVENTORY "+raw.decode("ascii"),end="",flush=True)
    signal.setitimer(signal.ITIMER_REAL,0)
    return 0

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",required=True);parser.add_argument("--seal",action="store_true")
    args=parser.parse_args()
    try:return seal(args.bundle) if args.seal else execute(args.bundle)
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL,0)
        if D is not None and D.ACTIVE is not None:
            proc,tracking,seconds=D.ACTIVE
            tracking.cleanup(proc,seconds,kill=True)
            D.ACTIVE=None
        print(json.dumps({"status":"FAILED_NO_ACCEPTANCE","failure":fail_code(exc),
                          "native_acceptance":None},sort_keys=True),flush=True)
        return 1
    finally:signal.setitimer(signal.ITIMER_REAL,0)
if __name__=="__main__":sys.exit(main())
