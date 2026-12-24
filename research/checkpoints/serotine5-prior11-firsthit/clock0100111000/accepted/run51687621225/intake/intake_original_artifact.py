#!/usr/bin/env python3
"""One original clock0100111000 artifact intake; no proof commands or gate imports."""
from pathlib import Path,PurePosixPath
import argparse,hashlib,json,re,shutil,stat,zipfile
ROOT=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--metadata",type=Path,required=True)
parser.add_argument("--zip",type=Path,required=True)
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
META_RAW=args.metadata.read_bytes();META=json.loads(META_RAW)
ZIP=args.zip.absolute();OUT=args.output.absolute()
assert not OUT.exists() and not OUT.is_symlink(),"Intake already exists; do not repeat"
assert not any(p.is_symlink() for p in OUT.parents),"Symlink output ancestor"
assert ZIP.is_file() and not ZIP.is_symlink(),"Original ZIP must be a regular file"
OUT.mkdir(parents=True)
(OUT/"binding.original.json").write_bytes(META_RAW)
EXPECTED=json.loads(r'''{"expected_inputs_sha256":"794683ca1ad1787e5d0694f2e65f8577784f7f6121cc173b78207532ec0f1210","expected_controller_sha256":"14ec74ea3a8afb72315289264524de1124498ef07a738aa36cba7a238322ac29","expected_runtime_script_sha256":"e138d7590a19995b5b93a4ada42a27082888e7138de51f2e011c598e63f70013","expected_workflow_sha256":"8c42185c86b64b0d90906642223c086829f15212cb935919732053953c756079","expected_imports":{"P196.Foundations.LychrelDigitSums":{"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object_sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","trace_sha256":"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}},"candidates":[{"audit":{"bytes":4985,"path":"audits/Clock0100111000Control.lean","sha256":"0d269683bddda9dc740fc6ba5c69994c0b7930bea479a95a804b5018ede65ae4"},"bytes":9220,"endpoints":["P196.Actual196NongrowthAdjacency.Clock0100111000Control.ordinary_control","P196.Actual196NongrowthAdjacency.Clock0100111000Control.row_one_third_coefficient_eq_fourteen"],"module":"P196.Actual196NongrowthAdjacency.Clock0100111000Control","sha256":"7bab7f1ffb52281c693267d21ab3cd60f671c8361846209b240f3a7481fadeda","source":"research/checkpoints/serotine5-clock0100111000/source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000Control.lean.txt"}],"expected_control_files":{"lean_source.py":{"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"},"runtime_setup.sh":{"bytes":5230,"sha256":"e138d7590a19995b5b93a4ada42a27082888e7138de51f2e011c598e63f70013"},"strict_gate.py":{"bytes":21806,"sha256":"14ec74ea3a8afb72315289264524de1124498ef07a738aa36cba7a238322ac29"}},"expected_accepted_manifest":{"bytes":2719,"sha256":"fec581c662362426f7e44aaa36f007e6a278ddd990b1fd9bb2005a581412c11b"}}''')
EXPECTED_WORKFLOW=json.loads(r'''{"path":".github/workflows/research-serotine5-rank-certificate.yml","sha256":"8c42185c86b64b0d90906642223c086829f15212cb935919732053953c756079","git_blob":"bf90c8d6faeb8a5e02e0e70bb7762b498fdf16da","bytes":7109}''')
MAX_ZIP=512*1024**2
MAX_EXTRACTED=512*1024**2
MAX_MEMBERS=4096
MAX_MEMBER=128*1024**2
class IncompleteGate(Exception):pass
receipt={"schema":1,"status":"RUNNING","compiler_invocations":0,"checker_invocations":0,
         "gate_invocations":0,"accepted_targets":{},"native_acceptance":False,"errors":[],
         "reader_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"binding_sha256":hashlib.sha256(META_RAW).hexdigest()}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def save(path,data):path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
def check(ok,message):
    if not ok:raise ValueError(message)
def js(name):return json.loads((OUT/"original"/name).read_text())
def raw(name):return (OUT/"original"/name).read_bytes()
def validate_metadata():
    check(META["schema"]=="p196-clock0100111000-original-artifact-binding-v1" and META["status"]=="ACTUAL_TERMINAL_RUN_BOUND","Actual metadata is pending")
    for key,value in EXPECTED.items():check(META[key]==value,"Frozen scope/control binding: "+key)
    source=META["source_commit"];run_id=META["workflow_run"];attempt=META["workflow_attempt"];job_id=META["workflow_job"]
    check(isinstance(source,str) and re.fullmatch(r"[0-9a-f]{40}",source) is not None,"Actual source commit")
    check(all(type(x) is int and x>0 for x in (run_id,attempt,job_id)) and attempt==1,"Actual run/job/attempt")
    check(META["workflow_binding"]=={**EXPECTED_WORKFLOW,"source_commit":source},"Actual source/workflow byte binding")
    run=META["run_metadata"];job=META["job_metadata"];artifact=META["artifact"]
    check(run["id"]==run_id and run["head_sha"]==source and run["run_attempt"]==attempt and
          run["head_branch"]=="research/serotine5-rank-certificate" and run["path"]==EXPECTED_WORKFLOW["path"],"Provider run identity")
    check(run["status"]==job["status"]=="completed","Provider run/job must be terminal")
    check(job["id"]==job_id and job["run_id"]==run_id and job["run_attempt"]==attempt and job["head_sha"]==source,"Provider job identity")
    check(artifact["workflow_run"]["id"]==run_id and artifact["workflow_run"]["head_sha"]==source,"Provider artifact identity")
    check(artifact["name"]=="serotine5-clock0100111000-"+str(run_id)+"-"+str(attempt),"Exact artifact name/attempt")
    check(type(artifact["id"]) is int and artifact["id"]>0 and type(artifact["size_in_bytes"]) is int and 0<artifact["size_in_bytes"]<=MAX_ZIP,"Provider artifact ID/size")
    check(isinstance(artifact["digest"],str) and re.fullmatch(r"sha256:[0-9a-f]{64}",artifact["digest"]) is not None,"Provider digest")

def require_provider_success():
    if META["run_metadata"]["conclusion"]!="success" or META["job_metadata"]["conclusion"]!="success":
        raise IncompleteGate("Original workflow/job did not complete successfully")
    expected_steps=("Bind the finite source packet","Bind the accepted Foundation import without proof execution",
        "Build and bind the official pinned runtime","Run exactly three new native stages",
        "Preserve actual controls receipts logs and object bytes","Upload original evidence on every outcome")
    steps=META["job_metadata"]["steps"]
    for name in expected_steps:
        found=[step for step in steps if step["name"]==name]
        if not (len(found)==1 and found[0]["status"]=="completed" and found[0]["conclusion"]=="success"):
            raise IncompleteGate("Original stage did not pass: "+name)

try:
    validate_metadata()
    artifact=META["artifact"]
    check(artifact["workflow_run"]["head_sha"]==META["source_commit"],"Artifact source commit")
    check(artifact["workflow_run"]["id"]==META["workflow_run"],"Artifact run")
    check(ZIP.stat().st_size==artifact["size_in_bytes"],"Bounded original ZIP size")
    data=ZIP.read_bytes()
    check(len(data)==artifact["size_in_bytes"],"Original ZIP size")
    check("sha256:"+digest(data)==artifact["digest"],"Original ZIP digest")
    (OUT/"original.zip").write_bytes(data)
    receipt.update(archive_sha256=digest(data),archive_bytes=len(data),artifact_id=artifact["id"],
                   source_commit=META["source_commit"],workflow_run=META["workflow_run"],workflow_job=META["workflow_job"],workflow_attempt=META["workflow_attempt"])
    extracted=OUT/"original";extracted.mkdir()
    members={}
    with zipfile.ZipFile(ZIP) as archive:
        infos=archive.infolist()
        check(len(infos)<=MAX_MEMBERS and sum(x.file_size for x in infos)<=MAX_EXTRACTED,"Bounded ZIP expansion")
        check(sum(x.file_size for x in infos)<shutil.disk_usage(OUT).free,"Extraction space")
        names=set()
        for item in infos:
            name=item.filename;p=PurePosixPath(name);canonical=p.as_posix()
            check(not p.is_absolute() and ".." not in p.parts and "\\" not in name,"Unsafe ZIP path")
            check(name.rstrip("/")==canonical and canonical not in names,"Aliased ZIP path")
            names.add(canonical)
            mode=stat.S_IFMT(item.external_attr>>16)
            check(mode in (0,stat.S_IFREG,stat.S_IFDIR) and not item.flag_bits&1,"Special ZIP entry")
            check(0<=item.file_size<=MAX_MEMBER,"Bounded ZIP member")
            if item.is_dir():continue
            check(mode!=stat.S_IFDIR,"ZIP member type mismatch")
            body=archive.read(item);check(len(body)==item.file_size,"ZIP member byte count");dest=extracted.joinpath(*p.parts)
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open("xb") as stream:stream.write(body)
            members[name]={"bytes":len(body),"sha256":digest(body)}
    save(OUT/"observed_members.json",members)
    index=js("artifact_files.json")["files"]
    check(set(index)==set(members)-{"artifact_files.json"},"Artifact index member set")
    check(all(index[n]==members[n] for n in index),"Original member hash")
    receipt["original_member_count"]=len(members)
    for name in ("artifact_provenance.json","preflight/result.json","proof/result.json"):
        if name in members:receipt.setdefault("observed_original_documents",{})[name]=js(name)
    if "proof/result.json" in members:
        observed=js("proof/result.json")
        receipt["observed_original_status"]=observed.get("status")
        receipt["observed_original_records"]=observed.get("records",[])
        receipt["observed_reported_accepted_targets"]=observed.get("accepted_targets",{})
        receipt["observed_original_errors"]=observed.get("errors",[])
    require_provider_success()
    provenance=js("artifact_provenance.json")
    check(provenance["source_commit"]==META["source_commit"],"Original source provenance")
    check(str(provenance["workflow_run"])==str(META["workflow_run"]),"Original run provenance")
    check(str(provenance["workflow_attempt"])==str(META["workflow_attempt"]),"Original attempt")
    check(provenance["snapshot_is_acceptance"] is False,"Snapshot verdict separation")
    check(provenance["expected_inputs_sha256"]==META["expected_inputs_sha256"],"Provenance inputs")
    inputs=js("proof/controls/inputs.json")
    check(digest(raw("proof/controls/inputs.json"))==META["expected_inputs_sha256"],"Input pin")
    check(inputs["schema"]=="r93-archival-inputs-v1" and inputs["control_files"]==EXPECTED["expected_control_files"],"Exact control set")
    for name,pin in inputs["control_files"].items():
        check(members["checkout-controls/"+name]==pin,"Original control bytes: "+name)
    check(members["checkout-controls/strict_gate.py"]["sha256"]==META["expected_controller_sha256"],"Controller identity")
    check(members["checkout-controls/runtime_setup.sh"]["sha256"]==META["expected_runtime_script_sha256"],"Runtime source identity")
    check(raw("checkout-controls/inputs.json")==raw("proof/controls/inputs.json")==raw("preflight/controls/inputs.json"),"Copied input identity")
    check(members["checkout-controls/accepted_inputs.json"]==EXPECTED["expected_accepted_manifest"],"Exact accepted manifest")
    check(raw("checkout-controls/accepted_inputs.json")==raw("proof/controls/accepted_inputs.json")==raw("preflight/controls/accepted_inputs.json"),"Accepted manifest copies")
    for phase in ("preflight","proof"):
        for name in ("strict_gate.py","lean_source.py"):
            check(raw(phase+"/controls/"+name)==raw("checkout-controls/"+name),"Executed control copy")
    result=js("proof/result.json");preflight=js("preflight/result.json")
    status="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
    check(result["status"]==status and result["errors"]==[],"Actual original gate result")
    check(result["source_commit"]==META["source_commit"],"Actual result source")
    check(result["inputs_sha256"]==META["expected_inputs_sha256"],"Actual result input")
    check(result["controller_sha256"]==META["expected_controller_sha256"],"Actual result controller")
    check(result["control_files"]==inputs["control_files"],"Actual control binding")
    check(result["native_proof_invocations"]==3 and len(result["records"])==3,"Actual native scope")
    check(result["expected_endpoint_count"]==2,"Actual endpoint scope")
    check(preflight["status"]=="PREFLIGHT_INPUTS_BOUND" and preflight["records"]==[] and
          preflight["native_proof_invocations"]==0,"Original copy-only preflight")
    original_receipt="fe957dc781a172e73ced728f21e2f10a62d5a337"
    original_bound=[]
    for name in members:
        if name.startswith("proof/evidence/"):
            body=raw(name)
            if hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()==original_receipt:
                original_bound.append(name)
    check(len(original_bound)==1,"Exact original accepted receipt bytes")
    canonical=js(original_bound[0])
    check(digest(raw(original_bound[0]))=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d","Original canonical report SHA")
    check(canonical["status"]=="passed" and canonical["errors"]==[] and
          canonical["source_commit"]=="92af573a93dc23479019fd189ca711318fb086a1" and
          canonical["toolchain"]=="leanprover/lean4:v4.19.0","Original Foundation acceptance")
    check(all(canonical["phases"][phase]["status"]=="passed" for phase in ("rules","build","kernel_replay","axioms")) and
          canonical["phases"]["kernel_replay"]["incomplete_count"]==0,"Original complete canonical gate")
    check(canonical["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9" and
          canonical["verification_support_sha256"]["lean_source.py"]=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","Original verifier binding")
    check(set(canonical["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"},"Original axiom policy")
    for phase,doc in (("preflight",preflight),("proof",result)):
        check(doc["source_commit"]==META["source_commit"],"Preflight source")
        check(doc["old_dependency_builds"]==doc["old_dependency_replays"]==0,"Accepted import rerun")
        check(doc["original_receipt_git_blob"]==original_receipt,"Original acceptance provenance")
        check(set(doc["imports"])==set(META["expected_imports"]),"Exact passive import set")
        for module,expected in META["expected_imports"].items():
            bound=doc["imports"][module]
            for key,value in expected.items():check(bound[key]==value,"Passive binding")
            stem=phase+"/work/"+module.replace(".","/")
            check(members[stem+".lean"]["sha256"]==expected["source_sha256"],"Passive source bytes")
            check(members[stem+".olean"]["sha256"]==expected["object_sha256"],"Passive object bytes")
            if bound["trace_sha256"] is not None:
                check(members[stem+".trace"]["sha256"]==bound["trace_sha256"],"Passive trace bytes")
                key=digest(b"leanprover/lean4:v4.19.0"+raw(stem+".olean")+raw(stem+".trace"))
                check(key==expected["accepted_key"]==canonical["phases"]["kernel_replay"]["accepted_module_keys"][module],"Copied original Foundation key")
                check(canonical["source_modules_sha256"][module]==expected["source_sha256"],"Original Foundation source")
            else:check(bound["accepted_key"] is None,"Unexpected synthetic accepted key")
    runtime=js("runtime/runtime-receipt.json")
    check(raw("runtime/runtime-receipt.json")==raw("proof/controls/runtime-receipt.json"),"Runtime receipt copy")
    check(digest(raw("runtime/runtime-receipt.json"))==result["runtime_receipt_sha256"],"Actual runtime pin")
    check(runtime["workflow_commit"]==META["source_commit"] and
          str(runtime["workflow_run_id"])==str(META["workflow_run"]),"Runtime source/run")
    check(runtime["lean_binary"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","Official compiler")
    check(runtime["checker_source_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f","Official checker source")
    check(runtime["install_provenance"]["archive_sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe","Official release")
    check(runtime["install_provenance"]["release_tag"]=="v4.19.0" and
          runtime["install_provenance"]["source_git_commit"]=="6caaee842e9495688c1567e78c0e68dbb96942aa" and
          runtime["install_provenance"]["archive_bytes"]==343842845 and
          runtime["install_provenance"]["actual_lean_version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)","Release identity")
    check(runtime["checker_build_log_sha256"]==members["runtime/checker-build.log"]["sha256"],"Checker build log")
    check(js("runtime/toolchain-download.json")["status"]=="PASS" and
          js("runtime/compiler-pin.json")["status"]=="PASS","Original runtime setup")
    checker=js("runtime/checker-provenance.json")
    check(checker["status"]=="BUILT_FROM_PINNED_OFFICIAL_SOURCE" and
          checker["checker_source_commit"]==runtime["checker_source_commit"] and
          checker["checker_binary_sha256"]==runtime["checker_binary"]["sha256"] and
          checker["checker_build_log_sha256"]==runtime["checker_build_log_sha256"],"Original checker provenance")
    receipt["workflow_binding"]=META["workflow_binding"]
    receipt["expected_workflow_sha256"]=META["expected_workflow_sha256"]
    allowed={"propext","Classical.choice","Quot.sound"}
    ax=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
    accepted={};all_endpoints=[]
    for i,candidate in enumerate(META["candidates"]):
        module=candidate["module"];stem=module.replace(".","/")
        source_path="proof/work/"+stem+".lean"
        object_path="proof/work/"+stem+".olean"
        audit_path="proof/"+candidate["audit"]["path"]
        check(members[source_path]=={"bytes":candidate["bytes"],"sha256":candidate["sha256"]},"Frozen candidate source")
        check(raw("preflight/work/"+stem+".lean")==raw(source_path),"Preflight candidate source")
        check(members[audit_path]=={"bytes":candidate["audit"]["bytes"],"sha256":candidate["audit"]["sha256"]},"Frozen literal audit")
        audit_text=raw(audit_path).decode()
        check(audit_text.count("#check (")==2,"Two literal type checks")
        check(re.findall(r"(?m)^#print axioms (\S+)\s*$",audit_text)==candidate["endpoints"],"Exact imported endpoint order")
        all_endpoints.extend(candidate["endpoints"])
        records=result["records"][3*i:3*i+3]
        check([r["stage"] for r in records]==["compile","replay","audit"],"Native stage order")
        object_pin=members[object_path]
        cwd=records[0]["cwd"]
        check(PurePosixPath(cwd).is_absolute() and PurePosixPath(cwd).as_posix()==cwd and
              cwd.endswith("/proof/work"),"Original bounded work directory")
        source_absolute=cwd+"/"+stem+".lean";object_absolute=cwd+"/"+stem+".olean"
        audit_absolute=PurePosixPath(cwd).parent.as_posix()+"/"+candidate["audit"]["path"]
        flags=["-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1"]
        commands={
            "compile":[runtime["lean_binary"]["path"]]+flags+["-o",object_absolute,source_absolute],
            "replay":[runtime["checker_binary"]["path"],"-v",module],
            "audit":[runtime["lean_binary"]["path"]]+flags+[audit_absolute]}
        logs={}
        for rec in records:
            stage=rec["stage"]
            check(rec["module"]==module and rec["status"]=="PASS" and rec["exit_code"]==0 and
                  rec["timed_out"] is False and rec["parent_reaped"] is True and
                  rec["process_group_gone"] is True,"Actual native stage outcome")
            check(rec["cwd"]==cwd and rec["LEAN_PATH"]==cwd and rec["LEAN_NUM_THREADS"]=="1","Original import environment")
            check(rec["memory_bytes"]==8*1024**3 and rec["cpu_seconds"]==1200 and rec["wall_seconds"]==1200 and
                  isinstance(rec["cpu_affinity"],list) and len(rec["cpu_affinity"])==1 and
                  type(rec["cpu_affinity"][0]) is int,"Original bounded native controls")
            check(rec["command"]==commands[stage],"Actual native command")
            check(rec["source_sha256"]==candidate["sha256"] and
                  rec["audit_source_sha256"]==candidate["audit"]["sha256"],"Stage source and type pins")
            check(rec["object_sha256"]==object_pin["sha256"] and rec["object_bytes"]==object_pin["bytes"],"Exact emitted object bytes")
            check(rec["input_object_sha256"]==(None if stage=="compile" else object_pin["sha256"]),"Same-object replay and audit")
            log_name=module.rsplit(".",1)[1]+"-"+stage+".log"
            check(rec["log"]==log_name,"Original log name")
            log_path="proof/"+log_name
            check(members[log_path]=={"bytes":rec["log_bytes"],"sha256":rec["log_sha256"]},"Actual native log bytes")
            logs[stage]={"path":log_path,**members[log_path]}
        replay_text=raw(logs["replay"]["path"]).decode()
        check(re.findall(r"(?m)^replaying\s+(\S+)\s*$",replay_text)==[module],"Official same-object replay marker")
        audit_log=raw(logs["audit"]["path"]).decode()
        axioms={}
        for ep,values in ax.findall(audit_log.replace("\n "," ")):
            check(ep not in axioms,"Repeated axiom endpoint")
            axioms[ep]=[v.strip() for v in values.split(",") if v.strip()]
        check(set(axioms)==set(candidate["endpoints"]),"Complete exact imported axiom audit")
        check(all(set(v)<=allowed for v in axioms.values()),"Unjustified axiom rejected")
        check(all(result["axioms"].get(ep)==values for ep,values in axioms.items()),"Master axiom evidence")
        expected_target={"source_sha256":candidate["sha256"],"object_sha256":object_pin["sha256"],
                         "object_bytes":object_pin["bytes"],"audit_source_sha256":candidate["audit"]["sha256"],
                         "axioms":axioms,"status":status}
        check(result["accepted_targets"][module]==expected_target,"Original accepted-target record")
        accepted[module]={**expected_target,"source_bytes":candidate["bytes"],
                          "source_member":source_path,"object_member":object_path,
                          "audit_member":audit_path,"audit_bytes":candidate["audit"]["bytes"],
                          "original_result_member":"proof/result.json","original_result_sha256":members["proof/result.json"]["sha256"],
                          "logs":logs,"original_records":records}
    check(set(result["accepted_targets"])==set(accepted) and set(result["axioms"])==set(all_endpoints),"Exact one-target two-endpoint scope")
    for phase,names in (("preflight",set(META["expected_imports"])),("proof",set(META["expected_imports"])|set(accepted))):
        expected={phase+"/work/"+n.replace(".","/")+".olean" for n in names}
        actual={n for n in members if n.startswith(phase+"/work/") and n.endswith(".olean")}
        check(actual==expected,"No unbound proof objects")
    for phase in ("preflight","proof"):
        expected_traces={phase+"/work/"+n.replace(".","/")+".trace" for n in META["expected_imports"]}
        actual_traces={n for n in members if n.startswith(phase+"/work/") and n.endswith(".trace")}
        check(actual_traces==expected_traces,"Only authentic Foundation traces are permitted")
        expected_sources={phase+"/work/"+n.replace(".","/")+".lean" for n in set(META["expected_imports"])|set(accepted)}
        actual_sources={n for n in members if n.startswith(phase+"/work/") and n.endswith(".lean")}
        check(actual_sources==expected_sources,"Exact bound source set")
    accepted_status="ORIGINAL_CLOCK0100111000_TWO_ENDPOINTS_ACCEPTED"
    save(OUT/"accepted_targets.json",{"schema":1,"status":accepted_status,"source_commit":META["source_commit"],
         "workflow_run":META["workflow_run"],"workflow_attempt":META["workflow_attempt"],"workflow_job":META["workflow_job"],
         "artifact_id":artifact["id"],"original_archive_sha256":digest(data),
         "original_result":members["proof/result.json"],"modules":accepted,"passive_imports":result["imports"]})
    receipt.update(status=accepted_status,native_acceptance=True,
                   source_commit=META["source_commit"],workflow_run=META["workflow_run"],workflow_job=META["workflow_job"],
                   workflow_attempt=META["workflow_attempt"],new_targets=1,new_endpoints=2,original_native_stages=3,
                   old_dependency_builds=0,old_dependency_replays=0,
                   original_result_member="proof/result.json",original_result_sha256=members["proof/result.json"]["sha256"],
                   accepted_targets=accepted,passive_imports=result["imports"],p196_status="UNDECIDED",
                   original_foundation_report_git_blob=original_receipt,passive_import_count=1)
except IncompleteGate as error:
    receipt.update(status="ORIGINAL_GATE_RETAINED_UNACCEPTED",native_acceptance=False,accepted_targets={})
    receipt["errors"].append({"type":type(error).__name__,"message":str(error)})
except BaseException as error:
    receipt.update(status="REJECTED",native_acceptance=False,accepted_targets={})
    receipt["errors"].append({"type":type(error).__name__,"message":str(error)})
finally:
    save(OUT/"intake_receipt.json",receipt)
print(json.dumps({"status":receipt["status"],"native_acceptance":receipt["native_acceptance"],
                  "accepted_modules":list(receipt["accepted_targets"]),"errors":receipt["errors"],
                  "receipt":str(OUT/"intake_receipt.json")}))
if not receipt["native_acceptance"]:raise SystemExit(1)
