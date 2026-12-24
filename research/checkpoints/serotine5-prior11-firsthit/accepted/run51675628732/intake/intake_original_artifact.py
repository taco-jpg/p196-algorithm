#!/usr/bin/env python3
"""One original prior11 artifact intake; no proof commands or gate imports."""
from pathlib import Path,PurePosixPath
import hashlib,json,re,shutil,stat,zipfile
ROOT=Path(__file__).resolve().parent
META=json.loads((ROOT/"intake_metadata.json").read_text())
ZIP=ROOT/"prior11-original-51675628732.zip"
OUT=ROOT/"intake"
assert not OUT.exists(),"Intake already exists; do not repeat"
OUT.mkdir()
receipt={"schema":1,"status":"RUNNING","compiler_invocations":0,"checker_invocations":0,
         "gate_invocations":0,"accepted_targets":{},"native_acceptance":False,"errors":[]}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def save(path,data):path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
def check(ok,message):
    if not ok:raise ValueError(message)
def js(name):return json.loads((OUT/"original"/name).read_text())
def raw(name):return (OUT/"original"/name).read_bytes()
try:
    artifact=META["artifact"]
    check(artifact["workflow_run"]["head_sha"]==META["source_commit"],"Artifact source commit")
    check(artifact["workflow_run"]["id"]==META["workflow_run"],"Artifact run")
    data=ZIP.read_bytes()
    check(len(data)==artifact["size_in_bytes"],"Original ZIP size")
    check("sha256:"+digest(data)==artifact["digest"],"Original ZIP digest")
    receipt.update(archive_sha256=digest(data),archive_bytes=len(data),artifact_id=artifact["id"])
    extracted=OUT/"original";extracted.mkdir()
    members={}
    with zipfile.ZipFile(ZIP) as archive:
        infos=archive.infolist()
        check(sum(x.file_size for x in infos)<shutil.disk_usage(OUT).free,"Extraction space")
        names=set()
        for item in infos:
            name=item.filename;p=PurePosixPath(name);canonical=p.as_posix()
            check(not p.is_absolute() and ".." not in p.parts and "\\" not in name,"Unsafe ZIP path")
            check(name.rstrip("/")==canonical and canonical not in names,"Aliased ZIP path")
            names.add(canonical)
            mode=stat.S_IFMT(item.external_attr>>16)
            check(mode in (0,stat.S_IFREG,stat.S_IFDIR) and not item.flag_bits&1,"Special ZIP entry")
            if item.is_dir():continue
            body=archive.read(item);dest=extracted.joinpath(*p.parts)
            dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open("xb") as stream:stream.write(body)
            members[name]={"bytes":len(body),"sha256":digest(body)}
    save(OUT/"observed_members.json",members)
    index=js("artifact_files.json")["files"]
    check(set(index)==set(members)-{"artifact_files.json"},"Artifact index member set")
    check(all(index[n]==members[n] for n in index),"Original member hash")
    receipt["original_member_count"]=len(members)
    provenance=js("artifact_provenance.json")
    check(provenance["source_commit"]==META["source_commit"],"Original source provenance")
    check(str(provenance["workflow_run"])==str(META["workflow_run"]),"Original run provenance")
    check(str(provenance["workflow_attempt"])=="1","Original attempt")
    check(provenance["snapshot_is_acceptance"] is False,"Snapshot verdict separation")
    check(provenance["expected_inputs_sha256"]==META["expected_inputs_sha256"],"Provenance inputs")
    inputs=js("proof/controls/inputs.json")
    check(digest(raw("proof/controls/inputs.json"))==META["expected_inputs_sha256"],"Input pin")
    for name,pin in inputs["control_files"].items():
        check(members["checkout-controls/"+name]==pin,"Original control bytes: "+name)
    check(members["checkout-controls/strict_gate.py"]["sha256"]==META["expected_controller_sha256"],"Controller identity")
    check(members["checkout-controls/runtime_setup.sh"]["sha256"]==META["expected_runtime_script_sha256"],"Runtime source identity")
    check(raw("checkout-controls/inputs.json")==raw("proof/controls/inputs.json"),"Copied input identity")
    result=js("proof/result.json");preflight=js("preflight/result.json")
    status="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
    receipt["observed_original_status"]=result.get("status")
    receipt["observed_original_records"]=result.get("records",[])
    receipt["observed_reported_accepted_targets"]=result.get("accepted_targets",{})
    receipt["observed_original_errors"]=result.get("errors",[])
    check(result["status"]==status and result["errors"]==[],"Actual original gate result")
    check(result["source_commit"]==META["source_commit"],"Actual result source")
    check(result["inputs_sha256"]==META["expected_inputs_sha256"],"Actual result input")
    check(result["controller_sha256"]==META["expected_controller_sha256"],"Actual result controller")
    check(result["control_files"]==inputs["control_files"],"Actual control binding")
    check(result["native_proof_invocations"]==6 and len(result["records"])==6,"Actual native scope")
    check(result["expected_endpoint_count"]==4,"Actual endpoint scope")
    check(preflight["status"]=="PREFLIGHT_INPUTS_BOUND" and preflight["records"]==[] and
          preflight["native_proof_invocations"]==0,"Original copy-only preflight")
    original_receipt="d9b015e6b58fcb8f48b3b1677c2a6cbb1d71a4f7"
    original_bound=[]
    for name in members:
        if name.startswith("proof/evidence/"):
            body=raw(name)
            if hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()==original_receipt:
                original_bound.append(name)
    check(len(original_bound)==1,"Exact original accepted receipt bytes")
    producer=META["divisible_producer"];producer_bound=[]
    for name in members:
        if name.startswith("proof/evidence/"):
            body=raw(name)
            if hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()==producer["receipt_git_blob"]:
                producer_bound.append(name)
                check(len(body)==producer["receipt_bytes"] and digest(body)==producer["receipt_sha256"],"Exact accepted Divisible receipt bytes")
                check(json.loads(body)["source_commit"]==producer["source_commit"],"Accepted Divisible producer source")
    check(len(producer_bound)==1,"One exact accepted Divisible receipt")
    receipt["accepted_divisible_receipt_member"]=producer_bound[0]
    receipt["accepted_divisible_receipt_git_blob"]=producer["receipt_git_blob"]
    for phase,doc in (("preflight",preflight),("proof",result)):
        check(doc["source_commit"]==META["source_commit"],"Preflight source")
        check(doc["old_dependency_builds"]==doc["old_dependency_replays"]==0,"Accepted import rerun")
        check(doc["original_receipt_git_blob"]==original_receipt,"Original acceptance provenance")
        check(doc["divisible_receipt_git_blob"]==producer["receipt_git_blob"],"Accepted Divisible provenance")
        check(set(doc["imports"])==set(META["expected_imports"]),"Exact passive import set")
        for module,expected in META["expected_imports"].items():
            bound=doc["imports"][module]
            for key,value in expected.items():check(bound[key]==value,"Passive binding")
            stem=phase+"/work/"+module.replace(".","/")
            check(members[stem+".lean"]["sha256"]==expected["source_sha256"],"Passive source bytes")
            check(members[stem+".olean"]["sha256"]==expected["object_sha256"],"Passive object bytes")
            if bound["trace_sha256"] is not None:
                check(members[stem+".trace"]["sha256"]==bound["trace_sha256"],"Passive trace bytes")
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
        check(audit_text.count("#check (")==len(candidate["endpoints"]),"Exact full literal type-check count")
        check(re.findall(r"(?m)^#check \((\S+)\s*:",audit_text)==candidate["endpoints"],"Full literal type annotations and endpoint order")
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
                          "literal_type_check_endpoints":candidate["endpoints"],
                          "literal_type_check_count":len(candidate["endpoints"]),
                          "source_member":source_path,"object_member":object_path,
                          "audit_member":audit_path,"audit_bytes":candidate["audit"]["bytes"],
                          "original_result_member":"proof/result.json","original_result_sha256":members["proof/result.json"]["sha256"],
                          "logs":logs,"original_records":records}
    check(set(result["accepted_targets"])==set(accepted) and set(result["axioms"])==set(all_endpoints),"Exact two-target four-endpoint scope")
    for phase,names in (("preflight",set(META["expected_imports"])),("proof",set(META["expected_imports"])|set(accepted))):
        expected={phase+"/work/"+n.replace(".","/")+".olean" for n in names}
        actual={n for n in members if n.startswith(phase+"/work/") and n.endswith(".olean")}
        check(actual==expected,"No unbound proof objects")
    receipt.update(status="ORIGINAL_TRANSPORT_BOUNDARY_FOUR_ENDPOINTS_ACCEPTED",native_acceptance=True,
                   source_commit=META["source_commit"],workflow_run=META["workflow_run"],workflow_job=META["workflow_job"],
                   new_targets=2,new_endpoints=4,original_native_stages=6,old_dependency_builds=0,old_dependency_replays=0,
                   original_result_member="proof/result.json",original_result_sha256=members["proof/result.json"]["sha256"],
                   accepted_targets=accepted,passive_imports=result["imports"],p196_status="UNDECIDED",
                   original_control_receipt_git_blob=original_receipt,passive_import_count=3,
                   accepted_divisible_receipt_git_blob=producer["receipt_git_blob"])
    save(OUT/"accepted_targets.json",{"schema":1,"status":receipt["status"],"source_commit":META["source_commit"],
         "workflow_run":META["workflow_run"],"artifact_id":artifact["id"],"original_archive_sha256":digest(data),
         "original_result":members["proof/result.json"],"modules":accepted,"passive_imports":result["imports"]})
except BaseException as error:
    receipt.update(status="REJECTED",native_acceptance=False,accepted_targets={})
    receipt["errors"].append({"type":type(error).__name__,"message":str(error)})
finally:
    save(OUT/"intake_receipt.json",receipt)
print(json.dumps({"status":receipt["status"],"native_acceptance":receipt["native_acceptance"],
                  "accepted_modules":list(receipt["accepted_targets"]),"errors":receipt["errors"],
                  "receipt":str(OUT/"intake_receipt.json")}))
if not receipt["native_acceptance"]:raise SystemExit(1)
