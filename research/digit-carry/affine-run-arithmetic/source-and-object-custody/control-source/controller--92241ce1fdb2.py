#!/usr/bin/env python3
"""Restore four exact original affine objects; rebuild one unchanged missing Guards artifact."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
TASK="root494839-affine-artifact-restoration1"
WORKFLOW_PATH=".github/workflows/research-494839-affine-artifact-restoration1-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-affine-artifact-restoration1"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION"
MANIFEST_PIN={"git_blob":"0c70712f18d0018742c2ddd9645df0fb57aa8a8a","bytes":6951,"sha256":"acd5f31c3cf22da720a24f4f78fd45f2385340fe6a7c1f2e67e7fed167a17c75"}
AUTHORITY_PIN={"git_blob":"0a3289795771ecefcc740483502030f868df8df9","bytes":3478,"sha256":"b32816dd3e1e7abe41b7c8d451e64d58adeded54e15fee97425c81811e4dde87"}
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-affine-artifact-restoration1-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-affine-artifact-restoration1-inputs-"+os.environ["GITHUB_RUN_ID"])
TOKEN=os.environ.get("GITHUB_TOKEN","")
BLOB_CACHE={}
EMITTED_CLOUD_FILES=set()
ARTIFACT_ONLY_FILES={}
CLOUD_ZLIB_BYTES=0
ARCHIVE_DOWNLOAD_ATTEMPTS=0
TRANSPORT_EVENT_COUNT=0
CURRENT_MANIFEST=None
RUN_STATE={"original_copies_completed":0,"dependency_build_attempted":False,
    "dependency_build_process_started":False,"fresh_artifact_audit_attempted":False,
    "fresh_artifact_audit_status":None,"result_status":"NOT_STARTED"}

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        if nxt is not None: nxt.remove_header("Authorization")
        return nxt


def require(value,message):
    if not value: raise RuntimeError(message)

def sha(data): return hashlib.sha256(data).hexdigest()

def blobsha(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def check(data,pin,label):
    require(len(data)==pin["bytes"] and sha(data)==pin["sha256"],label+": size/SHA256")
    if pin.get("git_blob"): require(blobsha(data)==pin["git_blob"],label+": Git blob")
    return data

def save(path,obj):
    with path.open("x",encoding="utf-8") as f:
        json.dump(obj,f,indent=2,sort_keys=True);f.write("\n");f.flush();os.fsync(f.fileno())

def transport_event(kind,fields):
    global TRANSPORT_EVENT_COUNT
    TRANSPORT_EVENT_COUNT+=1
    record={"schema":"P196_TRANSPORT_EVENT_V1","kind":kind,
            "automatic_retry":False,**fields}
    print("P196_TRANSPORT_EVENT "+json.dumps(record,sort_keys=True),flush=True)
    try:
        folder=OUT/"transport"
        folder.mkdir(exist_ok=True)
        save(folder/("event_%06d.json"%TRANSPORT_EVENT_COUNT),record)
    except OSError:
        print("P196_TRANSPORT_EVENT_FILE_UNAVAILABLE",flush=True)

def request(url,auth=False):
    require(url.startswith("https://"),"HTTPS required")
    headers={"User-Agent":"p196-native311-reviewed","Accept":"application/vnd.github+json"}
    if auth:
        require(urllib.parse.urlsplit(url).hostname=="api.github.com" and bool(TOKEN),"Token host")
        headers["Authorization"]="Bearer "+TOKEN
    try:
        return OPENER.open(urllib.request.Request(url,headers=headers),timeout=60)
    except urllib.error.HTTPError as exc:
        parsed=urllib.parse.urlsplit(url)
        response_headers=exc.headers or {}
        def safe_header(name):
            value=response_headers.get(name)
            return None if value is None else str(value)[:128]
        transport_event("HTTP_ERROR",{
            "host":parsed.hostname,"path":parsed.path[:512],
            "http_status":int(exc.code),
            "rate_limit_remaining":safe_header("X-RateLimit-Remaining"),
            "rate_limit_reset":safe_header("X-RateLimit-Reset"),
            "rate_limit_resource":safe_header("X-RateLimit-Resource"),
            "retry_after":safe_header("Retry-After"),
            "request_id":safe_header("X-GitHub-Request-Id")})
        raise

def download(url,path,pin,auth=False):
    total=0;h=hashlib.sha256()
    with request(url,auth) as src,path.open("xb") as dst:
        while True:
            b=src.read(1048576)
            if not b: break
            total+=len(b);require(total<=pin["bytes"],"Oversize download");h.update(b);dst.write(b)
        dst.flush();os.fsync(dst.fileno())
    require(total==pin["bytes"] and h.hexdigest()==pin["sha256"],"Download identity")

def imports_of(source):
    return [w for line in source.decode("utf-8").splitlines() if line.startswith("import ") for w in line[7:].split()]

def install_runtime(m):
    r=m["runtime"];archive=OUT.parent/("native311-runtime-"+os.environ["GITHUB_RUN_ID"]+".tar.zst")
    dest=OUT.parent/("native311-runtime-"+os.environ["GITHUB_RUN_ID"])
    require(shutil.which("zstd") and sys.version_info>=(3,12),"zstd and Python3.12 required")
    require(shutil.disk_usage(OUT.parent).free>=3*1024**3,"Runner storage")
    download(r["official_url"],archive,r["archive"]);dest.mkdir(exist_ok=False)
    p=subprocess.Popen(["zstd","-d","-q","-c",str(archive)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tf: tf.extractall(dest,filter="data")
    finally: p.stdout.close()
    require(p.wait()==0,"Runtime decompression")
    lean=dest/"lean-4.19.0-linux/bin/lean"
    check(lean.read_bytes(),r["executable"],"Official executable")
    save(OUT/"RUNTIME.json",{"archive":r["archive"],"executable":r["executable"],
        "hydration_receipt":r["hydration_pin"],"version_from_original":r["version"],
        "version_probe_invocations":0})
    return lean

def audits(text,expected):
    pattern=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
    rows=[]
    for match in pattern.finditer(text):
        ax=[] if match.group(2) is None else [v.strip() for v in match.group(2).split(",") if v.strip()]
        rows.append({"declaration":match.group(1),"axioms":ax})
    require([r["declaration"] for r in rows]==expected,"Exact ordered audits required")
    require(all(set(r["axioms"])<={"propext","Classical.choice","Quot.sound"} for r in rows),"Unapproved axiom")
    require("sorryAx" not in text,"Admitted proof")
    return rows

def api_json(path, maximum=16*1024**2):
    require(path.startswith("/repos/"+REPO+"/"),"Exact repository API scope")
    with request("https://api.github.com"+path,True) as response:
        raw=response.read(maximum+1)
    require(len(raw)<=maximum,"Bounded JSON response")
    return json.loads(raw)

def get_blob(pin):
    require(set(("git_blob","bytes","sha256"))<=set(pin),"Complete immutable input pin")
    key=pin["git_blob"]
    require(re.fullmatch(r"[0-9a-f]{40}",key) is not None,"Git blob identity")
    require(isinstance(pin["bytes"],int) and 0<=pin["bytes"]<=8*1024**2,"Bounded input")
    if key in BLOB_CACHE: return check(BLOB_CACHE[key].read_bytes(),pin,"Cached immutable input")
    doc=api_json("/repos/"+REPO+"/git/blobs/"+key,4*((pin["bytes"]+2)//3)+1024*1024)
    require(doc.get("sha")==key and doc.get("encoding")=="base64" and
            doc.get("size")==pin["bytes"],"Remote Git metadata")
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    check(raw,pin,"Remote immutable Git blob")
    path=INPUTS/key
    with path.open("xb") as f: f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(0o444);BLOB_CACHE[key]=path
    return raw

def content_at(path,ref):
    require(re.fullmatch(r"[0-9a-f]{40}",ref) is not None,"Exact content commit")
    doc=api_json("/repos/"+REPO+"/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+ref)
    require(doc.get("type")=="file" and doc.get("encoding")=="base64","Prepared stage file")
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    require(blobsha(raw)==doc.get("sha"),"Stage file identity")
    return raw

def invoke_original_guard(target,limit,lean,imports,index):
    role=target["role"];dependency=(role=="dependency_cache_rebuild")
    require(role in ("dependency_cache_rebuild","new_guard_source"),"Exact compiler-entry role")
    folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
    source=get_blob(target["source"])
    require(imports_of(source)==target["imports"],"New source imports")
    work=OUT.parent/("original-guard-source-"+str(index)+"-"+os.environ["GITHUB_RUN_ID"])
    path=work/target["relative_source"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
    (folder/"SOURCE.lean.txt").write_bytes(source)
    obj=folder/(target["module"].split(".")[-1]+".olean")
    command=[str(lean),"-j","1","-o",str(obj),target["relative_source"]]
    env=dict(os.environ)
    for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)
    env["LEAN_PATH"]=str(imports);env["LEAN_NUM_THREADS"]="1"
    def constrain():
        resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))
    save(folder/"SOURCE_CONSUMED.json",{"status":"CONSUMED_BEFORE_PROCESS_ENTRY","target":target,
        "command":command,"limits":limit,"role":role,"historical_object_reused":False,"reentry_allowed":False,"unknown_outcome_requires_preservation":True})
    emit_cloud_files(folder)
    started=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("xb") as out,(folder/"STDERR.txt").open("xb") as err:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,preexec_fn=constrain,start_new_session=True)
        save(folder/"PROCESS_STARTED.json",{"role":role,"module":target["module"],"pid":process.pid,
            "source":target["source"],"dependency_cache_compiler_invocations":1 if dependency else 0,
            "new_guard_source_compiler_invocations":0 if dependency else 1})
        try: code=process.wait(timeout=limit["timeout_seconds"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    elapsed=time.monotonic()-started
    out=(folder/"STDOUT.txt").read_bytes();err=(folder/"STDERR.txt").read_bytes()
    result={"schema":"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1","module":target["module"],"source":target["source"],
        "status":"TIMEOUT" if timed_out else "REJECTED","exit_code":code,"elapsed_seconds":elapsed,
        "limits":limit,"role":role,"original_invocations":0 if dependency else 1,
        "dependency_cache_compiler_invocations":1 if dependency else 0,
        "new_guard_source_compiler_invocations":0 if dependency else 1,
        "historical_object_reused":False,"historical_registry_or_ledger_writes":0,
        "stdout":{"bytes":len(out),"sha256":sha(out)},"stderr":{"bytes":len(err),"sha256":sha(err)},
        "adoptable_object":False}
    if obj.exists():
        b=obj.read_bytes();result["candidate_object"]={"bytes":len(b),"sha256":sha(b),"git_blob":blobsha(b)}
    if code==0 and not timed_out and obj.exists():
        try:
            result["printed_axioms"]=audits(out.decode("utf-8"),target["audits"])
            result["status"]="PASS";result["adoptable_object"]=True
        except (ValueError,RuntimeError) as exc: result["audit_error"]=str(exc)
    save(folder/"RECEIPT.json",result)
    print(json.dumps({k:result[k] for k in ("module","status","elapsed_seconds","exit_code","adoptable_object")}),flush=True)
    return result

def import_type_audit(d,limit,lean,imports,label):
    folder=OUT/label;folder.mkdir(exist_ok=False);source=get_blob(d["source"])
    work=OUT.parent/("original-guard-"+label+"-"+os.environ["GITHUB_RUN_ID"])
    path=work/d["relative_source"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
    (folder/"AUDIT.lean.txt").write_bytes(source);obj=folder/"Audit.olean"
    command=[str(lean),"-j","1","-o",str(obj),d["relative_source"]]
    env=dict(os.environ)
    for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)
    env["LEAN_PATH"]=str(imports);env["LEAN_NUM_THREADS"]="1"
    def constrain():
        resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))
    save(folder/"AUDIT_ENTRY.json",{"schema":"P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1",
        "source":d["source"],"command":command,"limits":limit,"original_subject_proof_recompilations":0,
        "accepted_provider_source_invocations":0,"separate_official_object_checker":False,
        "automatic_retry_allowed":False})
    emit_cloud_files(folder);started=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("xb") as out,(folder/"STDERR.txt").open("xb") as err:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,
            preexec_fn=constrain,start_new_session=True)
        try: code=process.wait(timeout=limit["timeout_seconds"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    out=(folder/"STDOUT.txt").read_bytes();err=(folder/"STDERR.txt").read_bytes()
    receipt={"schema":"P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1",
        "status":"TIMEOUT" if timed_out else "REJECTED","exit_code":code,
        "source":d["source"],"elapsed_seconds":time.monotonic()-started,"command":command,"limits":limit,
        "public_type_count":d["public_type_count"],"structure_field_count":d.get("structure_field_count",0),
        "stdout":{"bytes":len(out),"sha256":sha(out),"git_blob":blobsha(out)},
        "stderr":{"bytes":len(err),"sha256":sha(err),"git_blob":blobsha(err)},
        "original_subject_proof_recompilations":0,"accepted_provider_source_invocations":0,
        "separate_official_object_checker":False}
    if code==0 and not timed_out and obj.is_file():
        try:
            receipt["printed_axioms"]=audits(out.decode("utf-8"),d["audits"]);receipt["status"]="PASS"
        except (ValueError,RuntimeError) as exc: receipt["audit_error"]=str(exc)
    save(folder/"RECEIPT.json",receipt);emit_cloud_files(folder)
    return receipt

def install_fresh_object(target,receipt,imports,index):
    path=OUT/("source_"+str(index))/(target["module"].split(".")[-1]+".olean")
    data=check(path.read_bytes(),receipt["candidate_object"],"Fresh compiler object")
    dest=imports/(target["module"].replace(".","/")+".olean")
    require(not dest.exists(),"No cache object replacement")
    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
    check(dest.read_bytes(),receipt["candidate_object"],"Exact fresh cache object")
    return dest

OPENER=urllib.request.build_opener(SafeRedirect())

def activation_guard():
    require(PLAN_STATUS=="ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION","Disabled preparation cannot enter")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_REF")=="refs/heads/main","Activation push on main")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")
    head=os.environ["GITHUB_SHA"]
    raw=(Path(os.environ["RUNNER_TEMP"])/"affine-artifact-restoration1-ACTIVATE.json").read_bytes()
    activation=json.loads(raw)
    self_raw=Path(__file__).read_bytes()
    self_pin={"git_blob":blobsha(self_raw),"bytes":len(self_raw),"sha256":sha(self_raw)}
    authority_raw=get_blob(AUTHORITY_PIN);a=json.loads(authority_raw)
    require(a["schema"]=="P196_AFFINE_ARTIFACT_RESTORATION_AUTHORITY_V1" and
            a["status"]=="ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION" and
            a["execution_authorized"] is True,"Explicit Root authority")
    expected={"schema":"P196_AFFINE_ARTIFACT_RESTORATION_ACTIVATION_V1","status":"ROOT_ACTIVATED","task":TASK,
        "controller":self_pin,"authority":AUTHORITY_PIN,"manifest":MANIFEST_PIN,
        "selection":a["selection"],"workflow":activation.get("workflow"),
        "stage_commit":activation.get("stage_commit"),"automatic_retry_allowed":False}
    require(activation==expected,"Exact Root activation fields")
    stage=activation["stage_commit"]
    require(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage) is not None,
            "Prepared stage identity")
    commit=api_json("/repos/"+REPO+"/commits/"+head)
    require(commit.get("sha")==head and [p["sha"] for p in commit["parents"]]==[stage],
            "Exact sole activation parent")
    files=commit.get("files")
    require(isinstance(files,list) and len(files)==1 and files[0]["filename"]==ACTIVATION_PATH and
            files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw),"Activation-only child")
    run=api_json("/repos/"+REPO+"/actions/runs/"+os.environ["GITHUB_RUN_ID"])
    require(run["head_sha"]==head and run["event"]=="push" and run["head_branch"]=="main" and
            run["run_attempt"]==a["run_attempt"]==1 and run["run_number"]==a["workflow_run_number"]==1 and
            run["repository"]["full_name"]==REPO and run["path"]==WORKFLOW_PATH,
            "Exact separate original workflow")
    stage_files=[(CHECKPOINT_ROOT+"/CONTROLLER.py",self_pin),
        (CHECKPOINT_ROOT+"/AUTHORITY.json",AUTHORITY_PIN),
        (CHECKPOINT_ROOT+"/MANIFEST.json",MANIFEST_PIN),
        (CHECKPOINT_ROOT+"/SELECTION.json",a["selection"]),(WORKFLOW_PATH,activation["workflow"])]
    for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)
    save(OUT/"ACTIVATION_CUSTODY.json",{"activation_commit":head,"stage_commit":stage,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":1,"controller":self_pin,
        "authority":AUTHORITY_PIN,"workflow":activation["workflow"],
        "stage_files":[{"path":p,"pin":q} for p,q in stage_files],
        "whole_activation":activation,"whole_run_metadata":run,"whole_activation_commit":commit,
        "compiler_invocations":0})
    (OUT/"AUTHORITY.json").write_bytes(authority_raw);(OUT/"ACTIVATE.json").write_bytes(raw)
    return a

def identity(raw):
    return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}

def capture_input(name,pin):
    raw=get_blob(pin)
    folder=OUT/"authority_inputs";folder.mkdir(exist_ok=True)
    path=folder/name
    require(not path.exists(),"Unique authority evidence path")
    path.write_bytes(raw)
    return json.loads(raw)

def validate_inputs(a):
    global CURRENT_MANIFEST
    raw=get_blob(MANIFEST_PIN);(OUT/"MANIFEST.json").write_bytes(raw);m=json.loads(raw)
    require(m["schema"]=="P196_AFFINE_ARTIFACT_RESTORATION_MANIFEST_V1" and
        m["task"]==TASK and a["manifest"]==MANIFEST_PIN and
        a["selection"]==m["selection"],"Exact separate manifest")
    require(a["counts"]==m["counts"] and a["runtime"]==m["runtime"] and
        a["limits"]==m["limits"],"Authority scope")
    require(m["counts"]=={"original_objects_copied":4,"unchanged_accepted_source_builds_max":1,
        "fresh_artifact_import_audits_max":1,"named_artifact_audits":5,"full_public_type_examples":0,
        "new_mathematical_credit":0,"new_full_type_credit":0,"copied_provider_source_executions":0,
        "old_guard_source_type_gate_replays":0},"Exact four-copy one-build scope")
    require(m["guard27_mutation_or_entry"]==a["guard27_changes"]==0 and
        m["request_contract"]["additional_old_metadata_requests"]==0 and
        m["request_contract"]["archive_downloads_maximum"]==a["archive_downloads_maximum"]==1 and
        m["request_contract"]["artifact_id"]==17802523155 and
        m["request_contract"]["old_run_job_log_requests"]==0 and
        m["request_contract"]["automatic_retry"] is False,"Separate request boundary")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
        "Original bounded process limits")
    require(m["runtime"]["executable"]["sha256"]==
        "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and
        m["runtime"]["archive"]["sha256"]==
        "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
        "Exact official Lean4.19 runtime")
    s=capture_input("SELECTION.json",m["selection"])
    require(s["schema"]=="P196_AFFINE_ARTIFACT_RESTORATION_SELECTION_V1" and
        s["task"]==TASK and s["counts"]==m["counts"] and s["saved_guards_binary_route"] is None,
        "Fixed no-fallback selection")
    policy=capture_input("HISTORY_POLICY.json",m["original_policy"])
    selected=capture_input("ORIGINAL_SELECTED314.json",m["original_selection"])
    report=capture_input("FULL55_ORIGINAL_REPORT.json",m["full55_report"])
    metadata=capture_input("SAVED_ARTIFACT_METADATA.json",m["saved_artifact_metadata"])
    qualification=capture_input("CURRENT_METADATA_QUALIFICATION.json",m["metadata_qualification"])
    contract=capture_input("ORIGINAL_KEY_CONTRACT.json",m["key_contract"])
    reader=get_blob(m["original_reader"]);(OUT/"authority_inputs"/"ORIGINAL_READER.py.txt").write_bytes(reader)
    require(policy["original"]=={k:v for k,v in m["archive"].items() if k not in
        ("acquisition_owner","existing_acquisition_state")} and
        policy["runtime"]["compiler_sha256"]==m["runtime"]["executable"]["sha256"] and
        policy["runtime"]["toolchain"]==m["archive"]["toolchain"]=="leanprover/lean4:v4.19.0",
        "Original policy/runtime binding")
    require(m["archive"]["artifact_id"]==a["archive"]["artifact_id"]==17802523155 and
        m["archive"]["artifact_bytes"]==a["archive"]["bytes"]==56254409 and
        m["archive"]["zip_sha256"]==a["archive"]["sha256"]==
        "50d85d3a70f101ae0d3c97620221b8f46e5aa739f83a1e66237f3d6618c73cad",
        "Exact one ZIP identity")
    hits=[r for r in metadata["artifacts"] if r["id"]==17802523155]
    require(len(hits)==1,"Unique saved donor metadata");art=hits[0]
    require(art["name"]==m["archive"]["artifact_name"] and art["expired"] is False and
        art["size_in_bytes"]==m["archive"]["artifact_bytes"] and
        art["digest"]=="sha256:"+m["archive"]["zip_sha256"] and
        art["workflow_run"]["id"]==m["archive"]["run_id"] and
        art["workflow_run"]["head_sha"]==m["archive"]["source_commit"] and
        art["archive_download_url"]=="https://api.github.com/repos/"+REPO+
            "/actions/artifacts/17802523155/zip","Saved exact current metadata")
    require(qualification["actual_saved_metadata"]==m["saved_artifact_metadata"] and
        qualification["artifact"]==art and
        qualification["acquisition_accounting"]["additional_metadata_requests"]==0,
        "Metadata already acquired; no repeated original lookup")
    require(report["status"]=="passed" and report["errors"]==[] and
        report["source_commit"]==m["full55_source_commit"] and
        report["compiler_version"]==m["runtime"]["version"] and
        report["toolchain"]=="leanprover/lean4:v4.19.0" and
        all(report["phases"][k]["status"]=="passed" for k in ("rules","build","kernel_replay","axioms")),
        "Original five-source acceptance")
    require(contract["toolchain"]["text"].strip()==m["archive"]["toolchain"] and
        contract["interpretation"]["new_replay"] is False,"Original key contract")
    modules=["P196.MovingCorridorFlux.Core","P196.Agent102AffineScalar.Agent102RunDefs",
        "P196.Agent102AffineScalar.Agent102AffineArithmetic","P196.PaperAffineRuns.Sums"]
    require([r["module"] for r in s["copies"]]==modules,"Exact dependency-first four copies")
    source_pins={};seen={"Std","Lean"}
    for row in s["copies"]:
        module=row["module"];original=selected[module]
        require(original==row["original_qualification"] and
            original["acceptance_source"]=="original_history_native_ledger" and
            original["new_compilation"] is False and original["new_replay"] is False,
            "Original selected-row qualification")
        require(original["source_sha256"]==row["source"]["sha256"] and
            original["object_sha256"]==row["expected_original_object_sha256"] and
            original["original_stored_kernel_key"]==row["expected_original_key"] and
            original["original_proof_report_sha256"]==m["archive"]["report_sha256"],
            "Original source/object/key identity")
        source=get_blob(row["source"])
        require(imports_of(source)==row["imports"]==original["imports"] and
            all(v in seen for v in row["imports"]),"Original import cone")
        require(report["source_modules_sha256"][module]==row["source"]["sha256"] and
            report["phases"]["kernel_replay"]["accepted_module_keys"][module]==row["expected_original_key"],
            "Full55 unchanged original source/key")
        stem="lean/"+module.replace(".","/")
        require(row["source_member"]==stem+".lean" and row["object_member"]==stem+".olean" and
            row["optional_trace_member"]==stem+".trace","Literal original archive member paths")
        source_pins[module]=row["source"];seen.add(module)
    target=s["build_target"];audit=s["artifact_audit"]
    require(target["module"]=="P196.PaperAffineDynamics.Guards" and
        target["source"]["git_blob"]=="4b2822c82fc3df7177acdcc8ee001051759ed7c0" and
        target["source"]["bytes"]==3093 and target["role"]=="dependency_cache_rebuild" and
        target["imports"]==["P196.PaperAffineRuns.Sums"] and target["audits"]==[] and
        target["source_body_changes"]==0 and target["original_object_identity"] is None,
        "Only unchanged Guards artifact build")
    require(a["source_identity"]==target["source"] and a["fresh_artifact_audit_driver"]==audit["source"],
        "Root-authorized exact source and artifact audit")
    guards=get_blob(target["source"])
    require(imports_of(guards)==target["imports"] and
        report["source_modules_sha256"][target["module"]]==target["source"]["sha256"] and
        report["phases"]["kernel_replay"]["accepted_module_keys"][target["module"]]==
            target["original_accepted_key"],"Original Guards source acceptance remains distinct")
    require(not re.search(r"\b(?:sorry|admit|native_decide)\b",guards.decode("utf-8")) and
        not re.search(r"(?m)^\s*(?:axiom|unsafe)\b",guards.decode("utf-8")),
        "No new proof bypass")
    names=["PaperAffineDynamics."+n for n in
        re.findall(r"(?m)^theorem\s+([A-Za-z_][A-Za-z_0-9]*)",guards.decode("utf-8"))]
    require(names==audit["audits"] and len(names)==5 and audit["public_type_count"]==0 and
        audit["structure_field_count"]==0 and audit["relative_source"]=="Audit.lean",
        "Exactly five named artifact audits, zero new full types")
    expected=("import "+target["module"]+"\n\n"+
        "\n".join("#print axioms "+n for n in names)+"\n").encode()
    require(get_blob(audit["source"])==expected,"Exact import-only fresh artifact audit")
    require(m["metadata_members"]=={
        "manifest.json":m["archive"]["manifest_sha256"],
        "verification.json":m["archive"]["report_sha256"],
        "native_replay_ledger_binding.json":m["archive"]["binding_sha256"],
        "kernel-replay-ok.json":m["archive"]["ledger_sha256"]},"Original metadata member hashes")
    CURRENT_MANIFEST=m
    save(OUT/"INPUT_VALIDATION.json",{"status":"EXACT_INPUTS_VALIDATED","selection":m["selection"],
        "source_pins":source_pins,"build_source":target["source"],"audit_source":audit["source"],
        "original_metadata_reused":m["saved_artifact_metadata"],"new_mathematical_credit":0,
        "new_full_type_credit":0,"copied_provider_invocations":0,"guard27_changes":0})
    return m,s

def restore_original_four(m,s,imports):
    global ARCHIVE_DOWNLOAD_ATTEMPTS
    require(ARCHIVE_DOWNLOAD_ATTEMPTS==0,"Only one original archive acquisition")
    pin={"bytes":m["archive"]["artifact_bytes"],"sha256":m["archive"]["zip_sha256"]}
    archive=OUT/m["output_contract"]["original_archive_path"]
    require(archive.name=="original_history289.zip" and not archive.exists(),"Exact archive destination")
    ARCHIVE_DOWNLOAD_ATTEMPTS+=1
    save(OUT/"ARCHIVE_REQUEST.json",{"artifact_id":17802523155,"archive_download_attempt":1,
        "saved_metadata":m["saved_artifact_metadata"],"expected_archive":pin,
        "additional_old_metadata_requests":0,"old_run_job_log_requests":0,"automatic_retry":False})
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/17802523155/zip",
        archive,pin,True)
    raw_archive=archive.read_bytes();check(raw_archive,pin,"Original ZIP")
    archive_pin=identity(raw_archive);del raw_archive
    save(OUT/"ARCHIVE_PROVENANCE.json",{"status":"EXACT_ORIGINAL_ZIP_ACQUIRED",
        "artifact_id":17802523155,"source_commit":m["archive"]["source_commit"],
        "original_run_id":m["archive"]["run_id"],"original_run_attempt":m["archive"]["run_attempt"],
        "original_job_id":m["archive"]["job_id"],"saved_metadata":m["saved_artifact_metadata"],
        "archive":archive_pin,"artifact_path":archive.name,"archive_acquisitions":1,
        "old_metadata_requeries":0,"source_provider_or_type_execution":0})
    pending=[];metadata_pins={}
    with zipfile.ZipFile(archive) as z:
        infos=z.infolist();names=[v.filename for v in infos]
        require(len(infos)<=m["archive_limits"]["maximum_members"] and
            len(names)==len(set(names)),"Bounded unique ZIP members")
        require(sum(v.file_size for v in infos)<=m["archive_limits"]["maximum_total_uncompressed_bytes"],
            "Bounded uncompressed ZIP")
        by_name={}
        for info in infos:
            name=info.filename;p=PurePosixPath(name);mode=info.external_attr>>16
            require(name and "\x00" not in name and "\\" not in name and
                not p.is_absolute() and ".." not in p.parts and
                ":" not in p.parts[0] and str(p)==name.rstrip("/"),"Safe canonical ZIP path")
            require((mode&0o170000) in (0,0o100000,0o040000) and
                not info.flag_bits&1 and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
                "Regular unencrypted ZIP entries")
            require(0<=info.file_size<=m["archive_limits"]["maximum_member_bytes"],
                "Bounded individual ZIP member")
            by_name[name]=info
        def member(name,maximum=None):
            require(name in by_name and not by_name[name].is_dir(),"Exact regular ZIP member")
            info=by_name[name];limit=m["archive_limits"]["maximum_member_bytes"] if maximum is None else maximum
            require(info.file_size<=limit,"Selected member bound")
            with z.open(info) as stream:
                raw=stream.read(limit+1)
                require(len(raw)==info.file_size<=limit and stream.read(1)==b"","Complete bounded ZIP read")
            return raw
        metadata={};folder=OUT/"original_archive_metadata";folder.mkdir(exist_ok=False)
        for name,wanted in m["metadata_members"].items():
            raw=member(name);require(sha(raw)==wanted,"Pinned original metadata "+name)
            (folder/name).write_bytes(raw);metadata_pins[name]=identity(raw);metadata[name]=json.loads(raw)
        manifest=metadata["manifest.json"];report=metadata["verification.json"]
        binding=metadata["native_replay_ledger_binding.json"];ledger=metadata["kernel-replay-ok.json"]
        pins=m["archive"]
        require(report["status"]=="passed" and not report["errors"],"Original base gate")
        require(all(report["phases"][p]["status"]=="passed" for p in
            ("rules","build","kernel_replay","axioms")),"Original base phases")
        require(report["source_commit"]==manifest["source_commit"]==pins["source_commit"] and
            str(manifest["run_id"])==str(pins["run_id"]) and
            str(manifest["run_attempt"])==str(pins["run_attempt"]),"Original run/source binding")
        require(manifest["source_closure_complete"] and manifest["object_closure_complete"] and
            not manifest["missing_sources"] and not manifest["missing_objects"],"Original complete archive")
        require(binding["status"]=="EXACT_OFFICIAL_LEDGER_COPY" and
            binding["entries_created_or_modified"] is False,"Original untouched ledger authority")
        for field in ("source_commit","run_id","ledger_sha256","report_sha256"):
            require(str(binding[field])==str(pins[field]),"Original ledger binding "+field)
        accepted=report["phases"]["kernel_replay"]["accepted_module_keys"]
        require(len(accepted)==pins["selected_modules"]==binding["accepted_selected_modules"] and
            all(ledger.get(module)==key for module,key in accepted.items()),"Original selected acceptance")
        rows=manifest["modules"];modules=[r["module"] for r in rows]
        require(len(rows)==len(set(modules))==manifest["module_count"]==pins["dependency_modules"]==289 and
            set(accepted)<=set(modules),"Exact original closure identities")
        rows={r["module"]:r for r in rows}
        for target in s["copies"]:
            module=target["module"];row=rows[module]
            require(row["source_sha256"]==target["source"]["sha256"],"Original manifest source")
            entries={};allowed={target["source_member"],target["object_member"],target["optional_trace_member"]}
            for entry in row["files"]:
                name=entry["path"]
                require(name in allowed and name not in entries and isinstance(entry["bytes"],int) and
                    entry["bytes"]>=0,"Exact selected file declaration")
                entries[name]=entry
            require(target["source_member"] in entries and target["object_member"] in entries,
                "Complete original selected source/object pair")
            require((target["optional_trace_member"] in entries)==
                (target["optional_trace_member"] in by_name),"Do not omit an original trace")
            payloads={}
            for name,entry in entries.items():
                limit=m["archive_limits"]["maximum_selected_object_bytes"] if name.endswith(".olean") else \
                    m["archive_limits"]["maximum_member_bytes"]
                raw=member(name,limit)
                require(len(raw)==entry["bytes"] and sha(raw)==entry["sha256"],"Original selected bytes")
                payloads[name]=raw
            source=payloads[target["source_member"]];obj=payloads[target["object_member"]]
            check(source,target["source"],"Exact original selected source")
            require(source==get_blob(target["source"]) and imports_of(source)==target["imports"],
                "Current literal original source/import identity")
            require(sha(obj)==target["expected_original_object_sha256"],"Original object SHA256")
            h=hashlib.sha256(pins["toolchain"].encode());h.update(obj)
            trace=payloads.get(target["optional_trace_member"])
            if trace is not None:h.update(trace)
            require(h.hexdigest()==target["expected_original_key"]==ledger.get(module),
                "Exact original toolchain/object/optional-trace accepted key")
            pending.append((target,payloads,identity(obj),None if trace is None else identity(trace)))
        require(len(pending)==4,"All four originals verified before installation")
        receipts=[];receipt_folder=OUT/"original_copy_receipts";receipt_folder.mkdir(exist_ok=False)
        for index,(target,payloads,object_pin,trace_pin) in enumerate(pending):
            module=target["module"];retained={}
            for name,raw in payloads.items():
                relative=name.removeprefix("lean/")
                destination=imports/relative
                require(not destination.exists(),"No dependency overwrite")
                destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
                destination.chmod(0o444)
                check(destination.read_bytes(),identity(raw),"Exact installed original member")
                evidence=OUT/"restored_originals"/relative
                evidence.parent.mkdir(parents=True,exist_ok=True);evidence.write_bytes(raw)
                retained[name]={"path":str(evidence.relative_to(OUT)),"pin":identity(raw)}
            record={"schema":"P196_EXACT_HISTORY289_SELECTED_OBJECT_RESTORE_V1",
                "status":"EXACT_ORIGINAL_OBJECT_COPIED","module":module,"source":target["source"],
                "object":object_pin,"optional_trace":trace_pin,"imports":target["imports"],
                "original_selection_row":target["original_qualification"],
                "original_accepted_key":target["expected_original_key"],"recomputed_key":target["expected_original_key"],
                "original_zip":archive_pin,"original_metadata":metadata_pins,"retained":retained,
                "source_or_type_invocations":0,"new_mathematical_credit":0,"new_full_public_type_credit":0,
                "ledger_entries_created_or_modified":False}
            save(receipt_folder/("%02d.json"%index),record);receipts.append(record)
            RUN_STATE["original_copies_completed"]=len(receipts)
        result={"schema":"P196_AFFINE_FOUR_ORIGINAL_COPY_RESULT_V1","status":"COMPLETE_EXACT_COPY_ONLY",
            "original_zip":archive_pin,"metadata":metadata_pins,"providers":receipts,
            "objects":4,"object_bytes":sum(r["object"]["bytes"] for r in receipts),
            "source_or_type_invocations":0,"archive_downloads":1,"metadata_requeries":0,
            "new_mathematical_credit":0,"new_full_public_type_credit":0,"ledger_writes":0}
        save(OUT/"ORIGINAL_FOUR_RESTORE_RESULT.json",result)
        return result

def emit_cloud_files(folder):
    global CLOUD_ZLIB_BYTES
    import zlib
    for path in sorted(folder.rglob("*")):
        if not path.is_file():continue
        name=str(path.relative_to(OUT))
        if name in EMITTED_CLOUD_FILES:continue
        raw=path.read_bytes()
        if name=="original_history289.zip":
            current=identity(raw)
            expected={"bytes":56254409,"sha256":
                "50d85d3a70f101ae0d3c97620221b8f46e5aa739f83a1e66237f3d6618c73cad"}
            exact=current["bytes"]==expected["bytes"] and current["sha256"]==expected["sha256"]
            if name not in ARTIFACT_ONLY_FILES:
                print("P196_CLOUD_ARTIFACT_ONLY "+json.dumps({"path":name,"pin":current,
                    "expected":expected,"identity_matches_expected":exact,"artifact_bytes_retained":True,
                    "reason":"ORIGINAL_ARCHIVE_BODY_RETAINED_SEPARATELY","new_source_object_omission":False},
                    sort_keys=True),flush=True)
            ARTIFACT_ONLY_FILES[name]={"pin":current,"identity_matches_expected":exact}
            continue
        compressed=zlib.compress(raw,9)
        maximum=33554432 if CURRENT_MANIFEST is None else \
            CURRENT_MANIFEST["output_contract"]["maximum_cloud_zlib_bytes"]
        require(CLOUD_ZLIB_BYTES+len(compressed)<=maximum,"Bounded complete cloud payload")
        encoded=base64.b64encode(compressed).decode("ascii")
        parts=[encoded[i:i+12000] for i in range(0,len(encoded),12000)]
        print("P196_CLOUD_FILE "+json.dumps({"path":name,"bytes":len(raw),
            "sha256":sha(raw),"git_blob":blobsha(raw),"zlib_bytes":len(compressed),
            "zlib_sha256":sha(compressed),"parts":len(parts)},sort_keys=True),flush=True)
        for index,data in enumerate(parts):
            print("P196_CLOUD_CHUNK "+json.dumps({"path":name,"index":index,"data":data},
                sort_keys=True),flush=True)
        CLOUD_ZLIB_BYTES+=len(compressed);EMITTED_CLOUD_FILES.add(name)

def finalize_output_inventory():
    files=[]
    for path in sorted(OUT.rglob("*")):
        if not path.is_file():continue
        name=str(path.relative_to(OUT))
        require(name!="OUTPUT_INVENTORY.json","Output inventory written once")
        raw=path.read_bytes()
        files.append({"path":name,"pin":identity(raw),"artifact_retained":True,
            "cloud_payload_required":name!="original_history289.zip"})
    inventory={"schema":"P196_AFFINE_ARTIFACT_RESTORATION_OUTPUT_INVENTORY_V1",
        "status":"COMPLETE_FILE_LIST_AT_FINALIZATION","files":files,
        "file_count":len(files),"raw_bytes":sum(r["pin"]["bytes"] for r in files),
        "only_artifact_only_path":"original_history289.zip",
        "inventory_self_excluded":True,"all_selected_source_object_trace_bytes_required_in_cloud":True,
        "archive_download_attempts":ARCHIVE_DOWNLOAD_ATTEMPTS,"additional_old_metadata_requests":0,
        "state":dict(RUN_STATE)}
    save(OUT/"OUTPUT_INVENTORY.json",inventory)
    return inventory

def main():
    a=activation_guard();m,s=validate_inputs(a)
    imports=OUT.parent/("affine-artifact-restoration1-imports-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    lean=install_runtime(m)
    restored=restore_original_four(m,s,imports)
    emit_cloud_files(OUT)
    target=s["build_target"];audit=s["artifact_audit"]
    for row in restored["providers"]:
        check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),
            row["object"],"Unchanged original dependency before Guards")
    RUN_STATE["dependency_build_attempted"]=True
    receipt=invoke_original_guard(target,m["limits"],lean,imports,0)
    RUN_STATE["dependency_build_process_started"]=(OUT/"source_0"/"PROCESS_STARTED.json").is_file()
    fresh=None;audit_receipt=None
    if receipt["status"]=="PASS":
        install_fresh_object(target,receipt,imports,0)
        RUN_STATE["fresh_artifact_audit_attempted"]=True
        audit_receipt=import_type_audit(audit,m["limits"],lean,imports,"fresh_guards_audit")
        RUN_STATE["fresh_artifact_audit_status"]=audit_receipt["status"]
        if audit_receipt["status"]=="PASS":
            fresh=receipt["candidate_object"]
    else:
        save(OUT/"FRESH_ARTIFACT_AUDIT_UNINVOKED.json",{"status":"EXPLICIT_UNINVOKED",
            "reason":"UNCHANGED_GUARDS_BUILD_NOT_PASS","source_receipt_status":receipt["status"],
            "driver":audit["source"],"invocations":0})
    for row in restored["providers"]:
        check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),
            row["object"],"Original dependency unchanged after Guards")
    current={"module":target["module"],"source":target["source"],
        "status":"FRESH_DEPENDENCY_ARTIFACT_NAMED_AUDIT_PASS" if fresh else
            "BUILD_OR_FRESH_ARTIFACT_AUDIT_NOT_PASS",
        "fresh_object":fresh,"original_object_identity":None,
        "historical_accepted_key":target["original_accepted_key"],
        "source_receipt":{"path":"source_0/RECEIPT.json","pin":identity((OUT/"source_0"/"RECEIPT.json").read_bytes())},
        "artifact_audit_receipt":None if audit_receipt is None else
            {"path":"fresh_guards_audit/RECEIPT.json",
             "pin":identity((OUT/"fresh_guards_audit"/"RECEIPT.json").read_bytes())},
        "source_build_receipt":receipt,"named_artifact_audit":audit_receipt,
        "source_body_changes":0,"new_mathematical_credit":0,"new_full_public_type_credit":0,
        "historical_ledger_writes":0,"fresh_object_original_key_equality_claimed":False}
    result={"schema":"P196_AFFINE_ARTIFACT_RESTORATION_RESULT_V1","task":TASK,
        "status":"FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY" if fresh else
            "FOUR_ORIGINAL_COPIES_READY_GUARDS_NOT_QUALIFIED",
        "manifest":MANIFEST_PIN,"selection":m["selection"],
        "original_restore_result":{"path":"ORIGINAL_FOUR_RESTORE_RESULT.json",
            "pin":identity((OUT/"ORIGINAL_FOUR_RESTORE_RESULT.json").read_bytes())},
        "original_copies":restored["providers"],"fresh_guards":current,
        "original_archive_acquisitions":ARCHIVE_DOWNLOAD_ATTEMPTS,"old_metadata_requeries":0,
        "copied_provider_source_type_invocations":0,
        "unchanged_guards_source_invocations":1 if RUN_STATE["dependency_build_process_started"] else 0,
        "fresh_guards_import_audit_attempts":1 if audit_receipt is not None else 0,
        "new_mathematical_credit":0,"new_full_public_type_credit":0,
        "original_registry_or_ledger_writes":0,"guard27_changes":0,"automatic_retry_allowed":False}
    save(OUT/"RESULT.json",result)
    RUN_STATE["result_status"]=result["status"]
    if fresh is None:raise RuntimeError("Fresh Guards artifact did not qualify; no retry")

if __name__=="__main__":
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    failed=False
    try:
        main()
    except BaseException as exc:
        failed=True
        save(OUT/"EXCEPTION.json",{"schema":"P196_AFFINE_ARTIFACT_RESTORATION_EXCEPTION_V1",
            "error_type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
            "state":dict(RUN_STATE),"archive_download_attempts":ARCHIVE_DOWNLOAD_ATTEMPTS,
            "automatic_retry_allowed":False,"unknown_process_outcome_must_be_preserved":True})
    finally:
        try:
            finalize_output_inventory()
            emit_cloud_files(OUT)
        except BaseException:
            failed=True
            print("P196_AFFINE_FINAL_EVIDENCE_EMISSION_INCOMPLETE",flush=True)
            traceback.print_exc()
    if failed:sys.exit(1)
