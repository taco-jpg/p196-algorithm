#!/usr/bin/env python3
"""Isolated exact-source cache build and four original arithmetic-guard modules."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard1"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard1-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard1"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"3cb2ccea34c3bf74b704e88733d094645c1de0b0","bytes":67361,"sha256":"3a6ce2998e3ebabc49587ff93ae400532c5577407ad7ed1f2a6d3076a7a856ac"}
AUTHORITY_PIN={"git_blob":"a27f435cbcd2d765a86ac8b992deaa03b9e78872","bytes":3716,"sha256":"d5dd8f92ed5348eb9fbde4dfffa7af5accaabcaf83e75c1a006bf8f167f6dbcc"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard1-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard1-inputs-"+os.environ["GITHUB_RUN_ID"])
TOKEN=os.environ.get("GITHUB_TOKEN","")
BLOB_CACHE={}
EMITTED_CLOUD_FILES=set()
TRANSPORT_EVENT_COUNT=0
CURRENT_MANIFEST=None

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

def strings(x):
    if isinstance(x,str): yield x
    elif isinstance(x,list):
        for v in x: yield from strings(v)
    elif isinstance(x,dict):
        for v in x.values(): yield from strings(v)

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        if nxt is not None: nxt.remove_header("Authorization")
        return nxt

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

def emit_cloud_files(folder):
    import zlib
    for path in sorted(folder.rglob("*")):
        if not path.is_file(): continue
        name=str(path.relative_to(OUT))
        if name in EMITTED_CLOUD_FILES: continue
        raw=path.read_bytes()
        compressed=zlib.compress(raw,9)
        encoded=base64.b64encode(compressed).decode("ascii")
        parts=[encoded[i:i+12000] for i in range(0,len(encoded),12000)]
        print("P196_CLOUD_FILE "+json.dumps({"path":name,"bytes":len(raw),
            "sha256":sha(raw),"git_blob":blobsha(raw),"zlib_bytes":len(compressed),
            "zlib_sha256":sha(compressed),"parts":len(parts)},sort_keys=True),flush=True)
        for index,data in enumerate(parts):
            print("P196_CLOUD_CHUNK "+json.dumps({"path":name,"index":index,"data":data},
                sort_keys=True),flush=True)
        EMITTED_CLOUD_FILES.add(name)

OPENER=urllib.request.build_opener(SafeRedirect())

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

def activation_guard():
    require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_REF")=="refs/heads/main","Activation push on main")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")
    head=os.environ["GITHUB_SHA"]
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard1-ACTIVATE.json").read_bytes()
    activation=json.loads(raw)
    self_raw=Path(__file__).read_bytes()
    self_pin={"git_blob":blobsha(self_raw),"bytes":len(self_raw),"sha256":sha(self_raw)}
    authority_raw=get_blob(AUTHORITY_PIN);a=json.loads(authority_raw)
    require(a["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1" and
            a["status"]=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE" and
            a["execution_authorized"] is True,"Explicit Root authority")
    expected={"schema":"P196_ORIGINAL_GUARD_ACTIVATION_V1","status":"ROOT_ACTIVATED","task":TASK,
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

def validate_inputs(a):
    global CURRENT_MANIFEST
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw);CURRENT_MANIFEST=m
    require(m["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_SOURCE_BUILD_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES",
            "Exact isolated original-guard scope")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged per-process native limits")
    for key in ("selection","counts","historical_dependency_authority","current_consumption_context"):
        require(m[key]==a[key],"Authority field "+key)
    require(a["dependency_cache_rebuild_authorized"] is True and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["historical_objects_copied"]==a["historical_registry_or_ledger_writes"]==0 and
            a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
            "Explicit fresh-cache authorization")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD_FRESH_CACHE_SELECTION_V1" and
            s["build_order"]==m["build_order"] and s["counts"]==m["counts"] and
            s["limits"]==m["limits"],"Exact full isolated selection")
    history=json.loads(get_blob(m["historical_dependency_authority"]))
    require(history["status"]=="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE" and
            history["count"]==len(history["records"])==47 and history["provider_native_calls"]==0,
            "Literal historical source/object authority, not a fresh execution claim")
    old={r["module"]:r for r in history["records"]}
    ledger=json.loads(get_blob(m["current_consumption_context"]))
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==803,"Pinned earlier consumed context")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==17 and
            ids==a["source_ids"] and ids[:13]==a["dependency_cache_source_ids"] and
            ids[13:]==a["new_guard_source_ids"],"Exact thirteen dependencies plus four new modules")
    require(not set(ids[13:]).intersection(consumed),"No consumed new-source retry")
    require(m["counts"]=={"dependency_cache_sources":13,"new_guard_sources":4,
        "source_processes_max":17,"dependency_ordered_axioms":239,"new_guard_ordered_axioms":41,
        "total_source_ordered_axioms":280,"source_bytes":433579,"imported_type_audits_max":5,
        "core_public_types":19,"new_public_types":60},"Measured source and audit counts")
    require(sum(t["source"]["bytes"] for t in targets)==433579 and
            sum(len(t["audits"]) for t in targets[:13])==239 and
            sum(len(t["audits"]) for t in targets[13:])==41,"Whole source totals")
    bundle=json.loads(get_blob(m["source_bundle"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD_EXACT_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==17,"Full exact source carrier")
    seen=set()
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        require(t["index"]==i and t["relative_source"]==t["module"].replace(".","/")+".lean",
                "Exact source module path")
        require(imports_of(source)==t["imports"] and
                all(n in seen or n in OFFICIAL_SDK_MODULES for n in t["imports"]),
                "Topological source imports")
        require([x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"],
                "Literal options and audit commands")
        row=bundle["rows"][i]
        require(row["module"]==t["module"] and row["source"]==t["source"] and
                row["role"]==t["role"] and row["full_source"].encode("utf-8")==source,
                "Whole source bundle equality")
        if i<13:
            require(t["role"]=="dependency_cache_rebuild" and t["historical_reference"]==old[t["module"]] and
                    t["source"]==old[t["module"]]["source"] and t["imports"]==old[t["module"]]["imports"] and
                    t["historical_object_reuse"] is False and t["expected_output_object_identity"] is None,
                    "Exact historical dependency source; fresh object identity is not presumed")
        else:
            require(t["role"]=="new_guard_source" and t["new_subject_index"]==i-13,
                    "Exact new guard role")
            require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b",text,re.M),
                    "No new-source proof bypass")
        seen.add(t["module"])
    types=json.loads(get_blob(m["public_types"]))
    require(types["schema"]=="P196_ORIGINAL_GUARD_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["core"]["rows"])==19 and [len(x["rows"]) for x in types["new_modules"]]==[15,18,18,9],
            "Complete Core and four new public interfaces")
    drivers=[m["core_public_type_audit"]]+m["new_source_public_type_audits"]
    require(len(drivers)==5 and drivers==types["drivers"],"Exact five imported-type driver descriptors")
    for d in drivers:
        text=get_blob(d["source"]).decode("utf-8")
        require([x for x in text.splitlines() if x.startswith("#print axioms ")]==
                ["#print axioms "+name for name in d["audits"]],"Exact imported-type ordered audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No imported-type proof bypass")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EXACT_13_SOURCE_REBUILDS_PLUS_4_NEW_GUARDS",
        "selection":m["selection"],"historical_dependency_authority":m["historical_dependency_authority"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "historical_objects_copied":0,"dependency_compiler_invocations_so_far":0,
        "historical_registry_or_ledger_writes":0,"private_library_transfer_used":False})
    return m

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

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a);lean=install_runtime(m)
    imports=OUT.parent/("original-guard-empty-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready={};results=[];uninvoked=[];type_results=[]
    for index,target in enumerate(m["build_order"]):
        blockers=[x for x in target["imports"] if x not in OFFICIAL_SDK_MODULES and x not in ready]
        if blockers:
            folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
            row={"index":index,"module":target["module"],"source":target["source"],"role":target["role"],
                 "status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0}
            save(folder/"UNINVOKED.json",row);emit_cloud_files(folder);uninvoked.append(row);continue
        for name in target["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged fresh dependency "+name)
        receipt=invoke_original_guard(target,m["limits"],lean,imports,index)
        final={"index":index,"module":target["module"],"source":target["source"],"role":target["role"],
            "original":receipt,"status":receipt["status"],"usable_fresh_object":False,
            "historical_object_reused":False,"historical_registry_or_ledger_writes":0}
        if receipt["status"]=="PASS":
            dest=install_fresh_object(target,receipt,imports,index)
            descriptor=m["core_public_type_audit"] if index==12 else (
                m["new_source_public_type_audits"][index-13] if index>=13 else None)
            if descriptor is not None:
                audit=import_type_audit(descriptor,m["limits"],lean,imports,
                                        "source_"+str(index)+"_public_types")
                final["imported_type_audit"]=audit;type_results.append(audit)
                check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")
                if audit["status"]!="PASS":
                    final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()
            if final["status"]=="PASS":
                final["usable_fresh_object"]=True
                ready[target["module"]]={"object":receipt["candidate_object"],"source":target["source"],"index":index}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_CACHE_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD_FRESH_CACHE_V1",
        "historical_dependency_authority":m["historical_dependency_authority"],
        "dependency_compiler_invocations":dependency_calls,
        "rows":[{"module":t["module"],"fresh":ready[t["module"]],
                 "historical_reference":t["historical_reference"]}
                for t in m["build_order"][:13] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0,
        "automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if len(results)==17 and all(r["usable_fresh_object"] for r in results) else 1

if __name__=="__main__":
    try: exit_code=main()
    except Exception as exc:
        exit_code=1
        if OUT.exists():
            consumed=sorted(str(p.relative_to(OUT)) for p in OUT.glob("source_*/SOURCE_CONSUMED.json"))
            starts=[json.loads(p.read_bytes()) for p in sorted(OUT.glob("source_*/PROCESS_STARTED.json"))]
            save(OUT/"CONTROLLER_FAILURE.json",{"schema":"P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1",
                "error_type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
                "consumed_markers":consumed,"confirmed_process_starts":starts,
                "automatic_retry_allowed":False,"historical_registry_or_ledger_writes":0})
            if CURRENT_MANIFEST is not None:
                for i,target in enumerate(CURRENT_MANIFEST["build_order"]):
                    folder=OUT/("source_"+str(i))
                    if not (folder/"SOURCE_CONSUMED.json").exists() and not (folder/"UNINVOKED.json").exists():
                        folder.mkdir(exist_ok=True)
                        save(folder/"UNINVOKED.json",{"status":"EXPLICIT_UNINVOKED",
                            "source":target["source"],"module":target["module"],"role":target["role"],
                            "reason":"Controller stopped before this scope-entry consumption marker"})
        print("P196_ORIGINAL_GUARD_CONTROLLER_ERROR "+str(exc),flush=True)
    finally:
        if OUT.exists():
            evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
            for path in sorted(OUT.glob("*")):
                if path.is_file(): shutil.copyfile(path,evidence/path.name)
            for folder in sorted(OUT.iterdir()):
                if folder.is_dir(): emit_cloud_files(folder)
    sys.exit(exit_code)
