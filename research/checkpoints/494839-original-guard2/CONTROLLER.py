#!/usr/bin/env python3
"""Restore seven exact fresh objects and verify eight original-guard followup sources."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard2"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard2-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard2"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"cdb104820b2eebb87b8a16b7b0de622de7ec9d20","bytes":41013,"sha256":"a725d8d41f2c9fc69f23e6b34610ab12c2d0bada644e38af904ea0ba06b7e0de"}
AUTHORITY_PIN={"git_blob":"49ee23940865c996fecdabc1025de7d8fe99d806","bytes":4372,"sha256":"c84252c5bc077d8c1bcb302461ba5e55c921717e69a6b095f1a4a9059fe24663"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard2-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard2-inputs-"+os.environ["GITHUB_RUN_ID"])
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
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard2-ACTIVATE.json").read_bytes()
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
    require(m["schema"]=="P196_ORIGINAL_GUARD2_FOLLOWUP_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_SOURCE_BUILD_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES",
            "Exact measured original-guard followup scope")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged per-process native limits")
    for key in ("selection","counts","historical_dependency_authority","current_consumption_context","restoration"):
        require(m[key]==a[key],"Authority field "+key)
    require(a["dependency_cache_rebuild_authorized"] is True and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_fresh_objects_copied"]==7 and a["restored_provider_compiler_invocations"]==0 and
            a["historical_objects_copied"]==a["historical_registry_or_ledger_writes"]==0 and
            a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
            "Explicit two fresh dependency builds and six new guards")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD2_FOLLOWUP_SELECTION_V1" and
            s["build_order"]==m["build_order"] and s["counts"]==m["counts"] and
            s["limits"]==m["limits"] and s["restoration"]==m["restoration"],"Exact eight-source selection")
    history=json.loads(get_blob(m["historical_dependency_authority"]))
    require(history["status"]=="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE" and
            history["count"]==len(history["records"])==47 and history["provider_native_calls"]==0,
            "Literal historical reference only")
    old={r["module"]:r for r in history["records"]}
    ledger=json.loads(get_blob(m["current_consumption_context"]))
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==803,"Pinned earlier consumed context")
    restoration=json.loads(get_blob(m["restoration"]))
    prior=json.loads(get_blob(restoration["original_manifest"]))
    batch=json.loads(get_blob(restoration["batch"]))
    require(prior["runtime"]==m["runtime"] and prior["limits"]==m["limits"],"Same original toolchain and limits")
    require(batch["run_id"]==52932851288 and batch["head"]=="56565d7b06b2dcefe605af6047f0139a7272a8fd" and
            batch["attempt"]==1 and batch["manifest"]==restoration["original_manifest"] and
            batch["selection"]==restoration["original_selection"],"Exact prior original evidence")
    require([r["index"] for r in batch["results"]]==list(range(8)) and
            [r["status"] for r in batch["results"]]==["PASS"]*7+["REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==list(range(8,17)) and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch["uninvoked"]) and
            batch["dependency_cache_compiler_invocations"]==8 and batch["new_guard_source_compiler_invocations"]==0 and
            batch["imported_type_audit_compiler_invocations"]==0,
            "Measured seven pass, one consumed failure, nine explicit uninvoked")
    entered={r["source"]["git_blob"] for r in batch["results"]}
    uninvoked={r["index"]:r for r in batch["uninvoked"]}
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==8 and
            ids==a["source_ids"] and ids[:2]==a["dependency_cache_source_ids"] and
            ids[2:]==a["new_guard_source_ids"],"Exactly two dependency and six guard source processes")
    require(not set(ids).intersection(entered) and not set(ids[2:]).intersection(consumed),
            "No successful-provider or consumed-source reentry")
    require(m["counts"]=={"restored_fresh_objects":7,"restored_object_bytes":18150808,
        "restored_original_ordered_axioms":156,"dependency_cache_sources":2,"new_guard_sources":6,
        "source_processes_max":8,"dependency_ordered_axioms":11,"new_guard_ordered_axioms":57,
        "total_source_ordered_axioms":68,"source_bytes":57454,"imported_type_audits_max":7,
        "core_public_types":19,"new_public_types":76},"Measured followup counts")
    require(sum(t["source"]["bytes"] for t in targets)==57454 and
            sum(len(t["audits"]) for t in targets[:2])==11 and
            sum(len(t["audits"]) for t in targets[2:])==57,"Exact followup source and audit totals")
    bundle=json.loads(get_blob(m["source_bundle"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD2_EXACT_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==8,"Full eight-source carrier")
    seen={r["module"] for r in restoration["rows"]}
    require(len(seen)==7 and [r["module"] for r in restoration["rows"]]==
            [r["module"] for r in prior["build_order"][:7]],"Exact original seven cache modules")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        require(t["index"]==i and t["relative_source"]==t["module"].replace(".","/")+".lean",
                "Exact module and source path")
        require(imports_of(source)==t["imports"] and
                all(n in seen or n in OFFICIAL_SDK_MODULES for n in t["imports"]),"Closed followup source imports")
        require([x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"],
                "Exact options and ordered source audits")
        row=bundle["rows"][i]
        require(row["module"]==t["module"] and row["source"]==t["source"] and
                row["role"]==t["role"] and row["full_source"].encode("utf-8")==source,
                "Whole exact followup source")
        if i<2:
            require(t["role"]=="dependency_cache_rebuild" and t["historical_reference"]==old[t["module"]] and
                    t["historical_object_reuse"] is False and t["expected_output_object_identity"] is None,
                    "Declared fresh dependency source build, no presumed old object")
            if i==0:
                inv=json.loads(get_blob(t["import_only_repair"]))
                old_source=get_blob(inv["before"])
                require(t["original_guard1_index"]==11 and inv["after"]==t["source"] and
                        inv["before"]==prior["build_order"][11]["source"]==t["original_uninvoked_source"] and
                        old_source.startswith(inv["old_import"].encode()) and
                        source==inv["new_imports"].encode()+old_source[len(inv["old_import"].encode()):] and
                        inv["definitions_removed"]==inv["proofs_changed"]==0 and inv["limits_changed"] is False,
                        "Only the exact original DFA import prefix changed")
            else:
                require(t["original_guard1_index"]==12 and t["source"]==old[t["module"]]["source"] and
                        t["imports"]==old[t["module"]]["imports"],"Unchanged original Core source")
        else:
            require(t["role"]=="new_guard_source" and t["new_subject_index"]==i-2,"New guard role")
            require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b",text,re.M),
                    "No new-source proof bypass")
        if i<6:
            previous=uninvoked[t["original_guard1_index"]]
            require(previous["module"]==t["module"] and previous["source"]==
                    (t["original_uninvoked_source"] if i==0 else t["source"]),
                    "Prior explicit no-entry source binding")
        seen.add(t["module"])
    types=json.loads(get_blob(m["public_types"]))
    require(types["schema"]=="P196_ORIGINAL_GUARD2_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["core"]["rows"])==19 and [len(x["rows"]) for x in types["new_modules"]]==[15,18,18,9,6,10],
            "Complete Core and six guard public types")
    drivers=[m["core_public_type_audit"]]+m["new_source_public_type_audits"]
    require(len(drivers)==7 and drivers==types["drivers"] and
            m["public_type_audits_by_module"]==dict(zip([targets[1]["module"]]+[t["module"] for t in targets[2:]],drivers)),
            "Exact per-module imported-type drivers")
    for d in drivers:
        text=get_blob(d["source"]).decode("utf-8")
        require([x for x in text.splitlines() if x.startswith("#print axioms ")]==
                ["#print axioms "+name for name in d["audits"]],"Exact imported-type ordered audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No imported-type proof bypass")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EXACT_SEVEN_OBJECT_RESTORES_PLUS_EIGHT_SOURCE_BUILDS",
        "selection":m["selection"],"restoration":m["restoration"],"prior_batch":restoration["batch"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_fresh_objects_to_copy":7,"restored_provider_compiler_invocations":0,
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

def restore_original_guard1(m,imports):
    restoration_raw=get_blob(m["restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD2_EXACT_FRESH_CACHE_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]=="p196-original-guard1-exact-cloud-custody-v1" and
            inventory["run_id"]==52932851288 and inventory["job_id"]==163879659750 and
            inventory["count"]==len(inventory["members"])==81 and inventory["all_byte_verified"] is True,
            "Full authenticated original cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["members"]}
    require(len(members)==81,"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18316990341 and art["bytes"]==6116180 and
            art["sha256"]=="45fe6f6dafffefaa5e46591d8364ad33c945b9dfcbffa65add228bbf0cfe0c01" and
            run=={"run_id":52932851288,"job_id":163879659750,
                  "head":"56565d7b06b2dcefe605af6047f0139a7272a8fd","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard1-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_ARTIFACT_METADATA.json",meta)
    ready={};restored=[]
    with zipfile.ZipFile(archive) as z:
        names=[x.filename for x in z.infolist()]
        require(len(names)==len(set(names)),"No duplicate original ZIP member")
        for info in z.infolist():
            name=info.filename.rstrip("/")
            require(name and not name.startswith("/") and "\\" not in name and
                    all(part not in ("",".","..") for part in name.split("/")) and
                    not info.flag_bits & 1 and ((info.external_attr>>16)&0o170000)!=0o120000,
                    "Safe original ZIP member")
        def member(path,pin):
            info=z.getinfo(path)
            require(not info.is_dir() and info.file_size==pin["bytes"],"Exact original member length")
            return check(z.read(info),pin,"Original artifact member "+path)
        controls={}
        for key,item in r["archive_control_members"].items():
            require(members[item["path"]]==item["pin"],"Original control-member pin")
            raw=member(item["path"],item["pin"])
            require(raw==get_blob(item["pin"]),"Published and original control bytes agree")
            controls[key]=json.loads(raw)
        b=controls["batch"];cache=controls["fresh_cache"];original=controls["manifest"]
        require(b["manifest"]==r["original_manifest"] and b["selection"]==r["original_selection"] and
                len(cache["rows"])==len(r["rows"])==7 and cache["dependency_compiler_invocations"]==8,
                "Original batch/cache partition")
        for index,row in enumerate(r["rows"]):
            require(row["index"]==index and row["original_target"]==original["build_order"][index] and
                    row["original_receipt"]==b["results"][index]["original"] and
                    row["qualified_receipt"]==b["results"][index] and row["fresh_cache_row"]==cache["rows"][index],
                    "Exact original source, receipt and cache joins")
            raw={}
            for kind,path in row["archive_members"].items():
                require(members[path]==row["member_pins"][kind],"Exact original file inventory join")
                raw[kind]=member(path,row["member_pins"][kind])
            source=check(raw["source"],row["source"],"Restored original source")
            require(imports_of(source)==row["imports"] and source==get_blob(row["source"]),
                    "Exact original supplier source without recompilation")
            receipt=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
            consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
            require(receipt==row["original_receipt"] and qualified==row["qualified_receipt"] and
                    receipt["status"]==qualified["status"]=="PASS" and receipt["exit_code"]==0 and
                    receipt["adoptable_object"] is True and qualified["usable_fresh_object"] is True and
                    receipt["candidate_object"]==row["object"] and receipt["source"]==row["source"] and
                    receipt["limits"]==m["limits"] and receipt["dependency_cache_compiler_invocations"]==1 and
                    receipt["new_guard_source_compiler_invocations"]==0,"Original successful compile receipt")
            require(raw["stderr"]==b"" and
                    {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==receipt["stderr"] and
                    audits(raw["stdout"].decode("utf-8"),row["audits"])==receipt["printed_axioms"],
                    "Original exact ordered audit and stream joins")
            command=consumed["command"]
            require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                    consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                    consumed["role"]=="dependency_cache_rebuild" and consumed["reentry_allowed"] is False and
                    len(command)==6 and command[1:4]==["-j","1","-o"] and
                    command[-1]==row["original_target"]["relative_source"] and
                    Path(command[4]).name==row["module"].split(".")[-1]+".olean" and
                    started["module"]==row["module"] and started["source"]==row["source"] and
                    started["role"]=="dependency_cache_rebuild" and
                    started["dependency_cache_compiler_invocations"]==1 and
                    started["new_guard_source_compiler_invocations"]==0 and
                    isinstance(started["pid"],int) and started["pid"]>0,"Original real entry markers")
            data=check(raw["object"],row["object"],"Exact original fresh .olean")
            dest=imports/(row["module"].replace(".","/")+".olean")
            require(not dest.exists(),"No restored object replacement")
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            check(dest.read_bytes(),row["object"],"Restored fresh object readback")
            folder=OUT/("restored_"+str(index));folder.mkdir()
            for kind,value in raw.items():
                if kind!="object":
                    (folder/("ORIGINAL_"+kind.upper()+(".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
            record={"module":row["module"],"source":row["source"],"object":row["object"],
                "original_run":run,"artifact":art,"original_members":row["archive_members"],
                "member_pins":row["member_pins"],"status":"RESTORED_EXACT_PRIOR_FRESH_OBJECT",
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "historical_original37_object_identity_claim":False}
            save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
            ready[row["module"]]={"object":row["object"],"source":row["source"],"index":index,
                                  "origin":"ORIGINAL_GUARD1_FRESH_CACHE_COPIED"}
    require(len(restored)==7 and sum(x["object"]["bytes"] for x in restored)==18150808,
            "All seven exact fresh objects restored")
    save(OUT/"RESTORED_ORIGINAL_CACHE.json",{"status":"SEVEN_ORIGINAL_FRESH_OBJECTS_RESTORED",
        "restoration":m["restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard2-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_original_guard1(m,imports)
    lean=install_runtime(m)
    results=[];uninvoked=[];type_results=[]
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
                      ready[name]["object"],"Unchanged exact dependency "+name)
        receipt=invoke_original_guard(target,m["limits"],lean,imports,index)
        final={"index":index,"module":target["module"],"source":target["source"],"role":target["role"],
            "original":receipt,"status":receipt["status"],"usable_fresh_object":False,
            "historical_object_reused":False,"historical_registry_or_ledger_writes":0}
        if receipt["status"]=="PASS":
            dest=install_fresh_object(target,receipt,imports,index)
            descriptor=m["public_type_audits_by_module"].get(target["module"])
            if descriptor is not None:
                audit=import_type_audit(descriptor,m["limits"],lean,imports,
                                        "source_"+str(index)+"_public_types")
                final["imported_type_audit"]=audit;type_results.append(audit)
                check(dest.read_bytes(),receipt["candidate_object"],"Object unchanged by imported-type audit")
                if audit["status"]!="PASS":
                    final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()
            if final["status"]=="PASS":
                final["usable_fresh_object"]=True
                ready[target["module"]]={"object":receipt["candidate_object"],"source":target["source"],
                                         "index":index,"origin":"ORIGINAL_GUARD2_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD2_FRESH_CACHE_V1",
        "historical_dependency_authority":m["historical_dependency_authority"],
        "prior_fresh_object_restoration":m["restoration"],"restored_rows":restored,
        "dependency_compiler_invocations":dependency_calls,"restored_provider_compiler_invocations":0,
        "rows":[{"module":t["module"],"fresh":ready[t["module"]],
                "historical_reference":t["historical_reference"]}
                for t in m["build_order"][:2] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD2_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "restored_original_cache":restored,"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"prior_fresh_objects_copied":len(restored),
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if len(results)==8 and all(r["usable_fresh_object"] for r in results) else 1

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
