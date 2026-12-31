#!/usr/bin/env python3
"""Separate PURE3 originals; accepted objects are restored without provider recompilation."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-pure3-original1"
WORKFLOW_PATH=".github/workflows/research-494839-pure3-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-pure3"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_SEPARATE_PURE3_ORIGINAL"
MANIFEST_PIN={"git_blob":"748e05607f7787fb6336414c4737c11c2cb3c1f4","bytes":49287,"sha256":"2a9affa3da8073d33798eec1a84ab4d0bdc938be650719aede62e6d214395898"}
AUTHORITY_PIN={"git_blob":"33a5c1017f13b4c0aa146ee78a1ada36bb5a7f3f","bytes":2368,"sha256":"57f8d2c203224947f79b3b1de98d654da731a7c2f5f838201e88ef1f24a8e401"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-pure3-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-pure3-inputs-"+os.environ["GITHUB_RUN_ID"])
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

def legacy_objects(m):
    a=m["legacy_checkout_archive"]
    require(a["encoding"]=="concatenate_exact_raw_git_blob_bytes_in_index_order",
            "Exact local archive encoding")
    parts=a["parts"]
    require(len(parts)==26 and [x["index"] for x in parts]==list(range(26)),
            "Exact ordered archive parts")
    require(sum(x["bytes"] for x in parts)==a["zip"]["bytes"],
            "Archive parts total")
    mapping=json.loads(get_blob(a["equality_map"]))
    cache=json.loads(get_blob(a["cache_manifest"]))
    legacy=[r for r in m["providers"]
            if r["provider"]["kind"]=="original_partial_archive_member"]
    wanted={r["provider"]["member"]:r for r in legacy}
    mapped={r["module"]:r for r in mapping["members"]}
    require(len(legacy)==len(wanted)==len(mapped)==len(mapping["members"])==
            a["required_member_count"]==62,"Exact legacy member set")
    require(set(mapped)=={r["module"] for r in legacy},"Mapped legacy modules")
    require(sum(r["object"]["bytes"] for r in legacy)==a["required_member_bytes"]==
            mapping["current_raw_object_bytes"],"Exact legacy byte total")
    for row in legacy:
        item=mapped[row["module"]]
        member=row["provider"]["member"]
        require(item["source"]==row["source"] and item["object"]==row["object"] and
                item["current_provider"]==row["provider"] and
                item["current_destination"]==row["destination"] and
                item["checkout_archive_member"]==member,
                "Unchanged accepted legacy identity")
        archived=cache["files"][member]
        require(archived==item["checkout_member"] and
                archived["archive_type"]=="regular" and
                archived["bytes"]==row["object"]["bytes"] and
                archived["sha256"]==row["object"]["sha256"],
                "Exact old archive member equality")
    outer=OUT.parent/("native311-legacy-checkout-"+os.environ["GITHUB_RUN_ID"]+".zip")
    with outer.open("xb") as dst:
        for pin in parts:
            dst.write(get_blob(pin))
    check(outer.read_bytes(),a["zip"],"Joined local legacy ZIP")
    inner=outer.with_suffix(".tar.zst")
    with zipfile.ZipFile(outer) as zf:
        names=[x for x in zf.infolist() if Path(x.filename).name==a["inner_name"]]
        require(len(names)==1 and not names[0].is_dir() and
                names[0].file_size==a["inner"]["bytes"],"Unique bounded inner archive")
        with zf.open(names[0]) as src,inner.open("xb") as dst:
            shutil.copyfileobj(src,dst)
    check(inner.read_bytes(),a["inner"],"Local legacy inner archive")
    objects={};p=subprocess.Popen(["zstd","-d","-q","-c",str(inner)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tf:
            for member in tf:
                if member.name not in wanted: continue
                row=wanted[member.name]
                require(member.isfile() and member.size==row["object"]["bytes"],"Original member")
                require(row["module"] not in objects,"Duplicate member")
                with tf.extractfile(member) as f: data=f.read(row["object"]["bytes"]+1)
                objects[row["module"]]=check(data,row["object"],row["module"])
    finally: p.stdout.close()
    require(p.wait()==0 and len(objects)==len(wanted),"Missing original object")
    return objects

def gzip_object(row):
    p = row["provider"]
    pieces = []
    offset = 0
    for item in p["parts"]:
        require(item["index"] == len(pieces) and item["offset"] == offset,
                "Gzip part order")
        carrier = json.loads(get_blob(item["carrier"]))
        if "payload_key" in item:
            key = item["payload_key"]
            require(key in ("content", "data", "canonical_content"),
                    "Pinned gzip payload key")
            require(isinstance(carrier.get(key), str), "Gzip payload type")
            candidates = [carrier[key]]
        else:
            candidates = strings(carrier)
        matches = []
        for value in candidates:
            if len(value) < item["part"]["bytes"]:
                continue
            try:
                data = base64.b64decode("".join(value.split()), validate=True)
            except ValueError:
                continue
            if len(data) == item["part"]["bytes"] and sha(data) == item["part"]["sha256"]:
                matches.append(data)
        require(len(matches) == 1, "Unique authenticated gzip payload")
        pieces.append(check(matches[0], item["part"], "Gzip part"))
        offset += len(matches[0])
    compressed = check(b"".join(pieces), p["compressed"], "Gzip object")
    return check(gzip.decompress(compressed), row["object"], row["module"])

def accepted_receipt_record(row, document):
    p = row["provider"]
    mode = p.get("receipt_mode", "native")
    record = document
    if mode == "hosted_subject":
        subjects = document.get("subjects")
        require(isinstance(subjects, list), "Hosted subject list")
        matches = [x for x in subjects
                   if isinstance(x, dict) and x.get("module") == row["module"]]
        require(len(matches) == 1, "Unique original hosted subject")
        record = matches[0]
        require(record.get("status") == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "Hosted subject rejected")
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted subject process")
    elif mode == "hosted_envelope":
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted envelope process")
        require(record.get("encoding") == "gzip+base64", "Hosted envelope schema")
        require(record.get("module") == row["module"], "Hosted envelope module")
    else:
        require(mode == "native", "Known original receipt mode")
        require(record.get("status") == "PASS", "Provider original rejected")
    require(record.get("module") == row["module"], "Provider receipt module")
    if "source_git_blob" in record:
        source_blob = record["source_git_blob"]
    else:
        source_record = record.get("source")
        require(isinstance(source_record, dict), "Original source metadata type")
        source_blob = source_record.get("git_blob")
    require(source_blob == row["source"]["git_blob"], "Provider original source")
    if "candidate_object" in record:
        require(record.get("adoptable_object") is True, "Candidate object not adopted")
        object_record = record["candidate_object"]
        require(isinstance(object_record, dict), "Candidate object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    elif "object_sha256" in record:
        object_sha = record["object_sha256"]
        object_bytes = record.get("object_bytes")
    else:
        object_record = record.get("original_object") if mode == "hosted_envelope" else record.get("object")
        require(isinstance(object_record, dict), "Original object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    if p.get("adoptable_object_required"):
        require(record.get("adoptable_object") is True, "Explicit original adoption")
    require(object_sha == row["object"]["sha256"] and
            object_bytes == row["object"]["bytes"], "Provider raw object identity")
    return record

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

def invoke(target,limit,lean,imports,index):
    folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
    source=get_blob(target["source"])
    require(imports_of(source)==target["imports"],"New source imports")
    work=OUT.parent/("native311-source-"+str(index)+"-"+os.environ["GITHUB_RUN_ID"])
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
        "command":command,"limits":limit,"reentry_allowed":False,"unknown_outcome_requires_preservation":True})
    emit_cloud_files(folder)
    started=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("xb") as out,(folder/"STDERR.txt").open("xb") as err:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,preexec_fn=constrain,start_new_session=True)
        try: code=process.wait(timeout=limit["timeout_seconds"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    elapsed=time.monotonic()-started
    out=(folder/"STDOUT.txt").read_bytes();err=(folder/"STDERR.txt").read_bytes()
    result={"schema":"P196_SINGLE_NEW_CLOUD_ORIGINAL_V1","module":target["module"],"source":target["source"],
        "status":"TIMEOUT" if timed_out else "REJECTED","exit_code":code,"elapsed_seconds":elapsed,
        "limits":limit,"original_invocations":1,"accepted_provider_invocations":0,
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
    require(PLAN_STATUS=="ROOT_FROZEN_SEPARATE_PURE3_ORIGINAL","Disabled preparation cannot enter")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_REF")=="refs/heads/main","Activation push on main")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")
    head=os.environ["GITHUB_SHA"]
    raw=(Path(os.environ["RUNNER_TEMP"])/"pure3-ACTIVATE.json").read_bytes()
    activation=json.loads(raw)
    self_raw=Path(__file__).read_bytes()
    self_pin={"git_blob":blobsha(self_raw),"bytes":len(self_raw),"sha256":sha(self_raw)}
    authority_raw=get_blob(AUTHORITY_PIN);a=json.loads(authority_raw)
    require(a["schema"]=="P196_PURE3_SEPARATE_ORIGINAL_AUTHORITY_V1" and
            a["status"]=="ROOT_FROZEN_SEPARATE_PURE3_ORIGINAL" and
            a["execution_authorized"] is True,"Explicit Root authority")
    expected={"schema":"P196_PURE3_ACTIVATION_V1","status":"ROOT_ACTIVATED","task":TASK,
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
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_PURE3_MINIMAL_MANIFEST_V1" and m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_COMPILE_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES",
            "Exact result scope")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged native limits")
    for key in ("selection","canonical_registry","canonical_consumption","parallel_native67_selection","current_root_adoption"):
        require(m[key]==a[key],"Authority data join "+key)
    require(a["automatic_retry_allowed"] is False and a["accepted_provider_source_invocations"]==0 and
            a["separate_official_object_checker"] is False and a["scope_is_disjoint_from_native67"] is True,
            "Execution qualification")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    registry=json.loads(get_blob(m["canonical_registry"]))
    ledger=json.loads(get_blob(m["canonical_consumption"]))
    parallel=json.loads(get_blob(m["parallel_native67_selection"]))
    require(selection["schema"]=="P196_PURE3_EXACT_SOURCE_SELECTION_V1" and
            selection["subjects"]==m["subjects"] and selection["limits"]==m["limits"],
            "Full source selection equality")
    require(len(registry)==len({r["module"] for r in registry})==1103,"Current accepted baseline")
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==800,"Current consumed baseline")
    require(len(parallel["subjects"])==53,"Disjoint original67 selection")
    ids=[s["source"]["git_blob"] for s in m["subjects"]]
    require(ids==a["source_ids"] and len(ids)==len(set(ids))==3 and
            sum(s["source"]["bytes"] for s in m["subjects"])==185751 and
            sum(len(s["audits"]) for s in m["subjects"])==40,"Exact three original subjects")
    require(not set(ids).intersection(consumed) and
            not set(ids).intersection(s["source"]["git_blob"] for s in parallel["subjects"]) and
            not set(ids).intersection(r["source"]["git_blob"] for r in registry),
            "No original or accepted-provider retry")
    by_module={r["module"]:r for r in registry}
    require([r["module"] for r in m["providers"]]==a["provider_modules"] and
            m["provider_count"]==len(m["providers"])==6,"Exact six providers")
    seen=set()
    for row in m["providers"]:
        require(row==by_module[row["module"]],"Whole canonical provider row")
        require(all(n in OFFICIAL_SDK_MODULES or n in seen for n in row["imports"]),
                "Topological accepted dependency closure")
        require(row["provider"]["kind"] in ("original_partial_archive_member","retained_gzip_carriers"),
                "Reviewed carrier kinds")
        seen.add(row["module"])
    for i,target in enumerate(m["subjects"]):
        source=get_blob(target["source"]).decode("utf-8")
        require(target["index"]==i and target["relative_source"]==target["module"].replace(".","/")+".lean",
                "Source module path")
        require(imports_of(source.encode())==target["imports"] and
                all(n in seen or n in OFFICIAL_SDK_MODULES for n in target["imports"]),"Minimal source imports")
        require([x for x in source.splitlines() if x.startswith("set_option ")]==target["options"],
                "Literal source options")
        require([x for x in source.splitlines() if x.startswith("#print axioms ")]==
                target["literal_ordered_audits"],"Literal source audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b",source,re.M),
                "No proof bypass")
    types=json.loads(get_blob(m["source_type_contracts"]))
    require(types["schema"]=="P196_PURE3_IMPORTED_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["providers"])==67 and [len(x["rows"]) for x in types["subjects"]]==[40,41,54],
            "Whole public type contract scope")
    descriptors=[m["provider_public_type_audit"]]+m["subject_public_type_audits"]
    require(len(descriptors)==4,"Exact four import audit drivers")
    for i,d in enumerate(descriptors):
        driver=get_blob(d["source"]).decode("utf-8")
        require(d["source"]==types["drivers"][i]["source"] and
                d["audits"]==types["drivers"][i]["ordered_axioms"],"Pinned public type driver")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver,re.M),
                "No audit-driver proof bypass")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EXACT_3_SUBJECT_6_PROVIDER_INPUTS",
        "selection":m["selection"],"registry":m["canonical_registry"],"consumption":m["canonical_consumption"],
        "parallel_selection":m["parallel_native67_selection"],"public_types":m["source_type_contracts"],
        "original_source_invocations":0})
    return m,registry


def legacy_subset_objects(m,registry):
    a=m["legacy_checkout_archive"]
    require(a["encoding"]=="concatenate_exact_raw_git_blob_bytes_in_index_order","Retained archive encoding")
    parts=a["parts"]
    require(len(parts)==26 and [x["index"] for x in parts]==list(range(26)) and
            sum(x["bytes"] for x in parts)==a["zip"]["bytes"],"Ordered archive parts")
    mapping=json.loads(get_blob(a["equality_map"]));cache=json.loads(get_blob(a["cache_manifest"]))
    mapped={x["module"]:x for x in mapping["members"]};registered={x["module"]:x for x in registry}
    require(len(mapped)==len(mapping["members"])==a["required_member_count"]==62,
            "Preserved whole62 mapping authority")
    require(sum(x["object"]["bytes"] for x in mapping["members"])==a["required_member_bytes"]==
            mapping["current_raw_object_bytes"]==25589064,"Whole62 byte total")
    for item in mapping["members"]:
        row=registered[item["module"]];member=item["checkout_archive_member"]
        require(item["source"]==row["source"] and item["object"]==row["object"] and
                item["current_provider"]==row["provider"] and item["current_destination"]==row["destination"] and
                member==row["provider"]["member"],"Whole62 accepted identity equality")
        archived=cache["files"][member]
        require(archived==item["checkout_member"] and archived["archive_type"]=="regular" and
                archived["bytes"]==row["object"]["bytes"] and archived["sha256"]==row["object"]["sha256"],
                "Whole62 old member equality")
    selected=[r for r in m["providers"] if r["provider"]["kind"]=="original_partial_archive_member"]
    wanted={r["provider"]["member"]:r for r in selected}
    require(len(selected)==len(wanted)==5 and all(r["module"] in mapped for r in selected),
            "Exact five-member subset")
    outer=INPUTS/"retained-legacy.zip"
    with outer.open("xb") as dst:
        for pin in parts: dst.write(get_blob(pin))
    check(outer.read_bytes(),a["zip"],"Joined retained legacy ZIP")
    inner=INPUTS/"retained-legacy.tar.zst"
    with zipfile.ZipFile(outer) as zf:
        names=[x for x in zf.infolist() if Path(x.filename).name==a["inner_name"]]
        require(len(names)==1 and not names[0].is_dir() and names[0].file_size==a["inner"]["bytes"],
                "Unique bounded inner archive")
        with zf.open(names[0]) as src,inner.open("xb") as dst: shutil.copyfileobj(src,dst)
    check(inner.read_bytes(),a["inner"],"Retained inner archive identity")
    objects={};process=subprocess.Popen(["zstd","-d","-q","-c",str(inner)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tf:
            for member in tf:
                if member.name not in wanted: continue
                row=wanted[member.name]
                require(member.isfile() and member.size==row["object"]["bytes"],"Exact original member")
                require(row["module"] not in objects,"No duplicate member")
                with tf.extractfile(member) as stream:
                    objects[row["module"]]=check(stream.read(row["object"]["bytes"]+1),row["object"],row["module"])
    finally: process.stdout.close()
    require(process.wait()==0 and set(objects)=={r["module"] for r in selected},"All five accepted copies")
    save(OUT/"LEGACY_SUBSET_RECEIPT.json",{"schema":"P196_PURE3_EXACT_LEGACY_SUBSET_V1",
        "whole_mapping":a["equality_map"],"whole_mapping_count":62,"selected_count":5,
        "selected_modules":[r["module"] for r in selected],"whole_zip":a["zip"],"parts":parts,
        "accepted_provider_invocations":0})
    return objects

def restore_subset(m,registry):
    dest=OUT.parent/("pure3-provider-imports-"+os.environ["GITHUB_RUN_ID"]);dest.mkdir(exist_ok=False)
    old=legacy_subset_objects(m,registry);rows=[]
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"]))==row["imports"],"Accepted source import identity")
        require(row["destination"]==row["module"].replace(".","/")+".olean","Canonical provider destination")
        p=row["provider"]
        if p["kind"]=="original_partial_archive_member":
            data=old[row["module"]]
            require(p["original143"]["source_sha256"]==row["source"]["sha256"] and
                    p["original143"][".olean"]["sha256"]==row["object"]["sha256"] and
                    p["original143"][".olean"]["bytes"]==row["object"]["bytes"],"Original143 accepted binding")
        else:
            require(p["kind"]=="retained_gzip_carriers","Exact Boundary transport")
            data=gzip_object(row);receipt_raw=get_blob(p["receipt"])
            accepted_receipt_record(row,json.loads(receipt_raw))
            (OUT/"BOUNDARY_ORIGINAL_RECEIPT.json").write_bytes(receipt_raw)
        path=dest/row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()),"Provider destination confinement")
        path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data);path.chmod(0o444)
        rows.append({"module":row["module"],"source":row["source"],"object":row["object"],
                     "mode":"0444","provider":p["kind"]})
    save(OUT/"RESTORE_RECEIPT.json",{"status":"EXACT_ACCEPTED_COPIES","objects":rows,
        "accepted_compiler_invocations":0,"accepted_kernel_replays":0})
    return dest

def import_type_audit(d,limit,lean,imports,label):
    folder=OUT/label;folder.mkdir(exist_ok=False);source=get_blob(d["source"])
    work=OUT.parent/("pure3-"+label+"-"+os.environ["GITHUB_RUN_ID"])
    path=work/d["relative_source"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
    (folder/"AUDIT.lean.txt").write_bytes(source);obj=folder/"Audit.olean"
    command=[str(lean),"-j","1","-o",str(obj),d["relative_source"]]
    env=dict(os.environ)
    for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)
    env["LEAN_PATH"]=str(imports);env["LEAN_NUM_THREADS"]="1"
    def constrain():
        resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))
    save(folder/"AUDIT_ENTRY.json",{"schema":"P196_PURE3_IMPORT_TYPE_AUDIT_ENTRY_V1",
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
    receipt={"schema":"P196_PURE3_IMPORTED_PUBLIC_TYPE_AUDIT_V1",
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


def main():
    global CURRENT_MANIFEST
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    authority=activation_guard();m,registry=validate_inputs(authority);CURRENT_MANIFEST=m
    lean=install_runtime(m);imports=restore_subset(m,registry)
    provider_audit=import_type_audit(m["provider_public_type_audit"],m["limits"],
                                     lean,imports,"provider_public_types")
    require(provider_audit["status"]=="PASS","Imported provider public types and ordered axioms")
    results=[]
    for index,target in enumerate(m["subjects"]):
        original=invoke(target,m["limits"],lean,imports,index)
        final={"index":index,"module":target["module"],"source":target["source"],
            "original":original,"status":original["status"],"adoptable_after_imported_types":False,
            "original_source_invocations":1,"accepted_provider_source_invocations":0}
        if original["status"]=="PASS":
            source_object=OUT/("source_"+str(index))/(target["module"].split(".")[-1]+".olean")
            data=check(source_object.read_bytes(),original["candidate_object"],"Original candidate")
            audit_imports=OUT.parent/("pure3-audit-imports-"+str(index)+"-"+os.environ["GITHUB_RUN_ID"])
            shutil.copytree(imports,audit_imports)
            own_object=audit_imports/(target["module"].replace(".","/")+".olean")
            own_object.parent.mkdir(parents=True,exist_ok=True);own_object.write_bytes(data);own_object.chmod(0o444)
            final["imported_type_audit"]=import_type_audit(m["subject_public_type_audits"][index],
                m["limits"],lean,audit_imports,"source_"+str(index)+"_public_types")
            check(own_object.read_bytes(),original["candidate_object"],"Unchanged imported candidate")
            check(source_object.read_bytes(),original["candidate_object"],"Unchanged original candidate")
            if final["imported_type_audit"]["status"]=="PASS":
                final["status"]="PASS";final["adoptable_after_imported_types"]=True
            else: final["status"]="IMPORT_TYPE_AUDIT_REJECTED"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_PURE3_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":[],
        "original_source_invocations":3,"accepted_provider_source_invocations":0,
        "provider_public_type_audit":provider_audit,"automatic_retry_allowed":False,
        "separate_official_object_checker":False})
    return 0 if all(r["adoptable_after_imported_types"] for r in results) else 1

if __name__=="__main__":
    try: exit_code=main()
    except Exception as exc:
        exit_code=1
        if OUT.exists():
            consumed=sorted(str(p.relative_to(OUT)) for p in OUT.glob("source_*/SOURCE_CONSUMED.json"))
            save(OUT/"CONTROLLER_FAILURE.json",{"schema":"P196_PURE3_CONTROLLER_FAILURE_V1",
                "error_type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
                "consumed_markers":consumed,"automatic_retry_allowed":False,"accepted_provider_source_invocations":0})
            if CURRENT_MANIFEST is not None:
                for i,target in enumerate(CURRENT_MANIFEST["subjects"]):
                    folder=OUT/("source_"+str(i))
                    if not (folder/"SOURCE_CONSUMED.json").exists():
                        folder.mkdir(exist_ok=True)
                        save(folder/"UNINVOKED.json",{"status":"EXPLICIT_UNINVOKED",
                            "source":target["source"],"module":target["module"],
                            "reason":"Controller stopped before this source's consumption marker"})
        print("P196_PURE3_CONTROLLER_ERROR "+str(exc),flush=True)
    finally:
        if OUT.exists():
            evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
            for path in sorted(OUT.glob("*")):
                if path.is_file(): shutil.copyfile(path,evidence/path.name)
            for folder in sorted(OUT.iterdir()):
                if folder.is_dir(): emit_cloud_files(folder)
    sys.exit(exit_code)
