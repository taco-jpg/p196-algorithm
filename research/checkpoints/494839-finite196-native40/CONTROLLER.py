#!/usr/bin/env python3
"""Copy203 existing qualified Lean4.19 providers; verify only the manifest-selected frozen source and full-type pairs."""
import base64, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
WORKFLOW_PATH=".github/workflows/research-494839-finite196-native40-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-finite196-native40"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
MANIFEST_PIN={"git_blob":"e92973210755d667e57138ba68d8311cb716a332","bytes":225707,"sha256":"8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"}
EXPECTED_COUNTS={"copied_providers":208,"copied_object_bytes":119365528,"new_sources":7,"source_bytes":98242,"drivers":7,"driver_bytes":15199,"public_types":21,"ordered_audits":21}
CURRENT_CONSUMED_COUNT=1152
EXPECTED_RUNTIME=json.loads(r"""{"hydration_pin":{"git_blob":"d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba","bytes":1367,"sha256":"51ceb93ebbdd9b9362a0b2d47d30c9e21f89e8f44a94de5ae03c87d9869c4f2a"},"original_result_pin":{"git_blob":"770e671f24a4684ec3a45cb271126d7339249a75","bytes":12685,"sha256":"dad2967eeb63c15bde943fe309cc19781e9f6df2b4790840d19d468471688174"},"version":"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)","archive":{"bytes":343842845,"filename":"OFFICIAL_LEAN_4_19_0.tar.zst","sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe","source":"same single official release download"},"official_asset_id":250981932,"official_url":"https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst","executable":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"},"stdlib":"Supplied by the exact official archive; no external package build is required by this selected import cone."}""")
OFFICIAL_SDK_MODULES=("Std","Lean","Lean.Elab.Tactic.Omega")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-finite196-native40-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("finite196-native40-inputs-"+os.environ["GITHUB_RUN_ID"])
TOKEN=os.environ.get("GITHUB_TOKEN","")
BLOB_CACHE={}
EMITTED_CLOUD_FILES=set()
TRANSPORT_EVENT_COUNT=0
CURRENT_MANIFEST=None
CURRENT_ACTIVATION=None
PUBLICATION_COUNTS={"blob_creates":0,"tree_creates":0}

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
    require(isinstance(pin["bytes"],int) and 0<=pin["bytes"]<=64*1024**2,"Bounded input")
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



def identity(raw):
    return {"git_blob": blobsha(raw), "bytes": len(raw), "sha256": sha(raw)}
def encode_json(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
def select_path(value, path):
    for key in path:
        value = value[key]
    return value
def emit_cloud_files(folder):
    # Full current bytes stay in OUT; the log records compact identities.
    for path in sorted(folder.rglob("*")):
        if not path.is_file():
            continue
        name = str(path.relative_to(OUT))
        if name in EMITTED_CLOUD_FILES:
            continue
        print("P196_FINITE196_FILE_CHECKPOINT " + json.dumps(
            {"path": name, "pin": identity(path.read_bytes())}, sort_keys=True), flush=True)
        EMITTED_CLOUD_FILES.add(name)
def write_api(path, value):
    require(path in ("git/blobs", "git/trees"), "Immutable evidence publication only")
    data = json.dumps(value, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + path,
        method="POST", data=data, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "p196-finite196-native40-evidence"})
    with OPENER.open(req, timeout=180) as response:
        raw = response.read(33554433)
    require(len(raw) <= 33554432, "Bounded evidence API response")
    return json.loads(raw)
def publish_blob(raw):
    pin = identity(raw)
    result = write_api("git/blobs", {"encoding": "base64",
        "content": base64.b64encode(raw).decode("ascii")})
    require(result["sha"] == pin["git_blob"], "Published exact immutable blob")
    PUBLICATION_COUNTS["blob_creates"] += 1
    return pin
def activation_guard():
    global CURRENT_ACTIVATION
    require(os.environ["GITHUB_REPOSITORY"] == REPO, "Exact repository")
    require(os.environ["GITHUB_EVENT_NAME"] == "push", "Push activation")
    require(os.environ["GITHUB_REF"] == "refs/heads/main", "Main activation")
    require(os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
        os.environ["GITHUB_RUN_NUMBER"] == "1", "First attempt and first run only")
    head = os.environ["GITHUB_SHA"]
    raw = content_at(ACTIVATION_PATH, head)
    a = json.loads(raw)
    require(a["schema"] == "P196_FINITE196_NATIVE40_ACTIVATION_V1" and
        a["status"] == "ROOT_ACTIVATED_FIXED_FRESH_SOURCES", "Exact activation")
    require(a["controller"] == identity(Path(__file__).read_bytes()), "Executed controller pin")
    require(a["manifest"] == MANIFEST_PIN, "Frozen manifest pin")
    require(a["automatic_retry_allowed"] is False, "No automatic compiler retry")
    commit = api_json("/repos/" + REPO + "/commits/" + head)
    require([p["sha"] for p in commit["parents"]] == [a["stage_commit"]], "Sole stage parent")
    require(len(commit["files"]) == 1, "Sole activation change")
    change = commit["files"][0]
    require(change["filename"] == ACTIVATION_PATH and change["status"] == "added" and
        change["sha"] == identity(raw)["git_blob"], "Exact added activation file")
    check(content_at(CHECKPOINT_ROOT + "/CONTROLLER.py", a["stage_commit"]),
        a["controller"], "Prepared controller")
    check(content_at(CHECKPOINT_ROOT + "/MANIFEST.json", a["stage_commit"]),
        MANIFEST_PIN, "Prepared manifest")
    check(content_at(WORKFLOW_PATH, a["stage_commit"]), a["workflow"], "Prepared workflow")
    release = json.loads(get_blob(a["release"]))
    require(release["status"] == "ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH" and
        release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN and
        release["workflow"] == a["workflow"] and release["peer"] == a["peer"],
        "Reviewed frozen Root release")
    peer = json.loads(get_blob(a["peer"]))
    require(peer["status"] == "CLOSED_COMPACT_FINITE196_NATIVE40_CONTROL" and
        peer["subject"]["controller"] == a["controller"] and
        peer["subject"]["manifest"] == MANIFEST_PIN and
        peer["subject"]["workflow"] == a["workflow"] and peer["findings"] == [],
        "Independent executable control peer")
    save(OUT / "ACTIVATE.json", a)
    save(OUT / "ACTIVATION_CUSTODY.json", {"activation": identity(raw),
        "head": head, "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
        "run_number": 1, "stage_commit": a["stage_commit"],
        "controller": a["controller"], "workflow": a["workflow"],
        "manifest": a["manifest"], "release": a["release"], "peer": a["peer"],
        "activation_only_added_file": True})
    CURRENT_ACTIVATION = a
    return a

def validate_inputs():
    global CURRENT_MANIFEST
    raw = get_blob(MANIFEST_PIN)
    m = json.loads(raw)
    require(m["schema"] == "P196_FINITE196_NATIVE40_MANIFEST_V1" and
        m["repository"] == REPO and m["checkpoint_root"] == CHECKPOINT_ROOT and
        m["workflow_path"] == WORKFLOW_PATH and m["activation_path"] == ACTIVATION_PATH,
        "Exact batch identity")
    zero25 = json.loads(get_blob(m["baseline"]["native25_zero_entry_closure"]))
    require(zero25 == {"schema":"P196_NATIVE25_ROOT_ZERO_ENTRY_CLOSURE_V1","status":"ROOT_CLOSED_ORIGINAL_TRANSPORT_FAILURE_ZERO_SOURCE_ENTRY","origin":{"id":53210162018,"head":"0cef8340a0993190040656e2c4911c0b01500be8","stage":"c8f6e49727ef8981b0d406a32eacb2b4fa997e3e","attempt":1,"run_number":1,"job_name":"preserve-original-bytes","source_step":"Copy164 exact existing objects and verify frozen fresh Lean sources","job_id":164776929222},"activation_receipt":{"git_blob":"0f92ba6722d8359255bc4c5f3a94522798f3eb53","bytes":3795,"sha256":"4f5c86ae5d4aeebeaf51275d5692af842c8772b1018286e8325c74f4f49d2803"},"observer":{"git_blob":"131cf36c0713e051b49647fb15b5bdc1e2d9cf42","bytes":29366,"sha256":"cd38e985611d83171014eb2452031bc7e9072dcf2dd9277fb251b890a173a5c3"},"plan":{"git_blob":"147bcb3ac5de1db7997684ba854894fbd12a33fa","bytes":269690,"sha256":"69186c29d7edf8667c78236081a903ebdee457bf30dd54d4cb99ebeb95c7634f"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_input":{"git_blob":"a0906742c50c5487576e32e24cfcb39af213e163","bytes":31856,"sha256":"a1125db774f865a9a4d8cdeec3bcde17020557f39651f6db60d33de0f5a91c2d"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"original_result":{"git_blob":"20e597f44662d2cfe2ea6f163393016c9b19790f","bytes":1108,"sha256":"1bf4a51e303324db551669b33ab4171c0d7d2bf299af89f3df31e7039a9bc8dc"},"inventory":{"git_blob":"2b1b6ee3971750b60c4aa80bd529b8b6d34e8f41","bytes":3452,"sha256":"d9913f9290e5ba6643d9791e5cc7c5694e8e34c9a81ec8f088e0014fe2a01e12"},"custody":{"git_blob":"855c135adff7c6d82fa32460680f04501f6b04e3","bytes":7166,"sha256":"5dccc5f76e4dd41fa51393f752b1416939f39fe2e721d247eceaafacb670e087"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"original_log":{"git_blob":"0e9ac1b0211922b3658a67df309d2ca655d79035","bytes":9247,"sha256":"c12052a76fe39c97ac5154eeac8a0a8a8c30e2a3c390c0313d8740faff0583df"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"transport":{"git_blob":"b9b669a3cdfde021f0d03b43823aa36cd02d2085","bytes":419,"sha256":"8b7fb3d103dec97267f48fc3a2fea84e3d372b5b9a46e3b68e0b185dfe4b7ee9"},"failure":{"git_blob":"2c6170755a0857894a9fedbabe8e404214ca2918","bytes":2237,"sha256":"52168534ea93962cf6af2d3b8484a36f4ac7d5b7e206639c99b1a1cef33a6b5e"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":False},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":False},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":False},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":False},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":False}],"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"qualification":"The original run stopped at a GitHub HTTP500 while copying an already-qualified provider object. Exact original member bytes prove all five sources unentered. This closes the failed original run without changing provider or consumption authority. A separately bound recovery batch may attempt these same still-fresh source identities; no prior compiler or original endpoint is replayed.","findings":[]}, "Exact Root-closed original Native25 zero-entry history; authority unchanged")
    require(m["counts"] == EXPECTED_COUNTS, "Frozen complete batch counts")
    require(m["limits"] == {"timeout_seconds": 1200,
        "address_space_bytes": 6442450944, "jobs": 1}, "Same resource limits")
    require(m["runtime"] == EXPECTED_RUNTIME, "Same official Lean4.19 runtime")
    require(m["official_sdk_modules"] == list(OFFICIAL_SDK_MODULES),
        "Exact reviewed official SDK modules")
    mounted = json.loads(get_blob(m["baseline"]["qualified106"]))
    prior = json.loads(get_blob(m["baseline"]["actual98"]))
    require(prior["schema"] == "P196_ACTUAL98_QUALIFIED_PROVIDER_TABLE_V1" and
        prior["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE3_PARTITION_ADOPTED" and
        len(prior["providers"]) == 98 and prior["counts"]["total_object_bytes"] == 54315488 and
        prior["adoption"] == m["baseline"]["adoption"] and
        prior["current1004"] == m["baseline"]["current1004"],
        "Literal current98 original qualification")
    require(mounted["schema"] == "P196_QUALIFIED106_PROVIDER_TABLE_V1" and
        mounted["status"] == "ROOT_EXTENDED_EXISTING_QUALIFIED_PROVIDER_TABLE_NO_REEXECUTION" and
        mounted["retained_actual98"] == m["baseline"]["actual98"] and
        mounted["adoption"] == m["baseline"]["adoption"] and
        mounted["current1004"] == m["baseline"]["current1004"] and
        mounted["providers"][:98] == prior["providers"] and
        len(mounted["providers"]) == 106 and
        mounted["counts"]["total_object_bytes"] == 60504424 and
        mounted["counts"]["new_mathematical_admissions"] == 0,
        "Exact qualified106 existing-provider extension")
    old_motif = json.loads(get_blob(mounted["archived_motif_mount"]))
    old_modular = json.loads(get_blob(mounted["archived_modular_recovery"]))
    require(mounted["providers"][98:103] == old_motif["providers"] and
        len(old_motif["providers"]) == 5 and old_motif["compiler_invocations"] == 0 and
        old_modular["status"] == "THREE_EXACT_ARCHIVED_OBJECTS_RECOVERED_NO_LEAN_EXECUTION" and
        old_modular["lean_invocations"] == old_modular["ref_updates"] == 0 and
        len(old_modular["restored"]) == 3,
        "Five original motif suppliers and three byte-only recovered suppliers")
    modular_rows = mounted["providers"][103:]
    require(len(modular_rows) == 3 and
        all(p["module"] == r["module"] and p["source"] == r["source"] and
            p["object"] == r["object"] and p["provider_compiler_invocations"] == 0 and
            p["imported_type_audit_invocations"] == 0 and p["new_full_public_type_credit"] == 0
            for p, r in zip(modular_rows, old_modular["restored"])),
        "Original modular source/object qualification retained")
    prior_adoption = json.loads(get_blob(m["baseline"]["adoption"]))
    require(prior_adoption["status"] ==
        "VERIFIED_COMPLETE_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS" and
        prior_adoption["origin"]["run_id"] == 53127317652 and
        prior_adoption["provider_count_after_admission"] == 98 and
        prior_adoption["findings"] == [] and
        len(prior_adoption["source_and_type_admissions"]) == 4 and
        len(prior_adoption["rejected_sources"]) == 0,
        "Actual native3 complete qualification retained")
    prior_consumption = json.loads(get_blob(m["baseline"]["current1004"]))
    require(prior_consumption["schema"] == "P196_CURRENT_ORIGINAL1004_CONSUMPTION_V1" and
        prior_consumption["status"] == "ROOT_ADOPTED_CURRENT_EXACT1004" and
        prior_consumption["native3_adoption"] == m["baseline"]["adoption"] and
        prior_consumption["count"] == 1004 and
        len(set(prior_consumption["excluded_source_ids"])) == 1004,
        "Literal prior current1004 consumed identities")
    failure_adoption = json.loads(get_blob(m["baseline"]["native4_adoption"]))
    require(failure_adoption["schema"] == "P196_FINITE196_NATIVE4_ROOT_ADOPTION_V1" and
        failure_adoption["status"] == "ROOT_ADOPTED_COMPLETE_FAILURE_PARTITION_ZERO_ADMISSIONS" and
        failure_adoption["origin"]["run_id"] == 53132028288 and
        failure_adoption["prior_adoption"] == m["baseline"]["adoption"] and
        failure_adoption["qualified_providers"] == m["baseline"]["qualified106"] and
        failure_adoption["findings"] == [] and
        failure_adoption["source_and_type_admissions"] == [] and
        failure_adoption["provider_count_after_admission"] == 106 and
        failure_adoption["consumed"] == failure_adoption["rejected_sources"] and
        len(failure_adoption["consumed"]) == 2 and
        len(failure_adoption["uninvoked"]) == 2,
        "Exact actual Native4 failure partition retained")
    previous = json.loads(get_blob(m["baseline"]["current1006"]))
    expected_consumed = sorted(set(prior_consumption["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in failure_adoption["consumed"]})
    require(previous["schema"] == "P196_CURRENT_ORIGINAL1006_CONSUMPTION_V1" and
        previous["status"] == "ROOT_ADOPTED_CURRENT_EXACT1006" and
        previous["prior_context"] == m["baseline"]["current1004"] and
        previous["native4_adoption"] == m["baseline"]["native4_adoption"] and
        previous["entered_native4"] == failure_adoption["consumed"] and
        previous["native4_uninvoked"] == failure_adoption["uninvoked"] and
        previous["count"] == 1006 and
        previous["excluded_source_ids"] == expected_consumed and
        len(expected_consumed) == 1006,
        "Exact current1006 consumed identities")
    current_adoption = json.loads(get_blob(m["baseline"]["native5_adoption"]))
    require(current_adoption["schema"] == "P196_FINITE196_NATIVE5_ROOT_ADOPTION_V1" and
        current_adoption["status"] == "VERIFIED_COMPLETE_PARTITION_THREE_SOURCE_AND_TYPE_ADMISSIONS_ONE_REJECTION" and
        current_adoption["origin"]["run_id"] == 53134764104 and
        current_adoption["prior_adoption"] == m["baseline"]["native4_adoption"] and
        current_adoption["prior_qualified106"] == m["baseline"]["qualified106"] and
        current_adoption["findings"] == [] and
        len(current_adoption["source_and_type_admissions"]) == 3 and
        len(current_adoption["rejected_sources"]) == 1 and
        len(current_adoption["consumed"]) == 4 and current_adoption["uninvoked"] == [] and
        current_adoption["provider_count_after_admission"] == 109,
        "Exact actual Native5 three-pass one-rejection partition")
    current_providers = json.loads(get_blob(m["baseline"]["actual109"]))
    require(current_providers["schema"] == "P196_ACTUAL109_QUALIFIED_PROVIDER_TABLE_V1" and
        current_providers["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE5_PARTITION_ADOPTED" and
        current_providers["retained_qualified106"] == m["baseline"]["qualified106"] and
        current_providers["adoption"] == m["baseline"]["native5_adoption"] and
        current_providers["current1010"] == m["baseline"]["current1010"] and
        current_providers["providers"][:106] == mounted["providers"] and
        current_providers["providers"][106:] == current_adoption["source_and_type_admissions"] and
        len(current_providers["providers"]) == 109 and
        current_providers["counts"]["total_object_bytes"] == 61307688 and
        current_providers["binary_full_readback"] == m["baseline"]["binary_full_readback"],
        "Exact actual109 original provider scopes")
    current = json.loads(get_blob(m["baseline"]["current1010"]))
    current_ids = sorted(set(previous["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in current_adoption["consumed"]})
    require(current["schema"] == "P196_CURRENT_ORIGINAL1010_CONSUMPTION_V1" and
        current["status"] == "ROOT_ADOPTED_CURRENT_EXACT1010" and
        current["prior_context"] == m["baseline"]["current1006"] and
        current["native5_adoption"] == m["baseline"]["native5_adoption"] and
        current["entered_native5"] == current_adoption["consumed"] and
        current["native5_uninvoked"] == current_adoption["uninvoked"] and
        current["count"] == 1010 and
        current["excluded_source_ids"] == current_ids and len(current_ids) == 1010,
        "Exact current1010 consumed source identities")
    latest_adoption = json.loads(get_blob(m["baseline"]["native6_adoption"]))
    require(latest_adoption["schema"] == "P196_FINITE196_NATIVE6_ROOT_ADOPTION_V1" and
        latest_adoption["status"] == "VERIFIED_COMPLETE_NATIVE6_PARTITION" and
        latest_adoption["origin"]["run_id"] == 53138552122 and
        latest_adoption["origin"]["job_id"] == 164550882147 and
        latest_adoption["prior_adoption"] == m["baseline"]["native5_adoption"] and
        latest_adoption["prior_actual109"] == m["baseline"]["actual109"] and
        latest_adoption["findings"] == [] and latest_adoption["complete_batch"] is True and
        len(latest_adoption["source_and_type_admissions"]) == 7 and
        len(latest_adoption["consumed"]) == 7 and
        latest_adoption["rejected_sources"] == latest_adoption["uninvoked"] ==
        latest_adoption["unresolved_sources"] == latest_adoption["no_source_entry"] == [] and
        latest_adoption["original_provider_count"] == 109 and
        latest_adoption["provider_count_after_admission"] == 116 and
        latest_adoption["provider_recompilations"] == 0 and
        latest_adoption["binary_full_readback"] == m["baseline"]["native6_member_readback"],
        "Exact actual Native6 seven-source complete admission")
    require([r["source"] for r in latest_adoption["consumed"]] ==
        [r["source"] for r in latest_adoption["source_and_type_admissions"]] and
        sum(r["public_types"] for r in latest_adoption["source_and_type_admissions"]) == 80 and
        sum(len(r["ordered_source_audits"]) for r in
            latest_adoption["source_and_type_admissions"]) == 45,
        "Exact entered Native6 identities and original full-type qualification")
    latest_providers = json.loads(get_blob(m["baseline"]["actual116"]))
    require(latest_providers["schema"] == "P196_ACTUAL116_QUALIFIED_PROVIDER_TABLE_V1" and
        latest_providers["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE6_PARTITION_ADOPTED" and
        latest_providers["retained_actual109"] == m["baseline"]["actual109"] and
        latest_providers["adoption"] == m["baseline"]["native6_adoption"] and
        latest_providers["current1017"] == m["baseline"]["current1017"] and
        latest_providers["providers"][:109] == current_providers["providers"] and
        latest_providers["providers"][109:] == latest_adoption["source_and_type_admissions"] and
        len(latest_providers["providers"]) == 116 and
        latest_providers["counts"]["total_object_bytes"] == 66441208 and
        latest_providers["binary_full_readback"] == {
            "prior109": m["baseline"]["binary_full_readback"],
            "native6": m["baseline"]["native6_member_readback"]},
        "Exact actual116 retained original provider scopes")
    latest = json.loads(get_blob(m["baseline"]["current1017"]))
    latest_ids = sorted(set(current["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in latest_adoption["consumed"]})
    require(latest["schema"] == "P196_CURRENT_ORIGINAL1017_CONSUMPTION_V1" and
        latest["status"] == "ROOT_ADOPTED_CURRENT_EXACT1017" and
        latest["prior_context"] == m["baseline"]["current1010"] and
        latest["native6_adoption"] == m["baseline"]["native6_adoption"] and
        latest["entered_native6"] == latest_adoption["consumed"] and
        latest["native6_uninvoked"] == latest_adoption["uninvoked"] and
        latest["native6_unresolved"] == latest_adoption["unresolved_sources"] and
        latest["native6_no_source_entry"] == latest_adoption["no_source_entry"] and
        latest["count"] == 1017 and
        latest["excluded_source_ids"] == latest_ids and
        len(set(latest_ids)) == 1017,
        "Exact current1017 source-consumption union")
    ratification = json.loads(get_blob(m["baseline"]["native6_ratification"]))
    require(ratification["schema"] == "P196_FINITE196_NATIVE6_ROOT_RATIFICATION_V1" and
        ratification["status"] == "ROOT_ADOPTED_COMPLETE_SEVEN_SOURCE_AND_TYPE_PASS_PARTITION" and
        ratification["adoption"] == m["baseline"]["native6_adoption"] and
        ratification["current1017"] == m["baseline"]["current1017"] and
        ratification["actual116"] == m["baseline"]["actual116"] and
        ratification["actual_observer"] == latest_adoption["observer_result"] and
        ratification["member_readback"] == m["baseline"]["native6_member_readback"] and
        ratification["findings"] == [],
        "Root Native6 ratification of exact saved observation")
    next_adoption = json.loads(get_blob(m["baseline"]["native7_adoption"]))
    require(next_adoption["schema"] == "P196_FINITE196_NATIVE7_ROOT_ADOPTION_V1" and
        next_adoption["status"] == "VERIFIED_COMPLETE_NATIVE7_PARTITION" and
        next_adoption["origin"]["run_id"] == 53143451248 and
        next_adoption["origin"]["job_id"] == 164566200286 and
        next_adoption["prior_adoption"] == m["baseline"]["native6_adoption"] and
        next_adoption["prior_actual116"] == m["baseline"]["actual116"] and
        next_adoption["findings"] == [] and next_adoption["complete_batch"] is True and
        len(next_adoption["source_and_type_admissions"]) == 2 and
        len(next_adoption["consumed"]) == 4 and len(next_adoption["rejected_sources"]) == 2 and
        next_adoption["uninvoked"] == next_adoption["unresolved_sources"] ==
        next_adoption["no_source_entry"] == [] and
        next_adoption["original_provider_count"] == 116 and
        next_adoption["provider_count_after_admission"] == 118 and
        next_adoption["provider_recompilations"] == 0 and
        next_adoption["binary_full_readback"] == m["baseline"]["native7_member_readback"],
        "Exact actual Native7 two-admission partial-success partition")
    require([r["status"] for r in next_adoption["source_dispositions"]] == [
            "SOURCE_PASS_TYPE_REJECTED", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in next_adoption["source_and_type_admissions"]] == [
            "P196.OriginalMotifPrefixCycle", "P196.OriginalMotifPositiveReturn"] and
        sum(r["public_types"] for r in next_adoption["source_and_type_admissions"]) == 15 and
        sum(len(r["ordered_source_audits"]) for r in
            next_adoption["source_and_type_admissions"]) == 8,
        "Original source-PASS/type-rejected distinction and exact two full-type admissions")
    next_providers = json.loads(get_blob(m["baseline"]["actual118"]))
    require(next_providers["schema"] == "P196_ACTUAL118_QUALIFIED_PROVIDER_TABLE_V1" and
        next_providers["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE7_PARTITION_ADOPTED" and
        next_providers["retained_actual116"] == m["baseline"]["actual116"] and
        next_providers["adoption"] == m["baseline"]["native7_adoption"] and
        next_providers["current1021"] == m["baseline"]["current1021"] and
        next_providers["providers"][:116] == latest_providers["providers"] and
        next_providers["providers"][116:] == next_adoption["source_and_type_admissions"] and
        len(next_providers["providers"]) == 118 and
        next_providers["counts"]["total_object_bytes"] == 66979016 and
        next_providers["binary_full_readback"] == {
            "prior116": latest_providers["binary_full_readback"],
            "native7": m["baseline"]["native7_member_readback"]},
        "Exact actual118 retained original provider scopes")
    next_current = json.loads(get_blob(m["baseline"]["current1021"]))
    next_ids = sorted(set(latest["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in next_adoption["consumed"]})
    require(next_current["schema"] == "P196_CURRENT_ORIGINAL1021_CONSUMPTION_V1" and
        next_current["status"] == "ROOT_ADOPTED_CURRENT_EXACT1021" and
        next_current["prior_context"] == m["baseline"]["current1017"] and
        next_current["native7_adoption"] == m["baseline"]["native7_adoption"] and
        next_current["entered_native7"] == next_adoption["consumed"] and
        next_current["native7_uninvoked"] == next_adoption["uninvoked"] and
        next_current["native7_unresolved"] == next_adoption["unresolved_sources"] and
        next_current["native7_no_source_entry"] == next_adoption["no_source_entry"] and
        next_current["count"] == 1021 and
        next_current["excluded_source_ids"] == next_ids and
        len(set(next_ids)) == 1021,
        "Exact current1021 source-consumption union")
    ratification7 = json.loads(get_blob(m["baseline"]["native7_ratification"]))
    require(ratification7["schema"] == "P196_FINITE196_NATIVE7_ROOT_RATIFICATION_V1" and
        ratification7["status"] == "ROOT_ADOPTED_EXACT_NATIVE7_PARTITION" and
        ratification7["adoption"] == m["baseline"]["native7_adoption"] and
        ratification7["current1021"] == m["baseline"]["current1021"] and
        ratification7["actual118"] == m["baseline"]["actual118"] and
        ratification7["observation"] == next_adoption["observer_result"] and
        ratification7["observer_peer"] == next_adoption["observer_peer"] and
        ratification7["complete_current_member_readback"] == m["baseline"]["native7_member_readback"] and
        ratification7["counts"] == {"prior_providers": 116, "admitted": 2, "providers": 118,
            "entered": 4, "rejected": 2, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1021, "new_public_types": 15,
            "new_ordered_audits": 8} and
        ratification7["provider_object_bytes"] == 66979016 and
        ratification7["actual_observer_invocations"] == ratification7["actual_adopter_invocations"] ==
        ratification7["actual_original_log_acquisitions"] == 1,
        "Root Native7 ratification of exact saved observation")
    adoption8 = json.loads(get_blob(m["baseline"]["native8_adoption"]))
    require(adoption8["schema"] == "P196_FINITE196_NATIVE8_ROOT_ADOPTION_V1" and
        adoption8["status"] == "VERIFIED_COMPLETE_NATIVE8_PARTITION" and
        adoption8["origin"]["run_id"] == 53146616323 and
        adoption8["origin"]["job_id"] == 164576174716 and
        adoption8["prior_adoption"] == m["baseline"]["native7_adoption"] and
        adoption8["prior_actual118"] == m["baseline"]["actual118"] and
        adoption8["findings"] == [] and adoption8["complete_batch"] is True and
        len(adoption8["source_and_type_admissions"]) == 3 and
        len(adoption8["consumed"]) == 4 and len(adoption8["rejected_sources"]) == 1 and
        adoption8["uninvoked"] == adoption8["unresolved_sources"] ==
        adoption8["no_source_entry"] == [] and
        adoption8["original_provider_count"] == 118 and
        adoption8["provider_count_after_admission"] == 121 and
        adoption8["provider_recompilations"] == 0 and
        adoption8["new_original_object_bytes"] == 1531616 and
        adoption8["binary_full_readback"] == m["baseline"]["native8_member_readback"],
        "Exact original Native8 three-admission partition")
    require([r["status"] for r in adoption8["source_dispositions"]] == [
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption8["source_and_type_admissions"]] == [
            "P196.OriginalMotifCycleBudget", "P196.OriginalMotifFourObstruction",
            "P196.OriginalModNinePhase"] and
        sum(r["public_types"] for r in adoption8["source_and_type_admissions"]) == 12 and
        sum(len(r["ordered_source_audits"]) for r in adoption8["source_and_type_admissions"]) == 11,
        "Exactly three original source and full-type admissions")
    providers9 = json.loads(get_blob(m["baseline"]["actual121"]))
    require(providers9["schema"] == "P196_ACTUAL121_QUALIFIED_PROVIDER_TABLE_V1" and
        providers9["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE8_PARTITION_ADOPTED" and
        providers9["retained_actual118"] == m["baseline"]["actual118"] and
        providers9["adoption"] == m["baseline"]["native8_adoption"] and
        providers9["current1025"] == m["baseline"]["current1025"] and
        providers9["providers"][:118] == next_providers["providers"] and
        providers9["providers"][118:] == adoption8["source_and_type_admissions"] and
        len(providers9["providers"]) == 121 and
        providers9["counts"]["total_object_bytes"] == 68510632 and
        providers9["binary_full_readback"] == {
            "prior118": next_providers["binary_full_readback"],
            "native8": m["baseline"]["native8_member_readback"]},
        "Exact original118 rows plus three qualified Native8 objects")
    current9 = json.loads(get_blob(m["baseline"]["current1025"]))
    ids9 = sorted(set(next_current["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption8["consumed"]})
    require(current9["schema"] == "P196_CURRENT_ORIGINAL1025_CONSUMPTION_V1" and
        current9["status"] == "ROOT_ADOPTED_CURRENT_EXACT1025" and
        current9["prior_context"] == m["baseline"]["current1021"] and
        current9["native8_adoption"] == m["baseline"]["native8_adoption"] and
        current9["entered_native8"] == adoption8["consumed"] and
        current9["entered_native8_count"] == 4 and
        current9["native8_uninvoked"] == adoption8["uninvoked"] and
        current9["native8_unresolved"] == adoption8["unresolved_sources"] and
        current9["native8_no_source_entry"] == adoption8["no_source_entry"] and
        current9["count"] == 1025 and
        current9["excluded_source_ids"] == ids9 and
        len(set(ids9)) == 1025,
        "Exact current1025 source-consumption union")
    ratification8 = json.loads(get_blob(m["baseline"]["native8_ratification"]))
    require(ratification8["schema"] == "P196_FINITE196_NATIVE8_ROOT_RATIFICATION_V1" and
        ratification8["status"] == "ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION" and
        ratification8["authority"] == {
            "adoption": m["baseline"]["native8_adoption"],
            "current1025": m["baseline"]["current1025"],
            "actual121": m["baseline"]["actual121"]} and
        ratification8["prior_authority"] == {
            "adoption": m["baseline"]["native7_adoption"],
            "current1021": m["baseline"]["current1021"],
            "actual118": m["baseline"]["actual118"],
            "ratification": m["baseline"]["native7_ratification"]} and
        [ratification8["original"][k] for k in ("run_id", "job_id", "head", "stage")] ==
        [adoption8["origin"][k] for k in ("run_id", "job_id", "head", "stage")] and
        ratification8["original"]["inventory"] == adoption8["inventory"] and
        ratification8["verification"]["actual_observation"] == adoption8["observer_result"] and
        ratification8["verification"]["actual_input"] == adoption8["observer_input"] and
        ratification8["verification"]["observer"] == adoption8["observer"] and
        ratification8["verification"]["plan"] == adoption8["observer_plan"] and
        ratification8["verification"]["observer_peer"] == adoption8["observer_peer"] and
        ratification8["verification"]["custody"] == adoption8["custody"] and
        ratification8["verification"]["member_readback"] == m["baseline"]["native8_member_readback"] and
        ratification8["verification"]["comparisons"] == adoption8["comparisons"] == 743 and
        ratification8["verification"]["findings"] == 0 and
        ratification8["verification"]["actual_observer_invocations"] ==
        ratification8["verification"]["actual_data_adopter_invocations"] ==
        ratification8["verification"]["original_log_acquisitions"] == 1 and
        ratification8["counts"] == {"prior_providers": 118, "admitted": 3, "providers": 121,
            "entered": 4, "rejected": 1, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1025, "new_public_types": 12,
            "new_ordered_audits": 11, "new_object_bytes": 1531616,
            "qualified_object_bytes": 68510632},
        "Root Native8 ratification of exact saved observation and complete member custody")
    adoption9 = json.loads(get_blob(m["baseline"]["native9_adoption"]))
    require(adoption9["schema"] == "P196_FINITE196_NATIVE9_ROOT_ADOPTION_V1" and
        adoption9["status"] == "VERIFIED_COMPLETE_NATIVE9_PARTITION" and
        adoption9["origin"]["run_id"] == 53150372278 and
        adoption9["origin"]["job_id"] == 164587973515 and
        adoption9["prior_adoption"] == m["baseline"]["native8_adoption"] and
        adoption9["prior_actual121"] == m["baseline"]["actual121"] and
        adoption9["findings"] == [] and adoption9["complete_batch"] is True and
        len(adoption9["source_and_type_admissions"]) == 3 and
        len(adoption9["consumed"]) == 4 and len(adoption9["rejected_sources"]) == 1 and
        adoption9["uninvoked"] == adoption9["unresolved_sources"] ==
        adoption9["no_source_entry"] == [] and
        adoption9["original_provider_count"] == 121 and
        adoption9["provider_count_after_admission"] == 124 and
        adoption9["provider_recompilations"] == 0 and
        adoption9["new_original_object_bytes"] == 1006584 and
        adoption9["binary_full_readback"] == m["baseline"]["native9_member_readback"],
        "Exact original Native9 three-admission partition")
    require([r["status"] for r in adoption9["source_dispositions"]] == [
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_REJECTED", "SOURCE_AND_TYPE_PASS_CANDIDATE"] and
        [r["module"] for r in adoption9["source_and_type_admissions"]] == [
            "P196.OriginalMotif196PeriodBound", "P196.OriginalMotifWidthBudget",
            "P196.OriginalMotifStateCount"] and
        sum(r["public_types"] for r in adoption9["source_and_type_admissions"]) == 14 and
        sum(len(r["ordered_source_audits"]) for r in adoption9["source_and_type_admissions"]) == 14,
        "Exactly three original source and full-type admissions")
    providers10 = json.loads(get_blob(m["baseline"]["actual124"]))
    require(providers10["schema"] == "P196_ACTUAL124_QUALIFIED_PROVIDER_TABLE_V1" and
        providers10["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE9_PARTITION_ADOPTED" and
        providers10["retained_actual121"] == m["baseline"]["actual121"] and
        providers10["adoption"] == m["baseline"]["native9_adoption"] and
        providers10["current1029"] == m["baseline"]["current1029"] and
        providers10["providers"][:121] == providers9["providers"] and
        providers10["providers"][121:] == adoption9["source_and_type_admissions"] and
        len(providers10["providers"]) == 124 and
        providers10["counts"]["total_object_bytes"] == 69517216 and
        providers10["binary_full_readback"] == {
            "prior121": providers9["binary_full_readback"],
            "native9": m["baseline"]["native9_member_readback"]},
        "Exact original121 rows plus three qualified Native9 objects")
    current10 = json.loads(get_blob(m["baseline"]["current1029"]))
    ids10 = sorted(set(current9["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption9["consumed"]})
    require(current10["schema"] == "P196_CURRENT_ORIGINAL1029_CONSUMPTION_V1" and
        current10["status"] == "ROOT_ADOPTED_CURRENT_EXACT1029" and
        current10["prior_context"] == m["baseline"]["current1025"] and
        current10["native9_adoption"] == m["baseline"]["native9_adoption"] and
        current10["entered_native9"] == adoption9["consumed"] and
        current10["entered_native9_count"] == 4 and
        current10["native9_uninvoked"] == adoption9["uninvoked"] and
        current10["native9_unresolved"] == adoption9["unresolved_sources"] and
        current10["native9_no_source_entry"] == adoption9["no_source_entry"] and
        current10["count"] == 1029 and
        current10["excluded_source_ids"] == ids10 and
        len(set(ids10)) == 1029,
        "Exact current1029 source-consumption union")
    ratification9 = json.loads(get_blob(m["baseline"]["native9_ratification"]))
    require(ratification9["schema"] == "P196_FINITE196_NATIVE9_ROOT_RATIFICATION_V1" and
        ratification9["status"] == "ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION" and
        ratification9["authority"] == {
            "adoption": m["baseline"]["native9_adoption"],
            "current1029": m["baseline"]["current1029"],
            "actual124": m["baseline"]["actual124"]} and
        ratification9["prior_authority"] == {
            "adoption": m["baseline"]["native8_adoption"],
            "current1025": m["baseline"]["current1025"],
            "actual121": m["baseline"]["actual121"],
            "ratification": m["baseline"]["native8_ratification"]} and
        [ratification9["original"][k] for k in ("run_id", "job_id", "head", "stage")] ==
        [adoption9["origin"][k] for k in ("run_id", "job_id", "head", "stage")] and
        ratification9["original"]["inventory"] == adoption9["inventory"] and
        ratification9["verification"]["actual_observation"] == adoption9["observer_result"] and
        ratification9["verification"]["actual_input"] == adoption9["observer_input"] and
        ratification9["verification"]["observer"] == adoption9["observer"] and
        ratification9["verification"]["plan"] == adoption9["observer_plan"] and
        ratification9["verification"]["observer_peer"] == adoption9["observer_peer"] and
        ratification9["verification"]["custody"] == adoption9["custody"] and
        ratification9["verification"]["member_readback"] == m["baseline"]["native9_member_readback"] and
        ratification9["verification"]["comparisons"] == adoption9["comparisons"] == 743 and
        ratification9["verification"]["findings"] == 0 and
        ratification9["verification"]["actual_observer_invocations"] ==
        ratification9["verification"]["actual_data_adopter_invocations"] ==
        ratification9["verification"]["original_log_acquisitions"] == 1 and
        ratification9["counts"] == {"prior_providers": 121, "admitted": 3, "providers": 124,
            "entered": 4, "rejected": 1, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1029, "new_public_types": 14,
            "new_ordered_audits": 14, "new_object_bytes": 1006584,
            "qualified_object_bytes": 69517216},
        "Root Native9 ratification of exact saved observation and complete member custody")
    adoption10 = json.loads(get_blob(m["baseline"]["native10_adoption"]))
    require(adoption10["schema"] == "P196_FINITE196_NATIVE10_ROOT_ADOPTION_V1" and
        adoption10["status"] == "VERIFIED_COMPLETE_NATIVE10_PARTITION" and
        adoption10["origin"]["run_id"] == 53154469552 and
        adoption10["origin"]["job_id"] == 164600849323 and
        adoption10["prior_adoption"] == m["baseline"]["native9_adoption"] and
        adoption10["prior_actual124"] == m["baseline"]["actual124"] and
        adoption10["findings"] == [] and adoption10["complete_batch"] is True and
        len(adoption10["source_and_type_admissions"]) == 3 and
        len(adoption10["consumed"]) == 4 and len(adoption10["rejected_sources"]) == 1 and
        adoption10["uninvoked"] == adoption10["unresolved_sources"] ==
        adoption10["no_source_entry"] == [] and
        adoption10["original_provider_count"] == 124 and
        adoption10["provider_count_after_admission"] == 127 and
        adoption10["provider_recompilations"] == 0 and
        adoption10["new_original_object_bytes"] == 1324088 and
        adoption10["binary_full_readback"] == m["baseline"]["native10_member_readback"],
        "Exact original Native10 three-admission partition")
    require([r["status"] for r in adoption10["source_dispositions"]] == [
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption10["source_and_type_admissions"]] == [
            "P196.OriginalMotifPortBalance", "P196.OriginalMotifCarryBudget",
            "P196.OriginalMotifPotentialLoss"] and
        sum(r["public_types"] for r in adoption10["source_and_type_admissions"]) == 22 and
        sum(len(r["ordered_source_audits"]) for r in adoption10["source_and_type_admissions"]) == 18,
        "Exactly three original source and full-type admissions")
    providers11 = json.loads(get_blob(m["baseline"]["actual127"]))
    require(providers11["schema"] == "P196_ACTUAL127_QUALIFIED_PROVIDER_TABLE_V1" and
        providers11["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE10_PARTITION_ADOPTED" and
        providers11["retained_actual124"] == m["baseline"]["actual124"] and
        providers11["adoption"] == m["baseline"]["native10_adoption"] and
        providers11["current1033"] == m["baseline"]["current1033"] and
        providers11["providers"][:124] == providers10["providers"] and
        providers11["providers"][124:] == adoption10["source_and_type_admissions"] and
        len(providers11["providers"]) == 127 and
        providers11["counts"]["total_object_bytes"] == 70841304 and
        providers11["binary_full_readback"] == {
            "prior124": providers10["binary_full_readback"],
            "native10": m["baseline"]["native10_member_readback"]},
        "Exact original124 rows plus three qualified Native10 objects")
    current11 = json.loads(get_blob(m["baseline"]["current1033"]))
    ids11 = sorted(set(current10["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption10["consumed"]})
    require(current11["schema"] == "P196_CURRENT_ORIGINAL1033_CONSUMPTION_V1" and
        current11["status"] == "ROOT_ADOPTED_CURRENT_EXACT1033" and
        current11["prior_context"] == m["baseline"]["current1029"] and
        current11["native10_adoption"] == m["baseline"]["native10_adoption"] and
        current11["entered_native10"] == adoption10["consumed"] and
        current11["entered_native10_count"] == 4 and
        current11["native10_uninvoked"] == adoption10["uninvoked"] and
        current11["native10_unresolved"] == adoption10["unresolved_sources"] and
        current11["native10_no_source_entry"] == adoption10["no_source_entry"] and
        current11["count"] == 1033 and
        current11["excluded_source_ids"] == ids11 and
        len(set(ids11)) == 1033,
        "Exact current1033 source-consumption union")
    ratification10 = json.loads(get_blob(m["baseline"]["native10_ratification"]))
    require(ratification10["schema"] == "P196_FINITE196_NATIVE10_ROOT_RATIFICATION_V1" and
        ratification10["status"] == "ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION" and
        ratification10["authority"] == {
            "adoption": m["baseline"]["native10_adoption"],
            "current1033": m["baseline"]["current1033"],
            "actual127": m["baseline"]["actual127"]} and
        ratification10["prior_authority"] == {
            "adoption": m["baseline"]["native9_adoption"],
            "current1029": m["baseline"]["current1029"],
            "actual124": m["baseline"]["actual124"],
            "ratification": m["baseline"]["native9_ratification"]} and
        [ratification10["original"][k] for k in ("run_id", "job_id", "head", "stage")] ==
        [adoption10["origin"][k] for k in ("run_id", "job_id", "head", "stage")] and
        ratification10["original"]["inventory"] == adoption10["inventory"] and
        ratification10["verification"]["actual_observation"] == adoption10["observer_result"] and
        ratification10["verification"]["actual_input"] == adoption10["observer_input"] and
        ratification10["verification"]["observer"] == adoption10["observer"] and
        ratification10["verification"]["plan"] == adoption10["observer_plan"] and
        ratification10["verification"]["observer_peer"] == adoption10["observer_peer"] and
        ratification10["verification"]["custody"] == adoption10["custody"] and
        ratification10["verification"]["member_readback"] == m["baseline"]["native10_member_readback"] and
        ratification10["verification"]["comparisons"] == adoption10["comparisons"] == 743 and
        ratification10["verification"]["findings"] == 0 and
        ratification10["verification"]["actual_observer_invocations"] ==
        ratification10["verification"]["actual_data_adopter_invocations"] ==
        ratification10["verification"]["original_log_acquisitions"] == 1 and
        ratification10["counts"] == {"prior_providers": 124, "admitted": 3, "providers": 127,
            "entered": 4, "rejected": 1, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1033, "new_public_types": 22,
            "new_ordered_audits": 18, "new_object_bytes": 1324088,
            "qualified_object_bytes": 70841304},
        "Root Native10 ratification of exact saved observation and complete member custody")
    adoption12 = json.loads(get_blob(m["baseline"]["native12_adoption"]))
    require(adoption12["schema"] == "P196_FINITE196_NATIVE12_ROOT_ADOPTION_V1" and
        adoption12["status"] == "VERIFIED_COMPLETE_NATIVE12_PARTITION" and
        adoption12["origin"]["run_id"] == 53158405951 and
        adoption12["origin"]["job_id"] == 164613153941 and
        adoption12["prior_actual127"] == m["baseline"]["actual127"] and
        adoption12["prior_adoption"] == m["baseline"]["native10_adoption"] and
        adoption12["findings"] == [] and adoption12["complete_batch"] is True and
        adoption12["comparisons"] == 571 and
        len(adoption12["source_and_type_admissions"]) == 2 and
        len(adoption12["consumed"]) == 3 and len(adoption12["rejected_sources"]) == 1 and
        adoption12["uninvoked"] == adoption12["unresolved_sources"] ==
        adoption12["no_source_entry"] == [] and
        adoption12["original_provider_count"] == 127 and
        adoption12["provider_count_after_admission"] == 129 and
        adoption12["provider_recompilations"] == 0 and
        adoption12["new_original_object_bytes"] == 1734744 and
        adoption12["binary_full_readback"] == m["baseline"]["native12_member_readback"],
        "Exact original Native12 two-admission partition")
    require([r["status"] for r in adoption12["source_dispositions"]] == [
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED",
            "SOURCE_AND_TYPE_PASS_CANDIDATE"] and
        [r["module"] for r in adoption12["source_and_type_admissions"]] == [
            "P196.OriginalMotifGainResidue", "P196.OriginalMotifPositiveMass"] and
        sum(r["public_types"] for r in adoption12["source_and_type_admissions"]) == 5 and
        sum(len(r["ordered_source_audits"]) for r in adoption12["source_and_type_admissions"]) == 5,
        "Exactly two original source and full-type admissions")
    history11 = adoption12["historical_native11_pre_entry"]
    require(history11["closure"] == m["baseline"]["native11_pre_entry_closure"] and
        history11["status"] == "CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY" and
        all(history11[k] == 0 for k in ("source_entries", "type_entries", "admissions",
            "consumption_delta", "actual_observer_invocations")) and
        history11["retained_authority"] == {
            "adoption": m["baseline"]["native10_adoption"],
            "actual127": m["baseline"]["actual127"], "current1033": m["baseline"]["current1033"]},
        "Historical Native11 zero-entry closure confers no source or type credit")
    providers12 = json.loads(get_blob(m["baseline"]["actual129"]))
    require(providers12["schema"] == "P196_ACTUAL129_QUALIFIED_PROVIDER_TABLE_V1" and
        providers12["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE12_PARTITION_ADOPTED" and
        providers12["retained_actual127"] == m["baseline"]["actual127"] and
        providers12["adoption"] == m["baseline"]["native12_adoption"] and
        providers12["current1036"] == m["baseline"]["current1036"] and
        providers12["providers"][:127] == providers11["providers"] and
        providers12["providers"][127:] == adoption12["source_and_type_admissions"] and
        len(providers12["providers"]) == 129 and
        providers12["counts"]["total_object_bytes"] == 72576048 and
        providers12["binary_full_readback"] == {
            "prior127": providers11["binary_full_readback"],
            "native12": m["baseline"]["native12_member_readback"]},
        "First127 literal rows plus two original Native12 admitted objects")
    current12 = json.loads(get_blob(m["baseline"]["current1036"]))
    ids12 = sorted(set(current11["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption12["consumed"]})
    require(current12["schema"] == "P196_CURRENT_ORIGINAL1036_CONSUMPTION_V1" and
        current12["status"] == "ROOT_ADOPTED_CURRENT_EXACT1036" and
        current12["prior_context"] == m["baseline"]["current1033"] and
        current12["prior_count"] == 1033 and
        current12["native12_adoption"] == m["baseline"]["native12_adoption"] and
        current12["native12_observation"] == adoption12["observer_result"] and
        current12["native12_inventory"] == adoption12["inventory"] and
        current12["entered_native12"] == adoption12["consumed"] and
        current12["entered_native12_count"] == 3 and
        current12["native12_uninvoked"] == adoption12["uninvoked"] and
        current12["native12_unresolved"] == adoption12["unresolved_sources"] and
        current12["native12_no_source_entry"] == adoption12["no_source_entry"] and
        current12["count"] == 1036 and
        current12["excluded_source_ids"] == ids12 and
        len(set(ids12)) == 1036,
        "Exact current1036 union of actually entered Native12 source identities")
    ratification12 = json.loads(get_blob(m["baseline"]["native12_ratification"]))
    require(ratification12["schema"] == "P196_FINITE196_NATIVE12_ROOT_RATIFICATION_V1" and
        ratification12["status"] == "ROOT_ADOPTED_ACTUAL129_CURRENT1036" and
        ratification12["adoption"] == m["baseline"]["native12_adoption"] and
        ratification12["providers"] == m["baseline"]["actual129"] and
        ratification12["current"] == m["baseline"]["current1036"] and
        ratification12["observer"] == adoption12["observer_result"] and
        ratification12["observer_peer"] == adoption12["observer_peer"] and
        ratification12["findings"] == [] and
        all(r["pass"] is True for r in ratification12["checks"]) and
        ratification12["counts"] == {"providers": 129, "object_bytes": 72576048,
            "consumed": 3, "admissions": 2, "rejected": 1, "public_types": 5,
            "audits": 5, "exclusions": 1036} and
        ratification12["no_new_provider_execution"] == 0,
        "Root ratification of original Native12 observation and exact provider union")
    held_adoption = json.loads(get_blob(m["baseline"]["held_base_safety_adoption"]))
    require(held_adoption["schema"] == "P196_HELD_BASE_SAFETY_TYPE1_ROOT_ADOPTION_V1" and
        held_adoption["status"] == "ROOT_ADOPTED_ORIGINAL_SOURCE_AND_SEPARATE_CORRECTED_FULL_TYPES" and
        held_adoption["prior_actual129"] == m["baseline"]["actual129"] and
        held_adoption["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        held_adoption["prior_native12_ratification"] == m["baseline"]["native12_ratification"] and
        held_adoption["current1036"] == m["baseline"]["current1036"] and
        held_adoption["findings"] == [] and all(r["pass"] is True for r in held_adoption["checks"]) and
        held_adoption["prior_provider_scopes_unchanged"] is True and
        held_adoption["provider_count_after_admission"] == 130 and
        held_adoption["new_original_object_bytes"] == 214488 and
        all(held_adoption[k] == 0 for k in ("source_consumption_delta",
            "source_recompilations", "provider_recompilations", "old_failed_type_credit")) and
        len(held_adoption["source_and_type_admissions"]) == 1 and
        held_adoption["verifier"] == m["baseline"]["held_base_safety_verifier"] and
        held_adoption["verifier_peer"] == m["baseline"]["held_base_safety_verifier_peer"] and
        held_adoption["actual_observation"] == m["baseline"]["held_base_safety_observation"] and
        held_adoption["current_member_readback"] == m["baseline"]["held_base_safety_member_readback"],
        "Separate actual corrected-type admission with no source replay or consumption")
    held = held_adoption["source_and_type_admissions"][0]
    require(held["module"] == "P196.OriginalMotifBaseSafety" and
        held["status"] == "ACTUAL_ORIGINAL_SOURCE_AND_SEPARATE_CORRECTED_TYPES_PASS" and
        held["source"]["git_blob"] == "d5d0fcf78282c1146b5cb0e6ae32027e420ef565" and
        held["object"]["git_blob"] == "f9e5d2bd08ddf3ad97511a0676e912d6bdb38b4b" and
        held["object"]["bytes"] == 214488 and
        held["driver"]["git_blob"] == "e48e4c2cf02154d1c868498dc442766d24588c52" and
        held["source_authority"]["adoption"] == m["baseline"]["native7_adoption"] and
        held["source_authority"]["complete_subject_evidence"] == next_adoption["selected_source_evidence"][0] and
        held["original_object_member"]["pin"] == held["object"] and
        held["original_run"]["run_id"] == 53143451248 and
        held["original_run"]["job_id"] == 164566200286 and
        held["imported_type_original_run"]["run_id"] == 53157969285 and
        held["imported_type_original_run"]["job_id"] == 164611789595 and
        held["public_types"] == 11 and held["structure_fields"] == 4 and
        held["ordered_source_audits"] == held["ordered_type_audits"] and
        len(held["ordered_type_audits"]) == 5 and
        all(held[k] == 0 for k in ("source_consumption_delta", "source_recompilations",
            "provider_recompilations", "old_failed_driver_credit")) and
        held["source"]["git_blob"] in ids12,
        "Literal original Native7 source proof and distinct corrected full-type origin")
    providers13 = json.loads(get_blob(m["baseline"]["actual130"]))
    require(providers13["schema"] == "P196_ACTUAL130_QUALIFIED_PROVIDER_TABLE_V1" and
        providers13["status"] == "ACTUAL_NATIVE12_AND_HELD_BASE_SAFETY_CORRECTED_TYPE_ADOPTED" and
        providers13["retained_actual129"] == m["baseline"]["actual129"] and
        providers13["adoption"] == m["baseline"]["held_base_safety_adoption"] and
        providers13["native12_adoption"] == m["baseline"]["native12_adoption"] and
        providers13["current1036"] == m["baseline"]["current1036"] and
        providers13["providers"][:129] == providers12["providers"] and
        providers13["providers"][129:] == [held] and
        len(providers13["providers"]) == 130 and
        providers13["counts"]["total_object_bytes"] == 72790536 and
        sum(r["object"]["bytes"] for r in providers13["providers"]) == 72790536 and
        providers13["binary_full_readback"] == {
            "prior129": providers12["binary_full_readback"],
            "held_original_source": held_adoption["original_source_readback"],
            "corrected_type": held_adoption["current_member_readback"]},
        "First129 literal provider rows plus the separately qualified BaseSafety object")
    held_ratification = json.loads(get_blob(m["baseline"]["held_base_safety_ratification"]))
    require(held_ratification["schema"] == "P196_ACTUAL130_ROOT_RATIFICATION_V1" and
        held_ratification["status"] == "ROOT_ADOPTED_ACTUAL130_CURRENT1036" and
        held_ratification["providers"] == m["baseline"]["actual130"] and
        held_ratification["held_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        held_ratification["native12_adoption"] == m["baseline"]["native12_adoption"] and
        held_ratification["current1036"] == m["baseline"]["current1036"] and
        held_ratification["counts"] == providers13["counts"] and
        held_ratification["first129_rows_literal"] is True and
        held_ratification["source_consumption_delta"] == 0 and
        held_ratification["source_and_type_origins"] == {
            "source": held["original_run"], "corrected_type": held["imported_type_original_run"]} and
        held_ratification["findings"] == [],
        "Root ratification preserves both real origins and unchanged current1036")
    adoption13 = json.loads(get_blob(m["baseline"]["native13_adoption"]))
    require(adoption13["schema"] == "P196_FINITE196_NATIVE13_ROOT_ADOPTION_V1" and
        adoption13["status"] == "VERIFIED_COMPLETE_NATIVE13_PARTITION" and
        adoption13["origin"]["run_id"] == 53162233034 and
        adoption13["origin"]["job_id"] == 164625192905 and
        adoption13["prior_actual130"] == m["baseline"]["actual130"] and
        adoption13["prior_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption13["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption13["findings"] == [] and adoption13["complete_batch"] is True and
        adoption13["comparisons"] == 1006 and
        len(adoption13["source_and_type_admissions"]) == 5 and
        len(adoption13["consumed"]) == 5 and
        adoption13["rejected_sources"] == adoption13["uninvoked"] ==
        adoption13["unresolved_sources"] == adoption13["no_source_entry"] == [] and
        adoption13["original_provider_count"] == 130 and
        adoption13["provider_count_after_admission"] == 135 and
        adoption13["prior_provider_scopes_unchanged"] is True and
        adoption13["provider_recompilations"] == 0 and
        adoption13["new_original_object_bytes"] == 2355504 and
        adoption13["binary_full_readback"] == m["baseline"]["native13_member_readback"],
        "Exact original Native13 five-admission partition")
    require([r["status"] for r in adoption13["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE"] * 5 and
        [r["module"] for r in adoption13["source_and_type_admissions"]] == [
            "P196.OriginalMotifOuterLoss", "P196.OriginalMotifHighWindow",
            "P196.OriginalMotifSquare", "P196.OriginalMotifSquareSafety",
            "P196.OriginalMotifSquareCycle"] and
        sum(r["public_types"] for r in adoption13["source_and_type_admissions"]) == 24 and
        sum(len(r["ordered_source_audits"]) for r in adoption13["source_and_type_admissions"]) == 22,
        "Five exact original source and complete imported-type admissions")
    current13 = json.loads(get_blob(m["baseline"]["current1041"]))
    ids13 = sorted(set(current12["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption13["consumed"]})
    require(current13["schema"] == "P196_CURRENT_ORIGINAL1041_CONSUMPTION_V1" and
        current13["status"] == "ROOT_ADOPTED_CURRENT_EXACT1041" and
        current13["prior_context"] == m["baseline"]["current1036"] and
        current13["prior_count"] == 1036 and
        current13["native13_adoption"] == m["baseline"]["native13_adoption"] and
        current13["native13_observation"] == adoption13["observer_result"] and
        current13["native13_inventory"] == adoption13["inventory"] and
        current13["entered_native13"] == adoption13["consumed"] and
        current13["entered_native13_count"] == 5 and
        current13["native13_uninvoked"] == adoption13["uninvoked"] and
        current13["native13_unresolved"] == adoption13["unresolved_sources"] and
        current13["native13_no_source_entry"] == adoption13["no_source_entry"] and
        current13["count"] == 1041 and
        current13["excluded_source_ids"] == ids13 and
        len(set(ids13)) == 1041,
        "Exact current1041 union of actually entered Native13 source identities")
    providers14 = json.loads(get_blob(m["baseline"]["actual135"]))
    require(providers14["schema"] == "P196_ACTUAL135_QUALIFIED_PROVIDER_TABLE_V1" and
        providers14["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE13_PARTITION_ADOPTED" and
        providers14["retained_actual130"] == m["baseline"]["actual130"] and
        providers14["adoption"] == m["baseline"]["native13_adoption"] and
        providers14["current1041"] == m["baseline"]["current1041"] and
        providers14["providers"][:130] == providers13["providers"] and
        providers14["providers"][130:] == adoption13["source_and_type_admissions"] and
        len(providers14["providers"]) == 135 and
        providers14["counts"]["total_object_bytes"] == 75146040 and
        sum(r["object"]["bytes"] for r in providers14["providers"]) == 75146040 and
        providers14["binary_full_readback"] == {
            "prior130": providers13["binary_full_readback"],
            "native13": m["baseline"]["native13_member_readback"]},
        "First130 literal qualified rows plus five original Native13 admitted objects")
    ratification13 = json.loads(get_blob(m["baseline"]["native13_ratification"]))
    require(ratification13["schema"] == "P196_FINITE196_NATIVE13_ROOT_RATIFICATION_V1" and
        ratification13["status"] == "ADOPTED_EXACT_FIVE_SOURCE_AND_FULL_TYPE_PASS" and
        ratification13["authority"] == {
            "adoption": m["baseline"]["native13_adoption"],
            "providers": m["baseline"]["actual135"], "current": m["baseline"]["current1041"]} and
        ratification13["original"]["run_id"] == adoption13["origin"]["run_id"] and
        ratification13["original"]["job_id"] == adoption13["origin"]["job_id"] and
        ratification13["evidence"]["observation"] == adoption13["observer_result"] and
        ratification13["evidence"]["observer_peer"] == adoption13["observer_peer"] and
        ratification13["evidence"]["member_readback"] == m["baseline"]["native13_member_readback"] and
        ratification13["evidence"]["custody"] == adoption13["custody"] and
        ratification13["counts"] == {"prior_providers": 130, "admitted": 5, "providers": 135,
            "entered": 5, "rejected": 0, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1041, "new_public_types": 24,
            "new_ordered_audits": 22} and
        ratification13["total_object_bytes"] == 75146040 and
        ratification13["new_object_bytes"] == 2355504 and
        ratification13["first130_rows_literal"] is True and
        ratification13["actual_observer_invocations"] ==
        ratification13["actual_adopter_invocations"] ==
        ratification13["current_original_job_log_requests"] == 1,
        "Root ratification of exact Native13 original observation and immutable byte custody")
    adoption14 = json.loads(get_blob(m["baseline"]["native14_adoption"]))
    require(adoption14["schema"] == "P196_FINITE196_NATIVE14_ROOT_ADOPTION_V1" and
        adoption14["status"] == "VERIFIED_COMPLETE_NATIVE14_PARTITION" and
        adoption14["origin"]["run_id"] == 53165808334 and
        adoption14["origin"]["job_id"] == 164636448421 and
        adoption14["prior_actual135"] == m["baseline"]["actual135"] and
        adoption14["prior_adoption"] == m["baseline"]["native13_adoption"] and
        adoption14["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption14["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption14["findings"] == [] and adoption14["complete_batch"] is True and
        adoption14["comparisons"] == 662 and
        len(adoption14["source_and_type_admissions"]) == 3 and
        len(adoption14["consumed"]) == 3 and
        adoption14["rejected_sources"] == adoption14["uninvoked"] ==
        adoption14["unresolved_sources"] == adoption14["no_source_entry"] == [] and
        adoption14["original_provider_count"] == 135 and
        adoption14["provider_count_after_admission"] == 138 and
        adoption14["prior_provider_scopes_unchanged"] is True and
        adoption14["provider_recompilations"] == 0 and
        adoption14["new_original_object_bytes"] == 1761448 and
        adoption14["binary_full_readback"] == m["baseline"]["native14_member_readback"],
        "Exact original Native14 three-admission partition")
    require([r["status"] for r in adoption14["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE"] * 3 and
        [r["module"] for r in adoption14["source_and_type_admissions"]] == [
            "P196.OriginalMotifSixClockRecurrence",
            "P196.OriginalMotifPowerReduction", "P196.OriginalMotifPowerNormalForm"] and
        sum(r["public_types"] for r in adoption14["source_and_type_admissions"]) == 12 and
        sum(len(r["ordered_source_audits"]) for r in adoption14["source_and_type_admissions"]) == 12,
        "Three exact original source and complete imported-type admissions")
    current14 = json.loads(get_blob(m["baseline"]["current1044"]))
    ids14 = sorted(set(current13["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption14["consumed"]})
    require(current14["schema"] == "P196_CURRENT_ORIGINAL1044_CONSUMPTION_V1" and
        current14["status"] == "ROOT_ADOPTED_CURRENT_EXACT1044" and
        current14["prior_context"] == m["baseline"]["current1041"] and
        current14["prior_count"] == 1041 and
        current14["native14_adoption"] == m["baseline"]["native14_adoption"] and
        current14["native14_observation"] == adoption14["observer_result"] and
        current14["native14_inventory"] == adoption14["inventory"] and
        current14["entered_native14"] == adoption14["consumed"] and
        current14["entered_native14_count"] == 3 and
        current14["native14_uninvoked"] == adoption14["uninvoked"] and
        current14["native14_unresolved"] == adoption14["unresolved_sources"] and
        current14["native14_no_source_entry"] == adoption14["no_source_entry"] and
        current14["count"] == 1044 and
        current14["excluded_source_ids"] == ids14 and
        len(set(ids14)) == 1044,
        "Exact current1044 union of actually entered Native14 source identities")
    providers15 = json.loads(get_blob(m["baseline"]["actual138"]))
    require(providers15["schema"] == "P196_ACTUAL138_QUALIFIED_PROVIDER_TABLE_V1" and
        providers15["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE14_PARTITION_ADOPTED" and
        providers15["retained_actual135"] == m["baseline"]["actual135"] and
        providers15["adoption"] == m["baseline"]["native14_adoption"] and
        providers15["current1044"] == m["baseline"]["current1044"] and
        providers15["providers"][:135] == providers14["providers"] and
        providers15["providers"][135:] == adoption14["source_and_type_admissions"] and
        len(providers15["providers"]) == 138 and
        providers15["counts"]["total_object_bytes"] == 76907488 and
        sum(r["object"]["bytes"] for r in providers15["providers"]) == 76907488 and
        providers15["binary_full_readback"] == {
            "prior135": providers14["binary_full_readback"],
            "native14": m["baseline"]["native14_member_readback"]},
        "First135 literal qualified rows plus three original Native14 admitted objects")
    ratification14 = json.loads(get_blob(m["baseline"]["native14_ratification"]))
    require(ratification14["schema"] == "P196_FINITE196_NATIVE14_ROOT_RATIFICATION_V1" and
        ratification14["status"] == "EXACT_ORIGINAL_NATIVE14_COMPLETE_PARTITION_ADOPTED" and
        ratification14["adoption"] == m["baseline"]["native14_adoption"] and
        ratification14["actual138"] == m["baseline"]["actual138"] and
        ratification14["current1044"] == m["baseline"]["current1044"] and
        ratification14["origin"] == {k: adoption14["origin"][k]
            for k in ("run_id", "job_id", "head", "stage")} and
        ratification14["original_inventory"] == adoption14["inventory"] and
        ratification14["actual_observer"] == adoption14["observer_result"] and
        ratification14["observer_peer"] == adoption14["observer_peer"] and
        ratification14["actual_observer_input"] == adoption14["observer_input"] and
        ratification14["member_readback"] == m["baseline"]["native14_member_readback"] and
        ratification14["custody"] == adoption14["custody"] and
        ratification14["counts"] == {"prior_providers": 135, "admitted": 3, "providers": 138,
            "entered": 3, "rejected": 0, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1044, "new_public_types": 12,
            "new_ordered_audits": 12} and
        ratification14["first135_literal"] is True and
        ratification14["original_route_closed"] is True and
        ratification14["invocations"] == {"original_job_log": 1, "actual_observer": 1,
            "actual_data_adopter": 1, "prior_provider_source": 0,
            "prior_type_reexecution": 0, "old_endpoint": 0},
        "Root ratification of exact Native14 original observation and immutable byte custody")
    adoption15 = json.loads(get_blob(m["baseline"]["native15_adoption"]))
    require(adoption15["schema"] == "P196_FINITE196_NATIVE15_ROOT_ADOPTION_V1" and
        adoption15["status"] == "VERIFIED_COMPLETE_NATIVE15_PARTITION" and
        adoption15["origin"]["run_id"] == 53170684688 and
        adoption15["origin"]["job_id"] == 164651872989 and
        adoption15["prior_actual138"] == m["baseline"]["actual138"] and
        adoption15["prior_adoption"] == m["baseline"]["native14_adoption"] and
        adoption15["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption15["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption15["findings"] == [] and adoption15["complete_batch"] is True and
        adoption15["comparisons"] == 654 and
        len(adoption15["source_and_type_admissions"]) == 2 and
        len(adoption15["consumed"]) == 4 and len(adoption15["rejected_sources"]) == 2 and
        adoption15["uninvoked"] == adoption15["unresolved_sources"] ==
        adoption15["no_source_entry"] == [] and
        adoption15["original_provider_count"] == 138 and
        adoption15["provider_count_after_admission"] == 140 and
        adoption15["prior_provider_scopes_unchanged"] is True and
        adoption15["provider_recompilations"] == 0 and
        adoption15["new_original_object_bytes"] == 526200 and
        adoption15["binary_full_readback"] == m["baseline"]["native15_member_readback"],
        "Exact original Native15 two-admission and two-rejection partition")
    require([r["status"] for r in adoption15["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
             "SOURCE_REJECTED", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption15["source_and_type_admissions"]] == [
            "P196.OriginalMotifCapLossSeparation", "P196.OriginalMotifAllPhaseNormalForm"] and
        [r["module"] for r in adoption15["rejected_sources"]] == [
            "P196.OriginalMotifRightCapBalance", "P196.OriginalMotifGeometricValue"] and
        sum(r["public_types"] for r in adoption15["source_and_type_admissions"]) == 5 and
        sum(len(r["ordered_source_audits"]) for r in adoption15["source_and_type_admissions"]) == 5,
        "Only actual complete source-and-type passes receive proof credit")
    current15 = json.loads(get_blob(m["baseline"]["current1048"]))
    ids15 = sorted(set(current14["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption15["consumed"]})
    require(current15["schema"] == "P196_CURRENT_ORIGINAL1048_CONSUMPTION_V1" and
        current15["status"] == "ROOT_ADOPTED_CURRENT_EXACT1048" and
        current15["prior_context"] == m["baseline"]["current1044"] and
        current15["prior_count"] == 1044 and
        current15["native15_adoption"] == m["baseline"]["native15_adoption"] and
        current15["native15_observation"] == adoption15["observer_result"] and
        current15["native15_inventory"] == adoption15["inventory"] and
        current15["entered_native15"] == adoption15["consumed"] and
        current15["entered_native15_count"] == 4 and
        current15["native15_uninvoked"] == adoption15["uninvoked"] and
        current15["native15_unresolved"] == adoption15["unresolved_sources"] and
        current15["native15_no_source_entry"] == adoption15["no_source_entry"] and
        current15["count"] == 1048 and
        current15["excluded_source_ids"] == ids15 and
        len(set(ids15)) == 1048,
        "Exact current1048 union of actually entered Native15 source identities")
    providers16 = json.loads(get_blob(m["baseline"]["actual140"]))
    require(providers16["schema"] == "P196_ACTUAL140_QUALIFIED_PROVIDER_TABLE_V1" and
        providers16["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE15_PARTITION_ADOPTED" and
        providers16["retained_actual138"] == m["baseline"]["actual138"] and
        providers16["adoption"] == m["baseline"]["native15_adoption"] and
        providers16["current1048"] == m["baseline"]["current1048"] and
        providers16["providers"][:138] == providers15["providers"] and
        providers16["providers"][138:] == adoption15["source_and_type_admissions"] and
        len(providers16["providers"]) == 140 and
        providers16["counts"]["total_object_bytes"] == 77433688 and
        sum(r["object"]["bytes"] for r in providers16["providers"]) == 77433688 and
        providers16["binary_full_readback"] == {
            "prior138": providers15["binary_full_readback"],
            "native15": m["baseline"]["native15_member_readback"]},
        "First138 literal qualified rows plus two original Native15 admitted objects")
    ratification15 = json.loads(get_blob(m["baseline"]["native15_ratification"]))
    require(ratification15["schema"] == "P196_FINITE196_NATIVE15_ROOT_RATIFICATION_V1" and
        ratification15["status"] == "ROOT_ADOPTED_ACTUAL_COMPLETE_PARTITION" and
        ratification15["adoption"] == m["baseline"]["native15_adoption"] and
        ratification15["providers"] == m["baseline"]["actual140"] and
        ratification15["current_consumption"] == m["baseline"]["current1048"] and
        ratification15["original_run"] == adoption15["origin"] and
        ratification15["observer"] == adoption15["observer"] and
        ratification15["observation"] == adoption15["observer_result"] and
        ratification15["observer_peer"] == adoption15["observer_peer"] and
        ratification15["current_member_readback"] == m["baseline"]["native15_member_readback"] and
        ratification15["custody"] == adoption15["custody"] and
        ratification15["counts"] == {"prior_providers": 138, "admitted": 2, "providers": 140,
            "entered": 4, "rejected": 2, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1048, "new_public_types": 5,
            "new_ordered_audits": 5} and
        ratification15["object_bytes"] == 77433688 and
        ratification15["retained_provider_rows"] == 138 and
        ratification15["retained_rows_literal"] is True and
        ratification15["original_route"] == "CLOSED_DO_NOT_REPLAY" and
        ratification15["actual_observer_invocations"] == 1 and
        ratification15["actual_adopter_invocations"] == 1 and
        ratification15["original_job_log_requests"] == 1 and
        ratification15["provider_recompilations"] == 0,
        "Root ratification of exact Native15 original observation and immutable byte custody")
    adoption16 = json.loads(get_blob(m["baseline"]["native16_adoption"]))
    require(adoption16["schema"] == "P196_FINITE196_NATIVE16_ROOT_ADOPTION_V1" and
        adoption16["status"] == "VERIFIED_COMPLETE_NATIVE16_PARTITION" and
        adoption16["origin"]["run_id"] == 53174599317 and
        adoption16["origin"]["job_id"] == 164664205805 and
        adoption16["prior_actual140"] == m["baseline"]["actual140"] and
        adoption16["prior_adoption"] == m["baseline"]["native15_adoption"] and
        adoption16["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption16["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption16["findings"] == [] and adoption16["complete_batch"] is True and
        adoption16["comparisons"] == 826 and
        len(adoption16["source_and_type_admissions"]) == 3 and
        len(adoption16["consumed"]) == 5 and len(adoption16["rejected_sources"]) == 2 and
        adoption16["uninvoked"] == adoption16["unresolved_sources"] ==
        adoption16["no_source_entry"] == [] and
        adoption16["original_provider_count"] == 140 and
        adoption16["provider_count_after_admission"] == 143 and
        adoption16["prior_provider_scopes_unchanged"] is True and
        adoption16["provider_recompilations"] == 0 and
        adoption16["new_original_object_bytes"] == 1817104 and
        adoption16["binary_full_readback"] == m["baseline"]["native16_member_readback"],
        "Exact original Native16 three-admission and two-rejection partition")
    require([r["status"] for r in adoption16["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
             "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption16["source_and_type_admissions"]] == [
            "P196.OriginalMotifGeometricValue", "P196.OriginalMotifRightCapBalance",
            "P196.OriginalMotifPortBoundary"] and
        [r["module"] for r in adoption16["rejected_sources"]] == [
            "P196.OriginalMotifCarryCoefficient", "P196.OriginalMotifZeroDefectEntry"] and
        sum(r["public_types"] for r in adoption16["source_and_type_admissions"]) == 15 and
        sum(len(r["ordered_source_audits"]) for r in adoption16["source_and_type_admissions"]) == 10,
        "Only actual complete source-and-type passes receive proof credit")
    current16 = json.loads(get_blob(m["baseline"]["current1053"]))
    ids16 = sorted(set(current15["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption16["consumed"]})
    require(current16["schema"] == "P196_CURRENT_ORIGINAL1053_CONSUMPTION_V1" and
        current16["status"] == "ROOT_ADOPTED_CURRENT_EXACT1053" and
        current16["prior_context"] == m["baseline"]["current1048"] and
        current16["prior_count"] == 1048 and
        current16["native16_adoption"] == m["baseline"]["native16_adoption"] and
        current16["native16_observation"] == adoption16["observer_result"] and
        current16["native16_inventory"] == adoption16["inventory"] and
        current16["entered_native16"] == adoption16["consumed"] and
        current16["entered_native16_count"] == 5 and
        current16["native16_uninvoked"] == adoption16["uninvoked"] and
        current16["native16_unresolved"] == adoption16["unresolved_sources"] and
        current16["native16_no_source_entry"] == adoption16["no_source_entry"] and
        current16["count"] == 1053 and
        current16["excluded_source_ids"] == ids16 and
        len(set(ids16)) == 1053,
        "Exact current1053 union of actually entered Native16 source identities")
    providers17 = json.loads(get_blob(m["baseline"]["actual143"]))
    require(providers17["schema"] == "P196_ACTUAL143_QUALIFIED_PROVIDER_TABLE_V1" and
        providers17["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE16_PARTITION_ADOPTED" and
        providers17["retained_actual140"] == m["baseline"]["actual140"] and
        providers17["adoption"] == m["baseline"]["native16_adoption"] and
        providers17["current1053"] == m["baseline"]["current1053"] and
        providers17["providers"][:140] == providers16["providers"] and
        providers17["providers"][140:] == adoption16["source_and_type_admissions"] and
        len(providers17["providers"]) == 143 and
        providers17["counts"]["total_object_bytes"] == 79250792 and
        sum(r["object"]["bytes"] for r in providers17["providers"]) == 79250792 and
        providers17["binary_full_readback"] == {
            "prior140": providers16["binary_full_readback"],
            "native16": m["baseline"]["native16_member_readback"]},
        "First140 literal qualified rows plus three original Native16 admitted objects")
    ratification16 = json.loads(get_blob(m["baseline"]["native16_ratification"]))
    require(ratification16["schema"] == "P196_FINITE196_NATIVE16_ROOT_RATIFICATION_V1" and
        ratification16["status"] == "ROOT_ADOPTED_ACTUAL_COMPLETE_PARTITION" and
        ratification16["adoption"] == m["baseline"]["native16_adoption"] and
        ratification16["providers"] == m["baseline"]["actual143"] and
        ratification16["current_consumption"] == m["baseline"]["current1053"] and
        ratification16["original_run"] == adoption16["origin"] and
        ratification16["observer"] == adoption16["observer"] and
        ratification16["observation"] == adoption16["observer_result"] and
        ratification16["observer_peer"] == adoption16["observer_peer"] and
        ratification16["current_member_readback"] == m["baseline"]["native16_member_readback"] and
        ratification16["custody"] == adoption16["custody"] and
        ratification16["counts"] == {"prior_providers": 140, "admitted": 3, "providers": 143,
            "entered": 5, "rejected": 2, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1053, "new_public_types": 15,
            "new_ordered_audits": 10} and
        ratification16["object_bytes"] == 79250792 and
        ratification16["retained_provider_rows"] == 140 and
        ratification16["retained_rows_literal"] is True and
        ratification16["original_route"] == "CLOSED_DO_NOT_REPLAY" and
        ratification16["actual_observer_invocations"] == 2 and
        ratification16["complete_observer_results"] == 1 and
        ratification16["first_observer_invocation_completion"] == "NOT_ASSERTED" and
        ratification16["actual_adopter_invocations"] == 1 and
        ratification16["original_job_log_requests"] == 1 and
        ratification16["provider_recompilations"] == 0,
        "Root ratification of exact Native16 original observation and immutable byte custody")
    observer16_history = json.loads(get_blob(m["baseline"]["native16_observer_error_history"]))
    require(observer16_history["schema"] == "P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1" and
        observer16_history["status"] == "UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE" and
        observer16_history["observer"] == adoption16["observer"] and
        observer16_history["plan"] == adoption16["observer_plan"] and
        observer16_history["input"] == adoption16["observer_input"] and
        observer16_history["first_invocation"] == 1 and
        observer16_history["native_or_original_replays"] == 0 and
        adoption16["observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        ratification16["observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption16["actual_observer_invocations"] == 2 and
        adoption16["complete_results"] == 1 and adoption16["original_job_log_requests"] == 1 and
        adoption16["observer_execution"] == {
            "actual_observer_invocations": 2, "complete_results": 1,
            "original_job_log_requests": 1,
            "first_invocation_status": "UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE",
            "first_invocation_completion": "NOT_ASSERTED",
            "invalid_serialization": observer16_history["invalid_serialization"],
            "error_history": m["baseline"]["native16_observer_error_history"]},
        "Exact two pure observer invocations, one retained complete result, no native or original replay")
    adoption17 = json.loads(get_blob(m["baseline"]["native17_adoption"]))
    require(adoption17["schema"] == "P196_FINITE196_NATIVE17_ROOT_ADOPTION_V1" and
        adoption17["status"] == "VERIFIED_COMPLETE_NATIVE17_PARTITION" and
        adoption17["origin"]["run_id"] == 53178751828 and
        adoption17["origin"]["job_id"] == 164677375227 and
        adoption17["origin"]["head"] == "74516e4c13fc6442cdc9639e174fdab25a3c22b2" and
        adoption17["origin"]["stage"] == "0dbea87d42f7a2b706ec5f02b6baabe2ea99bd5e" and
        adoption17["prior_actual143"] == m["baseline"]["actual143"] and
        adoption17["prior_adoption"] == m["baseline"]["native16_adoption"] and
        adoption17["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption17["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption17["findings"] == [] and adoption17["complete_batch"] is True and
        adoption17["comparisons"] == 750 and
        len(adoption17["source_and_type_admissions"]) == 2 and
        len(adoption17["consumed"]) == 5 and len(adoption17["rejected_sources"]) == 3 and
        len(adoption17["uninvoked"]) == 1 and
        adoption17["unresolved_sources"] == adoption17["no_source_entry"] == [] and
        adoption17["original_provider_count"] == 143 and
        adoption17["provider_count_after_admission"] == 145 and
        adoption17["prior_provider_scopes_unchanged"] is True and
        adoption17["provider_recompilations"] == 0 and
        adoption17["new_original_object_bytes"] == 633088 and
        adoption17["binary_full_readback"] == m["baseline"]["native17_member_readback"],
        "Exact original Native17 two-admission, three-rejection and one-uninvoked partition")
    require([r["status"] for r in adoption17["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
             "SOURCE_REJECTED", "SOURCE_REJECTED", "SOURCE_REJECTED", "EXPLICIT_UNINVOKED"] and
        [r["module"] for r in adoption17["source_and_type_admissions"]] == [
            "P196.OriginalMotifCarryCoefficient", "P196.OriginalMotifZeroDefectEntry"] and
        [r["module"] for r in adoption17["rejected_sources"]] == [
            "P196.OriginalMotifZeroDefectCommutation", "P196.OriginalMotifCentralCarryProbe",
            "P196.OriginalMotifCycleCarry"] and
        adoption17["uninvoked"][0]["source"]["git_blob"] ==
            "b5abca88c49bb5b4646f66e4ee8768c4c606615f" and
        sum(r["public_types"] for r in adoption17["source_and_type_admissions"]) == 8 and
        sum(len(r["ordered_source_audits"]) for r in adoption17["source_and_type_admissions"]) == 6,
        "Only the two actual complete source-and-type passes receive proof credit")
    current17 = json.loads(get_blob(m["baseline"]["current1058"]))
    ids17 = sorted(set(current16["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption17["consumed"]})
    require(current17["schema"] == "P196_CURRENT_ORIGINAL1058_CONSUMPTION_V1" and
        current17["status"] == "ROOT_ADOPTED_CURRENT_EXACT1058" and
        current17["prior_context"] == m["baseline"]["current1053"] and
        current17["prior_count"] == 1053 and
        current17["native17_adoption"] == m["baseline"]["native17_adoption"] and
        current17["native17_observation"] == adoption17["observer_result"] and
        current17["native17_inventory"] == adoption17["inventory"] and
        current17["entered_native17"] == adoption17["consumed"] and
        current17["entered_native17_count"] == 5 and
        current17["native17_uninvoked"] == adoption17["uninvoked"] and
        current17["native17_unresolved"] == adoption17["unresolved_sources"] and
        current17["native17_no_source_entry"] == adoption17["no_source_entry"] and
        current17["count"] == 1058 and
        current17["excluded_source_ids"] == ids17 and
        len(set(ids17)) == 1058 and
        adoption17["uninvoked"][0]["source"]["git_blob"] not in ids17,
        "Exact current1058 union and retained eligibility of the uninvoked Transport source")
    providers18 = json.loads(get_blob(m["baseline"]["actual145"]))
    require(providers18["schema"] == "P196_ACTUAL145_QUALIFIED_PROVIDER_TABLE_V1" and
        providers18["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE17_PARTITION_ADOPTED" and
        providers18["retained_actual143"] == m["baseline"]["actual143"] and
        providers18["adoption"] == m["baseline"]["native17_adoption"] and
        providers18["current1058"] == m["baseline"]["current1058"] and
        providers18["providers"][:143] == providers17["providers"] and
        providers18["providers"][143:] == adoption17["source_and_type_admissions"] and
        len(providers18["providers"]) == 145 and
        providers18["counts"]["total_object_bytes"] == 79883880 and
        sum(r["object"]["bytes"] for r in providers18["providers"]) == 79883880 and
        providers18["binary_full_readback"] == {
            "prior143": providers17["binary_full_readback"],
            "native17": m["baseline"]["native17_member_readback"]},
        "First143 literal qualified rows plus two original Native17 admitted objects")
    ratification17 = json.loads(get_blob(m["baseline"]["native17_ratification"]))
    require(ratification17["schema"] == "P196_FINITE196_NATIVE17_ROOT_RATIFICATION_V1" and
        ratification17["status"] == "ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS" and
        ratification17["adoption"] == m["baseline"]["native17_adoption"] and
        ratification17["providers"] == m["baseline"]["actual145"] and
        ratification17["current"] == m["baseline"]["current1058"] and
        ratification17["prior_providers"] == m["baseline"]["actual143"] and
        ratification17["first143_rows_literal"] is True and
        ratification17["origin"] == adoption17["origin"] and
        ratification17["observer"] == adoption17["observer"] and
        ratification17["observation"] == adoption17["observer_result"] and
        ratification17["observer_peer"] == adoption17["observer_peer"] and
        ratification17["member_readback"] == m["baseline"]["native17_member_readback"] and
        ratification17["custody"] == adoption17["custody"] and
        ratification17["physical_evidence_checkpoint"] == adoption17["physical_checkpoint"]["commit"] and
        ratification17["counts"] == {"prior_providers": 143, "admitted": 2, "providers": 145,
            "entered": 5, "rejected": 3, "uninvoked": 1, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1058, "new_public_types": 8,
            "new_ordered_audits": 6} and
        ratification17["total_object_bytes"] == 79883880 and
        ratification17["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_original_job_log_requests": 1,
            "prior_native16_observer_invocations": 2, "prior_native16_complete_observer_results": 1,
            "native_replays": 0, "provider_reexecution": 0} and
        ratification17["uninvoked_source"] == adoption17["uninvoked"][0]["source"]["git_blob"],
        "Root ratification with exact current and prior execution accounting")
    require(adoption17["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption17["actual_observer_invocations"] == 1 and
        adoption17["complete_results"] == 1 and
        adoption17["original_job_log_requests"] == 1 and
        adoption17["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption17["prior_native16_observer_error_history"] ==
            m["baseline"]["native16_observer_error_history"] and
        adoption17["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "One current awaited result and the literal separate prior two-invocation history")
    adoption18 = json.loads(get_blob(m["baseline"]["native18_adoption"]))
    require(adoption18["schema"] == "P196_FINITE196_NATIVE18_ROOT_ADOPTION_V1" and
        adoption18["status"] == "VERIFIED_COMPLETE_NATIVE18_PARTITION" and
        adoption18["origin"] == {"run_id": 53183837326, "job_id": 164693423954,
            "head": "4e5f10821acd0414eeb62ea3f66a630ce5afa977",
            "stage": "3ac89beeee170bd0d270857f63268fd73546ff08", "attempt": 1, "run_number": 1} and
        adoption18["prior_actual145"] == m["baseline"]["actual145"] and
        adoption18["prior_adoption"] == m["baseline"]["native17_adoption"] and
        adoption18["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption18["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption18["findings"] == [] and adoption18["complete_batch"] is True and
        adoption18["comparisons"] == 1522 and
        len(adoption18["source_and_type_admissions"]) == 8 and
        len(adoption18["consumed"]) == 8 and adoption18["rejected_sources"] == [] and
        adoption18["uninvoked"] == adoption18["unresolved_sources"] == adoption18["no_source_entry"] == [] and
        adoption18["original_provider_count"] == 145 and
        adoption18["provider_count_after_admission"] == 153 and
        adoption18["prior_provider_scopes_unchanged"] is True and
        adoption18["provider_recompilations"] == 0 and
        adoption18["new_original_object_bytes"] == 2362104 and
        adoption18["binary_full_readback"] == m["baseline"]["native18_member_readback"],
        "Exact actual Native18 eight-source and complete-type admission partition")
    require([r["status"] for r in adoption18["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE"] * 8 and
        [r["module"] for r in adoption18["source_and_type_admissions"]] == [
            "P196.OriginalMotifZeroDefectCommutation",
            "P196.OriginalMotifCentralCarryProbe",
            "P196.OriginalMotifCycleCarry",
            "P196.OriginalMotifZeroDefectTransport",
            "P196.OriginalMotifCycleMultiplier",
            "P196.OriginalMotifCycleCancellation",
            "P196.OriginalMotifZeroRightNormalForm",
            "P196.OriginalMotifZeroRightEdge"] and
        [r["public_types"] for r in adoption18["source_and_type_admissions"]] == [3,1,5,3,2,2,3,3] and
        [len(r["ordered_source_audits"]) for r in adoption18["source_and_type_admissions"]] == [3,1,3,3,2,2,3,3] and
        sum(r["public_types"] for r in adoption18["source_and_type_admissions"]) == 22 and
        sum(len(r["ordered_source_audits"]) for r in adoption18["source_and_type_admissions"]) == 20,
        "Only actual original eight-source, twenty-two-type and twenty-audit passes")
    require(adoption18["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption18["actual_observer_invocations"] == 1 and
        adoption18["complete_results"] == 1 and adoption18["original_job_log_requests"] == 1 and
        adoption18["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption18["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption18["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption18["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption18["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native18 and prior Native17 single results preserve older Native16 two-invocation history")
    current18 = json.loads(get_blob(m["baseline"]["current1066"]))
    ids18 = sorted(set(current17["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption18["consumed"]})
    require(current18["schema"] == "P196_CURRENT_ORIGINAL1066_CONSUMPTION_V1" and
        current18["status"] == "ROOT_ADOPTED_CURRENT_EXACT1066" and
        current18["prior_context"] == m["baseline"]["current1058"] and
        current18["prior_count"] == 1058 and
        current18["native18_adoption"] == m["baseline"]["native18_adoption"] and
        current18["native18_observation"] == adoption18["observer_result"] and
        current18["native18_inventory"] == adoption18["inventory"] and
        current18["entered_native18"] == adoption18["consumed"] and
        current18["entered_native18_count"] == 8 and
        current18["native18_uninvoked"] == current18["native18_unresolved"] ==
            current18["native18_no_source_entry"] == [] and
        current18["count"] == 1066 and
        current18["excluded_source_ids"] == ids18 and
        len(set(ids18)) == 1066,
        "Exact current1066 union, eight entered sources and zero uninvoked sources")
    providers19 = json.loads(get_blob(m["baseline"]["actual153"]))
    require(providers19["schema"] == "P196_ACTUAL153_QUALIFIED_PROVIDER_TABLE_V1" and
        providers19["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE18_PARTITION_ADOPTED" and
        providers19["retained_actual145"] == m["baseline"]["actual145"] and
        providers19["adoption"] == m["baseline"]["native18_adoption"] and
        providers19["current1066"] == m["baseline"]["current1066"] and
        providers19["providers"][:145] == providers18["providers"] and
        providers19["providers"][145:] == adoption18["source_and_type_admissions"] and
        len(providers19["providers"]) == 153 and
        providers19["counts"] == {"prior_qualified": 145, "new_source_and_type_admissions": 8,
            "providers": 153, "total_object_bytes": 82245984, "new_object_bytes": 2362104,
            "new_public_types": 22, "new_ordered_audits": 20} and
        sum(r["object"]["bytes"] for r in providers19["providers"]) == 82245984 and
        providers19["binary_full_readback"] == {
            "prior145": providers18["binary_full_readback"],
            "native18": m["baseline"]["native18_member_readback"]},
        "First145 literal qualified rows plus eight original Native18 admitted objects")
    ratification18 = json.loads(get_blob(m["baseline"]["native18_ratification"]))
    require(ratification18["schema"] == "P196_FINITE196_NATIVE18_ROOT_RATIFICATION_V1" and
        ratification18["status"] == "ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS" and
        ratification18["adoption"] == m["baseline"]["native18_adoption"] and
        ratification18["providers"] == m["baseline"]["actual153"] and
        ratification18["current"] == m["baseline"]["current1066"] and
        ratification18["prior_providers"] == m["baseline"]["actual145"] and
        ratification18["first145_rows_literal"] is True and
        ratification18["origin"] == adoption18["origin"] and
        ratification18["observer"] == adoption18["observer"] and
        ratification18["observation"] == adoption18["observer_result"] and
        ratification18["observer_peer"] == adoption18["observer_peer"] and
        ratification18["member_readback"] == m["baseline"]["native18_member_readback"] and
        ratification18["custody"] == adoption18["custody"] and
        ratification18["physical_evidence_checkpoint"] == adoption18["physical_checkpoint"]["commit"] and
        ratification18["counts"] == {"prior_providers": 145, "admitted": 8, "providers": 153,
            "entered": 8, "rejected": 0, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1066, "new_public_types": 22,
            "new_ordered_audits": 20} and
        ratification18["total_object_bytes"] == 82245984 and
        ratification18["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_original_job_log_requests": 1,
            "prior_native17_observer_invocations": 1, "prior_native17_complete_observer_results": 1,
            "prior_native16_observer_invocations": 2, "prior_native16_complete_observer_results": 1,
            "native_replays": 0, "provider_reexecution": 0} and
        ratification18["uninvoked_sources"] == [],
        "Root current153 ratification with explicit empty uninvoked list and exact history")
    adoption19 = json.loads(get_blob(m["baseline"]["native19_adoption"]))
    require(adoption19["schema"] == "P196_FINITE196_NATIVE19_ROOT_ADOPTION_V1" and
        adoption19["status"] == "VERIFIED_COMPLETE_NATIVE19_PARTITION" and
        adoption19["origin"] == {"run_id": 53186712915, "job_id": 164702533899,
            "head": "58fb05e2058db03b21d65720f73928dd20916d20",
            "stage": "16c278304e17edd83552dd7cf609c65587ddd705", "attempt": 1, "run_number": 1} and
        adoption19["prior_actual153"] == m["baseline"]["actual153"] and
        adoption19["prior_adoption"] == m["baseline"]["native18_adoption"] and
        adoption19["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption19["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption19["findings"] == [] and adoption19["complete_batch"] is True and
        adoption19["comparisons"] == 571 and
        len(adoption19["source_and_type_admissions"]) == 2 and
        len(adoption19["consumed"]) == 3 and len(adoption19["rejected_sources"]) == 1 and
        adoption19["uninvoked"] == adoption19["unresolved_sources"] == adoption19["no_source_entry"] == [] and
        adoption19["original_provider_count"] == 153 and
        adoption19["provider_count_after_admission"] == 155 and
        adoption19["prior_provider_scopes_unchanged"] is True and
        adoption19["provider_recompilations"] == 0 and
        adoption19["new_original_object_bytes"] == 558448 and
        adoption19["binary_full_readback"] == m["baseline"]["native19_member_readback"],
        "Exact actual Native19 two-admission three-consumed partial-success partition")
    require([r["status"] for r in adoption19["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption19["source_and_type_admissions"]] == [
            "P196.OriginalMotifZeroRightCanonical", "P196.OriginalMotifZeroRightCertificate"] and
        [r["public_types"] for r in adoption19["source_and_type_admissions"]] == [4,3] and
        [len(r["ordered_source_audits"]) for r in adoption19["source_and_type_admissions"]] == [1,3] and
        sum(r["public_types"] for r in adoption19["source_and_type_admissions"]) == 7 and
        sum(len(r["ordered_source_audits"]) for r in adoption19["source_and_type_admissions"]) == 4 and
        [r["source"]["git_blob"] for r in adoption19["consumed"]] == [
            "ebe523d52c589ccb915002cba600368a05218d17",
            "e02de1f899b4669a3508169c13370a97554e3b33",
            "6ff2888213081747d3510d49b2939b748714f834"] and
        adoption19["rejected_sources"][0]["source"]["git_blob"] ==
            "6ff2888213081747d3510d49b2939b748714f834" and
        adoption19["rejected_sources"][0]["status"] == "SOURCE_REJECTED" and
        adoption19["rejected_sources"][0]["consumed"] is True and
        adoption19["rejected_sources"][0]["admitted"] is False,
        "Only Canonical and RootCertificate admitted; old Scalar remains consumed and unqualified")
    require(adoption19["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption19["actual_observer_invocations"] == 1 and
        adoption19["complete_results"] == 1 and adoption19["original_job_log_requests"] == 1 and
        adoption19["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption19["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption19["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption19["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption19["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption19["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption19["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native19 and prior18/prior17 single results preserve older Native16 two-invocation history")
    current19 = json.loads(get_blob(m["baseline"]["current1069"]))
    ids19 = sorted(set(current18["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption19["consumed"]})
    require(current19["schema"] == "P196_CURRENT_ORIGINAL1069_CONSUMPTION_V1" and
        current19["status"] == "ROOT_ADOPTED_CURRENT_EXACT1069" and
        current19["prior_context"] == m["baseline"]["current1066"] and
        current19["prior_count"] == 1066 and
        current19["native19_adoption"] == m["baseline"]["native19_adoption"] and
        current19["native19_observation"] == adoption19["observer_result"] and
        current19["native19_inventory"] == adoption19["inventory"] and
        current19["entered_native19"] == adoption19["consumed"] and
        current19["entered_native19_count"] == 3 and
        current19["native19_uninvoked"] == current19["native19_unresolved"] ==
            current19["native19_no_source_entry"] == [] and
        current19["count"] == 1069 and
        current19["excluded_source_ids"] == ids19 and
        len(set(ids19)) == 1069,
        "Exact current1069 union, three entered sources and zero uninvoked sources")
    providers20 = json.loads(get_blob(m["baseline"]["actual155"]))
    require(providers20["schema"] == "P196_ACTUAL155_QUALIFIED_PROVIDER_TABLE_V1" and
        providers20["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE19_PARTITION_ADOPTED" and
        providers20["retained_actual153"] == m["baseline"]["actual153"] and
        providers20["adoption"] == m["baseline"]["native19_adoption"] and
        providers20["current1069"] == m["baseline"]["current1069"] and
        providers20["providers"][:153] == providers19["providers"] and
        providers20["providers"][153:] == adoption19["source_and_type_admissions"] and
        len(providers20["providers"]) == 155 and
        providers20["counts"] == {"prior_qualified": 153, "new_source_and_type_admissions": 2,
            "providers": 155, "total_object_bytes": 82804432, "new_object_bytes": 558448,
            "new_public_types": 7, "new_ordered_audits": 4} and
        sum(r["object"]["bytes"] for r in providers20["providers"]) == 82804432 and
        providers20["binary_full_readback"] == {
            "prior153": providers19["binary_full_readback"],
            "native19": m["baseline"]["native19_member_readback"]},
        "First153 literal qualified rows plus two original Native19 admitted objects")
    ratification19 = json.loads(get_blob(m["baseline"]["native19_ratification"]))
    require(ratification19["schema"] == "P196_FINITE196_NATIVE19_ROOT_RATIFICATION_V1" and
        ratification19["status"] == "ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS" and
        ratification19["adoption"] == m["baseline"]["native19_adoption"] and
        ratification19["providers"] == m["baseline"]["actual155"] and
        ratification19["current"] == m["baseline"]["current1069"] and
        ratification19["prior_providers"] == m["baseline"]["actual153"] and
        ratification19["first153_rows_literal"] is True and
        ratification19["origin"] == adoption19["origin"] and
        ratification19["observer"] == adoption19["observer"] and
        ratification19["observation"] == adoption19["observer_result"] and
        ratification19["observer_peer"] == adoption19["observer_peer"] and
        ratification19["member_readback"] == m["baseline"]["native19_member_readback"] and
        ratification19["custody"] == adoption19["custody"] and
        ratification19["physical_evidence_checkpoint"] == adoption19["physical_checkpoint"]["commit"] and
        ratification19["counts"] == {"prior_providers": 153, "admitted": 2, "providers": 155,
            "entered": 3, "rejected": 1, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1069, "new_public_types": 7,
            "new_ordered_audits": 4} and
        ratification19["total_object_bytes"] == 82804432 and
        ratification19["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_original_job_log_requests": 1,
            "prior_native18_observer_invocations": 1, "prior_native18_complete_observer_results": 1,
            "prior_native17_observer_invocations": 1, "prior_native17_complete_observer_results": 1,
            "prior_native16_observer_invocations": 2, "prior_native16_complete_observer_results": 1,
            "native_replays": 0, "provider_reexecution": 0} and
        ratification19["uninvoked_sources"] == [],
        "Root current155 ratification with explicit empty uninvoked list and exact history")
    adoption20 = json.loads(get_blob(m["baseline"]["native20_adoption"]))
    require(adoption20["schema"] == "P196_FINITE196_NATIVE20_ROOT_ADOPTION_V1" and
        adoption20["status"] == "VERIFIED_COMPLETE_NATIVE20_PARTITION" and
        adoption20["origin"] == {"run_id": 53190452335, "job_id": 164714369602,
            "head": "a8de9f3c9829918572859bc60eb4d1c77570f997",
            "stage": "0840615f4345efaca1947cb35e05c072f16368b1", "attempt": 1, "run_number": 1} and
        adoption20["prior_actual155"] == m["baseline"]["actual155"] and
        adoption20["prior_adoption"] == m["baseline"]["native19_adoption"] and
        adoption20["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption20["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption20["findings"] == [] and adoption20["complete_batch"] is True and
        adoption20["comparisons"] == 412 and
        len(adoption20["source_and_type_admissions"]) == 1 and
        len(adoption20["consumed"]) == 2 and len(adoption20["rejected_sources"]) == 1 and
        len(adoption20["uninvoked"]) == 1 and
        adoption20["unresolved_sources"] == adoption20["no_source_entry"] == [] and
        adoption20["original_provider_count"] == 155 and
        adoption20["provider_count_after_admission"] == 156 and
        adoption20["prior_provider_scopes_unchanged"] is True and
        adoption20["provider_recompilations"] == 0 and
        adoption20["new_original_object_bytes"] == 195392 and
        adoption20["binary_full_readback"] == m["baseline"]["native20_member_readback"],
        "Exact actual Native20 one-admission two-consumed partial-success partition")
    require([r["status"] for r in adoption20["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED", "EXPLICIT_UNINVOKED"] and
        [r["module"] for r in adoption20["source_and_type_admissions"]] ==
            ["P196.OriginalMotifZeroScalarEscape"] and
        [r["public_types"] for r in adoption20["source_and_type_admissions"]] == [5] and
        [len(r["ordered_source_audits"]) for r in adoption20["source_and_type_admissions"]] == [5] and
        adoption20["source_and_type_admissions"][0]["source"]["git_blob"] ==
            "6ce5a9e58079675f8c4295de0aa7123c8ea02588" and
        adoption20["source_and_type_admissions"][0]["object"]["git_blob"] ==
            "033a0948d89fcf4d2217300d9ce502d819cf4b7a" and
        adoption20["source_and_type_admissions"][0]["object"]["bytes"] == 195392 and
        [r["source"]["git_blob"] for r in adoption20["consumed"]] == [
            "6ce5a9e58079675f8c4295de0aa7123c8ea02588",
            "9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c"] and
        adoption20["rejected_sources"][0]["source"]["git_blob"] ==
            "9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c" and
        adoption20["rejected_sources"][0]["status"] == "SOURCE_REJECTED" and
        adoption20["rejected_sources"][0]["consumed"] is True and
        adoption20["rejected_sources"][0]["admitted"] is False and
        adoption20["uninvoked"][0] == adoption20["source_dispositions"][2] and
        adoption20["uninvoked"][0]["source"]["git_blob"] ==
            "c2d52d804dfb04275751cd47db49d3fdba660985" and
        adoption20["uninvoked"][0]["status"] == "EXPLICIT_UNINVOKED" and
        adoption20["uninvoked"][0]["consumed"] is False,
        "Scalar is qualified; old AllFrames consumed and rejected; unchanged consumer remains unentered")
    require(adoption20["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption20["actual_observer_invocations"] == 1 and
        adoption20["complete_results"] == 1 and adoption20["original_job_log_requests"] == 1 and
        adoption20["prior_native19_observer_execution"] == adoption19["observer_execution"] and
        adoption20["prior_native19_ratification"] == m["baseline"]["native19_ratification"] and
        adoption20["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption20["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption20["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption20["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption20["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption20["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption20["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native20 and prior19/18/17 single results preserve Native16 two-invocation history")
    current20 = json.loads(get_blob(m["baseline"]["current1071"]))
    ids20 = sorted(set(current19["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption20["consumed"]})
    require(current20["schema"] == "P196_CURRENT_ORIGINAL1071_CONSUMPTION_V1" and
        current20["status"] == "ROOT_ADOPTED_CURRENT_EXACT1071" and
        current20["prior_context"] == m["baseline"]["current1069"] and
        current20["prior_count"] == 1069 and
        current20["native20_adoption"] == m["baseline"]["native20_adoption"] and
        current20["native20_observation"] == adoption20["observer_result"] and
        current20["native20_inventory"] == adoption20["inventory"] and
        current20["entered_native20"] == adoption20["consumed"] and
        current20["entered_native20_count"] == 2 and
        current20["native20_uninvoked"] == adoption20["uninvoked"] and
        current20["native20_unresolved"] == current20["native20_no_source_entry"] == [] and
        current20["count"] == 1071 and
        current20["excluded_source_ids"] == ids20 and
        len(set(ids20)) == 1071 and
        "c2d52d804dfb04275751cd47db49d3fdba660985" not in ids20,
        "Exact current1071 union includes only the two entered sources")
    providers21 = json.loads(get_blob(m["baseline"]["actual156"]))
    require(providers21["schema"] == "P196_ACTUAL156_QUALIFIED_PROVIDER_TABLE_V1" and
        providers21["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE20_PARTITION_ADOPTED" and
        providers21["retained_actual155"] == m["baseline"]["actual155"] and
        providers21["adoption"] == m["baseline"]["native20_adoption"] and
        providers21["current1071"] == m["baseline"]["current1071"] and
        providers21["providers"][:155] == providers20["providers"] and
        providers21["providers"][155:] == adoption20["source_and_type_admissions"] and
        len(providers21["providers"]) == 156 and
        providers21["counts"] == {"prior_qualified": 155, "new_source_and_type_admissions": 1,
            "providers": 156, "total_object_bytes": 82999824, "new_object_bytes": 195392,
            "new_public_types": 5, "new_ordered_audits": 5} and
        sum(r["object"]["bytes"] for r in providers21["providers"]) == 82999824 and
        providers21["binary_full_readback"] == {
            "prior155": providers20["binary_full_readback"],
            "native20": m["baseline"]["native20_member_readback"]},
        "First155 literal qualified rows plus the exact actual Scalar source/type admission")
    ratification20 = json.loads(get_blob(m["baseline"]["native20_ratification"]))
    require(ratification20["schema"] == "P196_FINITE196_NATIVE20_ROOT_RATIFICATION_V1" and
        ratification20["status"] == "ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS" and
        ratification20["adoption"] == m["baseline"]["native20_adoption"] and
        ratification20["providers"] == m["baseline"]["actual156"] and
        ratification20["current"] == m["baseline"]["current1071"] and
        ratification20["prior_providers"] == m["baseline"]["actual155"] and
        ratification20["first155_rows_literal"] is True and
        ratification20["origin"] == adoption20["origin"] and
        ratification20["observer"] == adoption20["observer"] and
        ratification20["observation"] == adoption20["observer_result"] and
        ratification20["observer_peer"] == adoption20["observer_peer"] and
        ratification20["member_readback"] == m["baseline"]["native20_member_readback"] and
        ratification20["custody"] == adoption20["custody"] and
        ratification20["physical_evidence_checkpoint"] == adoption20["physical_checkpoint"]["commit"] and
        ratification20["counts"] == {"prior_providers": 155, "admitted": 1, "providers": 156,
            "entered": 2, "rejected": 1, "uninvoked": 1, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1071, "new_public_types": 5,
            "new_ordered_audits": 5} and
        ratification20["total_object_bytes"] == 82999824 and
        ratification20["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_original_job_log_requests": 1,
            "prior_native19_observer_invocations": 1, "prior_native19_complete_observer_results": 1,
            "prior_native18_observer_invocations": 1, "prior_native18_complete_observer_results": 1,
            "prior_native17_observer_invocations": 1, "prior_native17_complete_observer_results": 1,
            "prior_native16_observer_invocations": 2, "prior_native16_complete_observer_results": 1,
            "native_replays": 0, "provider_reexecution": 0} and
        ratification20["uninvoked_sources"] == adoption20["uninvoked"],
        "Root current156 ratification with exact rejected and uninvoked scopes")
    adoption21 = json.loads(get_blob(m["baseline"]["native21_adoption"]))
    require(adoption21["schema"] == "P196_FINITE196_NATIVE21_ROOT_ADOPTION_V1" and
        adoption21["status"] == "VERIFIED_COMPLETE_NATIVE21_PARTITION" and
        adoption21["origin"] == {"run_id": 53194254423, "job_id": 164726450131,
            "head": "2fde3980317d01934fd35259492d77127cd87a34",
            "stage": "f773d151d1600c04a0cd13334c9c0b47167dc54e", "attempt": 1, "run_number": 1} and
        adoption21["prior_actual156"] == m["baseline"]["actual156"] and
        adoption21["prior_adoption"] == m["baseline"]["native20_adoption"] and
        adoption21["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption21["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption21["findings"] == [] and adoption21["complete_batch"] is True and
        adoption21["comparisons"] == 756 and
        len(adoption21["source_and_type_admissions"]) == 3 and
        len(adoption21["consumed"]) == 4 and len(adoption21["rejected_sources"]) == 1 and
        len(adoption21["uninvoked"]) == 1 and
        adoption21["unresolved_sources"] == adoption21["no_source_entry"] == [] and
        adoption21["original_provider_count"] == 156 and
        adoption21["provider_count_after_admission"] == 159 and
        adoption21["prior_provider_scopes_unchanged"] is True and
        adoption21["provider_recompilations"] == 0 and
        adoption21["new_original_object_bytes"] == 752584 and
        adoption21["binary_full_readback"] == m["baseline"]["native21_member_readback"],
        "Exact actual Native21 three-admission four-consumed partial-success partition")
    require([r["status"] for r in adoption21["source_dispositions"]] ==
            ["SOURCE_REJECTED", "EXPLICIT_UNINVOKED", "SOURCE_AND_TYPE_PASS_CANDIDATE",
             "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE"] and
        [r["index"] for r in adoption21["source_and_type_admissions"]] == [2, 3, 4] and
        [r["module"] for r in adoption21["source_and_type_admissions"]] == [
            "P196.OriginalMotifCycleSign", "P196.OriginalMotifEscapeAllFrames",
            "P196.OriginalMotifZeroEntryObstruction"] and
        [r["public_types"] for r in adoption21["source_and_type_admissions"]] == [5, 1, 1] and
        [len(r["ordered_source_audits"]) for r in adoption21["source_and_type_admissions"]] == [5, 1, 1] and
        [r["source"]["git_blob"] for r in adoption21["source_and_type_admissions"]] == [
            "199a964556152aa0952395785abfef12d972d7cd",
            "2d21128926d7e9cce7c44faf6c17b9f8bc449f43",
            "c2d52d804dfb04275751cd47db49d3fdba660985"] and
        [r["object"] for r in adoption21["source_and_type_admissions"]] == [
            {"git_blob": "2fb6751a8ee962375684dbadeff64e10a07dc7e6", "bytes": 490368,
             "sha256": "e9f8ac539961b98b98f46c4748633dc9404c19765ee38b2d1d521285c25def59"},
            {"git_blob": "615f1e895c601a1d57dc40c641eabdf88c0d7aa1", "bytes": 207768,
             "sha256": "09a925ea3736d7c5e86f5b884e0c909862d453f3236ecec48b130e637378a46a"},
            {"git_blob": "35568c5c90b241bf1ff0206f7a08b1c96860d506", "bytes": 54448,
             "sha256": "4f7ce1b90338b89c4c5af4b5836d94d264a23c70884c44f255c07da94086b527"}] and
        [r["source"]["git_blob"] for r in adoption21["consumed"]] == [
            "632b057b73ea69c1a96ca35df6de3664f65d1dd3",
            "199a964556152aa0952395785abfef12d972d7cd",
            "2d21128926d7e9cce7c44faf6c17b9f8bc449f43",
            "c2d52d804dfb04275751cd47db49d3fdba660985"] and
        adoption21["rejected_sources"][0]["source"]["git_blob"] ==
            "632b057b73ea69c1a96ca35df6de3664f65d1dd3" and
        adoption21["rejected_sources"][0]["status"] == "SOURCE_REJECTED" and
        adoption21["rejected_sources"][0]["consumed"] is True and
        adoption21["rejected_sources"][0]["admitted"] is False and
        adoption21["uninvoked"][0] == adoption21["source_dispositions"][1] and
        adoption21["uninvoked"][0]["source"]["git_blob"] ==
            "1846e2aa5790f1e9002725ce1625bd09feff71b2" and
        adoption21["uninvoked"][0]["status"] == "EXPLICIT_UNINVOKED" and
        adoption21["uninvoked"][0]["consumed"] is False,
        "Only actual CycleSign AllFrames ZeroEntry qualify; old Trace consumed and ActualEntry unentered")
    require(adoption21["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption21["actual_observer_invocations"] == 1 and
        adoption21["complete_results"] == 1 and adoption21["original_job_log_requests"] == 1 and
        adoption21["prior_native20_observer_execution"] == adoption20["observer_execution"] and
        adoption21["prior_native20_ratification"] == m["baseline"]["native20_ratification"] and
        adoption21["prior_native19_observer_execution"] == adoption19["observer_execution"] and
        adoption21["prior_native19_ratification"] == m["baseline"]["native19_ratification"] and
        adoption21["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption21["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption21["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption21["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption21["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption21["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption21["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native21 and prior20/19/18/17 single results preserve Native16 two-invocation history")
    current21 = json.loads(get_blob(m["baseline"]["current1075"]))
    ids21 = sorted(set(current20["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption21["consumed"]})
    require(current21["schema"] == "P196_CURRENT_ORIGINAL1075_CONSUMPTION_V1" and
        current21["status"] == "ROOT_ADOPTED_CURRENT_EXACT1075" and
        current21["prior_context"] == m["baseline"]["current1071"] and
        current21["prior_count"] == 1071 and
        current21["native21_adoption"] == m["baseline"]["native21_adoption"] and
        current21["native21_observation"] == adoption21["observer_result"] and
        current21["native21_inventory"] == adoption21["inventory"] and
        current21["entered_native21"] == adoption21["consumed"] and
        current21["entered_native21_count"] == 4 and
        current21["native21_uninvoked"] == adoption21["uninvoked"] and
        current21["native21_unresolved"] == current21["native21_no_source_entry"] == [] and
        current21["count"] == 1075 and
        current21["excluded_source_ids"] == ids21 and
        len(set(ids21)) == 1075 and
        "1846e2aa5790f1e9002725ce1625bd09feff71b2" not in ids21,
        "Exact current1075 union includes only four actual entered sources")
    providers22 = json.loads(get_blob(m["baseline"]["actual159"]))
    require(providers22["schema"] == "P196_ACTUAL159_QUALIFIED_PROVIDER_TABLE_V1" and
        providers22["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE21_PARTITION_ADOPTED" and
        providers22["retained_actual156"] == m["baseline"]["actual156"] and
        providers22["adoption"] == m["baseline"]["native21_adoption"] and
        providers22["current1075"] == m["baseline"]["current1075"] and
        providers22["providers"][:156] == providers21["providers"] and
        providers22["providers"][156:] == adoption21["source_and_type_admissions"] and
        len(providers22["providers"]) == 159 and
        providers22["counts"] == {"prior_qualified": 156, "new_source_and_type_admissions": 3,
            "providers": 159, "total_object_bytes": 83752408, "new_object_bytes": 752584,
            "new_public_types": 7, "new_ordered_audits": 7} and
        sum(r["object"]["bytes"] for r in providers22["providers"]) == 83752408 and
        providers22["binary_full_readback"] == {
            "prior156": providers21["binary_full_readback"],
            "native21": m["baseline"]["native21_member_readback"]},
        "First156 complete rows literal plus three exact actual source/type admissions")
    ratification21 = json.loads(get_blob(m["baseline"]["native21_ratification"]))
    require(ratification21["schema"] == "P196_NATIVE21_ROOT_ACTUAL_ADOPTION_RATIFICATION_V1" and
        ratification21["status"] == "ROOT_RATIFIED_ACTUAL159_CURRENT1075" and
        ratification21["adoption"] == m["baseline"]["native21_adoption"] and
        ratification21["providers"] == m["baseline"]["actual159"] and
        ratification21["current"] == m["baseline"]["current1075"] and
        ratification21["prior"] == {
            "providers": m["baseline"]["actual156"], "current": m["baseline"]["current1071"],
            "adoption": m["baseline"]["native20_adoption"], "ratification": m["baseline"]["native20_ratification"]} and
        ratification21["origin"] == adoption21["origin"] and
        ratification21["observation"] == adoption21["observer_result"] and
        ratification21["observer_peer"] == adoption21["observer_peer"] and
        ratification21["member_readback"] == m["baseline"]["native21_member_readback"] and
        ratification21["original_evidence_checkpoint"] == adoption21["physical_checkpoint"]["commit"] and
        ratification21["original_evidence_checkpoint_readback"] == m["baseline"]["native21_raw_evidence_checkpoint_readback"] and
        ratification21["counts"] == {"providers": 159, "current_consumed": 1075,
            "new_admissions": 3, "new_consumed": 4, "new_full_types": 7, "new_ordered_audits": 7,
            "total_object_bytes": 83752408, "new_object_bytes": 752584} and
        ratification21["admitted"] == [
            {k: r[k] for k in ("module", "source", "object")} for r in adoption21["source_and_type_admissions"]] and
        ratification21["rejected_sources"] == adoption21["rejected_sources"] and
        ratification21["uninvoked_sources"] == adoption21["uninvoked"] and
        ratification21["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_complete_adopter_results": 1,
            "current_original_job_log_requests": 1, "old_source_replays": 0,
            "old_driver_replays": 0, "old_original_endpoint_requests": 0},
        "Exact Root actual159 ratification retains three admissions and distinct rejected/uninvoked scopes")
    adoption22 = json.loads(get_blob(m["baseline"]["native22_adoption"]))
    require(adoption22["schema"] == "P196_FINITE196_NATIVE22_ROOT_ADOPTION_V1" and
        adoption22["status"] == "VERIFIED_COMPLETE_NATIVE22_PARTITION" and
        adoption22["origin"] == {"run_id": 53197549480, "job_id": 164736947671,
            "head": "e55680d149ff9587aac1354219d75cb96f8ceb96",
            "stage": "1992c37bd9f5082a9ad0dfa99044333abcd7ad4f", "attempt": 1, "run_number": 1} and
        adoption22["prior_actual159"] == m["baseline"]["actual159"] and
        adoption22["prior_adoption"] == m["baseline"]["native21_adoption"] and
        adoption22["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption22["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption22["findings"] == [] and adoption22["complete_batch"] is True and
        adoption22["comparisons"] == 662 and
        len(adoption22["source_and_type_admissions"]) == 3 and
        len(adoption22["consumed"]) == 3 and
        adoption22["rejected_sources"] == adoption22["uninvoked"] ==
            adoption22["unresolved_sources"] == adoption22["no_source_entry"] == [] and
        adoption22["original_provider_count"] == 159 and
        adoption22["provider_count_after_admission"] == 162 and
        adoption22["prior_provider_scopes_unchanged"] is True and
        adoption22["provider_recompilations"] == 0 and
        adoption22["new_original_object_bytes"] == 555792 and
        adoption22["binary_full_readback"] == m["baseline"]["native22_member_readback"],
        "Exact actual Native22 three-admission three-consumed complete partition")
    require([r["status"] for r in adoption22["source_dispositions"]] ==
            ["SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
             "SOURCE_AND_TYPE_PASS_CANDIDATE"] and
        [r["index"] for r in adoption22["source_and_type_admissions"]] == [0, 1, 2] and
        [r["module"] for r in adoption22["source_and_type_admissions"]] == [
            "P196.OriginalMotifEscapeTrace", "P196.OriginalMotifActualEntryObstruction",
            "P196.OriginalMotifDefectSignFlip"] and
        [r["public_types"] for r in adoption22["source_and_type_admissions"]] == [2, 2, 1] and
        [len(r["ordered_source_audits"]) for r in adoption22["source_and_type_admissions"]] == [2, 2, 1] and
        [r["source"]["git_blob"] for r in adoption22["source_and_type_admissions"]] == [
            "a33c13f3bbfc9e8ad06f463e53ccf95de9cac552",
            "1846e2aa5790f1e9002725ce1625bd09feff71b2",
            "678b1b22b877a5b9346fedf92107d5d09971599d"] and
        [r["object"] for r in adoption22["source_and_type_admissions"]] == [
            {"git_blob": "0ad29c870460e66b4a37bf795df630eee3ef0bee", "bytes": 371160,
             "sha256": "e966981d397e6ae2acce4d0e5d96e63a2ea39e922282c86104d755198ab133d7"},
            {"git_blob": "9446dd7aaac0150518f31b3a656a776ddd086fd9", "bytes": 80112,
             "sha256": "2ab42e563ce796315c5a9cfea674604babde0b70515115f48ac65c1e34d72f99"},
            {"git_blob": "b1952b093dc66c86415d2b4d144f2231242937dd", "bytes": 104520,
             "sha256": "9522838ca5a88a8c627ef2a8434137c42137a5cf305e56ad1ce41758ed5792bd"}] and
        adoption22["consumed"] == adoption22["source_dispositions"] and
        all(r["consumed"] is True for r in adoption22["consumed"]) and
        [r["source"]["git_blob"] for r in adoption22["consumed"]] == [
            "a33c13f3bbfc9e8ad06f463e53ccf95de9cac552",
            "1846e2aa5790f1e9002725ce1625bd09feff71b2",
            "678b1b22b877a5b9346fedf92107d5d09971599d"],
        "Only original Trace ActualEntry SignFlip qualify with all three identities consumed")
    require(adoption22["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption22["actual_observer_invocations"] == 1 and
        adoption22["complete_results"] == 1 and adoption22["original_job_log_requests"] == 1 and
        adoption22["prior_native21_observer_execution"] == adoption21["observer_execution"] and
        adoption22["prior_native21_ratification"] == m["baseline"]["native21_ratification"] and
        adoption22["prior_native20_observer_execution"] == adoption20["observer_execution"] and
        adoption22["prior_native20_ratification"] == m["baseline"]["native20_ratification"] and
        adoption22["prior_native19_observer_execution"] == adoption19["observer_execution"] and
        adoption22["prior_native19_ratification"] == m["baseline"]["native19_ratification"] and
        adoption22["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption22["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption22["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption22["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption22["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption22["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption22["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native22 and prior21/20/19/18/17 single results preserve Native16 two-invocation history")
    current22 = json.loads(get_blob(m["baseline"]["current1078"]))
    ids22 = sorted(set(current21["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption22["consumed"]})
    require(current22["schema"] == "P196_CURRENT_ORIGINAL1078_CONSUMPTION_V1" and
        current22["status"] == "ROOT_ADOPTED_CURRENT_EXACT1078" and
        current22["prior_context"] == m["baseline"]["current1075"] and
        current22["prior_count"] == 1075 and
        current22["native22_adoption"] == m["baseline"]["native22_adoption"] and
        current22["native22_observation"] == adoption22["observer_result"] and
        current22["native22_inventory"] == adoption22["inventory"] and
        current22["entered_native22"] == adoption22["consumed"] and
        current22["entered_native22_count"] == 3 and
        current22["native22_uninvoked"] == current22["native22_unresolved"] ==
            current22["native22_no_source_entry"] == [] and
        current22["count"] == 1078 and
        current22["excluded_source_ids"] == ids22 and
        len(set(ids22)) == 1078,
        "Exact current1078 union includes the three actual entered sources")
    providers23 = json.loads(get_blob(m["baseline"]["actual162"]))
    require(providers23["schema"] == "P196_ACTUAL162_QUALIFIED_PROVIDER_TABLE_V1" and
        providers23["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE22_PARTITION_ADOPTED" and
        providers23["retained_actual159"] == m["baseline"]["actual159"] and
        providers23["adoption"] == m["baseline"]["native22_adoption"] and
        providers23["current1078"] == m["baseline"]["current1078"] and
        providers23["providers"][:159] == providers22["providers"] and
        providers23["providers"][159:] == adoption22["source_and_type_admissions"] and
        len(providers23["providers"]) == 162 and
        providers23["counts"] == {"prior_qualified": 159, "new_source_and_type_admissions": 3,
            "providers": 162, "total_object_bytes": 84308200, "new_object_bytes": 555792,
            "new_public_types": 5, "new_ordered_audits": 5} and
        sum(r["object"]["bytes"] for r in providers23["providers"]) == 84308200 and
        providers23["binary_full_readback"] == {
            "prior159": providers22["binary_full_readback"],
            "native22": m["baseline"]["native22_member_readback"]},
        "First159 complete rows literal plus three exact actual source/type admissions")
    ratification22 = json.loads(get_blob(m["baseline"]["native22_ratification"]))
    require(ratification22["schema"] == "P196_NATIVE22_ROOT_ACTUAL_ADOPTION_RATIFICATION_V1" and
        ratification22["status"] == "ROOT_RATIFIED_ACTUAL162_CURRENT1078" and
        ratification22["adoption"] == m["baseline"]["native22_adoption"] and
        ratification22["providers"] == m["baseline"]["actual162"] and
        ratification22["current"] == m["baseline"]["current1078"] and
        ratification22["prior"] == {
            "providers": m["baseline"]["actual159"], "current": m["baseline"]["current1075"],
            "adoption": m["baseline"]["native21_adoption"], "ratification": m["baseline"]["native21_ratification"]} and
        ratification22["origin"] == adoption22["origin"] and
        ratification22["observation"] == adoption22["observer_result"] and
        ratification22["observer_peer"] == adoption22["observer_peer"] and
        ratification22["member_readback"] == m["baseline"]["native22_member_readback"] and
        ratification22["original_evidence_checkpoint"] == adoption22["physical_checkpoint"]["commit"] and
        ratification22["original_evidence_checkpoint_readback"] == m["baseline"]["native22_raw_evidence_checkpoint_readback"] and
        ratification22["counts"] == {"providers": 162, "current_consumed": 1078,
            "new_admissions": 3, "new_consumed": 3, "new_full_types": 5, "new_ordered_audits": 5,
            "total_object_bytes": 84308200, "new_object_bytes": 555792} and
        ratification22["admitted"] == [
            {k: r[k] for k in ("module", "source", "object")} for r in adoption22["source_and_type_admissions"]] and
        ratification22["rejected_sources"] == ratification22["uninvoked_sources"] == [] and
        ratification22["execution"] == {
            "current_observer_invocations": 1, "current_complete_observer_results": 1,
            "current_adopter_invocations": 1, "current_complete_adopter_results": 1,
            "current_original_job_log_requests": 1, "old_source_replays": 0,
            "old_driver_replays": 0, "old_original_endpoint_requests": 0},
        "Exact Root actual162 ratification retains all three admissions and zero other dispositions")
    adoption23 = json.loads(get_blob(m["baseline"]["native23_adoption"]))
    require(adoption23["schema"] == "P196_FINITE196_NATIVE23_ROOT_ADOPTION_V1" and
        adoption23["status"] == "VERIFIED_COMPLETE_NATIVE23_PARTITION" and
        adoption23["origin"] == {"run_id":53201465042,"job_id":164749343999,"head":"9b7d6cd0b0d0581cd9c439fc3d3748e0933a0eb0","stage":"57302411008667f40d1b8492b73b16ca912a49de","attempt":1,"run_number":1} and
        adoption23["prior_actual162"] == m["baseline"]["actual162"] and
        adoption23["prior_adoption"] == m["baseline"]["native22_adoption"] and
        adoption23["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption23["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption23["findings"] == [] and adoption23["complete_batch"] is True and
        adoption23["comparisons"] == 412 and
        len(adoption23["source_and_type_admissions"]) == 1 and
        len(adoption23["consumed"]) == 2 and len(adoption23["rejected_sources"]) == 1 and
        len(adoption23["uninvoked"]) == 1 and
        adoption23["unresolved_sources"] == adoption23["no_source_entry"] == [] and
        adoption23["original_provider_count"] == 162 and
        adoption23["provider_count_after_admission"] == 163 and
        adoption23["prior_provider_scopes_unchanged"] is True and
        adoption23["provider_recompilations"] == 0 and
        adoption23["new_original_object_bytes"] == 300096 and
        adoption23["binary_full_readback"] == m["baseline"]["native23_member_readback"],
        "Exact actual Native23 one-admission two-consumed mixed partition")
    require(adoption23["source_dispositions"] == [{"index":0,"module":"P196.OriginalMotifTwoCellGrowth","source":{"git_blob":"2151affd8d3aab0393bd4a2a0f0189010e9ea305","bytes":5008,"sha256":"af33eb91d5e14b01021b33a6e404c141cf0a2f3dbfe7daa118bcf207bef0e406"},"status":"SOURCE_REJECTED","consumed":True,"admitted":False},{"index":1,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"7306761cdae65e079bc0203e9b3bd061a3b507ac","bytes":7858,"sha256":"2b70b991db53cda4b3111e8324eea434d86841dfd4e217823567fd9dc5d37f63"},"status":"EXPLICIT_UNINVOKED","consumed":False},{"index":2,"module":"P196.OriginalMotifDistinctTrace25","source":{"git_blob":"4f0cafe32f7def1630d78e89a76d91d9431aa563","bytes":9439,"sha256":"8e6a5624619bea5ef945e0c2fe7563e5e95f8d052c2794d97f18d51ee64a4f63"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":True}] and
        adoption23["consumed"] == [adoption23["source_dispositions"][i] for i in (0, 2)] and
        adoption23["rejected_sources"] == [adoption23["source_dispositions"][0]] and
        adoption23["uninvoked"] == [adoption23["source_dispositions"][1]] and
        [r["index"] for r in adoption23["source_and_type_admissions"]] == [2] and
        [r["module"] for r in adoption23["source_and_type_admissions"]] ==
            ["P196.OriginalMotifDistinctTrace25"] and
        [r["source"] for r in adoption23["source_and_type_admissions"]] == [{"git_blob":"4f0cafe32f7def1630d78e89a76d91d9431aa563","bytes":9439,"sha256":"8e6a5624619bea5ef945e0c2fe7563e5e95f8d052c2794d97f18d51ee64a4f63"}] and
        [r["driver"] for r in adoption23["source_and_type_admissions"]] == [{"git_blob":"728f77a6d3380fad81a0734b1868e89a191cc903","bytes":1486,"sha256":"9c6a5f52ba77a3c8fe6120b0718d12ec24c753601e2c03a1af901ac8721e15be"}] and
        [r["source_API"] for r in adoption23["source_and_type_admissions"]] == [{"git_blob":"cef50b9c6d291a93510cae5223e3312d9f939002","bytes":248364,"sha256":"ffd1c00a92838cf77bd33b17b0a98dee5afbc6208729b22a8936f5f1fab18958"}] and
        [r["source_peer"] for r in adoption23["source_and_type_admissions"]] == [{"git_blob":"1e49fabd8ff4bebb89109fa94de7c5c45483682d","bytes":4993,"sha256":"e70518ffbb638ebd95c32fc478f426ffb0a2069d4c1471ba943228921360bdad"}] and
        [r["imports"] for r in adoption23["source_and_type_admissions"]] == [["P196.OriginalMotifCycleBudget","P196.OriginalMotifZeroDefectEntry","P196.OriginalMotifBaseSafety"]] and
        [r["public_types"] for r in adoption23["source_and_type_admissions"]] == [4] and
        [r["ordered_source_audits"] for r in adoption23["source_and_type_admissions"]] ==
            [["P196.OriginalMotifDistinctTrace25.row25_fold_no_nonempty_edge","P196.OriginalMotifDistinctTrace25.row25_original_attachment","P196.OriginalMotifDistinctTrace25.certificate_never_hits_row25_fold"]] and
        all(r["ordered_type_audits"] == r["ordered_source_audits"] and
            r["original_run"] == adoption23["origin"] for r in adoption23["source_and_type_admissions"]) and
        [r["object"] for r in adoption23["source_and_type_admissions"]] == [{"bytes":300096,"git_blob":"35aa3f1cfbfaa5fba4a50b9e20ad55051543680f","sha256":"4dc9c72b2844a2ec643b8e6059e6c65a2ee0420f5a69ce5ba86be03adc9a6fad"}],
        "Only original Row25 source and complete imported types qualify; rejected TwoCell consumed and Primitive uninvoked")
    require(adoption23["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption23["actual_observer_invocations"] == 1 and
        adoption23["complete_results"] == 1 and adoption23["original_job_log_requests"] == 1 and
        adoption23["prior_native22_observer_execution"] == adoption22["observer_execution"] and
        adoption23["prior_native22_ratification"] == m["baseline"]["native22_ratification"] and
        adoption23["prior_native21_observer_execution"] == adoption21["observer_execution"] and
        adoption23["prior_native21_ratification"] == m["baseline"]["native21_ratification"] and
        adoption23["prior_native20_observer_execution"] == adoption20["observer_execution"] and
        adoption23["prior_native20_ratification"] == m["baseline"]["native20_ratification"] and
        adoption23["prior_native19_observer_execution"] == adoption19["observer_execution"] and
        adoption23["prior_native19_ratification"] == m["baseline"]["native19_ratification"] and
        adoption23["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption23["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption23["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption23["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption23["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption23["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption23["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native23 one complete observer retains every earlier execution history including Native16 two invocations")
    current23 = json.loads(get_blob(m["baseline"]["current1080"]))
    ids23 = sorted(set(current22["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption23["consumed"]})
    require(current23["schema"] == "P196_CURRENT_ORIGINAL1080_CONSUMPTION_V1" and
        current23["status"] == "ROOT_ADOPTED_CURRENT_EXACT1080" and
        current23["prior_context"] == m["baseline"]["current1078"] and
        current23["prior_count"] == 1078 and
        current23["native23_adoption"] == m["baseline"]["native23_adoption"] and
        current23["native23_observation"] == adoption23["observer_result"] and
        current23["native23_inventory"] == adoption23["inventory"] and
        current23["entered_native23"] == adoption23["consumed"] and
        current23["entered_native23_count"] == 2 and
        current23["native23_uninvoked"] == adoption23["uninvoked"] and
        current23["native23_unresolved"] == current23["native23_no_source_entry"] == [] and
        current23["count"] == 1080 and
        current23["excluded_source_ids"] == ids23 and
        len(set(ids23)) == 1080 and
        "7306761cdae65e079bc0203e9b3bd061a3b507ac" not in ids23,
        "Exact current1080 union consumes only entered sources and preserves Primitive eligibility")
    providers24 = json.loads(get_blob(m["baseline"]["actual163"]))
    require(providers24["schema"] == "P196_ACTUAL163_QUALIFIED_PROVIDER_TABLE_V1" and
        providers24["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE23_PARTITION_ADOPTED" and
        providers24["retained_actual162"] == m["baseline"]["actual162"] and
        providers24["adoption"] == m["baseline"]["native23_adoption"] and
        providers24["current1080"] == m["baseline"]["current1080"] and
        providers24["providers"][:162] == providers23["providers"] and
        providers24["providers"][162:] == adoption23["source_and_type_admissions"] and
        len(providers24["providers"]) == 163 and
        providers24["counts"] == {"prior_qualified": 162, "new_source_and_type_admissions": 1,
            "providers": 163, "total_object_bytes": 84608296, "new_object_bytes": 300096,
            "new_public_types": 4, "new_ordered_audits": 3} and
        sum(r["object"]["bytes"] for r in providers24["providers"]) == 84608296 and
        providers24["binary_full_readback"] == {
            "prior162": providers23["binary_full_readback"],
            "native23": m["baseline"]["native23_member_readback"]},
        "First162 complete rows literal plus the exact actual Row25 source and complete-type admission")
    ratification23 = json.loads(get_blob(m["baseline"]["native23_ratification"]))
    require(ratification23["schema"] == "P196_FINITE196_NATIVE23_ROOT_RATIFICATION_V1" and
        ratification23["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification23["adoption"] == m["baseline"]["native23_adoption"] and
        ratification23["providers"] == m["baseline"]["actual163"] and
        ratification23["current"] == m["baseline"]["current1080"] and
        ratification23["prior"] == {
            "providers": m["baseline"]["actual162"], "current": m["baseline"]["current1078"],
            "adoption": m["baseline"]["native22_adoption"], "ratification": m["baseline"]["native22_ratification"]} and
        ratification23["origin"] == adoption23["origin"] and
        ratification23["observation"] == adoption23["observer_result"] and
        ratification23["observer_peer"] == adoption23["observer_peer"] and
        ratification23["member_readback"] == m["baseline"]["native23_member_readback"] and
        ratification23["original_evidence_checkpoint"] == adoption23["physical_checkpoint"]["commit"] and
        ratification23["original_evidence_checkpoint_readback"] == m["baseline"]["native23_raw_evidence_checkpoint_readback"] and
        ratification23["counts"] == {"providers":163,"consumed_ledger":1080,"new_admitted_sources":1,"new_consumed_sources":2,"rejected_sources":1,"uninvoked_sources":1,"unresolved_sources":0,"new_public_types":4,"new_ordered_audits":3,"new_object_bytes":300096,"total_object_bytes":84608296} and
        ratification23["admitted"] == [
            {k: r[k] for k in ("module", "source", "object", "public_types", "printed_axioms")}
            for r in adoption23["source_and_type_admissions"]] and
        ratification23["rejected_sources"] == adoption23["rejected_sources"] and
        ratification23["uninvoked_sources"] == adoption23["uninvoked"] and
        ratification23["execution"] == {"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"actual_native_activations":1,"publisher_invocations":2,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0},
        "Exact Root actual163 ratification distinguishes publisher calls2 from the single native activation")
    adoption24 = json.loads(get_blob(m["baseline"]["native24_adoption"]))
    require(adoption24["schema"] == "P196_FINITE196_NATIVE24_ROOT_ADOPTION_V1" and
        adoption24["status"] == "VERIFIED_COMPLETE_NATIVE24_PARTITION" and
        adoption24["origin"] == {"run_id":53205532185,"job_id":164762243534,"head":"7b8b457dc9edda294bf103de8e63022fcd429b01","stage":"8d433a92c02afb3bc942a7f12d9c14f01ffdb5ed","attempt":1,"run_number":1} and
        adoption24["prior_actual163"] == m["baseline"]["actual163"] and
        adoption24["prior_adoption"] == m["baseline"]["native23_adoption"] and
        adoption24["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption24["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption24["findings"] == [] and adoption24["complete_batch"] is True and
        adoption24["comparisons"] == 565 and
        len(adoption24["source_and_type_admissions"]) == 1 and
        len(adoption24["consumed"]) == 4 and len(adoption24["rejected_sources"]) == 3 and
        len(adoption24["uninvoked"]) == 0 and
        adoption24["unresolved_sources"] == adoption24["no_source_entry"] == [] and
        adoption24["original_provider_count"] == 163 and
        adoption24["provider_count_after_admission"] == 164 and
        adoption24["prior_provider_scopes_unchanged"] is True and
        adoption24["provider_recompilations"] == 0 and
        adoption24["new_original_object_bytes"] == 302200 and
        adoption24["binary_full_readback"] == m["baseline"]["native24_member_readback"],
        "Exact actual Native24 one-admission four-consumed mixed partition")
    require(adoption24["source_dispositions"] == [{"index":0,"module":"P196.OriginalMotifTwoCellGrowth","source":{"git_blob":"2a6e81d68cf0830792e3fa01eceb6ca6070f31b2","bytes":5039,"sha256":"e70895f45e09f152a97f10a79e8ff8cfefc2516d213428883f21f05b69aad18e"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":True},{"index":1,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"7306761cdae65e079bc0203e9b3bd061a3b507ac","bytes":7858,"sha256":"2b70b991db53cda4b3111e8324eea434d86841dfd4e217823567fd9dc5d37f63"},"status":"SOURCE_REJECTED","consumed":True,"admitted":False},{"index":2,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","bytes":23871,"sha256":"a4ae1238b422e2108960e8a109416755761f9a6598dd16e4b5d3a940ab54a8a5"},"status":"SOURCE_REJECTED","consumed":True,"admitted":False},{"index":3,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"f84c7f76c4ba5540df6233a7065c850de3df869e","bytes":6716,"sha256":"c3d0c4acbcb43ddf85484cd8f6cef609242ffd5b4d796b56f71c09e3f44cac4a"},"status":"SOURCE_REJECTED","consumed":True,"admitted":False}] and
        adoption24["consumed"] == adoption24["source_dispositions"] and
        adoption24["rejected_sources"] == adoption24["source_dispositions"][1:] and
        adoption24["uninvoked"] == [] and
        [r["index"] for r in adoption24["source_and_type_admissions"]] == [0] and
        [r["module"] for r in adoption24["source_and_type_admissions"]] == ["P196.OriginalMotifTwoCellGrowth"] and
        [r["source"] for r in adoption24["source_and_type_admissions"]] == [{"git_blob":"2a6e81d68cf0830792e3fa01eceb6ca6070f31b2","bytes":5039,"sha256":"e70895f45e09f152a97f10a79e8ff8cfefc2516d213428883f21f05b69aad18e"}] and
        [r["driver"] for r in adoption24["source_and_type_admissions"]] == [{"git_blob":"b65206c27eff0abd1ece5396ca120c8c5ba0f461","bytes":762,"sha256":"40f58b99953c61a642480433cb66fcf4924373f105bc25f0b689b42f32700820"}] and
        [r["source_API"] for r in adoption24["source_and_type_admissions"]] == [{"git_blob":"4e6e1ac87c30cd1fca777c0101fa41c50cfbb7f7","bytes":175994,"sha256":"84ae4cfe8334df637d77605c61411672ee21854898e8fc67a7ffbece493fd560"}] and
        [r["source_peer"] for r in adoption24["source_and_type_admissions"]] == [{"git_blob":"ca860ec0a1d36715708a350498a7f4b6ac607e59","bytes":6378,"sha256":"b426f586e07b6386d3fc10f89bd77e3a9c17451f5afb40c5591e9a2599e3f96f"}] and
        [r["imports"] for r in adoption24["source_and_type_admissions"]] == [["P196.OriginalMotifCarryBudget"]] and
        [r["public_types"] for r in adoption24["source_and_type_admissions"]] == [2] and
        [r["ordered_source_audits"] for r in adoption24["source_and_type_admissions"]] == [["P196.OriginalMotifTwoCellGrowth.two_cell_growth_loop","P196.OriginalMotifTwoCellGrowth.two_cell_growth_edge"]] and
        [r["object"] for r in adoption24["source_and_type_admissions"]] == [{"bytes":302200,"git_blob":"7b719e3d49d68daf07d2bec87cdb26579b14bd1a","sha256":"13683613a0322d011878cbafa71ddad6017d6b3b0beeecc22fedb12ed597c023"}] and
        all(r["ordered_type_audits"] == r["ordered_source_audits"] and r["original_run"] == adoption24["origin"] for r in adoption24["source_and_type_admissions"]),
        "Only actual corrected TwoCell2a6 source and both complete imported types qualify; all three rejects stay consumed")
    require(adoption24["observer_execution"] == {
            "actual_observer_invocations": 1, "complete_results": 1, "original_job_log_requests": 1} and
        adoption24["actual_observer_invocations"] == 1 and
        adoption24["complete_results"] == 1 and adoption24["original_job_log_requests"] == 1 and
        adoption24["prior_native23_observer_execution"] == adoption23["observer_execution"] and
        adoption24["prior_native23_ratification"] == m["baseline"]["native23_ratification"] and
        adoption24["prior_native23_publication_history"] == {"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}} and
        adoption24["prior_native22_observer_execution"] == adoption22["observer_execution"] and
        adoption24["prior_native22_ratification"] == m["baseline"]["native22_ratification"] and
        adoption24["prior_native21_observer_execution"] == adoption21["observer_execution"] and
        adoption24["prior_native21_ratification"] == m["baseline"]["native21_ratification"] and
        adoption24["prior_native20_observer_execution"] == adoption20["observer_execution"] and
        adoption24["prior_native20_ratification"] == m["baseline"]["native20_ratification"] and
        adoption24["prior_native19_observer_execution"] == adoption19["observer_execution"] and
        adoption24["prior_native19_ratification"] == m["baseline"]["native19_ratification"] and
        adoption24["prior_native18_observer_execution"] == adoption18["observer_execution"] and
        adoption24["prior_native18_ratification"] == m["baseline"]["native18_ratification"] and
        adoption24["prior_native17_observer_execution"] == adoption17["observer_execution"] and
        adoption24["prior_native17_ratification"] == m["baseline"]["native17_ratification"] and
        adoption24["prior_native16_observer_execution"] == adoption16["observer_execution"] and
        adoption24["prior_native16_observer_error_history"] == m["baseline"]["native16_observer_error_history"] and
        adoption24["prior_native16_ratification"] == m["baseline"]["native16_ratification"],
        "Current Native24 one complete observer retains every earlier execution history including Native16 two invocations")
    current24 = json.loads(get_blob(m["baseline"]["current1084"]))
    ids24 = sorted(set(current23["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption24["consumed"]})
    require(current24["schema"] == "P196_CURRENT_ORIGINAL1084_CONSUMPTION_V1" and
        current24["status"] == "ROOT_ADOPTED_CURRENT_EXACT1084" and
        current24["prior_context"] == m["baseline"]["current1080"] and
        current24["prior_count"] == 1080 and
        current24["native24_adoption"] == m["baseline"]["native24_adoption"] and
        current24["native24_observation"] == adoption24["observer_result"] and
        current24["native24_inventory"] == adoption24["inventory"] and
        current24["entered_native24"] == adoption24["consumed"] and
        current24["entered_native24_count"] == 4 and
        current24["native24_uninvoked"] == adoption24["uninvoked"] and
        current24["native24_unresolved"] == current24["native24_no_source_entry"] == [] and
        current24["count"] == 1084 and
        current24["excluded_source_ids"] == ids24 and
        len(set(ids24)) == 1084,
        "Exact current1084 union consumes only entered sources and preserves the three rejected scopes")
    providers25 = json.loads(get_blob(m["baseline"]["actual164"]))
    require(providers25["schema"] == "P196_ACTUAL164_QUALIFIED_PROVIDER_TABLE_V1" and
        providers25["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE24_PARTITION_ADOPTED" and
        providers25["retained_actual163"] == m["baseline"]["actual163"] and
        providers25["adoption"] == m["baseline"]["native24_adoption"] and
        providers25["current1084"] == m["baseline"]["current1084"] and
        providers25["providers"][:163] == providers24["providers"] and
        providers25["providers"][163:] == adoption24["source_and_type_admissions"] and
        len(providers25["providers"]) == 164 and
        providers25["counts"] == {"prior_qualified": 163, "new_source_and_type_admissions": 1,
            "providers": 164, "total_object_bytes": 84910496, "new_object_bytes": 302200,
            "new_public_types": 2, "new_ordered_audits": 2} and
        sum(r["object"]["bytes"] for r in providers25["providers"]) == 84910496 and
        providers25["binary_full_readback"] == {
            "prior163": providers24["binary_full_readback"],
            "native24": m["baseline"]["native24_member_readback"]},
        "First163 complete rows literal plus the exact actual corrected TwoCell source and complete-type admission")
    ratification24 = json.loads(get_blob(m["baseline"]["native24_ratification"]))
    require(ratification24["schema"] == "P196_FINITE196_NATIVE24_ROOT_RATIFICATION_V1" and
        ratification24["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification24["adoption"] == m["baseline"]["native24_adoption"] and
        ratification24["providers"] == m["baseline"]["actual164"] and
        ratification24["current"] == m["baseline"]["current1084"] and
        ratification24["prior"] == {
            "providers": m["baseline"]["actual163"], "current": m["baseline"]["current1080"],
            "adoption": m["baseline"]["native23_adoption"], "ratification": m["baseline"]["native23_ratification"]} and
        ratification24["origin"] == adoption24["origin"] and
        ratification24["observation"] == adoption24["observer_result"] and
        ratification24["observer_peer"] == adoption24["observer_peer"] and
        ratification24["member_readback"] == m["baseline"]["native24_member_readback"] and
        ratification24["original_evidence_checkpoint"] == adoption24["physical_checkpoint"]["commit"] and
        ratification24["original_evidence_checkpoint_readback"] == m["baseline"]["native24_raw_evidence_checkpoint_readback"] and
        ratification24["counts"] == {"providers":164,"consumed_ledger":1084,"new_admitted_sources":1,"new_consumed_sources":4,"rejected_sources":3,"uninvoked_sources":0,"unresolved_sources":0,"new_public_types":2,"new_ordered_audits":2,"new_object_bytes":302200,"total_object_bytes":84910496} and
        ratification24["admitted"] == [
            {k: r[k] for k in ("module", "source", "object", "public_types", "printed_axioms")}
            for r in adoption24["source_and_type_admissions"]] and
        ratification24["rejected_sources"] == adoption24["rejected_sources"] and
        ratification24["uninvoked_sources"] == adoption24["uninvoked"] and
        ratification24["execution"] == {"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0},
        "Exact Root actual164 ratification preserves two data evaluations, one distinct result and one original activation")
    adopter_receipt24 = json.loads(get_blob(m["baseline"]["native24_adopter_actual_receipt"]))
    adopter_recovery24 = json.loads(get_blob(m["baseline"]["native24_adopter_resolved_history"]))
    adopter_initial24 = json.loads(get_blob(m["baseline"]["native24_adopter_initial_uncertainty"]))
    require(ratification24["adopter_actual_receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        ratification24["adopter_host_reset_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adopter_receipt24 == {"schema":"P196_NATIVE24_ROOT_ACTUAL_ADOPTER_RECEIPT_V1","status":"EXACT_REVIEWED_DATA_RESULT_RECOVERED_AND_PUBLISHED","source":{"git_blob":"3eba473e2bfd3c61c9e76fc8b6d2d1359826b0ce","bytes":44732,"sha256":"b8fc10187643d820f0946a0954bdc1eb8f46e84f92ad82fdf6e87270b516b979"},"peer":{"git_blob":"385b1d0dc4263277fdff5db4f7244e3e4ffd8137","bytes":3911,"sha256":"203a8b1555b040bb317b57d4fb700c6f8d31db69e83521cdd5100e380ded955e"},"input":{"git_blob":"6ac3d9c6faff4f3ae544423147c0a14830826a83","bytes":1293394,"sha256":"7e6654c361f1389b5a4cad5440600b2a89ddd756c5c660f668c272eca45bf3d7"},"result":{"git_blob":"52adf560edd077f817d8f015c3fed7aeeec0c63d","bytes":1881059,"sha256":"c708bbbbcb1ec1426420ad392b90e8cf9809f1641f7274aa5d89702565c41993"},"documents":{"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"}},"counts":{"prior_providers":163,"admitted":1,"providers":164,"entered":4,"rejected":3,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1084,"new_public_types":2,"new_ordered_audits":2},"actual_adopter_invocations":2,"complete_results":2,"distinct_result_documents":1,"recovery":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"actual_observer_invocations":1,"original_job_log_requests":1,"source_or_type_replays":0,"native_replays":0,"old_original_endpoint_requests":0} and
        adopter_recovery24 == {"schema":"P196_NATIVE24_DATA_ADOPTER_RESET_RECOVERY_V1","status":"PRIOR_COMPLETE_RESULT_FOUND_IDENTICAL_RECOVERY_CONFIRMED","initial_history":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"input":{"git_blob":"6ac3d9c6faff4f3ae544423147c0a14830826a83","bytes":1293394,"sha256":"7e6654c361f1389b5a4cad5440600b2a89ddd756c5c660f668c272eca45bf3d7"},"result":{"git_blob":"52adf560edd077f817d8f015c3fed7aeeec0c63d","bytes":1881059,"sha256":"c708bbbbcb1ec1426420ad392b90e8cf9809f1641f7274aa5d89702565c41993"},"prior_result_whole_blob_present_before_recovery_write":True,"total_data_builder_evaluations":2,"completed_data_builder_evaluations":2,"distinct_immutable_results":1,"confirmed_recovery_evaluations":1,"original_observer_invocations":1,"original_log_requests":1,"source_or_type_replays":0,"observer_replays":0,"native_replays":0,"explanation":"The interrupted original exec had saved the complete deterministic result before the host reset. A single post-reset data-only evaluation reproduced its exact whole bytes, and the original result blob was found remotely before any recovery write. Both completed data evaluations are retained; only one distinct result is adopted."} and
        adopter_initial24 == {"schema":"P196_NATIVE24_DATA_ADOPTER_HOST_RESET_HISTORY_V1","status":"INTERRUPTED_DATA_ONLY_SAVE_PRIOR_HELPER_ENTRY_UNOBSERVED","tool_error":"gRPC code-mode session closed","runtime_notice":"The exec runtime was replaced. Stored values and running cells were lost. Prior external tool operations may have completed.","input":{"git_blob":"6ac3d9c6faff4f3ae544423147c0a14830826a83","bytes":1293394,"sha256":"7e6654c361f1389b5a4cad5440600b2a89ddd756c5c660f668c272eca45bf3d7"},"input_whole_remote_readback":True,"closed_root_peer":{"git_blob":"385b1d0dc4263277fdff5db4f7244e3e4ffd8137","bytes":3911,"sha256":"203a8b1555b040bb317b57d4fb700c6f8d31db69e83521cdd5100e380ded955e"},"closed_checks":{"git_blob":"000fd1f34d0a1aa2dc36f9a7dea074b6fffe871e","bytes":39667,"sha256":"4c7cde64e5c9d56fa3a4286dca76be207c247d3e503baeb20de345ca03b1d1fc"},"observer":{"git_blob":"7c0897833322ff99eb19fab564f8a9051feb27c3","bytes":57072,"sha256":"d809d3dd174e95bb20d26500bd87f898832d51944dc7a8284894c26337357e7c"},"prior_builder_invocations_min":0,"prior_builder_invocations_max":1,"prior_builder_result_returned_to_Root":False,"recovery_policy":"One confirmed deterministic data-only evaluation of the identical reviewed helper/input, then probe its complete result pin before writing. Never reenter compiler, source, driver, original endpoint, or actual observer.","source_or_type_replays":0,"observer_replays":0,"original_endpoint_replays":0} and
        adopter_receipt24["recovery"] == m["baseline"]["native24_adopter_resolved_history"] and
        adopter_recovery24["initial_history"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adopter_recovery24["input"] == adopter_receipt24["input"] and
        adopter_recovery24["result"] == adopter_receipt24["result"] and
        adopter_initial24["input"] == adopter_receipt24["input"],
        "Exact Native24 initial uncertainty and resolved two completed data evaluations with one distinct immutable result")
    adoption26 = json.loads(get_blob(m["baseline"]["native26_adoption"]))
    require(adoption26["schema"] == "P196_FINITE196_NATIVE26_ROOT_ADOPTION_V1" and
        adoption26["status"] == "VERIFIED_COMPLETE_NATIVE26_PARTITION" and
        adoption26["origin"] == json.loads(r"""{"run_id":53211970486,"job_id":164782680520,"head":"2482f17b1723961bf369c4db5a609b28527a3235","stage":"d674350ef656751491498e0747d6feb8f8862fd9","attempt":1,"run_number":1}""") and
        adoption26["prior_actual164"] == m["baseline"]["actual164"] and
        adoption26["prior_adoption"] == m["baseline"]["native24_adoption"] and
        adoption26["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption26["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption26["findings"] == [] and adoption26["complete_batch"] is True and
        adoption26["comparisons"] == 915 and
        len(adoption26["source_and_type_admissions"]) == 4 and
        len(adoption26["consumed"]) == 5 and len(adoption26["rejected_sources"]) == 1 and
        adoption26["uninvoked"] == adoption26["unresolved_sources"] == adoption26["no_source_entry"] == [] and
        adoption26["original_provider_count"] == 164 and
        adoption26["provider_count_after_admission"] == 168 and
        adoption26["prior_provider_scopes_unchanged"] is True and
        adoption26["provider_recompilations"] == 0 and
        adoption26["new_original_object_bytes"] == 1825592 and
        adoption26["binary_full_readback"] == m["baseline"]["native26_member_readback"],
        "Exact actual Native26 four-admission five-consumed mixed partition")
    require(adoption26["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]""") and
        adoption26["consumed"] == adoption26["source_dispositions"] and
        adoption26["rejected_sources"] == adoption26["source_dispositions"][4:] and
        adoption26["rejected_sources"][0]["admitted"] is False and
        [row["index"] for row in adoption26["source_and_type_admissions"]] == [0,1,2,3],
        "Four source and full-type admissions; rejected old Signs consumed; explicit empty uninvoked")
    expected_scopes26 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"driver":{"git_blob":"cf9347b28cf29d8faf266edb500d5ddff6120bf2","bytes":1124,"sha256":"03ad5c1443da135e3fdb2e399913b948fa6399e0e1b4307a95bcdc596d67a2c7"},"source_API":{"git_blob":"9a9dd2c669c002b19c747e7d673d0506fef1a649","bytes":103050,"sha256":"60d12cc292c45f59cedf04947235dc9b6202f96d9c436b074d483e46403c149e"},"source_peer":{"git_blob":"b849c8efd7cd64e9ffb81798000159d8aaf84866","bytes":6070,"sha256":"9864aa4976e2786a9657ce68e067e8b40feaeb78b7c9b3559ec39c45449da42b"},"imports":["P196.OriginalMotifTwoCellGrowth","P196.OriginalMotifAllPhaseNormalForm","P196.OriginalMotifWidthBudget","P196.OriginalMotifCycleSign"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifPrimitiveTwoObstruction.primitive_two_phase_return_impossible","P196.OriginalMotifPrimitiveTwoObstruction.primitive_returned_path_length_ne_two"],"ordered_type_audits":["P196.OriginalMotifPrimitiveTwoObstruction.primitive_two_phase_return_impossible","P196.OriginalMotifPrimitiveTwoObstruction.primitive_returned_path_length_ne_two"],"printed_axioms":[{"declaration":"P196.OriginalMotifPrimitiveTwoObstruction.primitive_two_phase_return_impossible","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifPrimitiveTwoObstruction.primitive_returned_path_length_ne_two","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":290744,"git_blob":"bb9c59303ff9263b4abc943185cb2afc9f89a4d3","sha256":"eff9dce3357546c3c097495dc38be597b346dbfcbb98e202d0cd4ddea101fb88"},"object_member":{"path":"source_0/OriginalMotifPrimitiveTwoObstruction.olean","pin":{"git_blob":"bb9c59303ff9263b4abc943185cb2afc9f89a4d3","bytes":290744,"sha256":"eff9dce3357546c3c097495dc38be597b346dbfcbb98e202d0cd4ddea101fb88"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"1b0f3058aa8584f27a1ed85281978e84aa1570d5","bytes":17344,"sha256":"85cdb5c1b7fe5de60229d07816af823ea3d9f9f9c8b588d1a598c8966d4c91a0"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"9ecd4312be7d4c5486a8e96fec7ac8ef6a21a566","bytes":2998,"sha256":"73064f7b2b74ab11f434e889b549dd02839501c1a7765a4ad0b9de6bfa6f2492"},"started":{"git_blob":"161116f9d9caf5ea9f564f1041b11c002b6599b1","bytes":376,"sha256":"4c5ff79e562cc4ea8f222f8ef6ce81a42438f841fb94e24ae7c746a44d956053"},"source_receipt":{"git_blob":"9bd91a67b3eff22db70175e0511ae2a791db7390","bytes":1615,"sha256":"4071fda2bbea27fa3466ebc6cd6b1d3a9b8abf221c7e554ca6bb24cb70496532"},"qualified_receipt":{"git_blob":"e38ccc30f056901965b99ea4193eaa0a6b23163b","bytes":3994,"sha256":"facb10bc14c9a5ba7407daad5dcd923cb4e2cd3d821c6a295ba643aafda6836b"},"source_stdout":{"git_blob":"b6f066c6fdb15377d13cdf8cf4de8ee1b1cd2fe9","bytes":286,"sha256":"1b67f894885fd368685d056ed8272614c99e688c3e09e4f4b9d100ceae4685c1"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"a14f377561640f37328ecc275fcd8850253e790a","bytes":827,"sha256":"6e9621d80b4304cc3e91eab15843e82f821d372abb16c81153b9d53a5ac3f487"},"type_receipt":{"git_blob":"1769482a12e9694775f19df1a10d80854177ff9c","bytes":1732,"sha256":"f3771be7cd9b92050132dffa0c5378e776f5172bb4da511bb1380f8fe81a9d84"},"type_stdout":{"git_blob":"97902587892ad0d2066932465d591fb30b4e0c43","bytes":1581,"sha256":"614292695bdb2a96c35f0d40b2813690b46e942d168cbc749d3c7b6cb8ee72a2"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53211970486,"job_id":164782680520,"head":"2482f17b1723961bf369c4db5a609b28527a3235","stage":"d674350ef656751491498e0747d6feb8f8862fd9","attempt":1,"run_number":1}},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"driver":{"git_blob":"51d4b16d8f8e72f30f76c0dba2a7ea4140c87bbc","bytes":1776,"sha256":"4a335525978735cfd8d273d7bab2aa226f1f40c1e986a8692514c92b8de11f25"},"source_API":{"git_blob":"9b0f9f1827345c86718eaa78bc03b26556fc16e5","bytes":169402,"sha256":"109f4f859f6c6336910afc18a57fb007f67bffcaa31f0aff0f6cc80193652b65"},"source_peer":{"git_blob":"b454c67195a90553be6d13f425ccd1a9575f1374","bytes":6320,"sha256":"e2ce3cac836ef49a871bcfb77fea59681181958d5355457fb46425c6c3798d8a"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifWidthBudget"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifEighteenObstruction.eighteen_edge_strip","P196.OriginalMotifEighteenObstruction.eighteen_returned_path_no_overflow","P196.OriginalMotifEighteenObstruction.returned_path_motif_ne_eighteen"],"ordered_type_audits":["P196.OriginalMotifEighteenObstruction.eighteen_edge_strip","P196.OriginalMotifEighteenObstruction.eighteen_returned_path_no_overflow","P196.OriginalMotifEighteenObstruction.returned_path_motif_ne_eighteen"],"printed_axioms":[{"declaration":"P196.OriginalMotifEighteenObstruction.eighteen_edge_strip","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifEighteenObstruction.eighteen_returned_path_no_overflow","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifEighteenObstruction.returned_path_motif_ne_eighteen","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":980704,"git_blob":"faf10910aa6b3d4e6f28a5ae10bd827f6a819f3a","sha256":"eecdf7a6447155add2fa967b0be8a821d1c064d4eea29019e34b7a1c40c90380"},"object_member":{"path":"source_1/OriginalMotifEighteenObstruction.olean","pin":{"git_blob":"faf10910aa6b3d4e6f28a5ae10bd827f6a819f3a","bytes":980704,"sha256":"eecdf7a6447155add2fa967b0be8a821d1c064d4eea29019e34b7a1c40c90380"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"c96cf8e32552c77ecfe39526b6c48897e9f3926f","bytes":17464,"sha256":"3c352061fa5802b598533f51628d882e4ea02c7238b6474f2a9e878d6c5db5bc"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"b78f7a7348a14bb61f3466ea2d4e303c3019110b","bytes":2988,"sha256":"feddd07613c3f327ba487fa339f5f2f8c22c64fce232cc988e34250060ac663e"},"started":{"git_blob":"b76205c67422223c837f0d7c06d0fd61335cba6f","bytes":373,"sha256":"88752f5aba045223022f11402c981701d28ea395bf487f62ffdd6c4f41ed6580"},"source_receipt":{"git_blob":"3e0a4c1b41e6db783ade6d45307a141b3e10b593","bytes":1784,"sha256":"e1c1807d48b300868f8b156e081cc80afdf77be6e95adc33f10993bb7c8fe8eb"},"qualified_receipt":{"git_blob":"6228c4d4bd15938570cc020c33ee92a4313e77b6","bytes":4360,"sha256":"6cd8b583ff700d95058008b2e91dc7b0b94e4bfc16693ed9da5c190085f008d9"},"source_stdout":{"git_blob":"c04b3f52a531dfebed2670f7c467db216a3ed3f9","bytes":670,"sha256":"193331ad0a40fa2b6615679895beb518eb8e77c18fed437e182db3212944d5ab"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"4981aee5cd6d26fdc77564e0b0404a3e6f16ad7b","bytes":823,"sha256":"8854373aad1caab64bbf8637e0baae216b237ef1ea8c2a9b193012698ae5d904"},"type_receipt":{"git_blob":"8e04211d8395ce354c435e36a92421b2d386416a","bytes":1900,"sha256":"3ed876c9882ac509a8acbc29e0be506028c37acae8853bfcf0c5401fb21ffa6d"},"type_stdout":{"git_blob":"ab6351e512ab20272b3d5d09d21644977e139997","bytes":2204,"sha256":"839568408dc6053222ff704c798591decd9e1cc7a8d516e1b07522dd1d5a14aa"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53211970486,"job_id":164782680520,"head":"2482f17b1723961bf369c4db5a609b28527a3235","stage":"d674350ef656751491498e0747d6feb8f8862fd9","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"driver":{"git_blob":"85a54a2d9253576a739d21a2ddb748ae23fa2fa2","bytes":818,"sha256":"0ced4dce92b6993f934cc04f568ee5d87579e7a067dcb7661b458b0ade05598a"},"source_API":{"git_blob":"f082f15167eee384a60aa43c8faf757f9f0f84b7","bytes":371796,"sha256":"3411756648a01ee4bbe87408fb0a96f42b70c1c9a4446cacfb1c6788b85733ee"},"source_peer":{"git_blob":"fcdd98d81b9c653ccd8d57caf4f6e1156fa5cc8d","bytes":8641,"sha256":"6cee7c9cea19053f5109b392a2f25ac40f92cc4f49f528a3feaabd8e084d66ef"},"imports":["P196.OriginalMotifZeroRightEdge","P196.OriginalMotifCarryBudget"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineRightDefect.nine_preserving_edge_nonzero_defect","P196.OriginalMotifNineRightDefect.returned_singleton_nine_phase_constraint"],"ordered_type_audits":["P196.OriginalMotifNineRightDefect.nine_preserving_edge_nonzero_defect","P196.OriginalMotifNineRightDefect.returned_singleton_nine_phase_constraint"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineRightDefect.nine_preserving_edge_nonzero_defect","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineRightDefect.returned_singleton_nine_phase_constraint","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":377792,"git_blob":"9fbafd10014c04c8e4d9ca584e7e10fdb6c188e4","sha256":"d47959678f26fd9c82d01c497010a3cf8cb23fd283134f482d21e1d586b46009"},"object_member":{"path":"source_2/OriginalMotifNineRightDefect.olean","pin":{"git_blob":"9fbafd10014c04c8e4d9ca584e7e10fdb6c188e4","bytes":377792,"sha256":"d47959678f26fd9c82d01c497010a3cf8cb23fd283134f482d21e1d586b46009"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"b559d0acf1d0eb70ccda2dbb0b0a639c4e903cd5","bytes":17336,"sha256":"c7b27810bb41d7ba3dc1356f10a8d57953dfb574c24f18db9732e7b30da6bd70"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"931c73b28d29e4ce218fe14e14b9ae7d922e75ef","bytes":2800,"sha256":"88c7edefe9adbc274a4f906f3ed5af8752c6b445c0c86a8a84aebb95edd74aae"},"started":{"git_blob":"329e073f8fc1bcf38c1ab5074c382290ce6371c0","bytes":368,"sha256":"da238f07725da664296cb628283e65804059460bd9e557de37f87a5baf03f1ee"},"source_receipt":{"git_blob":"cf751726abe8cb8d9c22e4c64990ac1dbbdf1482","bytes":1564,"sha256":"c24af5df99b8f59825725e54af00db05ff10908eec98080fca6030da121c9551"},"qualified_receipt":{"git_blob":"f303c48db271143fa65ed81cc9ee12db6a3a3a70","bytes":3878,"sha256":"4d1efb5a926b9f27b51255604d2915cfc64f16ceb9c4ba8bf1a4711132e02d6f"},"source_stdout":{"git_blob":"1136ae3cb8a078c72ccc0460595e407783f501ab","bytes":524,"sha256":"a6398817cd62c294a0322d1f733f1bc09b972ecd4561b8b06ec92335ce7cd006"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"ccb978b8f399b46be922421353ad703ee051017a","bytes":818,"sha256":"f488af5fbc62bf8cf9444e2b0045c99d0ddf7e6ea77aa2f35fc48e482dcb09dd"},"type_receipt":{"git_blob":"103a5525d605c3f67af2a75bb80ffbf92d56823c","bytes":1679,"sha256":"93e9a3d5cc9a417f1da9ae91058d46b2edac9903188cb4e683aee0db79dfe1bc"},"type_stdout":{"git_blob":"928adabca6c92c5be352f88ac5eae15439322cde","bytes":251,"sha256":"d2a2071cb52f094b774f5d93767a6100f804eba6056458a538b7255bac150026"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53211970486,"job_id":164782680520,"head":"2482f17b1723961bf369c4db5a609b28527a3235","stage":"d674350ef656751491498e0747d6feb8f8862fd9","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"driver":{"git_blob":"13256b23aa23d0de347c7a44a343cad80f8dbd1a","bytes":1142,"sha256":"bd291156f3cad82fb574507db0d3aa713bc10f8240caad8b458b89e28ab6be53"},"source_API":{"git_blob":"479669ed5e41d666c500956cf1648c1993557ed8","bytes":551992,"sha256":"78c6fab32546692d23dfa215b7a5276fbdaa08272e38eb2f2ec6b9cd5e6c250a"},"source_peer":{"git_blob":"46e625f42c1ccbef6d3e633b776ad44623d7325f","bytes":9331,"sha256":"780247a8df88ef054298398534fb420dd6747fd1e8b523382c8133c6e1c19fcd"},"imports":["P196.OriginalMotifPortBalance","P196.OriginalMotifGeometricValue"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineLocalSignFlip.nine_positive_defect_can_become_negative","P196.OriginalMotifNineLocalSignFlip.nine_flip_target_no_preserving_edge"],"ordered_type_audits":["P196.OriginalMotifNineLocalSignFlip.nine_positive_defect_can_become_negative","P196.OriginalMotifNineLocalSignFlip.nine_flip_target_no_preserving_edge"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineLocalSignFlip.nine_positive_defect_can_become_negative","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLocalSignFlip.nine_flip_target_no_preserving_edge","axioms":["propext","Quot.sound"]}],"object":{"bytes":176352,"git_blob":"2fabc19dfda1e04c9bee11767ebf8a5ab4e72278","sha256":"b0e13aa6248a9d98754884d6d97d0750afcc7c08d39374d241ec4173ac9bbb22"},"object_member":{"path":"source_3/OriginalMotifNineLocalSignFlip.olean","pin":{"git_blob":"2fabc19dfda1e04c9bee11767ebf8a5ab4e72278","bytes":176352,"sha256":"b0e13aa6248a9d98754884d6d97d0750afcc7c08d39374d241ec4173ac9bbb22"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"d89c657bac4659919defdde0e72634f549a0bae6","bytes":17336,"sha256":"22548a43668028776ab6adeea1253e530498db7a9bb2805ead773ef09e7af022"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"0c42a245c134d21334cc3871ccc3fb2d110580c1","bytes":2824,"sha256":"fcb09d27a18583ff1a029667205ff4e7bf0caa047bd90366099be91713062660"},"started":{"git_blob":"8fea90854207d837f991a9ab826cb95c496b9ca9","bytes":370,"sha256":"5875c4d1ef236542c63730f8eeacf68ee47ab26924a8da5b21239eaed85f0cd2"},"source_receipt":{"git_blob":"908af3f4bd002dde06b2cde3d5c143c4ff0ad640","bytes":1542,"sha256":"dd4401879480640515cfbcb657be8b9fe9ef2c3b2fa390fb0b4625276fe2c627"},"qualified_receipt":{"git_blob":"179d3bb1d0ea0806317a4e9965ce33f78231c4a3","bytes":3834,"sha256":"e4ef50eda0f869a57cbe97d4b9cac36410f94f29a69cdbcb542890cbe1a5f642"},"source_stdout":{"git_blob":"abb6af843b53f2b39876ca71eff6f9a838b4c9a0","bytes":235,"sha256":"a921b35d4f08af0e96ce214d5f8d1ba97f0270218f6915d6b5634aef2cbc6a65"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"135b80cf5eeef7d24070357fc26622bb56e26b6e","bytes":821,"sha256":"7a56c19b750124b908ffef622dc630240c6e69acc4d70c0c0e307152d2626094"},"type_receipt":{"git_blob":"45df9d0e80feae0cfb156113acb99fa4217b6c5e","bytes":1659,"sha256":"e47b07abb2b86377fa1e479a13b514e30ed84fe1d4a6d20483b8d9a5f360edd2"},"type_stdout":{"git_blob":"abb6af843b53f2b39876ca71eff6f9a838b4c9a0","bytes":235,"sha256":"a921b35d4f08af0e96ce214d5f8d1ba97f0270218f6915d6b5634aef2cbc6a65"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53211970486,"job_id":164782680520,"head":"2482f17b1723961bf369c4db5a609b28527a3235","stage":"d674350ef656751491498e0747d6feb8f8862fd9","attempt":1,"run_number":1}}]""")
    scope_fields26 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields26} for row in adoption26["source_and_type_admissions"]] == expected_scopes26 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption26["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption26["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption26["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption26["actual_observer_invocations"] == 1 and adoption26["complete_results"] == 1 and
        adoption26["original_job_log_requests"] == 1 and
        adoption26["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption26["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption26["prior_native24_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}}""") and
        adoption26["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption26["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption26["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption26["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption26["prior_native24_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}}"""),
        "One current observer; exact prior two completed data evaluations and one distinct result")
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption26["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption26["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption26["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption26["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history26 = adoption26["prior_native25_zero_entry_history"]
    require(zero_history26 == json.loads(r"""{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false}""") and
        zero_history26["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history26["counts"] == zero25["counts"] and
        zero_history26["execution"] == zero25["execution"] and
        zero_history26["source_dispositions"] == zero25["source_dispositions"] and
        zero_history26["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history26["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current26 = json.loads(get_blob(m["baseline"]["current1089"]))
    ids26 = sorted(set(current24["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption26["consumed"]]))
    require(current26["schema"] == "P196_CURRENT_ORIGINAL1089_CONSUMPTION_V1" and
        current26["status"] == "ROOT_ADOPTED_CURRENT_EXACT1089" and
        current26["prior_context"] == m["baseline"]["current1084"] and current26["prior_count"] == 1084 and
        current26["native26_adoption"] == m["baseline"]["native26_adoption"] and
        current26["native26_observation"] == adoption26["observer_result"] and
        current26["native26_inventory"] == adoption26["inventory"] and
        current26["entered_native26"] == adoption26["consumed"] and
        current26["entered_native26_count"] == 5 and
        current26["native26_uninvoked"] == current26["native26_unresolved"] == current26["native26_no_source_entry"] == [] and
        current26["count"] == 1089 and
        current26["excluded_source_ids"] == ids26 and len(set(ids26)) == 1089,
        "Exact sorted current1089 union of the five actually entered source identities")
    providers27 = json.loads(get_blob(m["baseline"]["actual168"]))
    require(providers27["schema"] == "P196_ACTUAL168_QUALIFIED_PROVIDER_TABLE_V1" and
        providers27["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE26_PARTITION_ADOPTED" and
        providers27["retained_actual164"] == m["baseline"]["actual164"] and
        providers27["adoption"] == m["baseline"]["native26_adoption"] and
        providers27["current1089"] == m["baseline"]["current1089"] and
        providers27["providers"][:164] == providers25["providers"] and
        providers27["providers"][164:] == adoption26["source_and_type_admissions"] and
        len(providers27["providers"]) == 168 and
        providers27["counts"] == json.loads(r"""{"prior_qualified":164,"new_source_and_type_admissions":4,"providers":168,"total_object_bytes":86736088,"new_object_bytes":1825592,"new_public_types":9,"new_ordered_audits":9}""") and
        sum(row["object"]["bytes"] for row in providers27["providers"]) == 86736088 and
        providers27["binary_full_readback"] ==
            {"prior164":providers25["binary_full_readback"],"native26":adoption26["binary_full_readback"]},
        "First164 complete scopes literal plus four exact source/type-qualified object rows")
    ratification26 = json.loads(get_blob(m["baseline"]["native26_ratification"]))
    require(ratification26["schema"] == "P196_FINITE196_NATIVE26_ROOT_RATIFICATION_V1" and
        ratification26["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification26["prior"] == {"providers":m["baseline"]["actual164"],"current":m["baseline"]["current1084"],
            "adoption":m["baseline"]["native24_adoption"],"ratification":m["baseline"]["native24_ratification"]} and
        ratification26["adoption"] == m["baseline"]["native26_adoption"] and
        ratification26["providers"] == m["baseline"]["actual168"] and ratification26["current"] == m["baseline"]["current1089"] and
        ratification26["origin"] == adoption26["origin"] and
        ratification26["observation"] == adoption26["observer_result"] and
        ratification26["observer_peer"] == adoption26["observer_peer"] and
        ratification26["member_readback"] == m["baseline"]["native26_member_readback"] and
        ratification26["original_evidence_checkpoint"] == adoption26["physical_checkpoint"]["commit"] and
        ratification26["original_evidence_checkpoint_readback"] == m["baseline"]["native26_raw_evidence_checkpoint_readback"] and
        ratification26["counts"] == json.loads(r"""{"providers":168,"consumed_ledger":1089,"new_admitted_sources":4,"new_consumed_sources":5,"rejected_sources":1,"uninvoked_sources":0,"unresolved_sources":0,"new_public_types":9,"new_ordered_audits":9,"new_object_bytes":1825592,"total_object_bytes":86736088}""") and
        ratification26["admitted"] == [{k: row[k] for k in ("module","source","object","public_types","printed_axioms")}
            for row in adoption26["source_and_type_admissions"]] and
        ratification26["rejected_sources"] == adoption26["rejected_sources"] and
        ratification26["uninvoked_sources"] == adoption26["uninvoked"] and
        ratification26["execution"] == json.loads(r"""{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification26["prior_native24_data_adopter_history"] == adoption26["prior_native24_data_adopter_history"] and
        ratification26["prior_native25_zero_entry_history"] == zero_history26,
        "Root actual168 ratification retains exact current counts and distinct prior histories")
    adopter_receipt26 = json.loads(get_blob(m["baseline"]["native26_adopter_actual_receipt"]))
    observer_receipt26 = json.loads(get_blob(m["baseline"]["native26_observer_actual_receipt"]))
    require(adopter_receipt26 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE26_ACTUAL_ADOPTER_RECEIPT_V1","status":"ONE_PURE_DATA_ADOPTER_CALL_COMPLETED_AND_ALL_DOCUMENTS_SAVED","source":{"git_blob":"f9d9bf6f89afaf43451d8916d824eb280be62b81","bytes":57930,"sha256":"cbf4d93670a0fa41538fbc43a19e79e8417f32c72cbbd628a78901c5426f4925"},"bindings":{"git_blob":"0b74edb80b60b4e665b7c84d493e535058bc2351","bytes":16593,"sha256":"eac3d82ec5a07c3c580f4a0dedcf395aa66b5705fb477da6f7128c5837a4c5f7"},"peer":{"git_blob":"9b74298d84b4bc79eb6e28f8bc081eb55de515e6","bytes":4120,"sha256":"375445e96caf8f216b7820ca20379104eaa2c413f984b19ff355c8e13091109e"},"input":{"git_blob":"93a3676ccd800a069106169cb4f02075f0c4e9de","bytes":1447546,"sha256":"e075ed43669a06c917f58cdd41d11f8f9c36de1a0d7a9fd9991d03f31fa5ac29"},"result":{"git_blob":"9892e273f19bc066feb194c360b0d35a2d247857","bytes":2010724,"sha256":"52d6a23f2ef0b51a478614930c95e60800f0000b5abae9a4e2311abbf4faac8b"},"documents":{"adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"current":{"git_blob":"d66a461ec4839809fa3298a71b750ced5599a40c","bytes":55388,"sha256":"66b265d98d6e908b80850d4049d1b02a5861bc23a888d21c34d5518a72c7a453"},"providers":{"git_blob":"a7306e0502b3cd13fe5719944779cdcd708846a1","bytes":771140,"sha256":"be2651ea92bdd0890ab2b3cff64166179e98e8595020f6770a53f23cb7aebe32"}},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"observer_replays":0,"native_or_provider_replays":0,"original_endpoint_requests":0,"ref_actions":0}""") and
        observer_receipt26 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE26_ACTUAL_OBSERVER_RECEIPT_V1","status":"ONE_ORIGINAL_OBSERVER_CALL_COMPLETED","observer":{"git_blob":"48101ad9ade4b56665f2a980f42305362f8bf1fd","bytes":29366,"sha256":"fa2a2a6b265092c365c2faee2842034d85d5d6d3cfb95be7224676cdeeca83ba"},"plan":{"git_blob":"bdb3007f3098cf6b18036e15e647364a7e88dc42","bytes":278948,"sha256":"3b78d0490b4a6605d2611cdf07af790b6af552e19d44fb62640c204df7edd56e"},"peer":{"git_blob":"3f6544a5de89dd04cdc8fe00877911291942d211","bytes":4399,"sha256":"424e653ba6216e4b0d673d739acd29686131b19a21ae2dfc347c20ef591ae270"},"input":{"git_blob":"d4854efb72acd4d3970869eb5f3c38ef50b6c48e","bytes":44798,"sha256":"ef1b2d62611da4ced44fef50406b71fe3fe69df1d997bb0d4b927c2ccab5000a"},"result":{"git_blob":"d446df62e773c8c73e839d94fdce9c0258952e46","bytes":100270,"sha256":"93ee7628910abcd615bf8eb37fdbc219c0b42583776f92d19dc6b17cbe23c0f7"},"current_member_readback":{"git_blob":"4afc75ff50ead29de04982174db4b6a78035e815","bytes":23400,"sha256":"029d446e683523dab18f46967a21b3091870e69f039a1bbde505a9028a03ba2e"},"custody":{"git_blob":"96c2f3688c8f31ec5b10c33bea66c8e7c8799604","bytes":3951,"sha256":"9660c6f390c2106d2f00e989b3c51389c7d1bfc57d186280cb91886c7c9f13a4"},"physical_checkpoint":{"commit":"643a287b9e67517ef1080a5e3cef18c2d8fb91d9","tree":"835b936fc1a0e276d434fb0adad4a59f0e381207","parent":"046233f4e7474e50cd8d589c1ed80517140b2471","paths":123,"attempt":1},"physical_readback":{"git_blob":"5c3a141f6a563bf39410434ff78e6b3e7fa34126","bytes":24115,"sha256":"c8f8485b2d49afdb098e2afb42cb2409503f21afce7da35271b5631ab9aa70d2"},"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"native_or_provider_replays":0,"old_original_endpoint_requests":0}""") and
        ratification26["adopter_actual_receipt"] == m["baseline"]["native26_adopter_actual_receipt"] and
        ratification26["observer_actual_receipt"] == m["baseline"]["native26_observer_actual_receipt"] and
        ratification26["adopter_peer"] == adopter_receipt26["peer"] and
        adopter_receipt26["documents"] == {"adoption":m["baseline"]["native26_adoption"],
            "current":m["baseline"]["current1089"],"providers":m["baseline"]["actual168"]} and
        observer_receipt26["observer"] == adoption26["observer"] and
        observer_receipt26["plan"] == adoption26["observer_plan"] and
        observer_receipt26["peer"] == adoption26["observer_peer"] and
        observer_receipt26["input"] == adoption26["observer_input"] and
        observer_receipt26["result"] == adoption26["observer_result"] and
        observer_receipt26["current_member_readback"] == adoption26["binary_full_readback"] and
        observer_receipt26["custody"] == adoption26["custody"] and
        observer_receipt26["physical_checkpoint"]["commit"] == adoption26["physical_checkpoint"]["commit"] and
        observer_receipt26["physical_readback"] == m["baseline"]["native26_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    authority_readback26 = json.loads(get_blob(m["baseline"]["native26_adoption_checkpoint_readback"]))
    require(authority_readback26["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback26["status"] == "ALL_PATHS_MATCH" and
        authority_readback26["commit"] == m["baseline"]["native26_adoption_checkpoint"] and
        authority_readback26["mismatches"] == 0 and
        authority_readback26["paths"] == len(authority_readback26["checks"]) and
        all(x["matched"] is True for x in authority_readback26["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback26["checks"])
            for name in ("actual168","current1089","native26_adoption","native26_ratification","native26_adopter_actual_receipt")),
        "Whole physical CP724 publication of the exact adopted authority")
    adoption27 = json.loads(get_blob(m["baseline"]["native27_adoption"]))
    require(adoption27["schema"] == "P196_FINITE196_NATIVE27_ROOT_ADOPTION_V1" and
        adoption27["status"] == "VERIFIED_COMPLETE_NATIVE27_PARTITION" and
        adoption27["origin"] == json.loads(r"""{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}""") and
        adoption27["prior_actual168"] == m["baseline"]["actual168"] and
        adoption27["prior_adoption"] == m["baseline"]["native26_adoption"] and
        adoption27["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption27["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption27["findings"] == [] and adoption27["complete_batch"] is True and
        adoption27["comparisons"] == 756 and
        len(adoption27["source_and_type_admissions"]) == 3 and
        len(adoption27["consumed"]) == 4 and len(adoption27["rejected_sources"]) == 1 and
        len(adoption27["uninvoked"]) == 1 and
        adoption27["unresolved_sources"] == adoption27["no_source_entry"] == [] and
        adoption27["original_provider_count"] == 168 and
        adoption27["provider_count_after_admission"] == 171 and
        adoption27["prior_provider_scopes_unchanged"] is True and
        adoption27["provider_recompilations"] == 0 and
        adoption27["new_original_object_bytes"] == 1987464 and
        adoption27["binary_full_readback"] == m["baseline"]["native27_member_readback"],
        "Exact actual Native27 three-admission four-consumed mixed partition")
    require(adoption27["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasSeam","source":{"git_blob":"ec32c0075cc2da812b81087db9402b06e21011af","bytes":35954,"sha256":"40ff5657a7ba3ce1df3e144e8c0b75cc5e4b11fa4ee27900f6e6f0e9d0fa9676"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":1,"module":"P196.OriginalMotifNineExtendibleSignFlip","source":{"git_blob":"511b0da2039b0bb75d51814f2e0d31b580a5f35c","bytes":6604,"sha256":"34015057c5e8ff93f218028a0f4b18dd60abce3a20892df877b31d152f195a05"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifNinePrefixDeterminism","source":{"git_blob":"d83b64ee14302055639f6e2f147ddce0e01bb6e2","bytes":12683,"sha256":"f1765bb82503234472bb3c7fe3d8097ebe6998783fc08f24bb36daad9a4b2f46"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"9340619790e1cdbead5e2d1c18c1e87ffa98f11c","bytes":27384,"sha256":"1e67c6b7a222ea74005b02bc3fb06b2491b38c8c49f442d8afd2ffab250a08b0"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifSixTwelveAliasPredecessors","source":{"git_blob":"e9cda34197736ec48c1602dbd34ed7c94abd3dcb","bytes":29687,"sha256":"5b28997198c9f0259b71562ae7a15939812cf41dd48efbd06537dac61fffed04"},"status":"EXPLICIT_UNINVOKED","consumed":false}]""") and
        adoption27["consumed"] == [row for row in adoption27["source_dispositions"] if row["consumed"] is True] and
        adoption27["rejected_sources"] == adoption27["source_dispositions"][:1] and
        adoption27["uninvoked"] == adoption27["source_dispositions"][4:] and
        adoption27["uninvoked"][0]["consumed"] is False and
        adoption27["rejected_sources"][0]["admitted"] is False and
        [row["index"] for row in adoption27["source_and_type_admissions"]] == [1,2,3],
        "Three source and full-type admissions; rejected Seam consumed; blocked Predecessor uninvoked")
    expected_scopes27 = json.loads(r"""[{"index":1,"module":"P196.OriginalMotifNineExtendibleSignFlip","source":{"git_blob":"511b0da2039b0bb75d51814f2e0d31b580a5f35c","bytes":6604,"sha256":"34015057c5e8ff93f218028a0f4b18dd60abce3a20892df877b31d152f195a05"},"driver":{"git_blob":"5f168abdb40d1227122bc2f9c27fe2655b1e6c4d","bytes":1885,"sha256":"ad9e3c64e67fe5dad0f155e4db4f584e4d9ff825f5872c029a43639a196ac0ce"},"source_API":{"git_blob":"8ae668af0efb0bf82a26103be7d60a5748b39669","bytes":185741,"sha256":"bbf2e1e68601f4d15238b1e00b05b9328182e5629b0ac4b1de7d3d9663e07343"},"source_peer":{"git_blob":"14630f44d065a47d35922427db5164bacda12463","bytes":7877,"sha256":"360a12f08d6de00163b2467092c3a171ff7a326870e740459bb1aa913e3b59be"},"imports":["P196.OriginalMotifGeometricValue"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifNineExtendibleSignFlip.nine_sign_change_has_preserving_successor"],"ordered_type_audits":["P196.OriginalMotifNineExtendibleSignFlip.nine_sign_change_has_preserving_successor"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineExtendibleSignFlip.nine_sign_change_has_preserving_successor","axioms":["propext","Quot.sound"]}],"object":{"bytes":125520,"git_blob":"2e6df6131d40f03be9696578507cc78a158d11b2","sha256":"e8cf0cf44ca35ecf6afdf918a57e5ae36ff4f67398f578fdd4c7f79fda11a7e1"},"object_member":{"path":"source_1/OriginalMotifNineExtendibleSignFlip.olean","pin":{"git_blob":"2e6df6131d40f03be9696578507cc78a158d11b2","bytes":125520,"sha256":"e8cf0cf44ca35ecf6afdf918a57e5ae36ff4f67398f578fdd4c7f79fda11a7e1"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"e0c3d7de4a37821f1a577cfda61a138fef55c74a","bytes":17344,"sha256":"b050e5a7f2f991a2335b6b856dc8877914f5272e15ee19b55d7e8df1ee8c9fa4"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"8acbed9f9cfbfdce5301bc473c56a75c342ae759","bytes":2696,"sha256":"875cf0c701b9b83b5ea4b12c4f3b09b34fbec806eab91878574f9285cd9a8168"},"started":{"git_blob":"8b79a99bcaec2fbf2e9eccc0bb5b40fcbec4fc44","bytes":375,"sha256":"2f1bad1941f8f10246bfa5e2fa826c1f573852ca414e198cbf836b4d606bcd0d"},"source_receipt":{"git_blob":"c285444a9a9777d366c20523de758e8bc5db9a1c","bytes":1378,"sha256":"f1070933a0451b06d8cd44e7cb74b65d4ac6fca87dd7c06c985e38dca467d0b0"},"qualified_receipt":{"git_blob":"3cd21e91cad81b35c45f64d125912b25f268cb96","bytes":3483,"sha256":"7d4c401c2a0a8c2e9931ce788ed28a75db4495303913ccfb9a86ad8ac3ccce3d"},"source_stdout":{"git_blob":"c003206de3d5e77b23d70ee3d360393398d6f5a5","bytes":127,"sha256":"7bb3362a0ee7d4b9eb3db34a6ad8eb1bfaa242cd5c520c251f8f0c956c2e4b12"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"4c7a4a70c5ee0efee1ca9f404e92f30b696464dd","bytes":826,"sha256":"ae6e6d36b59ff78485f847322ed17c1912e52892e01301a7ab946a68a8db508a"},"type_receipt":{"git_blob":"f22d5d292be01cd51f32393cc1da330281ad5199","bytes":1495,"sha256":"f57257bdd1493f378c0eadb2da5b8a72c255ed8645a4c4f242b35443d9e702ac"},"type_stdout":{"git_blob":"c003206de3d5e77b23d70ee3d360393398d6f5a5","bytes":127,"sha256":"7bb3362a0ee7d4b9eb3db34a6ad8eb1bfaa242cd5c520c251f8f0c956c2e4b12"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifNinePrefixDeterminism","source":{"git_blob":"d83b64ee14302055639f6e2f147ddce0e01bb6e2","bytes":12683,"sha256":"f1765bb82503234472bb3c7fe3d8097ebe6998783fc08f24bb36daad9a4b2f46"},"driver":{"git_blob":"659ee16f2cd4bae258d88330838587f56961c5f0","bytes":2150,"sha256":"e40d8241260a2b7b1ecaf44ea19c844336c5276621548e893c27edb0e02c5f39"},"source_API":{"git_blob":"9b1084e8470cb7a9ee9d4bb755444e526a4e34e5","bytes":104944,"sha256":"fb969ca8d00e5f6641c9b30833536580e6e3b95b3111d271ba5d9f8f623f8d7f"},"source_peer":{"git_blob":"3deac74c3934f788015aeb99ecbe2d3070f977e9","bytes":4433,"sha256":"010ccff6184713955eb78986d5d95905213e4e75dc834f8e69424ada11455308"},"imports":["P196.OriginalMotifNineRightDefect"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifNinePrefixDeterminism.nine_prefix_determines_carries","P196.OriginalMotifNinePrefixDeterminism.nine_same_left_same_prefix","P196.OriginalMotifNinePrefixDeterminism.returned_nine_same_left_same_schedule"],"ordered_type_audits":["P196.OriginalMotifNinePrefixDeterminism.nine_prefix_determines_carries","P196.OriginalMotifNinePrefixDeterminism.nine_same_left_same_prefix","P196.OriginalMotifNinePrefixDeterminism.returned_nine_same_left_same_schedule"],"printed_axioms":[{"declaration":"P196.OriginalMotifNinePrefixDeterminism.nine_prefix_determines_carries","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNinePrefixDeterminism.nine_same_left_same_prefix","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNinePrefixDeterminism.returned_nine_same_left_same_schedule","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":580920,"git_blob":"d48d59dd42722822bb319fcb563a62e083a3257b","sha256":"dc554368710537c700aef8e2ce642f7ee317892874dd2133cd1472aefafbbc94"},"object_member":{"path":"source_2/OriginalMotifNinePrefixDeterminism.olean","pin":{"git_blob":"d48d59dd42722822bb319fcb563a62e083a3257b","bytes":580920,"sha256":"dc554368710537c700aef8e2ce642f7ee317892874dd2133cd1472aefafbbc94"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"c77fbffc7c7e36bb3f61f0a3f087f0f63c1a3b68","bytes":17496,"sha256":"b6ca23b31ff3bf7e54cca7dd17aceefc6a918a3ca4b739f81e6d296c7f45faeb"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"9297133e8ff2c7d34ed45998d390eb2c816a1768","bytes":3013,"sha256":"1a293d2578a38b39364d3f560e1866c2e8b699d4d38591618b3c724c09c7a38d"},"started":{"git_blob":"9408156cc98359cbbfd4bccdf81cc72d234fbf65","bytes":375,"sha256":"bf3c5be6592d4236349eb54cd372b61d932f4f9bb91999ff62f62a01afb27958"},"source_receipt":{"git_blob":"d955453b7540d51f072fe732db2a9220343768c1","bytes":1744,"sha256":"950013c4e3b7594caf9dd9c97e11a2bea61d9af43b02fe656d71193d2c313c53"},"qualified_receipt":{"git_blob":"52c5c10da2fc3473719bebf8abd2bbb7a6fb1a5e","bytes":4275,"sha256":"bc3e282f7ceb083e41b0f64ccf7d2f4ef8a9d9af2e1d0327d784e5af8c4f5222"},"source_stdout":{"git_blob":"d60e69c979da1f1e8e4f5cd7dc87c29c11494899","bytes":365,"sha256":"2d3c3eb4ed1409140a92b520ffb461051ba5f4064432a9e39658b780205e6059"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"4396ad44932ff01f8f8d8603bc3ae286bd8fc985","bytes":825,"sha256":"e05fca672d1142bcaadf49a7cdf5dd5a2f14c6814f17588e901f78d8816ef98d"},"type_receipt":{"git_blob":"a0409f44278edd705aa2e80f42f9ede6780370fb","bytes":1861,"sha256":"b85a8c877752371f6814dcf421ebb2a9c410259ad5f383fe7f2e34ccdcc808cc"},"type_stdout":{"git_blob":"89dc8100584ca57137509d9f942b824a7c31408e","bytes":2947,"sha256":"a69bf3ff9e876a08576a58cbabaf51b0f5f015b91f3188635b2b73db55c8acfa"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"9340619790e1cdbead5e2d1c18c1e87ffa98f11c","bytes":27384,"sha256":"1e67c6b7a222ea74005b02bc3fb06b2491b38c8c49f442d8afd2ffab250a08b0"},"driver":{"git_blob":"213b8544419b5e1c8a0b65601e9250f70464c7b1","bytes":1868,"sha256":"117e289628c908ade6eec400cf01bed816a29e732cda9eab5fdea688f69d9430"},"source_API":{"git_blob":"3d309d033a505cc98b7abd4e6a4c782b5b4c08c4","bytes":180587,"sha256":"e4525309135ef96e3c96756d2cac6ebf690a34e7a997aabad8cfaa2121845304"},"source_peer":{"git_blob":"230eaee9244c5b9b4b2263cf562dce63ec10deab","bytes":6214,"sha256":"725c1d23bdeb3e0b7f4bdb13039ebedc79f26d54e21b8e46aaa5e1588203f85a"},"imports":["P196.OriginalMotifNineRightDefect","P196.OriginalMotifWidthBudget"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifNineReturnSigns.nine_preserving_prefix_order","P196.OriginalMotifNineReturnSigns.nine_preserving_port_defect_sign","P196.OriginalMotifNineReturnSigns.returned_singleton_nine_two_signs"],"ordered_type_audits":["P196.OriginalMotifNineReturnSigns.nine_preserving_prefix_order","P196.OriginalMotifNineReturnSigns.nine_preserving_port_defect_sign","P196.OriginalMotifNineReturnSigns.returned_singleton_nine_two_signs"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineReturnSigns.nine_preserving_prefix_order","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineReturnSigns.nine_preserving_port_defect_sign","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineReturnSigns.returned_singleton_nine_two_signs","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1281024,"git_blob":"8e69557e6fc8feb034df47418e03c77c94d730f6","sha256":"e2748b59b78156106d64087d0361a023f0b2998462d8f27b45250badda83a402"},"object_member":{"path":"source_3/OriginalMotifNineReturnSigns.olean","pin":{"git_blob":"8e69557e6fc8feb034df47418e03c77c94d730f6","bytes":1281024,"sha256":"e2748b59b78156106d64087d0361a023f0b2998462d8f27b45250badda83a402"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"93d115a5f102fb0189e601fb87a67551e8c3c38d","bytes":17336,"sha256":"e64bc9e9a991e175222ddc62b4b6a3140bafa22564572b9f50b04a688fc5cdba"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"eca5a3f5d45bf8935479ef6ff3e3734ce1c84684","bytes":2958,"sha256":"879954635de3107d6c9836ede863f21d07a8a8bbbada38f15712a416c59b6752"},"started":{"git_blob":"540c26085d6b0c8f624f2a3c676356543d1283e3","bytes":369,"sha256":"8c5215e369680346d9aeb38e4cbb0d0621c155a5ae73644c4eb7a111da08ffb0"},"source_receipt":{"git_blob":"f52dee978ec86a4214106d10b26e030188ecb838","bytes":1749,"sha256":"25c888790def814538c1405a48844445f1acafff2172b112c8d842d2baf98d3e"},"qualified_receipt":{"git_blob":"16c8c2dff3154741c7d87de86ebc8ee4e0bc8c40","bytes":4283,"sha256":"cc0d79361b427fb4b27f2f4335a4d9cee600442a230ec8391940752e60a129c5"},"source_stdout":{"git_blob":"4ef7ce941079f52f3baf6ead6e950fd5ce44fbad","bytes":525,"sha256":"df2639c7460d18a0825259377bbf9c946b789e74c9871d609bdf34220664531c"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"2da0994d0bcb13c5f555c41e770a5067145ec469","bytes":819,"sha256":"2183a14524c9bd3ba850bd0eb939eac2b94058c99722c7d9686924745365b3fa"},"type_receipt":{"git_blob":"7e7ec0a576af90b0f4bd62d104de1e680260c0c7","bytes":1866,"sha256":"dd46d8667dc5a5fb4cec16a6691ccde91e7f06ef18ad41a63e946e9f6d2523c7"},"type_stdout":{"git_blob":"8fa7fde50e3d01ab12bb0746a0e1aca78cb515ed","bytes":1804,"sha256":"ff7efee79d32a511ea60148aa02fc89efd79a51dbca5174d66bb1291627dfb46"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}}]""")
    scope_fields27 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields27} for row in adoption27["source_and_type_admissions"]] == expected_scopes27 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption27["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption27["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption27["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption27["actual_observer_invocations"] == 1 and adoption27["complete_results"] == 1 and
        adoption27["original_job_log_requests"] == 1 and
        adoption27["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption27["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption27["prior_native24_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}}""") and
        adoption27["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption27["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption27["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption27["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption27["prior_native24_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}}"""),
        "One current observer; exact prior two completed data evaluations and one distinct result")
    require(adoption27["prior_native26_observer_execution"] == adoption26["observer_execution"] and
        adoption27["prior_native26_ratification"] == m["baseline"]["native26_ratification"] and
        adoption27["prior_native26_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}}""") and
        adoption27["prior_native26_data_adopter_history"]["receipt"] == m["baseline"]["native26_adopter_actual_receipt"] and
        adoption27["prior_native26_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}}""") and
        adoption27["prior_native24_data_adopter_history"] == adoption26["prior_native24_data_adopter_history"] and
        adoption27["prior_native25_zero_entry_history"] == adoption26["prior_native25_zero_entry_history"],
        "Exact immediate Native26 history and literal older reset/zero-entry histories")
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption27["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption27["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption27["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption27["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history27 = adoption27["prior_native25_zero_entry_history"]
    require(zero_history27 == json.loads(r"""{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false}""") and
        zero_history27["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history27["counts"] == zero25["counts"] and
        zero_history27["execution"] == zero25["execution"] and
        zero_history27["source_dispositions"] == zero25["source_dispositions"] and
        zero_history27["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history27["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current27 = json.loads(get_blob(m["baseline"]["current1093"]))
    ids27 = sorted(set(current26["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption27["consumed"]]))
    require(current27["schema"] == "P196_CURRENT_ORIGINAL1093_CONSUMPTION_V1" and
        current27["status"] == "ROOT_ADOPTED_CURRENT_EXACT1093" and
        current27["prior_context"] == m["baseline"]["current1089"] and current27["prior_count"] == 1089 and
        current27["native27_adoption"] == m["baseline"]["native27_adoption"] and
        current27["native27_observation"] == adoption27["observer_result"] and
        current27["native27_inventory"] == adoption27["inventory"] and
        current27["entered_native27"] == adoption27["consumed"] and
        current27["entered_native27_count"] == 4 and
        current27["native27_uninvoked"] == adoption27["uninvoked"] and
        current27["native27_unresolved"] == current27["native27_no_source_entry"] == [] and
        current27["count"] == 1093 and
        current27["excluded_source_ids"] == ids27 and len(set(ids27)) == 1093,
        "Exact sorted current1093 union of the four actually entered source identities")
    providers28 = json.loads(get_blob(m["baseline"]["actual171"]))
    require(providers28["schema"] == "P196_ACTUAL171_QUALIFIED_PROVIDER_TABLE_V1" and
        providers28["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE27_PARTITION_ADOPTED" and
        providers28["retained_actual168"] == m["baseline"]["actual168"] and
        providers28["adoption"] == m["baseline"]["native27_adoption"] and
        providers28["current1093"] == m["baseline"]["current1093"] and
        providers28["providers"][:168] == providers27["providers"] and
        providers28["providers"][168:] == adoption27["source_and_type_admissions"] and
        len(providers28["providers"]) == 171 and
        providers28["counts"] == json.loads(r"""{"prior_qualified":168,"new_source_and_type_admissions":3,"providers":171,"total_object_bytes":88723552,"new_object_bytes":1987464,"new_public_types":7,"new_ordered_audits":7}""") and
        sum(row["object"]["bytes"] for row in providers28["providers"]) == 88723552 and
        providers28["binary_full_readback"] ==
            {"prior168":providers27["binary_full_readback"],"native27":adoption27["binary_full_readback"]},
        "First168 complete scopes literal plus three exact source/type-qualified object rows")
    ratification27 = json.loads(get_blob(m["baseline"]["native27_ratification"]))
    require(ratification27["schema"] == "P196_FINITE196_NATIVE27_ROOT_RATIFICATION_V1" and
        ratification27["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification27["prior"] == {"providers":m["baseline"]["actual168"],"current":m["baseline"]["current1089"],
            "adoption":m["baseline"]["native26_adoption"],"ratification":m["baseline"]["native26_ratification"]} and
        ratification27["adoption"] == m["baseline"]["native27_adoption"] and
        ratification27["providers"] == m["baseline"]["actual171"] and ratification27["current"] == m["baseline"]["current1093"] and
        ratification27["origin"] == adoption27["origin"] and
        ratification27["observation"] == adoption27["observer_result"] and
        ratification27["observer_peer"] == adoption27["observer_peer"] and
        ratification27["member_readback"] == m["baseline"]["native27_member_readback"] and
        ratification27["original_evidence_checkpoint"] == adoption27["physical_checkpoint"]["commit"] and
        ratification27["original_evidence_checkpoint_readback"] == m["baseline"]["native27_raw_evidence_checkpoint_readback"] and
        ratification27["counts"] == json.loads(r"""{"providers":171,"consumed_ledger":1093,"new_admitted_sources":3,"new_consumed_sources":4,"rejected_sources":1,"uninvoked_sources":1,"unresolved_sources":0,"new_public_types":7,"new_ordered_audits":7,"new_object_bytes":1987464,"total_object_bytes":88723552}""") and
        ratification27["admitted"] == [{k: row[k] for k in ("module","source","object","public_types","printed_axioms")}
            for row in adoption27["source_and_type_admissions"]] and
        ratification27["rejected_sources"] == adoption27["rejected_sources"] and
        ratification27["uninvoked_sources"] == adoption27["uninvoked"] and
        ratification27["execution"] == json.loads(r"""{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification27["prior_native24_data_adopter_history"] == adoption27["prior_native24_data_adopter_history"] and
        ratification27["prior_native25_zero_entry_history"] == zero_history27,
        "Root actual171 ratification retains exact current counts and distinct prior histories")
    adopter_receipt27 = json.loads(get_blob(m["baseline"]["native27_adopter_actual_receipt"]))
    observer_receipt27 = json.loads(get_blob(m["baseline"]["native27_observer_actual_receipt"]))
    require(adopter_receipt27 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE27_ROOT_ACTUAL_ADOPTER_RECEIPT_V1","status":"ONE_COMPLETE_ACTUAL_DATA_ONLY_RESULT_SAVED","source":{"git_blob":"c2f97251496a6ac76e469bd0e5d7f726f6f95ca8","bytes":62833,"sha256":"2193aea286fdd37fee697576ae9e496710b950810a47e4803bc5993901013e20"},"peer":{"git_blob":"cd8f461416291d64b933484fb2895083953fed80","bytes":4146,"sha256":"79c8f753fe65799bc850d0966635c999178bd616bc3b83186befbc22d5e725ff"},"input":{"git_blob":"c54de33595fb0b40ebe497f148d87e55499ac26d","bytes":1538003,"sha256":"c1319b860fc7de01844a832aa7f36b390574400541e0077708978974dad9ec01"},"result":{"git_blob":"bad07669c8f1d9e7ef2c6f338c9c01b63269decf","bytes":2028548,"sha256":"b4a6f94a1232536cb425d39e25332d5e05030ce891906ba8a13f4d55db869af9"},"output_documents":{"adoption":{"git_blob":"78826c7bff553ec8756c1a9eb7ebd97258d77418","bytes":65174,"sha256":"673dd9a230b2bf7a830bd0bd4469043ea3d9ba6a6a3889f45a42d4f77c73bf4a"},"current":{"git_blob":"81fff9301176195ed41d41e4944fc416e3739ffa","bytes":55585,"sha256":"4f1f9a6c324bc79d7f8045fd45bc47d59d922620e288f85078f02c8222d4d03e"},"providers":{"git_blob":"728041d3e44c8e30438a09cfff6101362e4b70e6","bytes":788040,"sha256":"a434cc902388301323e4de686ecc3147c4f5596e64762830a81d7e19ae38dd63"}},"counts":{"prior_providers":168,"admitted":3,"providers":171,"entered":4,"rejected":1,"uninvoked":1,"unresolved":0,"no_source_entry":0,"exclusions":1093,"new_public_types":7,"new_ordered_audits":7},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_observer_replays":0,"native_or_provider_replays":0,"original_endpoint_requests":0,"ref_actions":0}""") and
        observer_receipt27 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE27_ACTUAL_OBSERVER_RECEIPT_V1","status":"ONE_ORIGINAL_OBSERVER_CALL_COMPLETED","observer":{"git_blob":"dcc32b602695eb2597e2f12b9bb8c86930e10d41","bytes":29366,"sha256":"a6fbc06fb67167c47aac0f0876b840fe9d35ef41b2c0363909ef092004b07407"},"plan":{"git_blob":"bec4445fc6a46a2d87104bfbec331c1c16cb1897","bytes":288278,"sha256":"faa4af688901f2ba0779a4baba540e8d512ea886403cbd666e8af464bf2bca13"},"peer":{"git_blob":"588b72b22349680025b0f2060fef0497b2b9a108","bytes":5202,"sha256":"c70e9dbe62d0248ad9cb0ec0c269fd6f3f1185efc482417a9629fceb24945e41"},"input":{"git_blob":"8984a12af675b42ea4fc38d4a7a31087f4758efc","bytes":40403,"sha256":"d6579847c7776a0a004c67e4e8499a29b9d2cac4120e8f71ffec0bbb5fdacb64"},"result":{"git_blob":"a77df88fb1b0ce7a0b2c65e5649ecfca7a531859","bytes":82110,"sha256":"414eabcc9aefe9f66fefe2c6e6254b505e6c3efeb2e07c34d5fe5db7eb572377"},"current_member_readback":{"git_blob":"98a83bb8452e031c4c39685765c6bafb520d5280","bytes":18829,"sha256":"e8342feffdd22709ee41b99d99e80f72ebcccb6e62abe90c5096f8e4834eee74"},"custody":{"git_blob":"aa644f1abb69cd6e7ff68ec4a2fddb66475e3421","bytes":3949,"sha256":"e5dbe6d86f16340fbfbb4f7acb14e24251acb4b04b0addd71d94226c343b1d41"},"physical_checkpoint":{"commit":"a3a0fc18f4db5b9a738ccd0bc8db14bd2b409234","tree":"5849234ec1ddf941466a3f376326397e2ec6a170","parent":"b3ba2953950904d96c5b3c9aeaa5b3845aed095f","paths":66,"attempt":1},"physical_readback":{"git_blob":"dc78a2cc308ded6a5a2aff9e3547cda15cca713d","bytes":13220,"sha256":"4f0291223a9c78cf5f296ebd7842a4d83f9f95cc1b67fe4ba262cba8d5acf09f"},"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"native_or_provider_replays":0,"old_original_endpoint_requests":0}""") and
        ratification27["adopter_actual_receipt"] == m["baseline"]["native27_adopter_actual_receipt"] and
        ratification27["observer_actual_receipt"] == m["baseline"]["native27_observer_actual_receipt"] and
        ratification27["adopter_peer"] == adopter_receipt27["peer"] and
        adopter_receipt27["output_documents"] == {"adoption":m["baseline"]["native27_adoption"],
            "current":m["baseline"]["current1093"],"providers":m["baseline"]["actual171"]} and
        observer_receipt27["observer"] == adoption27["observer"] and
        observer_receipt27["plan"] == adoption27["observer_plan"] and
        observer_receipt27["peer"] == adoption27["observer_peer"] and
        observer_receipt27["input"] == adoption27["observer_input"] and
        observer_receipt27["result"] == adoption27["observer_result"] and
        observer_receipt27["current_member_readback"] == adoption27["binary_full_readback"] and
        observer_receipt27["custody"] == adoption27["custody"] and
        observer_receipt27["physical_checkpoint"]["commit"] == adoption27["physical_checkpoint"]["commit"] and
        observer_receipt27["physical_readback"] == m["baseline"]["native27_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    authority_readback27 = json.loads(get_blob(m["baseline"]["native27_adoption_checkpoint_readback"]))
    require(authority_readback27["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback27["status"] == "ALL_PATHS_MATCH" and
        authority_readback27["commit"] == m["baseline"]["native27_adoption_checkpoint"] and
        authority_readback27["mismatches"] == 0 and
        authority_readback27["paths"] == len(authority_readback27["checks"]) and
        all(x["matched"] is True for x in authority_readback27["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback27["checks"])
            for name in ("actual171","current1093","native27_adoption","native27_ratification","native27_adopter_actual_receipt")),
        "Whole physical CP727 publication of the exact adopted authority")
    adoption28 = json.loads(get_blob(m["baseline"]["native28_adoption"]))
    require(adoption28["schema"] == "P196_FINITE196_NATIVE28_ROOT_ADOPTION_V1" and
        adoption28["status"] == "VERIFIED_COMPLETE_NATIVE28_PARTITION" and
        adoption28["origin"] == json.loads(r"""{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}""") and
        adoption28["prior_actual171"] == m["baseline"]["actual171"] and
        adoption28["prior_adoption"] == m["baseline"]["native27_adoption"] and
        adoption28["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption28["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption28["findings"] == [] and adoption28["complete_batch"] is True and
        adoption28["comparisons"] == 817 and
        len(adoption28["source_and_type_admissions"]) == 2 and
        len(adoption28["consumed"]) == 6 and len(adoption28["rejected_sources"]) == 4 and
        adoption28["uninvoked"] == [] and
        adoption28["unresolved_sources"] == adoption28["no_source_entry"] == [] and
        adoption28["original_provider_count"] == 171 and
        adoption28["provider_count_after_admission"] == 173 and
        adoption28["prior_provider_scopes_unchanged"] is True and
        adoption28["provider_recompilations"] == 0 and
        adoption28["new_original_object_bytes"] == 1783392 and
        adoption28["binary_full_readback"] == m["baseline"]["native28_member_readback"],
        "Exact actual Native28 two-admission six-consumed mixed partition")
    require(adoption28["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasSeam","source":{"git_blob":"c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","bytes":35974,"sha256":"7b36cea16d0766c420f187022414221ae97973a2a7a1673e6d6e3339d3dd106b"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifSixTwelveAliasPredecessors","source":{"git_blob":"c9eb9ddf6b9bd02b2ec4041dd475eb4f660c1b85","bytes":29707,"sha256":"8c2a564b600c77a13e7584cce7372e901fea622e4a1c335749f0a2d6542e2e4c"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":2,"module":"P196.OriginalMotifNineLongCapProbe","source":{"git_blob":"a5f3e3a1314b54de4ed3019d5c373a7847b8607a","bytes":17345,"sha256":"d8c71530dd23d513a9d9b76f823126b0e8a3d63536578cbf8955bb32a1d74cc1"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":3,"module":"P196.OriginalMotifRightPadding","source":{"git_blob":"9a7409aa62fba779b23b69220bc9e69917a811c8","bytes":12415,"sha256":"a2e15e3263291f861ca9aa3b0ba0e42699632c220693cc731eec7c6f34795e74"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifScalarGrowthDebt","source":{"git_blob":"613616b29c9dc7ad944b621a1d1eb85c39612791","bytes":16374,"sha256":"7ee255917892d91ae9675b067b260f6ce413fc9f96fd7f6c13fff77306c6352f"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":5,"module":"P196.OriginalMotifScalarSuffixGrowth","source":{"git_blob":"1f68aee102f7a7c3d552bfda2a1feb42135fb7d8","bytes":4069,"sha256":"6190c5a75621d8764d69a487fc6cdb1a4ce006c7f9d78a663e959456f85b4530"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true}]""") and
        adoption28["consumed"] == [row for row in adoption28["source_dispositions"] if row["consumed"] is True] and
        adoption28["rejected_sources"] == adoption28["source_dispositions"][1:5] and
        adoption28["uninvoked"] == [] and
        all(row["admitted"] is False for row in adoption28["rejected_sources"]) and
        [row["index"] for row in adoption28["source_and_type_admissions"]] == [0,5],
        "Two exact source and full-type admissions; four rejected identities consumed; no uninvoked sources")
    expected_scopes28 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasSeam","source":{"git_blob":"c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","bytes":35974,"sha256":"7b36cea16d0766c420f187022414221ae97973a2a7a1673e6d6e3339d3dd106b"},"driver":{"git_blob":"e5d7ed17bc4b0b6117d57d55c66712092856301d","bytes":1417,"sha256":"0591b0308c3cb20c5422650c86ca64233cc242d090f09d1bf7a60e588ba13eab"},"source_API":{"git_blob":"98a1a20306f5f3df04f3afe19314c1040153fe28","bytes":338330,"sha256":"8e6e43c942a30879fb5e6c827800eb7dcddfca3e3108ad51b029c939cf769902"},"source_peer":{"git_blob":"cc9093f3ded7d239f68b1cc89295761245a7bf2f","bytes":4761,"sha256":"17278d92494044ade13d25e972eb2080595961adf4468dcd630719812f11487f"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifWidthBudget"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias"],"ordered_type_audits":["P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias"],"printed_axioms":[{"declaration":"P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1693712,"git_blob":"177caf316b873a6dda69956304dab1e867dc2476","sha256":"1b78a903aa8d7a1f6ae190943479e38c0e6930266df5f2edd25c54ba6dd9df73"},"object_member":{"path":"source_0/OriginalMotifSixTwelveAliasSeam.olean","pin":{"git_blob":"177caf316b873a6dda69956304dab1e867dc2476","bytes":1693712,"sha256":"1b78a903aa8d7a1f6ae190943479e38c0e6930266df5f2edd25c54ba6dd9df73"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"b9b4e75b23f6413157b13e00e3ccaaf6e234fe1b","bytes":17488,"sha256":"4983ade2fed20b433e35c56c549fcfe155dc3ccf52215ba5f885753762ed07c9"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"cb7ca7ccf1731818cfed86673cb43423b19d7105","bytes":2679,"sha256":"2d825e4acc387320d54c6ae9ec75da17245e459d88d0c49998bc1a69d0fe9587"},"started":{"git_blob":"cc27f76e12713096f4518005ffd8839fc63952a2","bytes":372,"sha256":"f23bc0e0dc8edab92e12548157fbf80bd8eaa811fa3a282725240f4e8c6f6bc3"},"source_receipt":{"git_blob":"849bec176ac0f893769953e19665b8432d0289bf","bytes":1390,"sha256":"20b300838cd167fdda14c7224ad221c6d6e111e9d4aff4f5eb7c242937efeabb"},"qualified_receipt":{"git_blob":"b2213cb79fc281a10efc22b18bf682f9fb50428f","bytes":3506,"sha256":"e97c99a3f3bb1fbc26f7541a3890110fba6d0710c51e6cbd2e8ecabd7fd1fb79"},"source_stdout":{"git_blob":"7783b59dc5e28eec798a61ee3640710eb1ef05cb","bytes":413,"sha256":"0851f08604206f475dc7912243e3ae9c66d653c82a5c73efd4cd5e49918a59bf"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"9bf745562e2f8b99f76f0667da3eb0463d1ebb35","bytes":822,"sha256":"d6824987254b97d80278c963e4d5f657700e28c654deebccda70b7ffcc84f100"},"type_receipt":{"git_blob":"c1a650774a3d00630a7a6d719ce323f9d76094b5","bytes":1505,"sha256":"7cbe66a1b55a8a11d66da550b88ab1e03c9286a86279f2d7d41c2d6a63c4aba5"},"type_stdout":{"git_blob":"ac9d36865e1b0cc7b4921cdba61a12844bf65670","bytes":679,"sha256":"9addbe584a7b90f6a78fcc0d6e36c3525006c896a00d34894261a287d6a21c52"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},{"index":5,"module":"P196.OriginalMotifScalarSuffixGrowth","source":{"git_blob":"1f68aee102f7a7c3d552bfda2a1feb42135fb7d8","bytes":4069,"sha256":"6190c5a75621d8764d69a487fc6cdb1a4ce006c7f9d78a663e959456f85b4530"},"driver":{"git_blob":"5dd326ecf004f22e181b97859a66174e08763ae3","bytes":862,"sha256":"80b2bb45c45fb5d26b8812b26e58b1ddeef78d8ac3232bdee18d0deb2936b9d8"},"source_API":{"git_blob":"895439c4dd148b11cd8691f58c718a62a70b3e57","bytes":143526,"sha256":"64e2a34bb2a0f254ed0f510dee1c3e11f0e90e09fb258998c5e0b03e5bb577c0"},"source_peer":{"git_blob":"c1c512c917c9fd5da78f131d40616f5a166bb9e3","bytes":7853,"sha256":"fc0bdce39d65c6a3ce42c17d60fccda9fa8494d910b0d3600ce56a6839e15f8c"},"imports":["P196.OriginalMotifCertificate"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow"],"ordered_type_audits":["P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarSuffixGrowth.matched_scalar_suffix_can_grow","axioms":["propext","Quot.sound"]}],"object":{"bytes":89680,"git_blob":"1031107a09baa451e66db9233b43024074e6e95b","sha256":"ee1b3851b54f0db8d33d852752e93c9466180a39a7a8d11ccebdf4adda8bb352"},"object_member":{"path":"source_5/OriginalMotifScalarSuffixGrowth.olean","pin":{"git_blob":"1031107a09baa451e66db9233b43024074e6e95b","bytes":89680,"sha256":"ee1b3851b54f0db8d33d852752e93c9466180a39a7a8d11ccebdf4adda8bb352"}},"type_object_member":{"path":"source_5_public_types/Audit.olean","pin":{"git_blob":"8c14c52d65c9705a8cd8ec3d78d6934705ab554e","bytes":17336,"sha256":"fe419ea5a8149d9de65ddc0ebc1bdda09c273724b9aaacf3f9be66c1f4ac33fa"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"7519bce2400df3f6ee447f83a146e1225a9dd622","bytes":2634,"sha256":"dfbf938927d26f38f3cb4db14076148699cead98edeba23080f35feb0429bc41"},"started":{"git_blob":"2f84c471745e69a5340701dde16a066c334c79a0","bytes":371,"sha256":"b42cb81c17e2ea87c1951048c8ec03d2d360b1865c80c833e468893f7cad0c7b"},"source_receipt":{"git_blob":"327a3d7434a7318bc5cdf3b45e63e126ba4837af","bytes":1359,"sha256":"85f26bd79b99e1c13268852b38065a52da09d7808cdc9d7e2d7856b7622db072"},"qualified_receipt":{"git_blob":"aec18b9eb19802a519baa4a793e8ea77c6518af0","bytes":3438,"sha256":"408ba86a5b9e797cbdd9d685ea33c24dd031acdf02302433d3cc26fae9445bd0"},"source_stdout":{"git_blob":"a649600d22ffb9e3952cfc79a3af4254426146d3","bytes":111,"sha256":"341e6ece9655bf1b91e475127bbfd4776f247f326f8b84bae5f6765ce69a09d8"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"d18deda464a8a87f5f36a6761ed7072017eb9ab6","bytes":821,"sha256":"17da59cbcca01d2e2919b2dd6f84cdb61caab6918d2a24879976992272aef444"},"type_receipt":{"git_blob":"ed5b4aa6524e70be14a2e77f280d289dcdd74bec","bytes":1473,"sha256":"5722e123a9cdaaef94950110d4fc57fd0a8f2eee56938cb209937445da06b372"},"type_stdout":{"git_blob":"a649600d22ffb9e3952cfc79a3af4254426146d3","bytes":111,"sha256":"341e6ece9655bf1b91e475127bbfd4776f247f326f8b84bae5f6765ce69a09d8"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}}]""")
    scope_fields28 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields28} for row in adoption28["source_and_type_admissions"]] == expected_scopes28 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption28["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption28["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption28["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption28["actual_observer_invocations"] == 1 and adoption28["complete_results"] == 1 and
        adoption28["original_job_log_requests"] == 1 and
        adoption28["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption28["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption28["prior_native24_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}}""") and
        adoption28["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption28["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption28["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption28["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption28["prior_native24_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}}"""),
        "One current observer; exact prior two completed data evaluations and one distinct result")
    require(adoption28["prior_native27_observer_execution"] == adoption27["observer_execution"] and
        adoption28["prior_native27_ratification"] == m["baseline"]["native27_ratification"] and
        adoption28["prior_native27_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}}""") and
        adoption28["prior_native27_data_adopter_history"]["receipt"] == m["baseline"]["native27_adopter_actual_receipt"] and
        adoption28["prior_native27_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}}""") and
        adoption28["prior_native24_data_adopter_history"] == adoption27["prior_native24_data_adopter_history"] and
        adoption28["prior_native25_zero_entry_history"] == adoption27["prior_native25_zero_entry_history"],
        "Exact immediate Native27 history and literal older reset/zero-entry histories")
    for old_history_key, old_history_value in adoption27.items():
        if old_history_key.startswith("prior_native"):
            require(adoption28[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption28["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption28["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption28["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption28["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history28 = adoption28["prior_native25_zero_entry_history"]
    require(zero_history28 == json.loads(r"""{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false}""") and
        zero_history28["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history28["counts"] == zero25["counts"] and
        zero_history28["execution"] == zero25["execution"] and
        zero_history28["source_dispositions"] == zero25["source_dispositions"] and
        zero_history28["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history28["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current28 = json.loads(get_blob(m["baseline"]["current1099"]))
    ids28 = sorted(set(current27["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption28["consumed"]]))
    require(current28["schema"] == "P196_CURRENT_ORIGINAL1099_CONSUMPTION_V1" and
        current28["status"] == "ROOT_ADOPTED_CURRENT_EXACT1099" and
        current28["prior_context"] == m["baseline"]["current1093"] and current28["prior_count"] == 1093 and
        current28["native28_adoption"] == m["baseline"]["native28_adoption"] and
        current28["native28_observation"] == adoption28["observer_result"] and
        current28["native28_inventory"] == adoption28["inventory"] and
        current28["entered_native28"] == adoption28["consumed"] and
        current28["entered_native28_count"] == 6 and
        current28["native28_uninvoked"] == adoption28["uninvoked"] and
        current28["native28_unresolved"] == current28["native28_no_source_entry"] == [] and
        current28["count"] == 1099 and
        current28["excluded_source_ids"] == ids28 and len(set(ids28)) == 1099,
        "Exact sorted current1099 union of the six actually entered source identities")
    providers29 = json.loads(get_blob(m["baseline"]["actual173"]))
    require(providers29["schema"] == "P196_ACTUAL173_QUALIFIED_PROVIDER_TABLE_V1" and
        providers29["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE28_PARTITION_ADOPTED" and
        providers29["retained_actual171"] == m["baseline"]["actual171"] and
        providers29["adoption"] == m["baseline"]["native28_adoption"] and
        providers29["current1099"] == m["baseline"]["current1099"] and
        providers29["providers"][:171] == providers28["providers"] and
        providers29["providers"][171:] == adoption28["source_and_type_admissions"] and
        len(providers29["providers"]) == 173 and
        providers29["counts"] == json.loads(r"""{"prior_qualified":171,"new_source_and_type_admissions":2,"providers":173,"total_object_bytes":90506944,"new_object_bytes":1783392,"new_public_types":2,"new_ordered_audits":2}""") and
        sum(row["object"]["bytes"] for row in providers29["providers"]) == 90506944 and
        providers29["binary_full_readback"] ==
            {"prior171":providers28["binary_full_readback"],"native28":adoption28["binary_full_readback"]},
        "First171 complete scopes literal plus two exact source/type-qualified object rows")
    ratification28 = json.loads(get_blob(m["baseline"]["native28_ratification"]))
    require(ratification28["schema"] == "P196_NATIVE28_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification28["status"] == "ROOT_ADOPTED_EXACT_NATIVE28_SOURCE_AND_IMPORTED_TYPES" and
        ratification28["prior"] == {"providers":m["baseline"]["actual171"],"current":m["baseline"]["current1093"],
            "adoption":m["baseline"]["native27_adoption"],"ratification":m["baseline"]["native27_ratification"]} and
        ratification28["adoption"] == m["baseline"]["native28_adoption"] and
        ratification28["providers"] == m["baseline"]["actual173"] and ratification28["current"] == m["baseline"]["current1099"] and
        ratification28["origin"] == adoption28["origin"] and
        ratification28["observation"] == adoption28["observer_result"] and
        ratification28["observer_peer"] == adoption28["observer_peer"] and
        ratification28["member_readback"] == m["baseline"]["native28_member_readback"] and
        ratification28["original_evidence_checkpoint"]["commit"] == adoption28["physical_checkpoint"]["commit"] and
        ratification28["original_evidence_checkpoint_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        ratification28["counts"] == json.loads(r"""{"providers":173,"consumed":1099,"object_bytes":90506944,"native28_admissions":2,"native28_consumed":6,"native28_rejected":4,"native28_uninvoked":0,"native28_unresolved":0,"new_full_types":2,"new_ordered_audits":2}""") and
        ratification28["admitted"] == adoption28["source_and_type_admissions"] and
        ratification28["rejected_sources"] == adoption28["rejected_sources"] and
        ratification28["uninvoked_sources"] == adoption28["uninvoked"] and
        ratification28["execution"] == json.loads(r"""{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification28["prior_native24_data_adopter_history"] == adoption28["prior_native24_data_adopter_history"] and
        ratification28["prior_native25_zero_entry_history"] == zero_history28,
        "Root actual173 ratification retains exact current counts and distinct prior histories")
    adopter_receipt28 = json.loads(get_blob(m["baseline"]["native28_adopter_actual_receipt"]))
    observer_receipt28 = json.loads(get_blob(m["baseline"]["native28_observer_actual_receipt"]))
    require(adopter_receipt28 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE28_ACTUAL_DATA_ADOPTER_RECEIPT_V1","status":"ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","source":{"git_blob":"5e8f2cb9c5bc00ddceab6dc0170e1c6f5b320cd6","bytes":69292,"sha256":"2d36fd991df3472e12445ee20f77c0430c304f743b44e39da17be8ee01c17572"},"interface":{"git_blob":"c210be88edcbe15f6e60a0d159920fce1deefa7f","bytes":31457,"sha256":"f73fe8fc4a006fb850bc4e3b59bcb261f15be8f950010c64e3f92bcd18a2821f"},"peer":{"git_blob":"bcfd0e19883c1460a7e0924eecf6b26eb21ea02a","bytes":4604,"sha256":"2c4011fd1117c3b26fcb577570154b87e2797ca912fc51dda9ff6d899b7c1d22"},"input":{"git_blob":"fc4192eb5d29b280c6294034edffba7e08b74705","bytes":1673419,"sha256":"654e04ac95002de3d457766615199580ab1143f62ccb183e782ba9efb596bbac"},"result":{"git_blob":"1bd88c1a9cc72cb02a49aba7b35f1fecba7fc9fe","bytes":2054747,"sha256":"b47f26ea32ff4aaf6363e73530ed21bf09de9af39cc59d1d90e4dced43398d96"},"documents":{"adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"current":{"git_blob":"80b16dea43020d56ec1711d65baa10ecc8f3d09e","bytes":56258,"sha256":"86178a70026869a4d5f3d5893d96849a3c23da5a6bfd3c29f4a03a3a53abde42"},"providers":{"git_blob":"e9c50838094ab1a18ccff0e4dc73d8b3d683d895","bytes":798495,"sha256":"ea57029e61fd7b6cf58a0173c570623b79c562d1e21e4ad904a8bc268c8c138f"}},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0,"root_ratification_pending":true}""") and
        observer_receipt28 == json.loads(r"""{"schema":"P196_NATIVE28_ACTUAL_OBSERVER_RECEIPT_V1","status":"ACTUAL_ORIGINAL_EVIDENCE_OBSERVER_COMPLETED","source":{"git_blob":"85ae1fcbb84d68f4c6d973186b515414be7cf85b","bytes":29366,"sha256":"f5d83e6d37cf2d1ce8f67a90946d6f7a0d70ca0585b11e89fd96ee6279645ecf"},"plan":{"git_blob":"23a3af6fffe88097fc55a0341a3a247e153d2a3e","bytes":302102,"sha256":"2dff3a3f4402c2f23b6f99102e7173e55558fa37a48b7cb7ad293cbdbf92756b"},"input":{"git_blob":"2e886639306dc5fefd8fe165b39b113515bd04ca","bytes":40947,"sha256":"c81bed8fa4f7702cedad73eb30689afb33d72d63810e305d2c4b32af0cd35711"},"result":{"git_blob":"b6960790773d01f76ba25fad87c8abdbd17058c8","bytes":83889,"sha256":"f4f1a2952ad4115d39d1695475d67983da05e4571e1e0f4f575761c35b26b00b"},"source_peer":{"git_blob":"936d4eb7ae523a52ae93d58e35d053923637d01c","bytes":3400,"sha256":"3155d2c1ddf08a77cb5ba97cd10b20b016774ef08a664272fa1943b839374bff"},"custody":{"git_blob":"6a567c6ea409dc7a86c611ff5798abcc908d0845","bytes":3772,"sha256":"025dc977b2aa229f3d55b956dadd79811ae333ec1c01f304ac5b4d9a4d16fdda"},"whole_member_readback":{"git_blob":"6f99d647e067b3b909c89096cf7dfd0ad4d8b08f","bytes":18424,"sha256":"b0f3c5b17afb7ac8bc12d5d5388d6c19b7c99ba5ac3ce4a35e36ac4c022e99b2"},"physical_readback":{"git_blob":"63db9372a1e11b58e70f93f5af100248c603017a","bytes":22277,"sha256":"91a5ff9eec28079df752262588a023f481ebe11213a573e474f6fe08d094dd36"},"actual_observer_invocations":1,"complete_results":1,"actual_adopter_invocations":0,"native_invocations":0,"provider_invocations":0,"original_endpoint_requests":0,"ref_actions":0,"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","comparisons":817,"findings":[]}""") and
        ratification28["adopter_actual_receipt"] == m["baseline"]["native28_adopter_actual_receipt"] and
        ratification28["observer_actual_receipt"] == m["baseline"]["native28_observer_actual_receipt"] and
        ratification28["adopter_peer"] == adopter_receipt28["peer"] and
        adopter_receipt28["documents"] == {"adoption":m["baseline"]["native28_adoption"],
            "current":m["baseline"]["current1099"],"providers":m["baseline"]["actual173"]} and
        observer_receipt28["source"] == adoption28["observer"] and
        observer_receipt28["plan"] == adoption28["observer_plan"] and
        observer_receipt28["source_peer"] == adoption28["observer_peer"] and
        observer_receipt28["input"] == adoption28["observer_input"] and
        observer_receipt28["result"] == adoption28["observer_result"] and
        observer_receipt28["whole_member_readback"] == adoption28["binary_full_readback"] and
        observer_receipt28["custody"] == adoption28["custody"] and
        observer_receipt28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    member_readback28 = json.loads(get_blob(m["baseline"]["native28_member_readback"]))
    custody28 = json.loads(get_blob(m["baseline"]["native28_custody"]))
    require(member_readback28["schema"] == "P196_NATIVE28_WHOLE_MEMBER_READBACK_V1" and
        member_readback28["status"] == "ALL_ORIGINAL_MEMBERS_HASH_MATCHED" and
        member_readback28["file_count"] == len(member_readback28["members"]) == 64 and
        member_readback28["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback28["members"]) == 2348008 and
        member_readback28["utf8_members"] == 60 and member_readback28["binary_members"] == 4 and
        len({x["path"] for x in member_readback28["members"]}) == 64 and
        all(x["matched"] is True for x in member_readback28["members"]) and
        member_readback28["physical_checkpoint"] == ratification28["original_evidence_checkpoint"] and
        member_readback28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        custody28["whole_member_readback"] == m["baseline"]["native28_member_readback"] and
        custody28["physical_checkpoint"] == member_readback28["physical_checkpoint"] and
        custody28["physical_readback"] == member_readback28["physical_readback"] and
        custody28["original_job_log_requests"] == 1 and
        adoption28["custody"] == m["baseline"]["native28_custody"],
        "Exact Native28 members/pin/matched custody selectors and all64 complete original byte receipts")
    authority_readback28 = json.loads(get_blob(m["baseline"]["native28_adoption_checkpoint_readback"]))
    require(authority_readback28["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback28["status"] == "ALL_PATHS_MATCH" and
        authority_readback28["commit"] == m["baseline"]["native28_adoption_checkpoint"] and
        authority_readback28["mismatches"] == 0 and
        authority_readback28["paths"] == len(authority_readback28["checks"]) and
        all(x["matched"] is True for x in authority_readback28["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback28["checks"])
            for name in ("actual173","current1099","native28_adoption","native28_ratification","native28_adopter_actual_receipt")),
        "Whole physical CP731 publication of the exact adopted authority")
    adoption29 = json.loads(get_blob(m["baseline"]["native29_adoption"]))
    require(adoption29["schema"] == "P196_FINITE196_NATIVE29_ROOT_ADOPTION_V1" and
        adoption29["status"] == "VERIFIED_COMPLETE_NATIVE29_PARTITION" and
        adoption29["origin"] == json.loads(r"""{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}""") and
        adoption29["prior_actual173"] == m["baseline"]["actual173"] and
        adoption29["prior_adoption"] == m["baseline"]["native28_adoption"] and
        adoption29["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption29["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption29["findings"] == [] and adoption29["complete_batch"] is True and
        adoption29["comparisons"] == 1527 and
        len(adoption29["source_and_type_admissions"]) == 7 and
        len(adoption29["consumed"]) == 9 and len(adoption29["rejected_sources"]) == 2 and
        len(adoption29["uninvoked"]) == 1 and
        adoption29["unresolved_sources"] == adoption29["no_source_entry"] == [] and
        adoption29["original_provider_count"] == 173 and
        adoption29["provider_count_after_admission"] == 180 and
        adoption29["prior_provider_scopes_unchanged"] is True and
        adoption29["provider_recompilations"] == 0 and
        adoption29["new_original_object_bytes"] == 4182936 and
        adoption29["binary_full_readback"] == m["baseline"]["native29_member_readback"],
        "Exact actual Native29 seven-admission nine-consumed mixed partition")
    require(adoption29["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasPredecessors","source":{"git_blob":"e48bde8b4ba1cd3d15add34eb86889c38898f02d","bytes":29893,"sha256":"b4bf6709306109339018d4dd36657b8b136bd2892f4a02999d855b00106b41ce"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifNineLongCapProbe","source":{"git_blob":"b30e31c1ff1d2a58d58ba6e2d04487cbcf16734e","bytes":17477,"sha256":"eb660e460f24e412c290e0065074ab33b8da673fe794b39088529d6d4e05916f"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":2,"module":"P196.OriginalMotifRightPadding","source":{"git_blob":"939313e04a102ad7d76d6c7d76b9b283e76e49db","bytes":12411,"sha256":"b09132968abd7a64946107a864ebc42cf08ffc13b94f3fa15ea65866613484fd"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNormalizedCarry","source":{"git_blob":"f709805e0c5bf779276391cf5b35571d8cdecd94","bytes":9339,"sha256":"844556ad9cdfb608e70957bdf34bad758efc88b94837fde0d71a287ab27675d3"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifScalarGrowthDebt","source":{"git_blob":"80b31d6872bf63886e3de39403cc718832f55894","bytes":16807,"sha256":"4cf3dab784f1af93184d36b514fc73c7a0df514146eb18bff1d60a98a99e3549"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":5,"module":"P196.OriginalMotifScalarFlatDebt","source":{"git_blob":"ce0747f45823585b762f66f67fe0fa60e849d3e5","bytes":18101,"sha256":"02e9d530df14415701dfb2b07f49a0672a3056cefea032f8fb87e3563ce6380e"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":6,"module":"P196.OriginalMotifScalarAliasChargeOrigin","source":{"git_blob":"74a96a42ab74391cc303f2ab0869788de7a92204","bytes":9372,"sha256":"1e05cb7bea6c8d690c0f3cc389bb5f7bf1f73c8ef385527be11df75afc5cf4ec"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":7,"module":"P196.OriginalMotifNineRightCore","source":{"git_blob":"0b5c0822b91ce1d8b35a47242977680d472f82bd","bytes":16471,"sha256":"0db4a90b905df1b74be214c33afecfbfd9bf6af54e7a3528c1ca489bb67aec2e"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":8,"module":"P196.OriginalMotifNineGrowthCore","source":{"git_blob":"30d268257dc1c971bae0cd8a1326458c13ee8b71","bytes":8573,"sha256":"da9594df88b7d62fef3ab453ff2034ea6dd36e3ca9949ab2873fc2700eab925a"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":9,"module":"P196.OriginalMotifNineCoreBirth","source":{"git_blob":"8e29c5be0ab2051a632d257efe03223097068720","bytes":8230,"sha256":"590826025e5b01314caf9d8af63cb3c9b7f8ad1f4023729e5ed7c5529a15c839"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true}]""") and
        adoption29["consumed"] == [row for row in adoption29["source_dispositions"] if row["consumed"] is True] and
        adoption29["rejected_sources"] == [adoption29["source_dispositions"][1],adoption29["source_dispositions"][4]] and
        adoption29["uninvoked"] == [adoption29["source_dispositions"][5]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption29["rejected_sources"]) and
        adoption29["uninvoked"][0]["consumed"] is False and
        [row["index"] for row in adoption29["source_and_type_admissions"]] == [0,2,3,6,7,8,9],
        "Seven exact admissions; two rejected source identities consumed; FlatDebt explicitly uninvoked")
    expected_scopes29 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifSixTwelveAliasPredecessors","source":{"git_blob":"e48bde8b4ba1cd3d15add34eb86889c38898f02d","bytes":29893,"sha256":"b4bf6709306109339018d4dd36657b8b136bd2892f4a02999d855b00106b41ce"},"driver":{"git_blob":"6a17585737d77259bd0ada394966e369b93cb1c7","bytes":2809,"sha256":"4b47dbcb0c5e415d138ec05b153c0408af6a8906fea5d0901ab048ab66aec538"},"source_API":{"git_blob":"387c97424e45ba642ae7d5db9bdccccbbb2236d0","bytes":328876,"sha256":"9a0d863c1507d6473d3566fd24ec58aaf46945a92fd88f718d9633e4b29ee0a0"},"source_peer":{"git_blob":"6d538d3e725ffaaadc9636df17b1615214c2afc0","bytes":9567,"sha256":"fc7379fb211e8df2d3a3cbbc9c38aefb9769689ee7e3c4e742a47d5e325858ec"},"imports":["P196.OriginalMotifSixTwelveAliasSeam"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifSixTwelveAliasPredecessors.growing_scalar_prefix_suffix_range","P196.OriginalMotifSixTwelveAliasPredecessors.returned_six_twelve_alias_two_flat_predecessors"],"ordered_type_audits":["P196.OriginalMotifSixTwelveAliasPredecessors.growing_scalar_prefix_suffix_range","P196.OriginalMotifSixTwelveAliasPredecessors.returned_six_twelve_alias_two_flat_predecessors"],"printed_axioms":[{"declaration":"P196.OriginalMotifSixTwelveAliasPredecessors.growing_scalar_prefix_suffix_range","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifSixTwelveAliasPredecessors.returned_six_twelve_alias_two_flat_predecessors","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1952408,"git_blob":"5d6889f25c38df3c1d839344f34c5e84493e93e7","sha256":"73efe1b67ca3079078668fa5bb279d612369ee35257ea4f0c2db981ab276f069"},"object_member":{"path":"source_0/OriginalMotifSixTwelveAliasPredecessors.olean","pin":{"git_blob":"5d6889f25c38df3c1d839344f34c5e84493e93e7","bytes":1952408,"sha256":"73efe1b67ca3079078668fa5bb279d612369ee35257ea4f0c2db981ab276f069"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"f44c46f314e2dc706795319a3eb1dfbfe4949f8c","bytes":17504,"sha256":"8dbbb40833a2354e135e97d9c2b1ea8145586f36f6c7ff0e9ae497b30fa2bc38"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"d1bd789d2ad925264fc39326ccd6d6eb40248905","bytes":2929,"sha256":"22220a0890980b17241eb8d0453c30fb4baacddd78f3dbfc3678edc9b25782d0"},"started":{"git_blob":"403931c71e910f80316ccb7a8afd685a46e9b2a5","bytes":380,"sha256":"eca9f2ed5b0acb7e2a2cd1ac332e62967a8987445a29fb6a37327664bd8b3ff2"},"source_receipt":{"git_blob":"ddfba03a2e45544502e0e4578a8ea753a5a4d7e0","bytes":1632,"sha256":"eb234058aa2e24565ffb8fd2344a0b352212a4daa57b7e1ed1b75c5032c8bd0a"},"qualified_receipt":{"git_blob":"d71408bc9c0d22bfada062b3b13d2fc1641455c6","bytes":4031,"sha256":"f747ebb637df2d33339479c2eaa5506922813222ca90f33a34271bd69a7e8d14"},"source_stdout":{"git_blob":"4b7c04d1219cf08c3d388be87c201a078231592d","bytes":933,"sha256":"4502759fded82f5c9a0e0f87beaec9faf186c36d66d60e0bf182f52acd07160f"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"3306293b8b5d7b75331eb16547094cf67bc9ca6c","bytes":830,"sha256":"914e678212f1537d272ffa9b9d1462ebb17f44dfae9ac2d5af8c20e1e8d4db22"},"type_receipt":{"git_blob":"d8e988af2e640baa2e7881ce26ee67a1a7270457","bytes":1748,"sha256":"197e720783a08239f12b49767d8c31cc4f52db22eff9b8bcfa3b76bbb1f46d9c"},"type_stdout":{"git_blob":"ef92d1c3262e190f85d747f6858e3ab9fe08d168","bytes":1617,"sha256":"04587c9034c304aea92652f8674b981f56f9c15507d809936f3f501fdf8048db"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifRightPadding","source":{"git_blob":"939313e04a102ad7d76d6c7d76b9b283e76e49db","bytes":12411,"sha256":"b09132968abd7a64946107a864ebc42cf08ffc13b94f3fa15ea65866613484fd"},"driver":{"git_blob":"6fbc859aade6e79ae3c21ea094bc53498d72f494","bytes":2560,"sha256":"eed8f79abd74fa95a06b3f0f9a6e1acee72319a94313a5e142559619caa10e36"},"source_API":{"git_blob":"aa69f761527947fb3f35cd5e42efd0b14410b302","bytes":189944,"sha256":"1bbb90d111fd46302e4f04cf40b64c81e7d1bb28f11b44a482c5373d4cde9bd2"},"source_peer":{"git_blob":"51200748974a3190a5be61993e9cc49f49016cc0","bytes":10491,"sha256":"4c639c58a212c9f793c07d9c78718a7dea5edf89cedf84844373556a229d899e"},"imports":["P196.OriginalMotifGeometricValue"],"public_types":6,"ordered_source_audits":["P196.OriginalMotifRightPadding.rightPad","P196.OriginalMotifRightPadding.rightPad_word","P196.OriginalMotifRightPadding.rightPadEdge","P196.OriginalMotifRightPadding.centralDefect_rightPad","P196.OriginalMotifRightPadding.rightPad_normalized_defect","P196.OriginalMotifRightPadding.returned_nine_padding_nonunique"],"ordered_type_audits":["P196.OriginalMotifRightPadding.rightPad","P196.OriginalMotifRightPadding.rightPad_word","P196.OriginalMotifRightPadding.rightPadEdge","P196.OriginalMotifRightPadding.centralDefect_rightPad","P196.OriginalMotifRightPadding.rightPad_normalized_defect","P196.OriginalMotifRightPadding.returned_nine_padding_nonunique"],"printed_axioms":[{"declaration":"P196.OriginalMotifRightPadding.rightPad","axioms":[]},{"declaration":"P196.OriginalMotifRightPadding.rightPad_word","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifRightPadding.rightPadEdge","axioms":["propext"]},{"declaration":"P196.OriginalMotifRightPadding.centralDefect_rightPad","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifRightPadding.rightPad_normalized_defect","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifRightPadding.returned_nine_padding_nonunique","axioms":["propext","Quot.sound"]}],"object":{"bytes":258416,"git_blob":"85a8ef112dda5ca1441398471354aa2560ce253c","sha256":"6c5f6e7fef4ebecb41a2f35a91664a83245827c4e6618bb3b9854e497150aa08"},"object_member":{"path":"source_2/OriginalMotifRightPadding.olean","pin":{"git_blob":"85a8ef112dda5ca1441398471354aa2560ce253c","bytes":258416,"sha256":"6c5f6e7fef4ebecb41a2f35a91664a83245827c4e6618bb3b9854e497150aa08"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"92e100e878e1afde927ea79dce31eaf043b1edf6","bytes":17480,"sha256":"092b083a3f431deb521f6349a07cc264ebe5c8a1712d984e5703aca37f0c21a8"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"1fd17be08b2750c6538e91ed9b2803a6402b333f","bytes":3170,"sha256":"a9a9db04d767b298f7869ea897240101f3c9ba3db4eb59ead47a2f23d71a6240"},"started":{"git_blob":"8c2af27c0d5f3f5b85048229b0eabc98b512ef3e","bytes":366,"sha256":"06e6a1dc6e3d2605c0a04bad2d7f263460c0aafd9c40c7dc13273089f8b858d0"},"source_receipt":{"git_blob":"014e036ce25068d0547e8f968a6fd13c52c3029e","bytes":2036,"sha256":"64227ded3b6226c8b59208d1c31e91fbd58eb746365c3c3a358ac54e2514014d"},"qualified_receipt":{"git_blob":"acd74b9c26a004be3f9d28c5e32b978c00cdb5f4","bytes":4913,"sha256":"8d371dd78b39fdbfed800350852a7bec52a9b43edbf5c99a5f0903acf4459cf4"},"source_stdout":{"git_blob":"270e19bcad362c172cdb4efd13ae478e4950cc93","bytes":694,"sha256":"97a158fef6f7e058b7b4defaa461fd249396fa640a6080ca76994261255dbfd7"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"109ac8d2b7e71ba44184b44c5b1068e41d9639a0","bytes":816,"sha256":"12c3844d657938c6073261a5921ec4ce2b61678800c3c751f1c32f87747d0fe2"},"type_receipt":{"git_blob":"68b9cef5b29f78a5dac1544f851a1f05a2ee4a16","bytes":2152,"sha256":"48fe6f1f1bd6efc6cc99a1c414b62704f7d023f1a445c7f8314ae04e61c4f614"},"type_stdout":{"git_blob":"5754c5b2b7eb75a9220233b2709544270be3a2cc","bytes":1589,"sha256":"c968b841286f2728ae83551c50903daaf21c81c1908b591f0c37d7e8ac000d85"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifNormalizedCarry","source":{"git_blob":"f709805e0c5bf779276391cf5b35571d8cdecd94","bytes":9339,"sha256":"844556ad9cdfb608e70957bdf34bad758efc88b94837fde0d71a287ab27675d3"},"driver":{"git_blob":"146ed1c0123dcaf219a97ed05b7be1a202214761","bytes":2552,"sha256":"f45327131b30d6a7d54e45da701a9084dbd116a8039d1ee1d081f1ad79075252"},"source_API":{"git_blob":"1d8423a5cb1f475c2a736128c066511a8bfebd82","bytes":187149,"sha256":"31e633c3797b22dbfc31498e80d8e6283aff7ac7fad8c0bb054041d918cd00b6"},"source_peer":{"git_blob":"b30b6c69683f56323375f3cc85d46a5ce2460da2","bytes":5254,"sha256":"70c6b55e35a7d27b8689931166daacd97be91edb0ef9dea31e2d55d7fc786214"},"imports":["P196.OriginalMotifCycleCarry","P196.OriginalMotifRightPadding"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry","P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace","P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace"],"ordered_type_audits":["P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry","P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace","P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace"],"printed_axioms":[{"declaration":"P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace","axioms":["propext","Quot.sound"]}],"object":{"bytes":240072,"git_blob":"2b14a7e66236cea4878b799242cf69b2a7b774e9","sha256":"0ca695857a7fb8e285f53f0b89969c962aa35c932ead9cde56ab377ff7039fa5"},"object_member":{"path":"source_3/OriginalMotifNormalizedCarry.olean","pin":{"git_blob":"2b14a7e66236cea4878b799242cf69b2a7b774e9","bytes":240072,"sha256":"0ca695857a7fb8e285f53f0b89969c962aa35c932ead9cde56ab377ff7039fa5"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"29bfabb3d947782a07bb0ffee4d715caa4fe8994","bytes":17480,"sha256":"7a8c63202c2a63331f02e4c6ebc58268d59ab04290b56bc816c7a2c0e927c1d8"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"d5b8e09802a29792ac0273b174a95c889ab1628c","bytes":2959,"sha256":"582b09581b4b59753379c9d31eb198d93d317a59f0a14330844348e2f1146726"},"started":{"git_blob":"63775386714b2b88adbb1fc240430c0a77005189","bytes":368,"sha256":"5918c085ae14e7d264060f3e0792b2967dbbe8eed3e3e1eebcfa9fc8c504dd99"},"source_receipt":{"git_blob":"c3fb07e313eee990e626a072324fad5b8d1b542c","bytes":1694,"sha256":"f63491ee5f0160d4b6c5da7e72584efdcde136eed4c062e8b5915292e2efdfee"},"qualified_receipt":{"git_blob":"5511b6428a927946e28af817a028be431ecfbf7e","bytes":4165,"sha256":"2873c7e0504d0255667621330d213a0e84d1be36bb62d825cfefa68162317d41"},"source_stdout":{"git_blob":"78c5595e4353c4b103910911101f0e8a67f1f8e0","bytes":330,"sha256":"9cbfca6804e97ec7a1089543d9acba45945e7e673736f051825dd873101067c3"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"c099db495e860451171b1d0c21e9afe7600034ad","bytes":819,"sha256":"1f49b266cb2151dd6f41d726f10ddd0581933e92c5ffb9cd8ffc8657dd4ee2d4"},"type_receipt":{"git_blob":"63c0641c15f4fa7395403b94e6313b562f6bf04d","bytes":1812,"sha256":"e8d445ea908b732badf6483dc05295bb5e0f371a55d7b9da114abea377a371bf"},"type_stdout":{"git_blob":"74b75acfd87eb834ae559b3256a5d8f077eaeb07","bytes":1932,"sha256":"0ca311348a9d96a4b92c98f918619f78a1c4bd3bc81929f2e04270c0cc14fd0d"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":6,"module":"P196.OriginalMotifScalarAliasChargeOrigin","source":{"git_blob":"74a96a42ab74391cc303f2ab0869788de7a92204","bytes":9372,"sha256":"1e05cb7bea6c8d690c0f3cc389bb5f7bf1f73c8ef385527be11df75afc5cf4ec"},"driver":{"git_blob":"180aa3a35714c7e6bbb294593b064c12fa73f49b","bytes":2329,"sha256":"c78ed5b1b1b1a865d1a6f28577b074b13a23509ff463ddb0607cd81dbe31aa4d"},"source_API":{"git_blob":"d4837a16e8bf1283a80a8d2a51fcc1bfadecd4d4","bytes":175731,"sha256":"7814b200f8946040b0a30e0235022cbaeb3b84fd9d3d259c9fa754ca40cd7dbe"},"source_peer":{"git_blob":"381d19838ee177b445bb0cafe990069755ac60b5","bytes":3773,"sha256":"53bb9d1325787f299c2b824a77d0f9102aaffa1aae942b2b0e8a44e75418414f"},"imports":["P196.OriginalMotifCertificate"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifScalarAliasChargeOrigin.growth_alias_without_two_flat_losses"],"ordered_type_audits":["P196.OriginalMotifScalarAliasChargeOrigin.growth_alias_without_two_flat_losses"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarAliasChargeOrigin.growth_alias_without_two_flat_losses","axioms":["propext","Quot.sound"]}],"object":{"bytes":197168,"git_blob":"6352b9e080cd9632d39d1d376fb703a2c430c3ab","sha256":"8249a435e218694ba2fddd97a355b2190847a57ea1069365b664697a695a509c"},"object_member":{"path":"source_6/OriginalMotifScalarAliasChargeOrigin.olean","pin":{"git_blob":"6352b9e080cd9632d39d1d376fb703a2c430c3ab","bytes":197168,"sha256":"8249a435e218694ba2fddd97a355b2190847a57ea1069365b664697a695a509c"}},"type_object_member":{"path":"source_6_public_types/Audit.olean","pin":{"git_blob":"c018ac1472120a47533379ed1b865e96fac1e83e","bytes":17496,"sha256":"6e733048ce43ccb6f73be70efdbc2c5ca851eeca25e4ebd023efc270bad66679"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"6679570a661e6b0dd35bdf4afd97b31c77fd3d79","bytes":2692,"sha256":"5cea1c3894451008698e5850b008e1973059e8c040ecf1a536e1ff09de9a13a4"},"started":{"git_blob":"720940e302ec88318b66ab298e4652617576d775","bytes":376,"sha256":"737b29558c82d33f7a53ae1907fbb36b36c5e4db3293f0298684a590d76d63f0"},"source_receipt":{"git_blob":"fa2e519f4136189506d463fe75f9ca53d18bc4ba","bytes":1374,"sha256":"cad38cb2a90ff75c786ebaae0651582422a4ba8c64cf1e8bfe8f37786168be7e"},"qualified_receipt":{"git_blob":"24a57fe481e6e0210571e871a5001007b2df34e3","bytes":3476,"sha256":"9a919234d418c50c2dd7da7c24b96cbe8330b092b95bf19211b9eda4776f6466"},"source_stdout":{"git_blob":"f55f0cfac4b485f1bdf468375166034413a7db69","bytes":123,"sha256":"ee9f8857f4ff2d1cb53740ab2b79eca3e40410bfcd34d8efd6e369aac4d55f1a"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"43c15e0c3513266a15053dc3aa818accb93ee79b","bytes":827,"sha256":"b51e41e774f7909018058dda4f0662334defcd0fd20280a5f168fbb6fb8af259"},"type_receipt":{"git_blob":"9f09170b2c5ef8ca0da1665c084c72ddd33b53ae","bytes":1491,"sha256":"57df8835c0306bb40e1bdf521cd8bc3feaf0b744ecfabda21461fb4b078bc758"},"type_stdout":{"git_blob":"f55f0cfac4b485f1bdf468375166034413a7db69","bytes":123,"sha256":"ee9f8857f4ff2d1cb53740ab2b79eca3e40410bfcd34d8efd6e369aac4d55f1a"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":7,"module":"P196.OriginalMotifNineRightCore","source":{"git_blob":"0b5c0822b91ce1d8b35a47242977680d472f82bd","bytes":16471,"sha256":"0db4a90b905df1b74be214c33afecfbfd9bf6af54e7a3528c1ca489bb67aec2e"},"driver":{"git_blob":"384bb80cca6c8e0f6214c190715ffaeb981d5c72","bytes":3589,"sha256":"a748806cd0997dc6110207a44d176caf0145df8aab204134860d35a39871f2f5"},"source_API":{"git_blob":"ebd93936724acaaa6ae580854913ace07b32d470","bytes":208750,"sha256":"154ebe3ae1bab8ab5649ce38c8547acd1453d61466e3c14052f848ea79b5073f"},"source_peer":{"git_blob":"fe7c19d628b7244e570828fd03eb66d2f361ebc4","bytes":3966,"sha256":"44897f15e4d3416f90d0a6532b65b35543719a310d5eb4b41fc04b1805b80fe5"},"imports":["P196.OriginalMotifNineRightDefect"],"public_types":6,"ordered_source_audits":["P196.OriginalMotifNineRightCore.rightNineCount","P196.OriginalMotifNineRightCore.rightNineCore","P196.OriginalMotifNineRightCore.right_nine_core_spec","P196.OriginalMotifNineRightCore.right_nine_core_word","P196.OriginalMotifNineRightCore.nine_edge_right_core","P196.OriginalMotifNineRightCore.returned_nine_right_core"],"ordered_type_audits":["P196.OriginalMotifNineRightCore.rightNineCount","P196.OriginalMotifNineRightCore.rightNineCore","P196.OriginalMotifNineRightCore.right_nine_core_spec","P196.OriginalMotifNineRightCore.right_nine_core_word","P196.OriginalMotifNineRightCore.nine_edge_right_core","P196.OriginalMotifNineRightCore.returned_nine_right_core"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineRightCore.rightNineCount","axioms":[]},{"declaration":"P196.OriginalMotifNineRightCore.rightNineCore","axioms":[]},{"declaration":"P196.OriginalMotifNineRightCore.right_nine_core_spec","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineRightCore.right_nine_core_word","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineRightCore.nine_edge_right_core","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineRightCore.returned_nine_right_core","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":608456,"git_blob":"26b429d6ae88e0af7e65a7d8e4894de1e8a75eb7","sha256":"2191362bf766d7725d7a5d34a4ec19a9ce473433ad8e9eb79a494ad512cb9ebd"},"object_member":{"path":"source_7/OriginalMotifNineRightCore.olean","pin":{"git_blob":"26b429d6ae88e0af7e65a7d8e4894de1e8a75eb7","bytes":608456,"sha256":"2191362bf766d7725d7a5d34a4ec19a9ce473433ad8e9eb79a494ad512cb9ebd"}},"type_object_member":{"path":"source_7_public_types/Audit.olean","pin":{"git_blob":"3557e9504ffacbb1af7fc65626eb823560f407c0","bytes":17568,"sha256":"418c59be32b11d34e694d30b83aa251eeae0ff343de5673a16a02630e7166140"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"cf3e6519d239e9b49816b22b99396cc3b528e433","bytes":3187,"sha256":"227079dffe14e56d80fe4173ea315560bcaec5a87b76eb84e64ee8613f5c8675"},"started":{"git_blob":"fc0c2f088439365e7fa28a4e407bb4bd39f604b6","bytes":367,"sha256":"7377268c7aa342aae310b7f4e22a42815c91dfb1b252ae106e296f26cd2a36c7"},"source_receipt":{"git_blob":"24edc08cb57f7f636697d22a87af4ad047b6c422","bytes":2045,"sha256":"fcd50227e75353c4de24f81f69449686c2e5ee20c359b6709887a074593a8a84"},"qualified_receipt":{"git_blob":"5995aaf69053a010b39f76793c49ec8726c4b696","bytes":4929,"sha256":"776f9e585111b4909f09c26d6b9f4ebe6d8d34bf93bc72f275b7f6419730245c"},"source_stdout":{"git_blob":"62cb07340324beb5e39395faf96b2d4a62c2ff90","bytes":563,"sha256":"722c8ee655099b55a7c9738b588efe285ba1e568a2e099f015bf27e1fc85c485"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"af7aec33d546776bbba9af84007bc19fce30a527","bytes":817,"sha256":"553ad62b2a95ab8bb3bf7e830362cf744e4a639140f06c8359395cfb121f0b89"},"type_receipt":{"git_blob":"311036c25df03a2b25f79d703d5d2adbf043ffab","bytes":2162,"sha256":"1e799ed2896abf1c412d9730e37d5b639b215748c5b681a1293c2c5a8175c441"},"type_stdout":{"git_blob":"090d7bc2b425fa8f7d525d307974ecbf5c9a919b","bytes":2137,"sha256":"edb4f6e659943f20f9997b7c7deca6d929aca2e5228ccfd5205e53a875799d6d"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":8,"module":"P196.OriginalMotifNineGrowthCore","source":{"git_blob":"30d268257dc1c971bae0cd8a1326458c13ee8b71","bytes":8573,"sha256":"da9594df88b7d62fef3ab453ff2034ea6dd36e3ca9949ab2873fc2700eab925a"},"driver":{"git_blob":"8591347a8d25a5cc5b5e3464952189b0606b0dc5","bytes":1641,"sha256":"29501d92bb3de7123af22ae9655e397009b1d56c46e5d585f2e7c5d65b1dbf2b"},"source_API":{"git_blob":"7b028e9dd9f14be12d4444f4c5194bd7fddc446e","bytes":174006,"sha256":"32f2bf99b7d791690c1ff4eb9796580bd674010ca704ba98816e9dbe117313b8"},"source_peer":{"git_blob":"da631c0dc04d2909ba82eee1671ff66ad7e9ddd6","bytes":8543,"sha256":"7789c09dadd7d822fe68b3da1ea41a513e0253d8f507af19911284ba2fc84622"},"imports":["P196.OriginalMotifNineRightDefect"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero","P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero","P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat"],"ordered_type_audits":["P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero","P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero","P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":374976,"git_blob":"f77ee20c5ef8871ac81d0baf046cb3c30f949433","sha256":"78a0445ce2944da4a6f8e7163fb9c16bc23cfb6b2eeb0b3f72e7522bb298c843"},"object_member":{"path":"source_8/OriginalMotifNineGrowthCore.olean","pin":{"git_blob":"f77ee20c5ef8871ac81d0baf046cb3c30f949433","bytes":374976,"sha256":"78a0445ce2944da4a6f8e7163fb9c16bc23cfb6b2eeb0b3f72e7522bb298c843"}},"type_object_member":{"path":"source_8_public_types/Audit.olean","pin":{"git_blob":"272b949ef54a45e372c7cae3b14821e989ce7d12","bytes":17480,"sha256":"40b07c8b65a1cd403e382174454a50ac2150ce7b42ae46cb77b479c08bcd2589"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"2ef5150cdcc27fe34b1f40d54ec38a5ead5cd8a9","bytes":2933,"sha256":"a6ba65015868ec20272ee095f400ca116114ef4e41792c9abf33e1c0fbe5451a"},"started":{"git_blob":"99aa1224ad2e1fef1aa0c3e00ca1fe241f88a3dc","bytes":367,"sha256":"11d4de6b612e8b5da6590ad60c7637935449fd6acad7180af8239edf41a84410"},"source_receipt":{"git_blob":"cb73c717080d392a008532ebe597e79be9470eb8","bytes":1758,"sha256":"e28bf17b7eddaa3b57a1210c962d72685b260069a1936034909bfb7ebf61c88d"},"qualified_receipt":{"git_blob":"5000c8a969b430fce439b104e3dbda3ec7658197","bytes":4299,"sha256":"f6c59634af3f141ed4b819342de2a4c56721baf0fd0b38d58740b9219e41ecd8"},"source_stdout":{"git_blob":"471b994ea50b5ea0321d3a5cf0e361fe93a811b6","bytes":378,"sha256":"420b851e9dd9c7e92eed7ba1c3d0f98010016dd82ca9993bdd575cf8b029e560"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"4e4a3f19fa2f9371c656d4deed213b92a1a60cba","bytes":818,"sha256":"daca926c97b3f695baa3c395a958b11d67aef438e693460cbf76e492eac9b183"},"type_receipt":{"git_blob":"7c017cba9996f76b73ce20e5b32a5ad4ba5a42fe","bytes":1875,"sha256":"b0c68ad2762605cdec53e6de7b1d0b3d1fc065dda19994cdb37893f59ebbfcb0"},"type_stdout":{"git_blob":"be4aa750b994aea9d46929a4a0c6e334cbf6167e","bytes":3042,"sha256":"6334a592e681c058ca58eead6045bd309cfc93d8be190a42b13c35d3be519b4e"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}},{"index":9,"module":"P196.OriginalMotifNineCoreBirth","source":{"git_blob":"8e29c5be0ab2051a632d257efe03223097068720","bytes":8230,"sha256":"590826025e5b01314caf9d8af63cb3c9b7f8ad1f4023729e5ed7c5529a15c839"},"driver":{"git_blob":"67e7523f8a5196861b0917855abf22c3f86f7f6a","bytes":1390,"sha256":"534baed0f67692436221e3b854a0771bf5e6025e2db43c1039181a3145d87994"},"source_API":{"git_blob":"0aac688c168f2b140afd718c0f6cc0beb1d534b5","bytes":191786,"sha256":"75f999b28ffdba3e43d805e2b0eec42fadff0b5e849ae7cbac9a43ebb6847be8"},"source_peer":{"git_blob":"bb63583f955c09f54129b7cca8aea1c7559d0aba","bytes":9260,"sha256":"c60373c00954eb873e35cd9b7ee809bef0f035e2121820d9c1abbbe273d934c6"},"imports":["P196.OriginalMotifNineGrowthCore","P196.OriginalMotifWidthBudget"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineCoreBirth.nine_core_right_birth","P196.OriginalMotifNineCoreBirth.nine_core_phase_return_has_alias"],"ordered_type_audits":["P196.OriginalMotifNineCoreBirth.nine_core_right_birth","P196.OriginalMotifNineCoreBirth.nine_core_phase_return_has_alias"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineCoreBirth.nine_core_right_birth","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineCoreBirth.nine_core_phase_return_has_alias","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":551440,"git_blob":"25a884a78386b089505c1cab3a84466913cdd71a","sha256":"da11bcae6e36b3426f1dcefba2931e4a66d639fd5d3f074d444163e2bcc81d6d"},"object_member":{"path":"source_9/OriginalMotifNineCoreBirth.olean","pin":{"git_blob":"25a884a78386b089505c1cab3a84466913cdd71a","bytes":551440,"sha256":"da11bcae6e36b3426f1dcefba2931e4a66d639fd5d3f074d444163e2bcc81d6d"}},"type_object_member":{"path":"source_9_public_types/Audit.olean","pin":{"git_blob":"bfd595e47e0d20cf749cd833e6d2b54c6f7736cf","bytes":17336,"sha256":"3786a5d0b8711559307c63ca565d8bf13ec61fd61aa08af709916791d92c3842"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"12811aa2d45b8a39c664f67e216571c502a80a49","bytes":2764,"sha256":"71d53cf148f2d3279edc2899303c711c7dc2ffb6af082463af60afd1dac7f23a"},"started":{"git_blob":"bc42a5246ddaed5e400fec6b39eb6d9538d0bdc1","bytes":366,"sha256":"43ead05b73c8d1b78877f116d42e77da48dd9ce64720018814381403e0a472fa"},"source_receipt":{"git_blob":"8e6364a8ffa771a555c072458df7d818613b9ca4","bytes":1535,"sha256":"9bed12452ec467c2f17e02cb94a58aabddff081b449275b969eaf3b35fe13483"},"qualified_receipt":{"git_blob":"f9f69723583e5c59d958d8b8106c7cbb59195781","bytes":3820,"sha256":"fc3a17d846f629cb095d03c740c5ba3964a7f12ef7f1658dc1a58b380ba428e9"},"source_stdout":{"git_blob":"bd3c3712c9f11ad283529aa1e4e78bffcb89fe12","bytes":381,"sha256":"bd0a15edb44e9da0a4b28da8e9328c0369d2e17e17975cf12cceef9a5bbac8d6"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"33a8414edd43ef78acb3826107001dc82f3961dd","bytes":817,"sha256":"4757632cfe58c452837dc62d24598728e532d9f81db9fe653e390c38849f9894"},"type_receipt":{"git_blob":"8da6350bb4cc34f6351a9ce55f537272999c6050","bytes":1652,"sha256":"0ab58e9268c421016dcb5bcac1088cb1db30cfc02f1aaf62ee70c22de5487d58"},"type_stdout":{"git_blob":"39934aa0ce6ad048adb4197837afbc0631d6b18a","bytes":399,"sha256":"11eb8dbe116b86b558c434702d3233c3e985ff1b1c82778ee302651558ab7ee5"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53225833596,"job_id":164827112114,"head":"34e268e998137dcd5017390dc2bcbaf2718d9bb2","stage":"affc4819dedcc91fdc04835ee5a315bbebebdf09","attempt":1,"run_number":1}}]""")
    scope_fields29 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields29} for row in adoption29["source_and_type_admissions"]] == expected_scopes29 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption29["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption29["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption29["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption29["actual_observer_invocations"] == adoption29["complete_results"] ==
            adoption29["original_job_log_requests"] == 1 and
        adoption29["prior_native28_observer_execution"] == adoption28["observer_execution"] and
        adoption29["prior_native28_ratification"] == m["baseline"]["native28_ratification"] and
        adoption29["prior_native28_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fdfccf2a90314687ac42af5ffd28cbe3bc878a3f","bytes":2014,"sha256":"c7afb3cb417c56ebdb20aec6ef297912fca763aab3b14a450b7b296c36e663a2"}}""") and
        adoption29["prior_native28_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"origin":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}}"""),
        "One current observer and exact immediately prior Native28 histories")
    for old_history_key, old_history_value in adoption28.items():
        if old_history_key.startswith("prior_native"):
            require(adoption29[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption29["prior_native24_data_adopter_history"] == adoption28["prior_native24_data_adopter_history"] and
        adoption29["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption29["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption29["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption29["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history29 = adoption29["prior_native25_zero_entry_history"]
    require(zero_history29 == adoption28["prior_native25_zero_entry_history"] and
        zero_history29["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history29["counts"] == zero25["counts"] and
        zero_history29["execution"] == zero25["execution"] and
        zero_history29["source_dispositions"] == zero25["source_dispositions"] and
        zero_history29["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history29["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current29 = json.loads(get_blob(m["baseline"]["current1108"]))
    ids29 = sorted(set(current28["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption29["consumed"]]))
    require(current29["schema"] == "P196_CURRENT_ORIGINAL1108_CONSUMPTION_V1" and
        current29["status"] == "ROOT_ADOPTED_CURRENT_EXACT1108" and
        current29["prior_context"] == m["baseline"]["current1099"] and current29["prior_count"] == 1099 and
        current29["native29_adoption"] == m["baseline"]["native29_adoption"] and
        current29["native29_observation"] == adoption29["observer_result"] and
        current29["native29_inventory"] == adoption29["inventory"] and
        current29["entered_native29"] == adoption29["consumed"] and
        current29["entered_native29_count"] == 9 and
        current29["native29_uninvoked"] == adoption29["uninvoked"] and
        current29["native29_unresolved"] == current29["native29_no_source_entry"] == [] and
        current29["count"] == 1108 and
        current29["excluded_source_ids"] == ids29 and len(set(ids29)) == 1108 and
        all(x["source"]["git_blob"] not in ids29 for x in adoption29["uninvoked"]),
        "Exact sorted current1108 union; uninvoked FlatDebt is not consumed")
    providers30 = json.loads(get_blob(m["baseline"]["actual180"]))
    require(providers30["schema"] == "P196_ACTUAL180_QUALIFIED_PROVIDER_TABLE_V1" and
        providers30["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE29_PARTITION_ADOPTED" and
        providers30["retained_actual173"] == m["baseline"]["actual173"] and
        providers30["adoption"] == m["baseline"]["native29_adoption"] and
        providers30["current1108"] == m["baseline"]["current1108"] and
        providers30["providers"][:173] == providers29["providers"] and
        providers30["providers"][173:] == adoption29["source_and_type_admissions"] and
        len(providers30["providers"]) == 180 and
        providers30["counts"] == json.loads(r"""{"prior_qualified":173,"new_source_and_type_admissions":7,"providers":180,"total_object_bytes":94689880,"new_object_bytes":4182936,"new_public_types":23,"new_ordered_audits":23}""") and
        sum(row["object"]["bytes"] for row in providers30["providers"]) == 94689880 and
        providers30["binary_full_readback"] ==
            {"prior173":providers29["binary_full_readback"],"native29":adoption29["binary_full_readback"]},
        "First173 complete provider rows literal plus seven exact source/type-qualified object rows")
    ratification29 = json.loads(get_blob(m["baseline"]["native29_ratification"]))
    require(ratification29["schema"] == "P196_NATIVE29_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification29["status"] == "ROOT_ADOPTED_EXACT_NATIVE29_SOURCE_AND_IMPORTED_TYPES" and
        ratification29["prior"] == {"providers":m["baseline"]["actual173"],"current":m["baseline"]["current1099"],
            "adoption":m["baseline"]["native28_adoption"],"ratification":m["baseline"]["native28_ratification"]} and
        ratification29["adoption"] == m["baseline"]["native29_adoption"] and
        ratification29["providers"] == m["baseline"]["actual180"] and ratification29["current"] == m["baseline"]["current1108"] and
        ratification29["origin"] == adoption29["origin"] and
        ratification29["source_and_type_admissions"] == adoption29["source_and_type_admissions"] and
        ratification29["counts"] == json.loads(r"""{"prior_qualified":173,"new_source_and_type_admissions":7,"providers":180,"total_object_bytes":94689880,"new_object_bytes":4182936,"new_public_types":23,"new_ordered_audits":23}""") and
        ratification29["partition"] == json.loads(r"""{"consumed":9,"admitted":7,"rejected":2,"uninvoked":1,"unresolved":0,"no_source_entry":0}""") and
        ratification29["execution"] == json.loads(r"""{"actual_observer_invocations":1,"complete_observer_results":1,"original_log_requests":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":2,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification29["current_publication_history"] == adoption29["current_native29_publication_history"] and
        ratification29["prior_native24_data_adopter_history"] == adoption29["prior_native24_data_adopter_history"] and
        ratification29["prior_native25_zero_entry_history"] == zero_history29,
        "Exact actual180 Root ratification with current selector schema and complete scopes")
    publication29 = adoption29["current_native29_publication_history"]
    require(publication29 == json.loads(r"""{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."}""") and
        publication29["publisher_invocations"] == 2 and publication29["actual_native_activations"] == 1 and
        publication29["first_publisher_activation_creations"] == publication29["first_publisher_ref_actions"] == 0,
        "First read-only canonical-path404 then one actual Native29 activation; no compiler replay")
    adopter_receipt29 = json.loads(get_blob(m["baseline"]["native29_adopter_actual_receipt"]))
    observer_receipt29 = json.loads(get_blob(m["baseline"]["native29_observer_actual_receipt"]))
    require(adopter_receipt29 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE29_ACTUAL_DATA_ADOPTER_RECEIPT_V1","status":"ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","source":{"git_blob":"16a9a3e86ea33d4585b63f05395128d1ef6b0906","bytes":81676,"sha256":"c2b07c142e1fdfb6adfcaa0a6d89672b37341445b130d6058d6a2fe3c61198f6"},"bindings":{"git_blob":"27869c39501d58b2c214dff5e53b05afdd01e1e3","bytes":22327,"sha256":"fcfe9696844e3641f46a5853525c66c9a99945dbbbe4214ad25d8012b21bb466"},"source_peer":{"git_blob":"7f414f6111280bcac8ee1650b3ba6f4e85f9bb91","bytes":3489,"sha256":"2c27fad90cbde2dc119bf4427a8768ff8c23d70369c9e58501fe1afcb3cb5ee3"},"input":{"git_blob":"a5f162363fd3f99ce20c95b7e59da3540c1b3e22","bytes":1952816,"sha256":"78f0eb7d10577155a2b6a7c63604bd16bffdaf7df5beff757cc63a06fcfb9efa"},"result":{"git_blob":"950907ff7cd3376963d1cdcf177988f48f48174d","bytes":2287116,"sha256":"d0096bccce31203a90d8f00cdee32b9cce304e560f09d2d7ddddeed5f212a70c"},"documents":{"adoption":{"git_blob":"e5fb1b1d7f6da1840294872fd4c2e282f1a18422","bytes":127527,"sha256":"17b6cfa949e4369bccc4d2ae14653b9b4d30c1ac11365c92617073d6852d436a"},"current":{"git_blob":"1be44e616e3a9ee8853d804e4f13640dc7077934","bytes":58084,"sha256":"602fe2b3a7c065cbf31ad3b41b6fb8ac314e7c059b80aef46aca82eacae34c4f"},"providers":{"git_blob":"2e58dba1bc3b74d9ddde67bec1aef78e6a5037aa","bytes":838598,"sha256":"7125a1243756b4c56875386290a9d6c144671384fc8707f60175293fa0dc2488"}},"counts":{"prior_providers":173,"admitted":7,"providers":180,"entered":9,"rejected":2,"uninvoked":1,"unresolved":0,"no_source_entry":0,"exclusions":1108,"new_public_types":23,"new_ordered_audits":23},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_native_activations":1,"publisher_invocations":2,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0,"qualification":"Whole source/type current candidates derived once; Root validates immutable outputs before ratifying exact admissions."}""") and
        observer_receipt29 == json.loads(r"""{"schema":"P196_NATIVE29_ROOT_ACTUAL_OBSERVER_RECEIPT_V1","status":"ONE_ORIGINAL_AWAITED_OBSERVATION_COMPLETED","source":{"git_blob":"4fe32b9adfd90074cf7c8dc9dbd92f243b5c57e3","bytes":29366,"sha256":"2c5cef6c8b9019c666ab0e794c98bd47709809ecf605dae5738b1e43f9aca66e"},"plan":{"git_blob":"612fab00eb0253aca602e3f30211d0d69921a081","bytes":327894,"sha256":"79c98cfd4832dab45805db61907f768fc669d04141710852faf7e10f6d532a7c"},"source_peer":{"git_blob":"5a2e81d548dce377e7d00ed8fdb05eb4b90ab843","bytes":3861,"sha256":"3981d7c8739ede2b9fd0bdf718a37911e711cade849b3fcc9dcbefe3c7fa4792"},"input":{"git_blob":"07ced241d5d4d7a58b859825e3c0aadf32822091","bytes":57476,"sha256":"c9eac8986fcd21416a7ede50db5d558e9d089b95406363612dd3d67e150d74a0"},"complete_results":{"git_blob":"5316b252a97532eee1668e6b2cd598277a43459e","bytes":169673,"sha256":"25501ceb7ff70880603a2d253ea1e219bb1e26cb0778ed6b3a87716587af20d9"},"custody":{"git_blob":"99c7e2875e7345d68244d83b78ffb8f0f40cc9c0","bytes":3484,"sha256":"77240a3e022a9fdc8f889bebbe3001e100dacc199ffda4251e8da930370c7079"},"whole_member_readback":{"git_blob":"9201b28656d3a3aae686da8077a887e574bf80e1","bytes":34365,"sha256":"4be2db88284402d0f6497df86cd4625ff4d9a2c472c27597cdd1f789f9c207af"},"physical_checkpoint":"988615b7d7fcdda21245ec1abaa6e9bb0760a992","physical_readback":{"git_blob":"5919ccb1695eeeb3f018a6d38c730d9f9f7c19ac","bytes":24949,"sha256":"198e50af066b0be1eaf536fd9bd935f857c24a0a67b2b401eada0a9dbcd88286"},"actual_observer_invocations":1,"actual_observer_completions":1,"original_job_log_requests":1,"actual_native_activations":1,"publisher_invocations":2,"actual_adopter_invocations":0,"qualification":"Observer candidates only; exact current admission still required."}""") and
        ratification29["adopter_actual_receipt"] == m["baseline"]["native29_adopter_actual_receipt"] and
        ratification29["observer_actual_receipt"] == m["baseline"]["native29_observer_actual_receipt"] and
        ratification29["adopter_source"] == adopter_receipt29["source"] and
        ratification29["adopter_peer"] == adopter_receipt29["source_peer"] and
        adopter_receipt29["documents"] == {"adoption":m["baseline"]["native29_adoption"],
            "current":m["baseline"]["current1108"],"providers":m["baseline"]["actual180"]} and
        observer_receipt29["source"] == adoption29["observer"] and
        observer_receipt29["plan"] == adoption29["observer_plan"] and
        observer_receipt29["source_peer"] == adoption29["observer_peer"] and
        observer_receipt29["input"] == adoption29["observer_input"] and
        observer_receipt29["complete_results"] == adoption29["observer_result"] and
        observer_receipt29["whole_member_readback"] == adoption29["binary_full_readback"] and
        observer_receipt29["custody"] == adoption29["custody"] and
        observer_receipt29["physical_readback"] == m["baseline"]["native29_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one data-adopter receipt; original actual field names preserved")
    member_readback29 = json.loads(get_blob(m["baseline"]["native29_member_readback"]))
    custody29 = json.loads(get_blob(m["baseline"]["native29_custody"]))
    require(member_readback29["schema"] == "P196_NATIVE29_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback29["status"] == "ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback29["file_count"] == len(member_readback29["members"]) == 121 and
        member_readback29["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback29["members"]) == 4975209 and
        member_readback29["utf8_members"] == 107 and member_readback29["binary_members"] == 14 and
        len({x["path"] for x in member_readback29["members"]}) == 121 and
        len({x["pin"]["git_blob"] for x in member_readback29["members"]}) == 105 and
        all(x["matched"] is True for x in member_readback29["members"]) and
        member_readback29["physical_checkpoint"] == adoption29["physical_checkpoint"]["commit"] and
        member_readback29["physical_readback"] == m["baseline"]["native29_raw_evidence_checkpoint_readback"] and
        custody29["whole_member_readback"] == m["baseline"]["native29_member_readback"] and
        custody29["physical_checkpoint"] == member_readback29["physical_checkpoint"] and
        custody29["physical_readback"] == member_readback29["physical_readback"] and
        custody29["complete_current_member_access"] is True and
        custody29["documents"]["inventory"] == adoption29["inventory"] and
        custody29["original_job_log_requests"] == 1 and
        adoption29["custody"] == m["baseline"]["native29_custody"],
        "All121 original members fully matched with exact commit-string custody selectors")
    authority_readback29 = json.loads(get_blob(m["baseline"]["native29_adoption_checkpoint_readback"]))
    require(authority_readback29["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback29["status"] == "ALL_PATHS_MATCH" and
        authority_readback29["commit"] == m["baseline"]["native29_adoption_checkpoint"] and
        authority_readback29["mismatches"] == 0 and
        authority_readback29["paths"] == len(authority_readback29["checks"]) and
        all(x["matched"] is True for x in authority_readback29["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback29["checks"])
            for name in ("actual180","current1108","native29_adoption","native29_ratification","native29_adopter_actual_receipt")),
        "Whole physical CP738 publication of the exact adopted authority")
    adoption30 = json.loads(get_blob(m["baseline"]["native30_adoption"]))
    require(adoption30["schema"] == "P196_FINITE196_NATIVE30_ROOT_ADOPTION_V1" and
        adoption30["status"] == "VERIFIED_COMPLETE_NATIVE30_PARTITION" and
        adoption30["origin"] == json.loads(r"""{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}""") and
        adoption30["prior_actual180"] == m["baseline"]["actual180"] and
        adoption30["prior_adoption"] == m["baseline"]["native29_adoption"] and
        adoption30["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption30["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption30["findings"] == [] and adoption30["complete_batch"] is True and
        adoption30["comparisons"] == 1087 and
        len(adoption30["source_and_type_admissions"]) == 5 and
        len(adoption30["consumed"]) == 6 and len(adoption30["rejected_sources"]) == 1 and
        len(adoption30["uninvoked"]) == 0 and
        adoption30["unresolved_sources"] == adoption30["no_source_entry"] == [] and
        adoption30["original_provider_count"] == 180 and
        adoption30["provider_count_after_admission"] == 185 and
        adoption30["prior_provider_scopes_unchanged"] is True and
        adoption30["provider_recompilations"] == 0 and
        adoption30["new_original_object_bytes"] == 3649016 and
        adoption30["binary_full_readback"] == m["baseline"]["native30_member_readback"],
        "Exact actual Native30 five-admission six-consumed mixed partition")
    require(adoption30["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineLongCapProbe","source":{"git_blob":"c9e0fc4ebdbdf7fc4151ad824d373e84aa0622b5","bytes":17679,"sha256":"d59858f1f9a4e695fe9465c7529773db01b35a3afb104a73cbd980127632e73b"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifScalarGrowthDebt","source":{"git_blob":"dad09b674cc4c9ebd9b60251b871879f899015b6","bytes":18455,"sha256":"6e158651c4bb6980fe89b154ed9ee0c4554706659f7feabbaeb40008f32fa205"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarFlatDebt","source":{"git_blob":"ce0747f45823585b762f66f67fe0fa60e849d3e5","bytes":18101,"sha256":"02e9d530df14415701dfb2b07f49a0672a3056cefea032f8fb87e3563ce6380e"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineCanonicalAlias","source":{"git_blob":"d0ff1b610fded5c099c84026e7e4308395bed775","bytes":6301,"sha256":"ad8537de9189eafdd31d60707bd9b83d78a701c4eb4265b35d1eb78a5682a1aa"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifNineFlatPreimage","source":{"git_blob":"22a61e6246bb12d80434616df19055771565dbe8","bytes":8097,"sha256":"3e753978ee47781e8c3278028dc33f730aef86a20cb38f1769c2fede1c8bb7a8"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":5,"module":"P196.OriginalMotifSixTwelveRightAlias","source":{"git_blob":"adc8de67a078a124321c3095df77c30deb9b2f35","bytes":23960,"sha256":"c91e53ae6a4099236442529642f00478f713e57f49923e53d7463c513e0b2630"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]""") and
        adoption30["consumed"] == [row for row in adoption30["source_dispositions"] if row["consumed"] is True] and
        adoption30["rejected_sources"] == [adoption30["source_dispositions"][5]] and
        adoption30["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption30["rejected_sources"]) and
        [row["index"] for row in adoption30["source_and_type_admissions"]] == [0,1,2,3,4],
        "Five exact admissions; rejected RightAlias consumed; no uninvoked source")
    expected_scopes30 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineLongCapProbe","source":{"git_blob":"c9e0fc4ebdbdf7fc4151ad824d373e84aa0622b5","bytes":17679,"sha256":"d59858f1f9a4e695fe9465c7529773db01b35a3afb104a73cbd980127632e73b"},"driver":{"git_blob":"ee48da4f8770e227d35b91a5493eacda3fb33ba7","bytes":3649,"sha256":"8d0228fb56ebadd4df13ba11aa218cf2366b7bdab1aff6a4ac974a41391c7a9e"},"source_API":{"git_blob":"2d5f85c61d52425fd47ce9a02d228b4d1465d73c","bytes":281886,"sha256":"fa9cd07bb8c72912590a30514eac1150e1fad3126cc76f849e2d0c2b94a930c9"},"source_peer":{"git_blob":"448c54a051a8f45939b7db2b0b75bc68301ce705","bytes":6449,"sha256":"cacfe0150b9a863f28dbd8a122b0ba8bc50e14caada527f6a49aa1dbbaba0027"},"imports":["P196.OriginalMotifCarryCoefficient"],"public_types":4,"ordered_source_audits":["P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges","P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe","P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor","P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded"],"ordered_type_audits":["P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges","P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe","P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor","P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded","axioms":["propext","Quot.sound"]}],"object":{"bytes":543712,"git_blob":"15ec5821b2fdc9e58ae801c6cb104b0639d4aa75","sha256":"5b9bcdcc1bb18aefa85a113c499be17eef918f9973823a70066ca71fa4c8bf89"},"object_member":{"path":"source_0/OriginalMotifNineLongCapProbe.olean","pin":{"git_blob":"15ec5821b2fdc9e58ae801c6cb104b0639d4aa75","bytes":543712,"sha256":"5b9bcdcc1bb18aefa85a113c499be17eef918f9973823a70066ca71fa4c8bf89"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"08003f300257b06bb4503323ad8f7665f2814d50","bytes":17336,"sha256":"577d23edf257ebfe8dd1579d010208352b48f4c03fe5a76032dac3aaa85b719d"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"2c1a668b1282dab7579c35f46e09641d2381bb00","bytes":3123,"sha256":"b9dff665cfd83e309e880763c3f3ae47c059360e0b29a4ebab712ca58d99fd6f"},"started":{"git_blob":"92093b12d9aa6d3b2f9fe0d1ebbb4c7bda802253","bytes":370,"sha256":"d3555bf20c0f7c2999c02a62afd716711050d8b68cfc8a4b6e906156cf0500ba"},"source_receipt":{"git_blob":"d679c3a3ef88fd805bdac9e795fb695b8ec28cd8","bytes":1884,"sha256":"17601d9884996f4b542bfa91a60ed6ad1c5d33b4e1444b35e142257cea45b8ee"},"qualified_receipt":{"git_blob":"db376b7816af7ed752e10159e56f37d692aba331","bytes":4573,"sha256":"c4d2c67376245ed689abb43b67e0378f8e518aab274c7853d0d1f60e6b0b9396"},"source_stdout":{"git_blob":"a2d8aa34544d436b43bb7947d0791d583781558a","bytes":626,"sha256":"81d106fa5989a8e67024d829c23e7b149ce16a7470d9ccea153cd9f0707336f7"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"d343631cf4bff762f751f1cbf8c46a9301917d3d","bytes":820,"sha256":"3f2e4371cb9e91edcd06554dc8295d92bda26763c8abd19f6054523c36ff507a"},"type_receipt":{"git_blob":"5a700431bc12b2320f54d092ecb845a50e6fae71","bytes":2000,"sha256":"29dcb99d8b93250f2f4c2a1e4e5f425d80e581eea846ecacefc6dda7cf1c8e78"},"type_stdout":{"git_blob":"df7830de9a6cde948475c5a4574f3f4320e3d64b","bytes":458,"sha256":"a52cda81ce2516ca49e41bba4c4f626703c82d0b09a5f827663e36d9f02a109b"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}},{"index":1,"module":"P196.OriginalMotifScalarGrowthDebt","source":{"git_blob":"dad09b674cc4c9ebd9b60251b871879f899015b6","bytes":18455,"sha256":"6e158651c4bb6980fe89b154ed9ee0c4554706659f7feabbaeb40008f32fa205"},"driver":{"git_blob":"b8cd18904a7a6fb05f9c3c027f9e34820776f282","bytes":1598,"sha256":"1a03788b62eb1bfc309f5035198ddb2eb6a8961cb37325b1a23f92a29a3825ab"},"source_API":{"git_blob":"6cae59b3f1f58ba68669003670bb0d00e5995ee9","bytes":187149,"sha256":"0242c1f346371fbcdc7508e3e2259729bc45bd878141408c50cc973eb706986a"},"source_peer":{"git_blob":"359645502f31034501f096371d755e356e67c301","bytes":5071,"sha256":"f64d2f1daf4434357dc3e7b05971f9c74f4eae8774e97060f668ddb182aba913"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifCycleBudget"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt","P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt"],"ordered_type_audits":["P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt","P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1251576,"git_blob":"5673c39d27e1c11e80cb7c36d5b834db46279f0f","sha256":"2c9adce769b04dd943167b1bb22b68773ad61b68039d65334ad22da47bacbcbd"},"object_member":{"path":"source_1/OriginalMotifScalarGrowthDebt.olean","pin":{"git_blob":"5673c39d27e1c11e80cb7c36d5b834db46279f0f","bytes":1251576,"sha256":"2c9adce769b04dd943167b1bb22b68773ad61b68039d65334ad22da47bacbcbd"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"ba82a84065f97b839b0ff78678951942120ea6fe","bytes":17336,"sha256":"a026215bd1e1ef2c866577bac410bc9fff04ba2f06e7e3416e8b968bb833af21"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"c2fa4ba4e3415e50fc0055d2a710abfe5da3fa22","bytes":2793,"sha256":"664667dd2ce42c7b837d1c037d2953572fa406aa1e6a3715e0fa31d6eb93b980"},"started":{"git_blob":"54a5e6b81169c5f8a7b86d19570b647d7a1dc80a","bytes":370,"sha256":"cd977fb487483ddfdb9c92b4b7580eba773d3fb1147ee47208bdac4ab9f756fc"},"source_receipt":{"git_blob":"1018376a6800ef5f3e9a519be216898e11274950","bytes":1574,"sha256":"c461dfc7e1d895d311e17c6a8e0b5c753f774c7ddbbc75064e84e063e3a46276"},"qualified_receipt":{"git_blob":"868225d910ea9f8fb6ab8b4536ba91bb915cd27e","bytes":3905,"sha256":"be63489c81b9c00c195bdfdc20ab521a31448f6333188b35686603262e082446"},"source_stdout":{"git_blob":"84116b9d43919561576ada5247ec7ab1cd1d10cf","bytes":387,"sha256":"e95e401cad33beb10d63fc1c6ba4d40e9fc9962f55b544b2af2f5a74c3dffae7"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"c0f0ae659a2efa45349aa2c28169f1d1f6b621e9","bytes":820,"sha256":"4bbcc75211a9624e4bcacd88523c0b5ef9d610029b4dd19d62b87e961989555d"},"type_receipt":{"git_blob":"547ccb9f43f91d659ea66005144c35069286eba3","bytes":1690,"sha256":"53ae1b20b7527fc711c4c525dba4ada27eb71ce48b4aa32c993175869bbbaf2c"},"type_stdout":{"git_blob":"536b72d45fabfc31b9b697e473ea6a2c119c4417","bytes":1491,"sha256":"d08d58fc559ee2c93606d7d5217d845aef370acfb24e1a2bab2991febf99a32f"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifScalarFlatDebt","source":{"git_blob":"ce0747f45823585b762f66f67fe0fa60e849d3e5","bytes":18101,"sha256":"02e9d530df14415701dfb2b07f49a0672a3056cefea032f8fb87e3563ce6380e"},"driver":{"git_blob":"333d720626e8fc828be6f989a9e4fadca28ecd21","bytes":2349,"sha256":"850471371e7fa3897b1b5a3e5559b03446452b23978d45c3f081fa2339672513"},"source_API":{"git_blob":"63ad3571a48eb544887107ff154b95ff113af047","bytes":194102,"sha256":"c41e7b8ab7fda8de7e1fe19879eb56b78ddb0dbe8dd6e7e7b31c7eaf3d3ea38b"},"source_peer":{"git_blob":"de28b7ca484e9421131bc6cd9fe90e52d914ca07","bytes":5406,"sha256":"2230b29e5a7ae2acbd7a5cec5de08ce643550552cac27fa9b247bf87853135a1"},"imports":["P196.OriginalMotifScalarGrowthDebt"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss","P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss","P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt"],"ordered_type_audits":["P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss","P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss","P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1129432,"git_blob":"413090a4979350a1cd8af6191488c141a31ddf4d","sha256":"43ca940868a0b2f5b96889f2095451fc2b20987b1175a6b5f7099d2169fcfeee"},"object_member":{"path":"source_2/OriginalMotifScalarFlatDebt.olean","pin":{"git_blob":"413090a4979350a1cd8af6191488c141a31ddf4d","bytes":1129432,"sha256":"43ca940868a0b2f5b96889f2095451fc2b20987b1175a6b5f7099d2169fcfeee"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"78a8d60b94e397096a99715c71cae924de64f971","bytes":17480,"sha256":"187f582e8f8572e5316b813ba9843e5a40ec5bf9a97e139b3713c24ef50792c3"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"a44912fadc1968ff663e7abc935e3774e8b5eb36","bytes":2869,"sha256":"53e8346d905780986d632dcaaaf9f07be5d413d2851994dd87fb43a49067d4e6"},"started":{"git_blob":"72fa080f869ca1998d43873232f72382d0704fdd","bytes":368,"sha256":"5911cbbe384209fd216a532cff706bb63b86c548afa360e7a51cbfc16c67b1ce"},"source_receipt":{"git_blob":"7600c9afc95b551c00fa62172dbbe2e7ac110b7c","bytes":1754,"sha256":"d55ba37ce2cfdae08e80a60a7a1a5d0210febe64d5c0dab7d607e0e9381844e4"},"qualified_receipt":{"git_blob":"fae4b3fc066747386e7b989906073efb93c987a2","bytes":4296,"sha256":"ddd42706963e2ba58bb4a9785d96208767e45d8db38665d1231941bf6c116960"},"source_stdout":{"git_blob":"6b4ed66c85821d8f6c636b47bad14a3202a33f4c","bytes":766,"sha256":"93d60f6d162fccbcc9c55f6c2449a48fa79a3d65e3126548b40d1b51487b1f88"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"16988839c67d9172d6237341c583774f274d7df4","bytes":818,"sha256":"e107c1acfbc31c080166435d9bd361a31ed86ec1e76ab4817adb540ffd57ffa8"},"type_receipt":{"git_blob":"00055f02b50ae3b33d6dde5c897d03af23462a6e","bytes":1871,"sha256":"88ae08fd31089e227f810c9e8d72f2fad35e1469e506337c2d16dd86fe9d0e19"},"type_stdout":{"git_blob":"3beeee499613e30d8a0e2e8aebb990d7a2d9214c","bytes":1945,"sha256":"2fe3966dd9d921a98b853367e9cb7baf7bc5d737cf8a17631feaf6c035faa731"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifNineCanonicalAlias","source":{"git_blob":"d0ff1b610fded5c099c84026e7e4308395bed775","bytes":6301,"sha256":"ad8537de9189eafdd31d60707bd9b83d78a701c4eb4265b35d1eb78a5682a1aa"},"driver":{"git_blob":"d2e17d20a02be0075e38ef4899533843ff0eb378","bytes":1732,"sha256":"5fa1f23df3a134841b7d1c96bd245a75730c7ae00c712d181a1c12d115218aee"},"source_API":{"git_blob":"4dac40cd4c4a8bac9da85a27cb64b08cbe4e9b1f","bytes":155730,"sha256":"0bc0a7c69df2738e5fae2fe7250198f0c92df617faa0084f31163de8e2512049"},"source_peer":{"git_blob":"1b958fbe50dbe1e90e1407971e180e26e6f8586b","bytes":4237,"sha256":"47045fe51e80d1a11181b49175310fce0e7a856750fb22cb7d45df67e13fa156"},"imports":["P196.OriginalMotifNineRightCore","P196.OriginalMotifNineCoreBirth"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineCanonicalAlias.returned_nine_core_alias_of_positive_gain","P196.OriginalMotifNineCanonicalAlias.nine_phase_return_has_core_alias"],"ordered_type_audits":["P196.OriginalMotifNineCanonicalAlias.returned_nine_core_alias_of_positive_gain","P196.OriginalMotifNineCanonicalAlias.nine_phase_return_has_core_alias"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineCanonicalAlias.returned_nine_core_alias_of_positive_gain","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineCanonicalAlias.nine_phase_return_has_core_alias","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":258856,"git_blob":"05d302eb2bf08da68612647469347a33a0bfcea1","sha256":"936f62786f264f87ffb86eb822d2394920361241fe1b1672ee7cb4b9a56f6f45"},"object_member":{"path":"source_3/OriginalMotifNineCanonicalAlias.olean","pin":{"git_blob":"05d302eb2bf08da68612647469347a33a0bfcea1","bytes":258856,"sha256":"936f62786f264f87ffb86eb822d2394920361241fe1b1672ee7cb4b9a56f6f45"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"4313f3b81b4d777d61f2f44e8617194f6f14bfef","bytes":17336,"sha256":"95da0157b277470f9580d990b9da57a168aa30cbc0ff0dc8cac43052d42755f4"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"b5091dff7054d80cb11586f1c8da3daf06c56ccd","bytes":2860,"sha256":"1fc4bf5673aab90b902bca644d6e216e52a071ae5e095096484ee103666a8b68"},"started":{"git_blob":"df70f2b34cefefe33ed04728d2184bd4bb6542f0","bytes":371,"sha256":"935f8bcbdc38efd731cf278eb7074b49543e6c3e3bc9022a09349dc6cde4510b"},"source_receipt":{"git_blob":"0b91b1c9eef513bddc79937d2b3945242289cd02","bytes":1599,"sha256":"77b601789bbf155b6d04e3bad3af845631108900e8be371d982f0c380db40726"},"qualified_receipt":{"git_blob":"c047d13957be651a77dd5dabaeddab0c623f7d05","bytes":3957,"sha256":"d4469a97e12e00d8e40721e87cb71db9b72b56ee594221e83df97abd605491aa"},"source_stdout":{"git_blob":"70f8da08a6ff3990817edf775a6f648bfea1093d","bytes":436,"sha256":"9b20322cba03e63fa9bd19dd7a5ab1fabe7080c188e0c4df943baeae93bdcf2c"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"50b9ab833cdcec526bf783560ed83cf266064a7b","bytes":822,"sha256":"d0a77e33cbb77f52b91b0ac19b1f733ae8ee9d6ec0b8fbe21b2512f990429f5a"},"type_receipt":{"git_blob":"abf81b9b20e3a822ec8355fb4ac950024ccd5d36","bytes":1716,"sha256":"4a3657ab80cf50a0030f2dd5166d6603344f04a1274e759d94dcd1c640a8cd2d"},"type_stdout":{"git_blob":"81748e19487569a53099d818e4fcb717416d5719","bytes":1915,"sha256":"474b4f3bee2e34957b1487473e3e6b481c6ecad8217269a15df3c7dd2763e100"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}},{"index":4,"module":"P196.OriginalMotifNineFlatPreimage","source":{"git_blob":"22a61e6246bb12d80434616df19055771565dbe8","bytes":8097,"sha256":"3e753978ee47781e8c3278028dc33f730aef86a20cb38f1769c2fede1c8bb7a8"},"driver":{"git_blob":"fc71258cbef6b7e77529d8d6abb54a25feed8f97","bytes":1268,"sha256":"ffc49ed16b24a17a2f5c1ba5868c11323197a4cecb9825fe4a069fa8bdd5f254"},"source_API":{"git_blob":"c04fc3c714694f63a95003c064b7c914845d71a9","bytes":143856,"sha256":"ce726916701898834f78db4e0169b34df1692617e76037c2c520708d9408db26"},"source_peer":{"git_blob":"ced579c7d49c0ae7b596f20ba47bf935b48d45a7","bytes":8171,"sha256":"3463c6f49b7f7fbc8fdaf7c609fb7974d8d0ac8dbc87c0530293dc3509d08595"},"imports":["P196.OriginalMotifNineRightDefect"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineFlatPreimage.flat_nine_preimage","P196.OriginalMotifNineFlatPreimage.nine_flat_gain_preimage"],"ordered_type_audits":["P196.OriginalMotifNineFlatPreimage.flat_nine_preimage","P196.OriginalMotifNineFlatPreimage.nine_flat_gain_preimage"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineFlatPreimage.flat_nine_preimage","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineFlatPreimage.nine_flat_gain_preimage","axioms":["propext","Quot.sound"]}],"object":{"bytes":465440,"git_blob":"039d8375652c65a2a130a9d61105047cd365c81c","sha256":"dcd53f209d263094cd2239c71a043be93fec19fe823c978a5ab36ad95313b199"},"object_member":{"path":"source_4/OriginalMotifNineFlatPreimage.olean","pin":{"git_blob":"039d8375652c65a2a130a9d61105047cd365c81c","bytes":465440,"sha256":"dcd53f209d263094cd2239c71a043be93fec19fe823c978a5ab36ad95313b199"}},"type_object_member":{"path":"source_4_public_types/Audit.olean","pin":{"git_blob":"2399ad97525f44b3f3994931ced2856dae7f55ba","bytes":17336,"sha256":"5dba7c98424432a861cb642bf4a2b1e78d4846a857e81ee82b5dc5fd213b73f8"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"f1271dd1c964b78902ffc977c446dd7b2ae59571","bytes":2735,"sha256":"082cbc010c1678279e6d0022e8699b7d7e11a77aef54441b4ce4cdd773c9ba10"},"started":{"git_blob":"2e7b5d2ac4f676ca693208ca116d5fec40d684ff","bytes":369,"sha256":"0be6cc09f3c150d6d2731d461b839441b63296210d9f2ba755e82a7f15e492d3"},"source_receipt":{"git_blob":"da17b0c98c8a171288096c370775a0898880bf7d","bytes":1505,"sha256":"74b8855d7586c86e9f6a0198a9a014df59afb76c290fd4f21395eeb5a1293c08"},"qualified_receipt":{"git_blob":"5ead12cdb1533e42829f4ce0ebf767261916d502","bytes":3758,"sha256":"ddcc12af2397de8cdda87db0b5c0911d6701c145ad5fb8a90e4ec4bbcd358375"},"source_stdout":{"git_blob":"278f6fa4c82c7021f806bb8f2ef7524fff68aba2","bytes":199,"sha256":"f246698796de4907ecb9358f00916380744b56d86792766b98007a7256b6f2fb"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"e9c4b83f2899638dcd421e4e7b9b23e31c17d19d","bytes":820,"sha256":"a02e7b1c106f6540b123915ad95cb3693922a62279c07d53f20c089d84bef264"},"type_receipt":{"git_blob":"63cf2b6e4890707ec3a70d499fd2824c1bd9d1a8","bytes":1621,"sha256":"e78cf268a8e136f3b839bbc10a20fa2173ca77204616fbbd3b861f6ae26025fd"},"type_stdout":{"git_blob":"278f6fa4c82c7021f806bb8f2ef7524fff68aba2","bytes":199,"sha256":"f246698796de4907ecb9358f00916380744b56d86792766b98007a7256b6f2fb"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}}]""")
    scope_fields30 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields30} for row in adoption30["source_and_type_admissions"]] == expected_scopes30 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption30["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption30["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption30["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption30["actual_observer_invocations"] == adoption30["complete_results"] ==
            adoption30["original_job_log_requests"] == 1 and
        adoption30["prior_native29_observer_execution"] == adoption29["observer_execution"] and
        adoption30["prior_native29_ratification"] == m["baseline"]["native29_ratification"] and
        adoption30["prior_native29_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"0fcb517056abbef54111d338b5840cbe8d6f40f6","bytes":2398,"sha256":"3abd61f6c67f774a33753ac906d924bfb0247eeb4946b92895d820a94b2ffef1"}}""") and
        adoption30["prior_native29_publication_history"] == json.loads(r"""{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."}"""),
        "One current observer and exact immediately prior Native29 histories")
    for old_history_key, old_history_value in adoption29.items():
        if old_history_key.startswith("prior_native"):
            require(adoption30[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption30["prior_native24_data_adopter_history"] == adoption29["prior_native24_data_adopter_history"] and
        adoption30["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption30["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption30["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption30["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history30 = adoption30["prior_native25_zero_entry_history"]
    require(zero_history30 == adoption29["prior_native25_zero_entry_history"] and
        zero_history30["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history30["counts"] == zero25["counts"] and
        zero_history30["execution"] == zero25["execution"] and
        zero_history30["source_dispositions"] == zero25["source_dispositions"] and
        zero_history30["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history30["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current30 = json.loads(get_blob(m["baseline"]["current1114"]))
    ids30 = sorted(set(current29["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption30["consumed"]]))
    require(current30["schema"] == "P196_CURRENT_ORIGINAL1114_CONSUMPTION_V1" and
        current30["status"] == "ROOT_ADOPTED_CURRENT_EXACT1114" and
        current30["prior_context"] == m["baseline"]["current1108"] and current30["prior_count"] == 1108 and
        current30["native30_adoption"] == m["baseline"]["native30_adoption"] and
        current30["native30_observation"] == adoption30["observer_result"] and
        current30["native30_inventory"] == adoption30["inventory"] and
        current30["entered_native30"] == adoption30["consumed"] and
        current30["entered_native30_count"] == 6 and
        current30["native30_uninvoked"] == adoption30["uninvoked"] and
        current30["native30_unresolved"] == current30["native30_no_source_entry"] == [] and
        current30["count"] == 1114 and
        current30["excluded_source_ids"] == ids30 and len(set(ids30)) == 1114 and
        all(x["source"]["git_blob"] not in ids30 for x in adoption30["uninvoked"]),
        "Exact sorted current1114 union from six actual source markers")
    providers31 = json.loads(get_blob(m["baseline"]["actual185"]))
    require(providers31["schema"] == "P196_ACTUAL185_QUALIFIED_PROVIDER_TABLE_V1" and
        providers31["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE30_PARTITION_ADOPTED" and
        providers31["retained_actual180"] == m["baseline"]["actual180"] and
        providers31["adoption"] == m["baseline"]["native30_adoption"] and
        providers31["current1114"] == m["baseline"]["current1114"] and
        providers31["providers"][:180] == providers30["providers"] and
        providers31["providers"][180:] == adoption30["source_and_type_admissions"] and
        len(providers31["providers"]) == 185 and
        providers31["counts"] == json.loads(r"""{"prior_qualified":180,"new_source_and_type_admissions":5,"providers":185,"total_object_bytes":98338896,"new_object_bytes":3649016,"new_public_types":13,"new_ordered_audits":13}""") and
        sum(row["object"]["bytes"] for row in providers31["providers"]) == 98338896 and
        providers31["binary_full_readback"] ==
            {"prior180":providers30["binary_full_readback"],"native30":adoption30["binary_full_readback"]},
        "First180 complete provider rows literal plus five exact source/type-qualified object rows")
    ratification30 = json.loads(get_blob(m["baseline"]["native30_ratification"]))
    require(ratification30["schema"] == "P196_NATIVE30_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification30["status"] == "ROOT_ADOPTED_EXACT_NATIVE30_SOURCE_AND_IMPORTED_TYPES" and
        ratification30["prior"] == {"providers":m["baseline"]["actual180"],"current":m["baseline"]["current1108"],
            "adoption":m["baseline"]["native29_adoption"],"ratification":m["baseline"]["native29_ratification"]} and
        ratification30["adoption"] == m["baseline"]["native30_adoption"] and
        ratification30["providers"] == m["baseline"]["actual185"] and ratification30["current"] == m["baseline"]["current1114"] and
        ratification30["origin"] == adoption30["origin"] and
        ratification30["source_and_type_admissions"] == adoption30["source_and_type_admissions"] and
        ratification30["counts"] == json.loads(r"""{"prior_qualified":180,"new_source_and_type_admissions":5,"providers":185,"total_object_bytes":98338896,"new_object_bytes":3649016,"new_public_types":13,"new_ordered_audits":13}""") and
        ratification30["partition"] == json.loads(r"""{"consumed":6,"admitted":5,"rejected":1,"uninvoked":0,"unresolved":0,"no_source_entry":0,"complete":true}""") and
        ratification30["execution"] == json.loads(r"""{"actual_observer_invocations":1,"complete_observer_results":1,"original_log_requests":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":2,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification30["current_publication_history"] == adoption30["current_native30_publication_history"] and
        ratification30["prior_native24_data_adopter_history"] == adoption30["prior_native24_data_adopter_history"] and
        ratification30["prior_native25_zero_entry_history"] == zero_history30,
        "Exact actual185 Root ratification with current selector schema and complete scopes")
    publication30 = adoption30["current_native30_publication_history"]
    require(publication30 == json.loads(r"""{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."}""") and
        publication30["publisher_invocations"] == 2 and publication30["actual_native_activations"] == 1 and
        publication30["first_publisher_activation_creations"] == publication30["first_publisher_ref_actions"] == 0,
        "First read-only controller fetch failure then one actual Native30 activation; no compiler replay")
    adopter_receipt30 = json.loads(get_blob(m["baseline"]["native30_adopter_actual_receipt"]))
    observer_receipt30 = json.loads(get_blob(m["baseline"]["native30_observer_actual_receipt"]))
    require(adopter_receipt30 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE30_ACTUAL_DATA_ADOPTER_RECEIPT_V1","status":"ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","source":{"git_blob":"5a103e2e3ec3a11d82da707a5767a2eabeda58b3","bytes":95347,"sha256":"079e20859f0e762791a8118390f30f4da2e09ab37936055ce18d8868884e36e3"},"bindings":{"git_blob":"9f86fe9ed31f01bc68e956ca3ac10566206aec9a","bytes":27099,"sha256":"8343898a923f8720b600fb34b4efd652e3dd80522c2c435d49d27ec95a6b91d5"},"source_peer":{"git_blob":"7468a76dba63fc39e0f21641e976f0d81412f474","bytes":5080,"sha256":"0b94f5703611e47757b7db8648fea82bd7b0747d395cf54362febab8681e3b33"},"input":{"git_blob":"153334244346e5c673a3b5fe0d25174a9dcee133","bytes":2147547,"sha256":"7521ddf6b9415b7b6a9280822d1727b04156e3f45c06f356d4e4352fd2fdfbd5"},"result":{"git_blob":"93c0c9fe0208e51ceda726cd44fc55b28afeba3d","bytes":2276139,"sha256":"75f02c242f03b6848af0b2d1416604bc106e7831a3deb5c354e0786034e8bdcd"},"documents":{"adoption":{"git_blob":"82b5da4b5fa5f90b296a81417ec2744785229e2b","bytes":95914,"sha256":"73559de41b9a37749b88b247bb0eba4805d993f2248083d0c3a905579ab6cd88"},"current":{"git_blob":"2ba1208e8ce07ce707e49e59e9ebd2fb64cfc8a4","bytes":56941,"sha256":"7e2187d85fa820ade499de9c760b96f43f36432710189345be9bfbe1d998e8ff"},"providers":{"git_blob":"1a5c9038ddd5f963872d918195be0a4525c19a23","bytes":866718,"sha256":"d02cd8f3f9ddb8bbd2150622bb7517377a143b79c25127dda347a1388deee342"}},"counts":{"prior_providers":180,"admitted":5,"providers":185,"entered":6,"rejected":1,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1114,"new_public_types":13,"new_ordered_audits":13},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_native_activations":1,"publisher_invocations":2,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0,"qualification":"Five exact original source/type admissions; every prior full provider row retained literally; one rejected current source remains consumed and unadmitted."}""") and
        observer_receipt30 == json.loads(r"""{"schema":"P196_NATIVE30_ROOT_ACTUAL_OBSERVER_RECEIPT_V1","status":"ONE_ORIGINAL_AWAITED_OBSERVATION_COMPLETED","source":{"git_blob":"2aebde6061a963ecf6a3dea4161a913ba5a328d5","bytes":29366,"sha256":"65086085d65f724bf9b9cdd993a42a479874872c1d24317e7c5a15479b3f1549"},"plan":{"git_blob":"cd61f5664662645223f2c093e80b284e9b909ba8","bytes":330568,"sha256":"6e6b1239b2c9f48d17998ff5449a0274016eaa9ed78d0f4a7c21f067ec14c485"},"source_peer":{"git_blob":"300fd7fd2a25971c5ce855bbbf59f4e3c7fbdefe","bytes":4412,"sha256":"0bcb3158a46396af78a300ef2625d65df34eea9f7010d57a7f0b73e501bad824"},"input":{"git_blob":"c5e15aa02537dd1c979028c6c011a8674e383102","bytes":49752,"sha256":"1ab6ca6561474012558595802586d3a7d6c4f1321ce3298d3cb6ee161e618aba"},"complete_results":{"git_blob":"0669d168d522e4add102e21bb0a7cd04f56386be","bytes":120096,"sha256":"cef72a0a91c627419bff0f1da3361eb209e1fe7fc7871df5b3e56330495202de"},"custody":{"git_blob":"cf0d4f97371ace56fa06e167bbd29082607ddadb","bytes":3483,"sha256":"4b4efeee70b0173b1b0e68821baaaabacf8221b4023458f71cf7edd0e8d3c997"},"whole_member_readback":{"git_blob":"e8cacc6cd16d0e26c93dfa8e53274850c84fc575","bytes":27065,"sha256":"1889905ca2a1931ef4a9e0d0ee1dfc6d5bcbc6541519447a655045585604d30f"},"physical_checkpoint":"a4601d186e83da23698f48b536330fb866c9458b","physical_readback":{"git_blob":"f265fe59922e94eeca71b4fb1939a8125f963395","bytes":33378,"sha256":"baae5309c447a091fab01fb0b43d0c35f3cba3ab4fd74565266b1406bcc62ab3"},"actual_observer_invocations":1,"actual_observer_completions":1,"original_job_log_requests":1,"actual_native_activations":1,"publisher_invocations":2,"actual_adopter_invocations":0,"qualification":"Current source/type candidates only; exact current admission remains required."}""") and
        ratification30["adopter_actual_receipt"] == m["baseline"]["native30_adopter_actual_receipt"] and
        ratification30["observer_actual_receipt"] == m["baseline"]["native30_observer_actual_receipt"] and
        ratification30["adopter_source"] == adopter_receipt30["source"] and
        ratification30["adopter_peer"] == adopter_receipt30["source_peer"] and
        adopter_receipt30["documents"] == {"adoption":m["baseline"]["native30_adoption"],
            "current":m["baseline"]["current1114"],"providers":m["baseline"]["actual185"]} and
        observer_receipt30["source"] == adoption30["observer"] and
        observer_receipt30["plan"] == adoption30["observer_plan"] and
        observer_receipt30["source_peer"] == adoption30["observer_peer"] and
        observer_receipt30["input"] == adoption30["observer_input"] and
        observer_receipt30["complete_results"] == adoption30["observer_result"] and
        observer_receipt30["whole_member_readback"] == adoption30["binary_full_readback"] and
        observer_receipt30["custody"] == adoption30["custody"] and
        observer_receipt30["physical_readback"] == m["baseline"]["native30_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one data-adopter receipt; original actual field names preserved")
    member_readback30 = json.loads(get_blob(m["baseline"]["native30_member_readback"]))
    custody30 = json.loads(get_blob(m["baseline"]["native30_custody"]))
    require(member_readback30["schema"] == "P196_NATIVE30_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback30["status"] == "ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback30["file_count"] == len(member_readback30["members"]) == 85 and
        member_readback30["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback30["members"]) == 4302889 and
        member_readback30["utf8_members"] == 75 and member_readback30["binary_members"] == 10 and
        len({x["path"] for x in member_readback30["members"]}) == 85 and
        len({x["pin"]["git_blob"] for x in member_readback30["members"]}) == 74 and
        all(x["matched"] is True for x in member_readback30["members"]) and
        member_readback30["physical_checkpoint"] == adoption30["physical_checkpoint"]["commit"] and
        member_readback30["physical_readback"] == m["baseline"]["native30_raw_evidence_checkpoint_readback"] and
        custody30["whole_member_readback"] == m["baseline"]["native30_member_readback"] and
        custody30["physical_checkpoint"] == member_readback30["physical_checkpoint"] and
        custody30["physical_readback"] == member_readback30["physical_readback"] and
        custody30["complete_current_member_access"] is True and
        custody30["documents"]["inventory"] == adoption30["inventory"] and
        custody30["original_job_log_requests"] == 1 and
        adoption30["custody"] == m["baseline"]["native30_custody"],
        "All85 original members fully matched with exact commit-string custody selectors")
    authority_readback30 = json.loads(get_blob(m["baseline"]["native30_adoption_checkpoint_readback"]))
    require(authority_readback30["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback30["status"] == "ALL_PATHS_MATCH" and
        authority_readback30["commit"] == m["baseline"]["native30_adoption_checkpoint"] and
        authority_readback30["mismatches"] == 0 and
        authority_readback30["paths"] == len(authority_readback30["checks"]) and
        all(x["matched"] is True for x in authority_readback30["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback30["checks"])
            for name in ("actual185","current1114","native30_adoption","native30_ratification","native30_adopter_actual_receipt")),
        "Whole physical CP742 publication of the exact adopted authority")
    adoption31 = json.loads(get_blob(m["baseline"]["native31_adoption"]))
    require(adoption31["schema"] == "P196_FINITE196_NATIVE31_ROOT_ADOPTION_V1" and
        adoption31["status"] == "VERIFIED_COMPLETE_NATIVE31_PARTITION" and
        adoption31["origin"] == json.loads(r"""{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}""") and
        adoption31["prior_actual185"] == m["baseline"]["actual185"] and
        adoption31["prior_adoption"] == m["baseline"]["native30_adoption"] and
        adoption31["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption31["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption31["findings"] == [] and adoption31["complete_batch"] is True and
        adoption31["comparisons"] == 915 and
        len(adoption31["source_and_type_admissions"]) == 4 and
        len(adoption31["consumed"]) == 5 and len(adoption31["rejected_sources"]) == 1 and
        len(adoption31["uninvoked"]) == 0 and
        adoption31["unresolved_sources"] == adoption31["no_source_entry"] == [] and
        adoption31["original_provider_count"] == 185 and
        adoption31["provider_count_after_admission"] == 189 and
        adoption31["prior_provider_scopes_unchanged"] is True and
        adoption31["provider_recompilations"] == 0 and
        adoption31["new_original_object_bytes"] == 3870288 and
        adoption31["binary_full_readback"] == m["baseline"]["native31_member_readback"],
        "Exact actual Native31 four-admission five-consumed mixed partition")
    require(adoption31["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifStrictRightResource","source":{"git_blob":"345fdeef89022b9b9f6c8141174dc69e4f588a4e","bytes":7445,"sha256":"c5705dfdd277fe228d9cdf09fd607ee2a4d06f1ca4e1c0484eb9a2eef735b8b4"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifScalarRightBirthSign","source":{"git_blob":"6e1f251099c0c0995ebcdd019a7e41d1843c4a54","bytes":25396,"sha256":"477f606a7cf26493ac4fc71d62460d0d8f6c38ea9ff3015b11f70e4a78f58fb5"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarReturnedBirthSign","source":{"git_blob":"2f8059b806e531fd521caecadbe0d97be82f38eb","bytes":6021,"sha256":"943be280f3641e3d3de763fd7b5f0ccaa125c9dab0b22065d791617a01468997"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifSixTwelveRightAlias","source":{"git_blob":"a989be679ffc483ba4bd92392122899477fbfe81","bytes":24078,"sha256":"b8bd11ca4e9f73ba4dd3880a1fbbd750a3cc38c8d69be757dda39b967004a84c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"f8b116e673f545dfb015113d7d948df23632b17c","bytes":32310,"sha256":"e7a5643447055cae4793416ef43b3561f1d28abe12d5cf5c0beec7970e4a5660"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]""") and
        adoption31["consumed"] == [row for row in adoption31["source_dispositions"] if row["consumed"] is True] and
        adoption31["rejected_sources"] == [adoption31["source_dispositions"][4]] and
        adoption31["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption31["rejected_sources"]) and
        [row["index"] for row in adoption31["source_and_type_admissions"]] == [0,1,2,3],
        "Four exact admissions; rejected Contraction consumed; no uninvoked source")
    expected_scopes31 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifStrictRightResource","source":{"git_blob":"345fdeef89022b9b9f6c8141174dc69e4f588a4e","bytes":7445,"sha256":"c5705dfdd277fe228d9cdf09fd607ee2a4d06f1ca4e1c0484eb9a2eef735b8b4"},"driver":{"git_blob":"250055ec45ba3c1aa4d3301d0204e08a98b9a37a","bytes":801,"sha256":"b96ec53547e3d022b55d07bff2c4af054c55f155f66b596fdecd9e9b733dffe6"},"source_API":{"git_blob":"8cf46dd7a6b440eddd0a893611c369357e802d0d","bytes":172770,"sha256":"b834ef1b8e20b8ca9a9b13caa6453432c6166cd392971c7c8f69668d261943a1"},"source_peer":{"git_blob":"300e0617db5af6b843f1574286d0ebb4eca82d76","bytes":9686,"sha256":"0e61376fe96f3715e3fd730a06f396acb4bb7032206d2db084ead11f5d5b01c0"},"imports":["P196.OriginalMotifWidthBudget"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifStrictRightResource.returned_right_resource_increases"],"ordered_type_audits":["P196.OriginalMotifStrictRightResource.returned_right_resource_increases"],"printed_axioms":[{"declaration":"P196.OriginalMotifStrictRightResource.returned_right_resource_increases","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":307760,"git_blob":"152e03e1c440ade87b215e3fc536866a4d8f252c","sha256":"924fd8d8f8dd6e4658b6d473d2d9bbac4bc55128a1fa705e08cb6f0a532d9085"},"object_member":{"path":"source_0/OriginalMotifStrictRightResource.olean","pin":{"git_blob":"152e03e1c440ade87b215e3fc536866a4d8f252c","bytes":307760,"sha256":"924fd8d8f8dd6e4658b6d473d2d9bbac4bc55128a1fa705e08cb6f0a532d9085"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"05f79fdd4393d7821f97bc9f74c7f9f0d97acc26","bytes":17344,"sha256":"449968429b662ce5f298a8a96890c04767cef68319cc1e95315b904e073b7a51"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"d927c35602016a44fed21b08cda0d463ab18ed23","bytes":2649,"sha256":"ed318f744aaa8f5968c88329e7fad52f71f84f2e1eb80b7c863d62905277a62f"},"started":{"git_blob":"4a69fbd8c39307f768450c03b65d6c0827b03af5","bytes":372,"sha256":"f6a9677beb10041d1ca5580b246706cfbd579a82c6fa5d31df9a8d0b21ba0df2"},"source_receipt":{"git_blob":"0d38c26ed9ce7aeae5a8494c33527c6f8040f78c","bytes":1392,"sha256":"7ab3644cced463bff9e4a274b71593863511d34fc63a5efe27430660f4a7a256"},"qualified_receipt":{"git_blob":"b823dbd25be679f8d10af3794ec4b298e8fa6793","bytes":3509,"sha256":"a1ffda83f4a6fb52844d8333164a68142e88ed3e7a17cfc3b274141082051947"},"source_stdout":{"git_blob":"76ba9eb85cd5d9814d87ec19ea7367ecbccbf10b","bytes":276,"sha256":"8ae0b9db1a999093b360d228439a9b9e3756ef51139fbf11ed129db8d4a1e3eb"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"20221eaf4d1414eaa654953c46567fdaac59e71a","bytes":822,"sha256":"d98fda1495f565035669a34bfefec1364ce1a384695489808687db272e13391e"},"type_receipt":{"git_blob":"a4557ce13d1d1be37658c255c550af676709c4c7","bytes":1506,"sha256":"2eb82bed2c64e5c5c325c9187f1c0fa9ac74b13af12afe3f2e9b9f639a2910ec"},"type_stdout":{"git_blob":"7f52dedcd06615a3cc0e1ddcedae7fccdb925071","bytes":869,"sha256":"8ee58736238956493c269e35aa6adad1f2a144245b7255e8eed8c42a18f5ca7a"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}},{"index":1,"module":"P196.OriginalMotifScalarRightBirthSign","source":{"git_blob":"6e1f251099c0c0995ebcdd019a7e41d1843c4a54","bytes":25396,"sha256":"477f606a7cf26493ac4fc71d62460d0d8f6c38ea9ff3015b11f70e4a78f58fb5"},"driver":{"git_blob":"cf8c701a6e87f45f021c3a0473e10c7175e936ca","bytes":1057,"sha256":"ed09c2f189da1c4ed090f7257d3c9d03bb2bb68b0cb60724d9c0df591b966a69"},"source_API":{"git_blob":"732fbdda00dc94f9ec99d28af44893286f082af8","bytes":171804,"sha256":"578d6a69a8ab751186bc61e4d3dae59208e507ddde3e3e7ee69a4cce955b0414"},"source_peer":{"git_blob":"f0b74ac85464870ade887abaee7ca580d26f6bd0","bytes":10080,"sha256":"cfa12a7f8c9e1978a2102d4e4b952b593c504d01646be25c626d02ee417a8608"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifZeroDefectCommutation","P196.OriginalMotifRightPadding"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifScalarRightBirthSign.productive_scalar_right_sign"],"ordered_type_audits":["P196.OriginalMotifScalarRightBirthSign.productive_scalar_right_sign"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarRightBirthSign.productive_scalar_right_sign","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1645824,"git_blob":"3760022c4061c438b4b48d128cec7f4ebd9b6053","sha256":"16e5eae0f2edd0b44e6e8f6b02020373187189bce62c955ce8db28081f275467"},"object_member":{"path":"source_1/OriginalMotifScalarRightBirthSign.olean","pin":{"git_blob":"3760022c4061c438b4b48d128cec7f4ebd9b6053","bytes":1645824,"sha256":"16e5eae0f2edd0b44e6e8f6b02020373187189bce62c955ce8db28081f275467"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"dc75aff318993d64d702ae0cbabb5c230a4c8e95","bytes":17344,"sha256":"be422e59f4a674b5545ac273466bf67bf569f5f44cb1bc6bc088765720b652de"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"201f296893b353419a5118e9c55ecb3f27091a98","bytes":2740,"sha256":"2b8f28d2177f8d0bfc1506bf36ba891d1361e91391aee70e8f59ca00b0889032"},"started":{"git_blob":"32be8f8d80cc610dfc42c89a0a543d704a6c5fd1","bytes":374,"sha256":"bb3b8961bfc0b558b3f0c2b2ecad2936760eb947a424d243c049498c026b82a6"},"source_receipt":{"git_blob":"352079971173c41ebcc6a916ef56333bbeeaa06e","bytes":1390,"sha256":"ad91c3921edb83c7b6aaa250b8c8f6d3e5785a1b6a49668e8d45f675bdfb8ae7"},"qualified_receipt":{"git_blob":"9d5fa3cbb995577ad8d96b8b0c774e1a48cc2750","bytes":3509,"sha256":"164a46aad976068b5c48eba342d88f9bc02cd147d568d756db248fc8e864bc7c"},"source_stdout":{"git_blob":"4e1d1686503c4d2030f469549ff5b2ae17442af0","bytes":131,"sha256":"b948c2ae99cde4bff9036711078bb9c5df9f95d1297f4cf194a68667f9112a03"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"4fc9472e219c772b25eb6f1b38decc0091f628dd","bytes":824,"sha256":"f9ddfd725909a62db3980152fdbabe39c18100006599aa1793003fbf7d76aa88"},"type_receipt":{"git_blob":"4538fd5fe3911d385abff0547e480e6b588dbc85","bytes":1506,"sha256":"e162896e514ad984ebb4bf823e342196eafab2967fa964b8c829f5172b3405f7"},"type_stdout":{"git_blob":"ed2c3cad9975faff2fad9f8205408b967114d324","bytes":1055,"sha256":"92bed7a5d09387b7bcc9a6a7111546cbc518cc62daf9fa6f434f6c1711d609d0"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifScalarReturnedBirthSign","source":{"git_blob":"2f8059b806e531fd521caecadbe0d97be82f38eb","bytes":6021,"sha256":"943be280f3641e3d3de763fd7b5f0ccaa125c9dab0b22065d791617a01468997"},"driver":{"git_blob":"cba0a5f4a23a4da65fdf0d3711f100394e39e190","bytes":1172,"sha256":"7ba6c09817dbe456a41a95617631ab6d36edf79664a9e097233e8052e69d33b7"},"source_API":{"git_blob":"6935c297421ec5c418b7ce09fa7459d364dc884f","bytes":71821,"sha256":"38f3bb07b715c802b97cccd11d959dbea8916b0214c0a0a05968c9e0db5f457c"},"source_peer":{"git_blob":"1c9f75c6c308a79a5055eaa8076042de9e84ebde","bytes":12231,"sha256":"beddcf385945afd951e15383eec089ff7f3ec56332ce476051a92eb0e64d03c2"},"imports":["P196.OriginalMotifStrictRightResource","P196.OriginalMotifScalarRightBirthSign","P196.OriginalMotifZeroDefectTransport"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifScalarReturnedBirthSign.returned_scalar_productive_birth_sign"],"ordered_type_audits":["P196.OriginalMotifScalarReturnedBirthSign.returned_scalar_productive_birth_sign"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarReturnedBirthSign.returned_scalar_productive_birth_sign","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":251480,"git_blob":"9edc01b42d9d4d40eb4ce7fefde9f9756cd61173","sha256":"70ea34fda69b2ab00522f81cbe8cbd11e92a0a759a6ebeb82a324243a3016a4a"},"object_member":{"path":"source_2/OriginalMotifScalarReturnedBirthSign.olean","pin":{"git_blob":"9edc01b42d9d4d40eb4ce7fefde9f9756cd61173","bytes":251480,"sha256":"70ea34fda69b2ab00522f81cbe8cbd11e92a0a759a6ebeb82a324243a3016a4a"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"e86afa678a5824176d3b4ed1f28bdd595f3b77a1","bytes":17344,"sha256":"b3e17c0420d4473f39f704797a8773fb3f329747710cdce41eb51cb876c1b473"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"9f49ded93be68ab13b38153d30f1ab212112cef3","bytes":2797,"sha256":"5afa9525c8d32c04cefd18eca24f8731cb0212dd7e65fbea10dadad980894f07"},"started":{"git_blob":"5d1b92b4c4c54b5586b9f3a36b3cc64d2684ad4c","bytes":376,"sha256":"f545f1e09abfe2417ba046e25ef55050f88465ba64bc27126806419e71f7c4e7"},"source_receipt":{"git_blob":"476e6347a13f09191b392756388ad8ae9b8c5487","bytes":1404,"sha256":"0022ccffad0e9078821755e1a293e9150660ee5dc8faeb156ac0b04a59aca14d"},"qualified_receipt":{"git_blob":"eec00a642611ed3b5bb0fbda14b30a5858c6a88c","bytes":3539,"sha256":"ccc6f3e1699972a805f51aa0612f6e6b7af53b7b0a1a6ac4c49345fa113cd7b9"},"source_stdout":{"git_blob":"6b713fbe7193834c6aefabac5e2b369bc3e63e0c","bytes":287,"sha256":"e3edd9d441d4f78d9e4f45e5571068ca62706abc69bdcd0783f318d02a720a47"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"b5096e430717d75479a614d2184536395fcfc49d","bytes":827,"sha256":"138bcec1ac1519b84f2bc6e4cd5147739ed296a6e008ab57fd41cf378560d0ed"},"type_receipt":{"git_blob":"8fee79cd24f8925bda491b869a1c2b9ec5e4d09e","bytes":1520,"sha256":"47a96f5b9a2ed04e456b8c8fd52ac40d3d78b23b65d3818bd79d4a6fd4ec3132"},"type_stdout":{"git_blob":"514b81c02ec4421ab15f6b4600d8c030646648a9","bytes":893,"sha256":"d3bf06e4243b2b82fc29432cd2fd19f6c32f4cb74989e781008a18c9596bce9f"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifSixTwelveRightAlias","source":{"git_blob":"a989be679ffc483ba4bd92392122899477fbfe81","bytes":24078,"sha256":"b8bd11ca4e9f73ba4dd3880a1fbbd750a3cc38c8d69be757dda39b967004a84c"},"driver":{"git_blob":"abb5d88a897f4a4668dd9ca0a618b63a9ca0b653","bytes":805,"sha256":"1a79c12526561a41c6629b573b22049f6c7e98635da91d55e854a150f7d0c4f3"},"source_API":{"git_blob":"8cbca4f2f8bad3f4791200a348ff620af6a13ac7","bytes":316515,"sha256":"28afb1feb5e0d376ec6f7e63bec5bfdbd7bc0b07bc98995bfce746d99154c113"},"source_peer":{"git_blob":"3833c6f5dea4772bc738eba196c1993a8db88154","bytes":8447,"sha256":"ff9be27b170f3c4053355685c50365f07eb460634615aa4d55c01b1cfcc7dcaa"},"imports":["P196.OriginalMotifCarryBudget","P196.OriginalMotifZeroDefectTransport","P196.OriginalMotifWidthBudget"],"public_types":1,"ordered_source_audits":["P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias"],"ordered_type_audits":["P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias"],"printed_axioms":[{"declaration":"P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1665224,"git_blob":"229ed477e6fa040e50293c7acffc3d8f37ea07e7","sha256":"6e1eaa69ddd547b1109cd66f356df87e4e753cb66feb3bf72c2b61d582fa88ef"},"object_member":{"path":"source_3/OriginalMotifSixTwelveRightAlias.olean","pin":{"git_blob":"229ed477e6fa040e50293c7acffc3d8f37ea07e7","bytes":1665224,"sha256":"6e1eaa69ddd547b1109cd66f356df87e4e753cb66feb3bf72c2b61d582fa88ef"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"4d91c3281a8b0b86ca32a6c7271e5211ee74ce44","bytes":17496,"sha256":"ad4c3badb1406707598c7ab1776761dd25ec54956937cc5664a3da411c388fb7"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"5dc47537978a486fec800248db766894e9c88449","bytes":2740,"sha256":"495c4b8228a83f12096703c5d0abfe5928d50ec04978874a0d13cd9d21603b09"},"started":{"git_blob":"d569acf3b901587c9fa727ac59a2f44de344bbd7","bytes":373,"sha256":"25b7920eafa752f95564cdd84a54e9917885a078cb42bd3cc852924f66bb6a22"},"source_receipt":{"git_blob":"37668d7d6978b163f7a60f5222b62615a829fc75","bytes":1395,"sha256":"08c49a774bdb34d1c9a1e32efcf0297e2fd5b0cece89473d46db9d23bd47cf6d"},"qualified_receipt":{"git_blob":"c4fed6e78989a9518da17fe618814a10986a6b83","bytes":3516,"sha256":"e6d3db978e5253b292cc51fbbfc57e32ce32f478c62ac8731d107411ad731e72"},"source_stdout":{"git_blob":"22615581cdcc2588b799d5a7ff33562b79823fd5","bytes":278,"sha256":"b3386b2a77516539de3cd98651e96a93a6f431df772128fac123e5eacd0076a8"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"77587351ba4f090355c20f9a7117629ba23338cf","bytes":822,"sha256":"f9ab0874143db5628b6c14dcaa47a85f5c5c4b67a5f5cf84b2f37ca54c093a4e"},"type_receipt":{"git_blob":"29b1ad2b8c6ef147ba21039a68d2bae19daf4cd0","bytes":1509,"sha256":"55a4a90884d0c200a6d98256ce604b3d5e6efde653d48504037765d124f779bb"},"type_stdout":{"git_blob":"7a793904e10ba67fe97ed630a65a0f29a92a10e2","bytes":870,"sha256":"0b081d0be7a80992c798aae73103fce6af06a8caf5fe2a9e94ba2bd193b2351d"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}}]""")
    scope_fields31 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields31} for row in adoption31["source_and_type_admissions"]] == expected_scopes31 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption31["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption31["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption31["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption31["actual_observer_invocations"] == adoption31["complete_results"] ==
            adoption31["original_job_log_requests"] == 1 and
        adoption31["prior_native30_observer_execution"] == adoption30["observer_execution"] and
        adoption31["prior_native30_ratification"] == m["baseline"]["native30_ratification"] and
        adoption31["prior_native30_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"d428dec337ec71c69ee86b56a640599db619af81","bytes":2433,"sha256":"ed25deeaba8d1b4d0953f23562c72ab369e4c1314a52f850cc9e117e5b4373c4"}}""") and
        adoption31["prior_native30_publication_history"] == json.loads(r"""{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."}"""),
        "One current observer and exact immediately prior Native30 histories")
    for old_history_key, old_history_value in adoption30.items():
        if old_history_key.startswith("prior_native"):
            require(adoption31[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption31["prior_native24_data_adopter_history"] == adoption30["prior_native24_data_adopter_history"] and
        adoption31["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption31["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption31["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption31["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history31 = adoption31["prior_native25_zero_entry_history"]
    require(zero_history31 == adoption30["prior_native25_zero_entry_history"] and
        zero_history31["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history31["counts"] == zero25["counts"] and
        zero_history31["execution"] == zero25["execution"] and
        zero_history31["source_dispositions"] == zero25["source_dispositions"] and
        zero_history31["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history31["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current31 = json.loads(get_blob(m["baseline"]["current1119"]))
    ids31 = sorted(set(current30["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption31["consumed"]]))
    require(current31["schema"] == "P196_CURRENT_ORIGINAL1119_CONSUMPTION_V1" and
        current31["status"] == "ROOT_ADOPTED_CURRENT_EXACT1119" and
        current31["prior_context"] == m["baseline"]["current1114"] and current31["prior_count"] == 1114 and
        current31["native31_adoption"] == m["baseline"]["native31_adoption"] and
        current31["native31_observation"] == adoption31["observer_result"] and
        current31["native31_inventory"] == adoption31["inventory"] and
        current31["entered_native31"] == adoption31["consumed"] and
        current31["entered_native31_count"] == 5 and
        current31["native31_uninvoked"] == adoption31["uninvoked"] and
        current31["native31_unresolved"] == current31["native31_no_source_entry"] == [] and
        current31["count"] == 1119 and
        current31["excluded_source_ids"] == ids31 and len(set(ids31)) == 1119 and
        all(x["source"]["git_blob"] not in ids31 for x in adoption31["uninvoked"]),
        "Exact sorted current1119 union from five actual source markers")
    providers32 = json.loads(get_blob(m["baseline"]["actual189"]))
    require(providers32["schema"] == "P196_ACTUAL189_QUALIFIED_PROVIDER_TABLE_V1" and
        providers32["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE31_PARTITION_ADOPTED" and
        providers32["retained_actual185"] == m["baseline"]["actual185"] and
        providers32["adoption"] == m["baseline"]["native31_adoption"] and
        providers32["current1119"] == m["baseline"]["current1119"] and
        providers32["providers"][:185] == providers31["providers"] and
        providers32["providers"][185:] == adoption31["source_and_type_admissions"] and
        len(providers32["providers"]) == 189 and
        providers32["counts"] == json.loads(r"""{"prior_qualified":185,"new_source_and_type_admissions":4,"providers":189,"total_object_bytes":102209184,"new_object_bytes":3870288,"new_public_types":5,"new_ordered_audits":4}""") and
        sum(row["object"]["bytes"] for row in providers32["providers"]) == 102209184 and
        providers32["binary_full_readback"] ==
            {"prior185":providers31["binary_full_readback"],"native31":adoption31["binary_full_readback"]},
        "First185 complete provider rows literal plus four exact source/type-qualified object rows")
    ratification31 = json.loads(get_blob(m["baseline"]["native31_ratification"]))
    require(ratification31["schema"] == "P196_NATIVE31_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification31["status"] == "ROOT_ADOPTED_EXACT_NATIVE31_SOURCE_AND_IMPORTED_TYPES" and
        ratification31["prior"] == {"providers":m["baseline"]["actual185"],"current":m["baseline"]["current1114"],
            "adoption":m["baseline"]["native30_adoption"],"ratification":m["baseline"]["native30_ratification"]} and
        ratification31["adoption"] == m["baseline"]["native31_adoption"] and
        ratification31["providers"] == m["baseline"]["actual189"] and ratification31["current"] == m["baseline"]["current1119"] and
        ratification31["origin"] == adoption31["origin"] and
        ratification31["source_and_type_admissions"] == adoption31["source_and_type_admissions"] and
        ratification31["counts"] == json.loads(r"""{"prior_qualified":185,"new_source_and_type_admissions":4,"providers":189,"total_object_bytes":102209184,"new_object_bytes":3870288,"new_public_types":5,"new_ordered_audits":4}""") and
        ratification31["partition"] == json.loads(r"""{"consumed":5,"admitted":4,"rejected":1,"uninvoked":0,"unresolved":0,"no_source_entry":0,"complete":true}""") and
        ratification31["execution"] == json.loads(r"""{"actual_observer_invocations":1,"complete_observer_results":1,"original_log_requests":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification31["current_publication_history"] == adoption31["current_native31_publication_history"] and
        ratification31["prior_native24_data_adopter_history"] == adoption31["prior_native24_data_adopter_history"] and
        ratification31["prior_native25_zero_entry_history"] == zero_history31,
        "Exact actual189 Root ratification with current selector schema and complete scopes")
    publication31 = adoption31["current_native31_publication_history"]
    require(publication31 == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."}""") and
        publication31["publisher_invocations"] == publication31["actual_native_activations"] == 1 and
        publication31["successful_publisher_checks"] == 6 and publication31["automatic_retry"] is False,
        "One exact original Native31 publication and activation with no retry")
    publication_receipt31 = json.loads(get_blob(m["baseline"]["native31_publication_receipt"]))
    require(publication_receipt31 == json.loads(r"""{"schema":"P196_NATIVE31_ROOT_PUBLISHER_RECEIPT_V1","invocation":1,"source":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"checkpoint":{"commit":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","tree":"2b017f01cc9c39760337811d9087d7a5e8a3e301","parent":"274d88b3546ee3fc3e4ef59aee9252b90a616e32","paths":135,"attempt":1},"checkpoint_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"result":{"parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","commit":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","activation":{"git_blob":"caa3a7436b09b588ba3385544ffa1d137968bdd7","bytes":1246,"sha256":"72668347dfa1f035bab5092be84eb534c56b4844a8ea57fa84bff7484a84e112"},"checks":6,"ref":{"success":true}},"activation_successful":true,"automatic_retry":false}""") and
        publication31["activation_receipt"] == m["baseline"]["native31_publication_receipt"] and
        publication_receipt31["invocation"] == 1 and
        publication_receipt31["activation_successful"] is True and
        publication_receipt31["result"]["checks"] == 6 and publication_receipt31["result"]["ref"]["success"] is True and
        publication_receipt31["result"]["parent"] == adoption31["origin"]["stage"] and
        publication_receipt31["result"]["commit"] == adoption31["origin"]["head"] and
        publication31["publication_result"] == {"record":m["baseline"]["native31_publication_receipt"],"path":["result"]},
        "Exact embedded publisher result and original one-call origin")
    adopter_receipt31 = json.loads(get_blob(m["baseline"]["native31_adopter_actual_receipt"]))
    observer_receipt31 = json.loads(get_blob(m["baseline"]["native31_observer_actual_receipt"]))
    require(adopter_receipt31 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE31_ACTUAL_DATA_ADOPTER_RECEIPT_V1","status":"ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","source":{"git_blob":"1e010c50a8e9f83d018a3ea30f8f4130760cd9ba","bytes":107984,"sha256":"f29eae47f700077ee3c240f999adc56a6d93ba4f1769f95a0a0d19ed2ce9c454"},"bindings":{"git_blob":"1cb015af0334d91f0ed56341a70e3f9ae0cfea0f","bytes":33312,"sha256":"6fbbe635a76699bc8752b537a64d7db87a083f0b75e813b323ab3e782f6400d5"},"source_peer":{"git_blob":"9afbc602d40ab3a323ed80102664564d33e4000f","bytes":2429,"sha256":"83c0b39d1c7d342cdb1bb8e7c7a1c15ff201fcd7c6afb7aba01e5641d62103bc"},"entry":{"git_blob":"3e75d3cb62c950739871379587d7c09ed74e6737","bytes":842,"sha256":"3362e15a520fa82fd3b8336f95ee7ab796c615c4558af4da67ff74eeecded89b"},"input":{"git_blob":"2b4bbf0bc0fcaf9c4c2ca4ad32ef94de42986e97","bytes":2338434,"sha256":"c114abdb476c7354a348a00708f15e61a9b9a82d16bb449188fc5c57a23770c8"},"result":{"git_blob":"2f8069066877c9ae5a89d6ac277a141de6af0d3d","bytes":2299508,"sha256":"95dfd4620f056a1caef3280f4efb0d79232e7fc9a474f92291d987e8a6ef9127"},"documents":{"adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"current":{"git_blob":"cd21899b2f79034617dfeea1f617754d5743eacc","bytes":56845,"sha256":"4b42dcf511e63a789588011eea8042b8e3a8cc2708326f8abf220f925816f6a2"},"providers":{"git_blob":"11fc3aa90981be17797434b21c3289033d1e1704","bytes":887413,"sha256":"160197a5959d2bc3f375739bdd4c161e5df5004c1285005d736ac2430cb66b57"}},"counts":{"prior_providers":185,"admitted":4,"providers":189,"entered":5,"rejected":1,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1119,"new_public_types":5,"new_ordered_audits":4},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0,"qualification":"Four exact original source/type admissions; every prior full provider row retained literally; one rejected current source remains consumed and unadmitted."}""") and
        observer_receipt31 == json.loads(r"""{"schema":"P196_NATIVE31_ROOT_OBSERVER_RECEIPT_V1","source":{"git_blob":"d96ec2acfd8a1fe1b5dd47b08f45cfb9cad8bfeb","bytes":29366,"sha256":"7886cf7ee6ed38d57434abc23127f06d4e806d82d8a8927300472bd9c5658642"},"plan":{"git_blob":"10446ecd0c6b43d868de127a96e9fdbb0cec8eeb","bytes":342768,"sha256":"fe3f4c263dac53eb7ec053f81a5012e600829f5f296ed30bb8bcb8ac2ae5702e"},"peer":{"git_blob":"b4585b40786ecbe4f990a67565a17bcc5664a10d","bytes":2441,"sha256":"0ffb4dac7e7d007287636092787350f0988b5a72c71db9d499f86be8be2befd0"},"input":{"git_blob":"84e625e79998759e435d209653198c561a5aef51","bytes":43904,"sha256":"0a8968d11bd4c8bf31d9c6e1eac7aab5ea8e25ce38da2eadc79603d1a82f5354"},"entry":{"git_blob":"5e9a2bf4f29e7ca3c25305b0d2fbe39291119f5c","bytes":1014,"sha256":"b2d5688d42df03e6a5a372bda3fd1ffb327315069dcc3a1ecd2febfaa9113ff9"},"output":{"git_blob":"7dbdbc729bb8cbdc6164c93cfc015ece87c43c61","bytes":98859,"sha256":"749ba7ec567ba9cca1818992529735c7dfbe98b0a374950b358ff6fd9097dd24"},"actual_invocations":1,"completed_results":1,"comparisons":915,"findings":[],"original_job_log_requests":1,"member_readback":{"git_blob":"df9be603799a906be50cc0e52f4b6ee0b19f7ea0","bytes":37096,"sha256":"35be43b9b4a9da2f8598511e6774d93fd2a7ec9ab09bbec2cdf662e46695801e"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifStrictRightResource","source":{"git_blob":"345fdeef89022b9b9f6c8141174dc69e4f588a4e","bytes":7445,"sha256":"c5705dfdd277fe228d9cdf09fd607ee2a4d06f1ca4e1c0484eb9a2eef735b8b4"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifScalarRightBirthSign","source":{"git_blob":"6e1f251099c0c0995ebcdd019a7e41d1843c4a54","bytes":25396,"sha256":"477f606a7cf26493ac4fc71d62460d0d8f6c38ea9ff3015b11f70e4a78f58fb5"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarReturnedBirthSign","source":{"git_blob":"2f8059b806e531fd521caecadbe0d97be82f38eb","bytes":6021,"sha256":"943be280f3641e3d3de763fd7b5f0ccaa125c9dab0b22065d791617a01468997"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifSixTwelveRightAlias","source":{"git_blob":"a989be679ffc483ba4bd92392122899477fbfe81","bytes":24078,"sha256":"b8bd11ca4e9f73ba4dd3880a1fbbd750a3cc38c8d69be757dda39b967004a84c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"f8b116e673f545dfb015113d7d948df23632b17c","bytes":32310,"sha256":"e7a5643447055cae4793416ef43b3561f1d28abe12d5cf5c0beec7970e4a5660"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}],"admitted_source_count":4,"admitted_full_types":5,"admitted_ordered_audits":4}""") and
        ratification31["adopter_actual_receipt"] == m["baseline"]["native31_adopter_actual_receipt"] and
        ratification31["observer_actual_receipt"] == m["baseline"]["native31_observer_actual_receipt"] and
        ratification31["adopter_source"] == adopter_receipt31["source"] and
        ratification31["adopter_peer"] == adopter_receipt31["source_peer"] and
        adopter_receipt31["documents"] == {"adoption":m["baseline"]["native31_adoption"],
            "current":m["baseline"]["current1119"],"providers":m["baseline"]["actual189"]} and
        observer_receipt31["source"] == adoption31["observer"] and
        observer_receipt31["plan"] == adoption31["observer_plan"] and
        observer_receipt31["peer"] == adoption31["observer_peer"] and
        observer_receipt31["input"] == adoption31["observer_input"] and
        observer_receipt31["output"] == adoption31["observer_result"] and
        observer_receipt31["member_readback"] == adoption31["binary_full_readback"] and
        observer_receipt31["actual_invocations"] == observer_receipt31["completed_results"] ==
            observer_receipt31["original_job_log_requests"] == 1,
        "Exact current one observer and one data-adopter receipt with actual original selectors")
    observer_entry31 = json.loads(get_blob(m["baseline"]["native31_observer_entry"]))
    original_log_receipt31 = json.loads(get_blob(m["baseline"]["native31_original_log_receipt"]))
    require(observer_entry31 == json.loads(r"""{"schema":"P196_NATIVE31_ROOT_OBSERVER_ENTRY_V1","source":{"git_blob":"d96ec2acfd8a1fe1b5dd47b08f45cfb9cad8bfeb","bytes":29366,"sha256":"7886cf7ee6ed38d57434abc23127f06d4e806d82d8a8927300472bd9c5658642"},"plan":{"git_blob":"10446ecd0c6b43d868de127a96e9fdbb0cec8eeb","bytes":342768,"sha256":"fe3f4c263dac53eb7ec053f81a5012e600829f5f296ed30bb8bcb8ac2ae5702e"},"peer":{"git_blob":"b4585b40786ecbe4f990a67565a17bcc5664a10d","bytes":2441,"sha256":"0ffb4dac7e7d007287636092787350f0988b5a72c71db9d499f86be8be2befd0"},"input":{"git_blob":"84e625e79998759e435d209653198c561a5aef51","bytes":43904,"sha256":"0a8968d11bd4c8bf31d9c6e1eac7aab5ea8e25ce38da2eadc79603d1a82f5354"},"member_readback":{"git_blob":"df9be603799a906be50cc0e52f4b6ee0b19f7ea0","bytes":37096,"sha256":"35be43b9b4a9da2f8598511e6774d93fd2a7ec9ab09bbec2cdf662e46695801e"},"actual_invocations":1,"automatic_retry":false}""") and
        original_log_receipt31 == json.loads(r"""{"schema":"P196_NATIVE31_ORIGINAL_LOG_RECEIPT_V1","run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"requests":1,"request":{"git_blob":"ce7baf98d5bd731831ad6449623378e7cce8361c","bytes":282,"sha256":"835fb870ee5508878805e4ceedf0172d24697bfa67868cf65c5ab3012f63bc62"},"raw":{"git_blob":"d06ff06b259bb0236928df61f8c93ff2eaa90ba5","bytes":26017,"sha256":"3575bbcc65d0e5f564c406555e69785d9c2c0fb6d4025cfb820c0a1286057c0d"},"status":"ORIGINAL_RESPONSE_SAVED"}""") and
        observer_receipt31["entry"] == m["baseline"]["native31_observer_entry"] and
        observer_entry31["source"] == observer_receipt31["source"] and
        observer_entry31["input"] == observer_receipt31["input"] and
        observer_entry31["actual_invocations"] == original_log_receipt31["requests"] == 1 and
        observer_entry31["automatic_retry"] is False,
        "Exact immutable observer entry and sole original log acquisition")
    member_readback31 = json.loads(get_blob(m["baseline"]["native31_member_readback"]))
    custody31 = json.loads(get_blob(m["baseline"]["native31_custody"]))
    require(member_readback31["schema"] == "P196_NATIVE31_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback31["status"] == "ALL_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback31["members"] == len(member_readback31["checks"]) ==
            member_readback31["comparisons"] == 71 and
        member_readback31["unique_members"] == 63 and member_readback31["findings"] == [] and
        member_readback31["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback31["checks"]) == 4478364 and
        len({x["path"] for x in member_readback31["checks"]}) == 71 and
        len({x["pin"]["git_blob"] for x in member_readback31["checks"]}) == 63 and
        all(x["matched"] is True for x in member_readback31["checks"]) and
        sum(1 for x in member_readback31["checks"] if x["encoding"] == "utf8") == 63 and
        sum(1 for x in member_readback31["checks"] if x["encoding"] == "base64") == 8 and
        all(x["origin"] == json.loads(r"""{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c"}""")
            for x in member_readback31["checks"]) and
        member_readback31["checkpoint"]["commit"] == adoption31["physical_checkpoint"]["commit"] and
        custody31["whole_member_readback"] == m["baseline"]["native31_member_readback"] and
        custody31["physical_checkpoint"] == member_readback31["checkpoint"] and
        custody31["physical_path_readback"] == m["baseline"]["native31_raw_evidence_checkpoint_readback"] and
        custody31["complete_current_member_access"] is True and
        custody31["documents"]["inventory"] == member_readback31["inventory"] == adoption31["inventory"] and
        custody31["original_job_log_receipt"] == m["baseline"]["native31_original_log_receipt"] and
        custody31["original_job_log"] == original_log_receipt31["raw"] and
        adoption31["custody"] == m["baseline"]["native31_custody"],
        "All71 original members fully matched through exact checks-array and checkpoint-object custody")
    raw_path_readback31 = json.loads(get_blob(m["baseline"]["native31_raw_evidence_checkpoint_readback"]))
    require(raw_path_readback31["status"] == "ALL_PATHS_MATCH" and raw_path_readback31["mismatches"] == 0 and
        raw_path_readback31["commit"] == member_readback31["checkpoint"]["commit"] and
        raw_path_readback31["tree"] == member_readback31["checkpoint"]["tree"] and
        raw_path_readback31["parent"] == member_readback31["checkpoint"]["parent"] and
        raw_path_readback31["paths"] == len(raw_path_readback31["checks"]) and
        all(x["matched"] is True for x in raw_path_readback31["checks"]),
        "Whole exact original physical path readback")
    raw_member_paths31 = {x["path"]: x["sha"] for x in raw_path_readback31["checks"]}
    require(all(raw_member_paths31.get("research/checkpoints/494839-finite196-native31/original/" + x["path"]) == x["pin"]["git_blob"]
            for x in member_readback31["checks"]),
        "Every whole-read original member has its exact immutable physical placement")
    authority_readback31 = json.loads(get_blob(m["baseline"]["native31_adoption_checkpoint_readback"]))
    require(authority_readback31["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback31["status"] == "ALL_PATHS_MATCH" and
        authority_readback31["commit"] == m["baseline"]["native31_adoption_checkpoint"] and
        authority_readback31["mismatches"] == 0 and
        authority_readback31["paths"] == len(authority_readback31["checks"]) and
        all(x["matched"] is True for x in authority_readback31["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback31["checks"])
            for name in ("actual189","current1119","native31_adoption","native31_ratification","native31_adopter_actual_receipt")),
        "Whole physical CP745 publication of the exact adopted authority")
    prior_manifest34 = json.loads(get_blob(m["baseline"]["native34_original_manifest"]))
    prior_manifest37 = json.loads(get_blob(m["baseline"]["native37_original_manifest"]))
    adoption32 = json.loads(get_blob(m["baseline"]["native32_adoption"]))
    require(adoption32["schema"] == "P196_FINITE196_NATIVE32_ROOT_ADOPTION_V1" and
        adoption32["status"] == "VERIFIED_COMPLETE_NATIVE32_PARTITION" and
        adoption32["origin"] == json.loads(r"""{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1}""") and
        adoption32["prior_actual189"] == m["baseline"]["actual189"] and
        adoption32["prior_adoption"] == m["baseline"]["native31_adoption"] and
        adoption32["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption32["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption32["findings"] == [] and adoption32["complete_batch"] is True and
        adoption32["comparisons"] == 909 and
        len(adoption32["source_and_type_admissions"]) == 3 and
        len(adoption32["consumed"]) == 6 and len(adoption32["rejected_sources"]) == 3 and
        len(adoption32["uninvoked"]) == 0 and
        adoption32["unresolved_sources"] == adoption32["no_source_entry"] == [] and
        adoption32["original_provider_count"] == 189 and
        adoption32["provider_count_after_admission"] == 192 and
        adoption32["prior_provider_scopes_unchanged"] is True and
        adoption32["provider_recompilations"] == 0 and
        adoption32["new_original_object_bytes"] == 1357120 and
        adoption32["binary_full_readback"] == m["baseline"]["native32_member_readback"],
        "Exact actual Native32 three-admission six-consumed mixed partition")
    require(adoption32["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"df58877147d6e6ff1d0aa1dd26eee09a1e1bcadd","bytes":32345,"sha256":"7f5f7e922f63a7d5814ad1d22c39c51da031644a023785cd28a5ec768fc8cec7"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":1,"module":"P196.OriginalMotifNineLongCapEscape","source":{"git_blob":"a2351caf75daa5a1c986e78f8beed47591ae56eb","bytes":9469,"sha256":"543c1d223ea5d42156d4997a54eb60884e8ff109cd64521578fb42dde27fb0dc"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"262e7c095cf8ea49d41131874f732b906f0b9639","bytes":3883,"sha256":"1ba2a4084250ade5ef3e2f900c0d1e7b9ef42b2a595872584dfdf2c823519f90"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":3,"module":"P196.OriginalMotifScalarSignDebtCountersegments","source":{"git_blob":"d35e0acdede94f6e765a242d875cf0c4780a735b","bytes":34326,"sha256":"3de1692768d3073a47cfa9334972a86547dc211ba048d3f54716477a50325d99"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifScalarRightStockPositive","source":{"git_blob":"7b09e6de0c1345e2875261e4153e08d626ede6e2","bytes":10341,"sha256":"0bbdbddc41d12a761a6db231ebb8346b5422388df157b83a2ce972c908a1f596"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":5,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"efa57d07e51a767073718f1ce1874c79e6cf1453","bytes":5310,"sha256":"523de6557e7aa1a93357f267a5f07bd096f7fc4ec0fa6104576c17d8ba107b4f"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]""") and
        adoption32["consumed"] == [row for row in adoption32["source_dispositions"] if row["consumed"] is True] and
        adoption32["rejected_sources"] == [adoption32["source_dispositions"][i] for i in [0,2,5]] and
        adoption32["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption32["rejected_sources"]) and
        [row["index"] for row in adoption32["source_and_type_admissions"]] == [1,3,4],
        "Three exact admissions; three rejected sources consumed; no uninvoked source")
    expected_scopes32 = json.loads(r"""[{"index":1,"module":"P196.OriginalMotifNineLongCapEscape","source":{"git_blob":"a2351caf75daa5a1c986e78f8beed47591ae56eb","bytes":9469,"sha256":"543c1d223ea5d42156d4997a54eb60884e8ff109cd64521578fb42dde27fb0dc"},"driver":{"git_blob":"b65630768c75b159e650aee56cdc07d92c5f3778","bytes":1610,"sha256":"83aa3826647628009cf7bdd8b0b11d2f06fe58c05e53a637d22375cab839c048"},"source_API":{"git_blob":"ac6892f36b16ec5c4af4291f8ceb3c07d66a6b92","bytes":183377,"sha256":"22605623bb5f3060ff96acec50257941ed02869e08722e7a38498bd6e3a55d11"},"source_peer":{"git_blob":"9f177ad49c5c3151b765d4a379b9315e67ca5b65","bytes":7181,"sha256":"122a802647b07ef4a6b145265baa66871c778f0cf841ca3292981014fc77ee79"},"imports":["P196.OriginalMotifNineLongCapProbe"],"public_types":4,"ordered_source_audits":["P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine","P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine","P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine","P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine"],"ordered_type_audits":["P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine","P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine","P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine","P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine","axioms":["propext","Quot.sound"]}],"object":{"bytes":272088,"git_blob":"76cb9eede51a5cbc3ae22310e90312aa8a2724f7","sha256":"0334826b9bb09a061a0afced406a8485fe2be0c26fd951c01434cd57212815f1"},"object_member":{"path":"source_1/OriginalMotifNineLongCapEscape.olean","pin":{"git_blob":"76cb9eede51a5cbc3ae22310e90312aa8a2724f7","bytes":272088,"sha256":"0334826b9bb09a061a0afced406a8485fe2be0c26fd951c01434cd57212815f1"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"882801d8d9369e36c208fe5f3e8d230a97b53ac3","bytes":17336,"sha256":"92470969874de9c6d1c942cc4c3cdbf12be8c2a7c8f2d8e894b2be6f07436bb8"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"520b3bd888aaa7b00b7108030d7e80cae49308ec","bytes":3069,"sha256":"221847562fc6e91b020ae19ad618fe0f84e5de7ebf3139928393bc71e15174d5"},"started":{"git_blob":"b58bba1a4a3c9340ebd42fe3e10f3435a3c574a0","bytes":370,"sha256":"ec7501eefe2ee4fc7aa8ada5981bef3589f5eb4a67697f09c85d081b6fcdcebc"},"source_receipt":{"git_blob":"9f2e534c35c645393d5831aa3bb916afdb86ee80","bytes":1855,"sha256":"c968e97ba428b4dd5e56846f66eed085aaf6e10799c71998c27ded7264be9000"},"qualified_receipt":{"git_blob":"c97434cd075289601ace54a3353dfb1bc8078963","bytes":4517,"sha256":"b6a105c2490600e6d7ee5d9cff37b5be0e579576ac368e9d04836dcaf728c325"},"source_stdout":{"git_blob":"ad0706d47da75ee785879caa263f454125b22ccd","bytes":428,"sha256":"5d89d6b0dcb312c236a24514f0145a4ae1d149ce45cf8ce19b0e2d0124ebd0fa"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"48ffee950bd6450e59112e8a1608a6cafac6a6c0","bytes":821,"sha256":"99979fb2321970fec38dcc91b84e2b808e107f5caf53f65afc2716e268a46d5a"},"type_receipt":{"git_blob":"52cf9266ff092465083d5c385ad1610c39765c27","bytes":1973,"sha256":"df835d5ebc475fe5b00d543cce654c8cab5a4add6636c46d15223c3d55762205"},"type_stdout":{"git_blob":"5ef7eabe125c1633efab41f09676934c7dbd82da","bytes":1492,"sha256":"a877bf6e1caeff8c11548deddf0a7e7bfa105a3c0594a781051060eab24748af"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1}},{"index":3,"module":"P196.OriginalMotifScalarSignDebtCountersegments","source":{"git_blob":"d35e0acdede94f6e765a242d875cf0c4780a735b","bytes":34326,"sha256":"3de1692768d3073a47cfa9334972a86547dc211ba048d3f54716477a50325d99"},"driver":{"git_blob":"15f870fa0f02a45ae396c7edddd3847d52fb0ce4","bytes":6437,"sha256":"fb67fc9cc2a430e3ea19072aaf82f58a7bcb2248e1dbddda3d30410fd7385a97"},"source_API":{"git_blob":"4a9f994f76609271c80bf92af4587d9c3a15a0c5","bytes":220891,"sha256":"4a1d0e8d6a6706a97f4340065aed73c1e239deb7f34a13a9f48f6f4a39a57851"},"source_peer":{"git_blob":"afaf61a02c56beacb8d72983e74b1a7c47ece889","bytes":5614,"sha256":"fa4b640d2269348ba674f54a7afd8c46175ee8b75624576285e1ed7a678aabf1"},"imports":["P196.OriginalMotifScalarFlatDebt","P196.OriginalMotifGeometricValue"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifScalarSignDebtCountersegments.positive_birth_sign_switch_without_flat_debt","P196.OriginalMotifScalarSignDebtCountersegments.negative_birth_sign_switch_without_flat_debt"],"ordered_type_audits":["P196.OriginalMotifScalarSignDebtCountersegments.positive_birth_sign_switch_without_flat_debt","P196.OriginalMotifScalarSignDebtCountersegments.negative_birth_sign_switch_without_flat_debt"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarSignDebtCountersegments.positive_birth_sign_switch_without_flat_debt","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarSignDebtCountersegments.negative_birth_sign_switch_without_flat_debt","axioms":["propext","Quot.sound"]}],"object":{"bytes":501832,"git_blob":"413fe58b2ca83ad90be4a842c5bf80cf0afefc91","sha256":"9fd82e9a9e2a1cdc9e1d9a2f1822547f6a796a508dea511b524f5ff469040448"},"object_member":{"path":"source_3/OriginalMotifScalarSignDebtCountersegments.olean","pin":{"git_blob":"413fe58b2ca83ad90be4a842c5bf80cf0afefc91","bytes":501832,"sha256":"9fd82e9a9e2a1cdc9e1d9a2f1822547f6a796a508dea511b524f5ff469040448"}},"type_object_member":{"path":"source_3_public_types/Audit.olean","pin":{"git_blob":"ea45383a8eed40a9b506ef659608b84c17261dca","bytes":17352,"sha256":"73d17d26c07ff21742be46714572e38858d9e526fe6d1e3624e60d06da31389d"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"53e11369dc2a3a08b78f735efaab28c792e13af0","bytes":3014,"sha256":"58a1db9ea5fd0f01a38a2f7dea1686e0ade18f951595d3b6eae9a261f16d16dc"},"started":{"git_blob":"7055b0a84ee9a81d57dfa0bb0e68baa1eba63ee3","bytes":383,"sha256":"b95e24660b11aefcc13fa4dbba1aba062f513903439ddde4d5c1c08d85b4c25a"},"source_receipt":{"git_blob":"7741263c9344e657eba9ff0881c2c566e6bc3627","bytes":1592,"sha256":"0470da067b7337fabd29e3fd39e0ae369aa023027912b0a21087106e3bf5d39f"},"qualified_receipt":{"git_blob":"fd8f3889b04d621aa5efad641c7c62c9cbb879d7","bytes":3946,"sha256":"7c9d27c2ef58f88d0b9a5d54dc05b0d2faf8dea29a1a28606f054a8a8968a843"},"source_stdout":{"git_blob":"75a39de1517077b1afcd7a50b7b829d2b2aee3ef","bytes":274,"sha256":"c06fae3d2b6c50bcbe1d4b79aed8760d1c75d5f4672b9425143138fb1a3738d6"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"e5078e450e6eedeff186ff6a0904ab05cf7a3881","bytes":833,"sha256":"dd5365ae56831b376cb04ddb340eda905d8f8cfb95ff62775b6484556d13b3ef"},"type_receipt":{"git_blob":"60bb0fffa05a264fe2119da3295be9115c4c1874","bytes":1708,"sha256":"d03104294314dc9bc3cbd8e0ea8f0ce9af5e0b2747b937b1a97ad2fdc99dd798"},"type_stdout":{"git_blob":"75a39de1517077b1afcd7a50b7b829d2b2aee3ef","bytes":274,"sha256":"c06fae3d2b6c50bcbe1d4b79aed8760d1c75d5f4672b9425143138fb1a3738d6"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1}},{"index":4,"module":"P196.OriginalMotifScalarRightStockPositive","source":{"git_blob":"7b09e6de0c1345e2875261e4153e08d626ede6e2","bytes":10341,"sha256":"0bbdbddc41d12a761a6db231ebb8346b5422388df157b83a2ce972c908a1f596"},"driver":{"git_blob":"703be75d8cd633c51aac6d68d12bddde26db3f86","bytes":1353,"sha256":"daa3ecc3db2759b480926d29b2b8229a5d9b513b866d2227cb4dcbc336868422"},"source_API":{"git_blob":"2b827bd0767ef677d62dd68e06f3545e66ecd24f","bytes":107450,"sha256":"73d6e33b45ef50bbe6b33a7e920249ec62e8760afca3ae1511204a92237b0f48"},"source_peer":{"git_blob":"f5c6d7e334a86bebc8a21033aa4098f5337dbe73","bytes":4865,"sha256":"08d63a3ba78ed2a51bb3d9db23e333a7f617407b691265077efe26ee0cc5c334"},"imports":["P196.OriginalMotifScalarRightBirthSign","P196.OriginalMotifStrictRightResource","P196.OriginalMotifZeroDefectTransport"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs","P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos"],"ordered_type_audits":["P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs","P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":583200,"git_blob":"8ba08aed3593a2e13678e1b15bca3a011ffbd6dd","sha256":"6cfd8bdc9cfa84b1800b33a20f113c045e52a35cec1c5e8560b98144d8417d82"},"object_member":{"path":"source_4/OriginalMotifScalarRightStockPositive.olean","pin":{"git_blob":"8ba08aed3593a2e13678e1b15bca3a011ffbd6dd","bytes":583200,"sha256":"6cfd8bdc9cfa84b1800b33a20f113c045e52a35cec1c5e8560b98144d8417d82"}},"type_object_member":{"path":"source_4_public_types/Audit.olean","pin":{"git_blob":"8824d3ef8bd1db9a2c2cf246620e1e1e46ca464b","bytes":17344,"sha256":"b84dfc110a3ad2c8f4ff92e6c8a85506417696258fb78bdc9cc72e72707cec00"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"ad10dad7f2b7924def71c5d7c29f489ecf4354c1","bytes":2965,"sha256":"b91544dc4b1992d0e2b20cee2707ea27f038f513862dbbdf7128496a2c8fc472"},"started":{"git_blob":"568f7979dc8568be40ebbd2880a9e2193a9d7d68","bytes":378,"sha256":"bc4112c8b50c5133011bcfed9ef63254deab83ade8a13da62b6384ee9349047f"},"source_receipt":{"git_blob":"75b73ce103741aa079c7cb4fddd4f99f11e49fc8","bytes":1607,"sha256":"70cd2e2237b21df43f944da6a04bc3bb2d1587a812c6574ada7c8dd858a787b8"},"qualified_receipt":{"git_blob":"41f0daedfa0a38683b062d5e6354039df0d683b4","bytes":3980,"sha256":"3eee147bfe5e42f9ab0110f46f52ef8ed60bc91d72d35a22b32c66d91e21f11f"},"source_stdout":{"git_blob":"c7d02df51f42a13e9f67e20637bca57b6c58bcb5","bytes":421,"sha256":"4489fe8102495110f58de0575725c2d522d8c332d4578753a762794c95180c06"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"40079ea9388b56819776a0bf2fd313a1ae7d8294","bytes":828,"sha256":"be8cb7f5e3561c63b895f4fbe38352f21c0863ff8081bee81e361b5a9506d70b"},"type_receipt":{"git_blob":"b57eca396be6b5653230f1b358f5683f35c4945f","bytes":1724,"sha256":"8b9fcd92e1e2eb5533002489987c7b2f234d2dd749f60a03a5cf7a8743fd7074"},"type_stdout":{"git_blob":"44fca3370a582f32a9506c352fd90b5638ff2bbd","bytes":2153,"sha256":"c0031cdabeff961b4bf0acc1f638bcd53c6508c7943aeffe796c5ee941e97327"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1}}]""")
    scope_fields32 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    require([{k: row[k] for k in scope_fields32} for row in adoption32["source_and_type_admissions"]] == expected_scopes32 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption32["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption32["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption32["observer_execution"] == json.loads(r"""{"actual_observer_invocations":2,"complete_results":2,"valid_results":1,"source_specific_invocations":1,"source_specific_complete_results":1,"original_job_log_requests":1}""") and
        adoption32["actual_observer_invocations"] == adoption32["complete_results"] == 2 and
        adoption32["valid_results"] == adoption32["original_job_log_requests"] == 1 and
        adoption32["prior_native31_observer_execution"] == adoption31["observer_execution"] and
        adoption32["prior_native31_ratification"] == m["baseline"]["native31_ratification"] and
        adoption32["prior_native31_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"33a964c143801c95e67425da10af7cc9ba7e8e59","bytes":2609,"sha256":"84ddc94d91d5f234a5633fa0d8994213f7beb5dfc67ca11432f1f42692c8d345"}}""") and
        adoption32["prior_native31_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."}"""),
        "Two completed current observations, one valid; exact immediately prior Native31 histories")
    for old_history_key, old_history_value in adoption31.items():
        if old_history_key.startswith("prior_native"):
            require(adoption32[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption32["prior_native24_data_adopter_history"] == adoption31["prior_native24_data_adopter_history"] and
        adoption32["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption32["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption32["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption32["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history32 = adoption32["prior_native25_zero_entry_history"]
    require(zero_history32 == adoption31["prior_native25_zero_entry_history"] and
        zero_history32["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history32["counts"] == zero25["counts"] and
        zero_history32["execution"] == zero25["execution"] and
        zero_history32["source_dispositions"] == zero25["source_dispositions"] and
        zero_history32["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history32["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current32 = json.loads(get_blob(m["baseline"]["current1125"]))
    ids32 = sorted(set(current31["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption32["consumed"]]))
    require(current32["schema"] == "P196_CURRENT_ORIGINAL1125_CONSUMPTION_V1" and
        current32["status"] == "ROOT_ADOPTED_CURRENT_EXACT1125" and
        current32["prior_context"] == m["baseline"]["current1119"] and current32["prior_count"] == 1119 and
        current32["native32_adoption"] == m["baseline"]["native32_adoption"] and
        current32["native32_observation"] == adoption32["observer_result"] and
        current32["native32_inventory"] == adoption32["inventory"] and
        current32["entered_native32"] == adoption32["consumed"] and
        current32["entered_native32_count"] == 6 and
        current32["native32_uninvoked"] == adoption32["uninvoked"] and
        current32["native32_unresolved"] == current32["native32_no_source_entry"] == [] and
        current32["count"] == 1125 and
        current32["excluded_source_ids"] == ids32 and len(set(ids32)) == 1125 and
        all(x["source"]["git_blob"] not in ids32 for x in adoption32["uninvoked"]),
        "Exact sorted current1125 union from six actual source markers")
    providers33 = json.loads(get_blob(m["baseline"]["actual192"]))
    require(providers33["schema"] == "P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1" and
        providers33["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE32_PARTITION_ADOPTED" and
        providers33["retained_actual189"] == m["baseline"]["actual189"] and
        providers33["adoption"] == m["baseline"]["native32_adoption"] and
        providers33["current1125"] == m["baseline"]["current1125"] and
        providers33["providers"][:189] == providers32["providers"] and
        providers33["providers"][189:] == adoption32["source_and_type_admissions"] and
        len(providers33["providers"]) == 192 and
        providers33["counts"] == json.loads(r"""{"prior_qualified":189,"new_source_and_type_admissions":3,"providers":192,"total_object_bytes":103566304,"new_object_bytes":1357120,"new_public_types":8,"new_ordered_audits":8}""") and
        sum(row["object"]["bytes"] for row in providers33["providers"]) == 103566304 and
        providers33["binary_full_readback"] ==
            {"prior189":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]},
        "First189 complete provider rows literal plus three exact source/type-qualified object rows")
    ratification32 = json.loads(get_blob(m["baseline"]["native32_ratification"]))
    require(ratification32["schema"] == "P196_NATIVE32_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification32["status"] == "ROOT_ADOPTED_EXACT_NATIVE32_SOURCE_AND_IMPORTED_TYPES" and
        ratification32["prior"] == {"providers":m["baseline"]["actual189"],"current":m["baseline"]["current1119"],
            "adoption":m["baseline"]["native31_adoption"],"ratification":m["baseline"]["native31_ratification"]} and
        ratification32["adoption"] == m["baseline"]["native32_adoption"] and
        ratification32["providers"] == m["baseline"]["actual192"] and ratification32["current"] == m["baseline"]["current1125"] and
        ratification32["origin"] == adoption32["origin"] and
        ratification32["source_and_type_admissions"] == adoption32["source_and_type_admissions"] and
        ratification32["counts"] == json.loads(r"""{"prior_qualified":189,"new_source_and_type_admissions":3,"providers":192,"total_object_bytes":103566304,"new_object_bytes":1357120,"new_public_types":8,"new_ordered_audits":8}""") and
        ratification32["partition"] == json.loads(r"""{"consumed":6,"admitted":3,"rejected":3,"uninvoked":0,"unresolved":0,"no_source_entry":0,"complete":true}""") and
        ratification32["execution"] == json.loads(r"""{"actual_observer_invocations":2,"complete_observer_results":2,"valid_observer_results":1,"original_log_requests":1,"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}""") and
        ratification32["current_publication_history"] == adoption32["current_native32_publication_history"] and
        ratification32["prior_native24_data_adopter_history"] == adoption32["prior_native24_data_adopter_history"] and
        ratification32["prior_native25_zero_entry_history"] == zero_history32,
        "Exact actual192 Root ratification with current selector schema and complete scopes")
    publication32 = adoption32["current_native32_publication_history"]
    require(publication32 == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"publisher_entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"actual_receipt_schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"initial_stage_checkpoint":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","initial_stage_readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"actual_activation_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_activation_head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"returned_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."}""") and
        publication32["publisher_invocations"] == publication32["actual_native_activations"] == 1 and
        publication32["successful_publisher_checks"] == 6 and publication32["automatic_retry"] is False,
        "One exact original Native32 publication and activation with no retry")
    publication_receipt32 = json.loads(get_blob(m["baseline"]["native32_publication_receipt"]))
    require(publication_receipt32 == json.loads(r"""{"schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"publisher_invocations":1,"stage_checkpoint":{"commit":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","tree":"a5a4feafff4b68693bb383f47903f4d4e9eda7bd","parent":"5f431e41585b9ec14e409434c4c98ddefe7047e2","paths":83,"attempt":1},"actual_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_commit":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","activation":{"git_blob":"25d7d0b63435a96c0f803aaec0fcbca0f3571437","bytes":1248,"sha256":"67d765a7216fefc4cf9b6a97c4d9291d3946141b4a2d867a08eb5ed10cb0c891"},"parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}},{"activation_absent":true}],"result":{"parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","commit":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","activation":{"git_blob":"25d7d0b63435a96c0f803aaec0fcbca0f3571437","bytes":1248,"sha256":"67d765a7216fefc4cf9b6a97c4d9291d3946141b4a2d867a08eb5ed10cb0c891"},"checks":6,"ref":{"success":true}},"successful":true}""") and
        publication32["activation_receipt"] == m["baseline"]["native32_publication_receipt"] and
        publication_receipt32["publisher_invocations"] == 1 and
        publication_receipt32["successful"] is True and
        publication_receipt32["result"]["checks"] == 6 and publication_receipt32["result"]["ref"]["success"] is True and
        publication_receipt32["result"]["parent"] == adoption32["origin"]["stage"] and
        publication_receipt32["result"]["commit"] == adoption32["origin"]["head"] and
        publication32["publication_result"] == {"record":m["baseline"]["native32_publication_receipt"],"path":["result"]},
        "Exact embedded publisher result and original one-call origin")
    adopter_receipt32 = json.loads(get_blob(m["baseline"]["native32_adopter_actual_receipt"]))
    observer_receipt32 = json.loads(get_blob(m["baseline"]["native32_observer_actual_receipt"]))
    require(adopter_receipt32 == json.loads(r"""{"schema":"P196_NATIVE32_ACTUAL_DATA_ADOPTER_RECEIPT_V1","source":{"git_blob":"87c51181ef8cc013aee8882a2cf0f24ec48cb304","bytes":128193,"sha256":"cb7e80657d66db70ea98ca391397c32cd19ac47655727f757b8661d7a8728735"},"bindings":{"git_blob":"281a0a95cedfb3a9a3a10c69edda5638e47f6034","bytes":40315,"sha256":"22a5c15a546182c88257a11b62a70682181ddaecedb9fe6a04629ed9aa524ce3"},"input":{"git_blob":"453c315500f246af64215cb7981a84d18747e36a","bytes":2672994,"sha256":"cae9a1fa2249a5dab9b6bb10d4ab7f991732a450b9f27d994116231587447133"},"entry":{"git_blob":"4a75da5c3aa0d8d9a4399a1da17085428f5a5684","bytes":1333,"sha256":"589ceb92e21f776f7408bd7f21e7bfdbc67e9e25374ed6f0cdabdadc0a21ea70"},"peer":{"git_blob":"3b289f9086ceed1b90f6285c7620a527e342a4f5","bytes":2489,"sha256":"f6b716151cc15b98c40e821fdeff9588aab1335846e5ba76adee3967db8ebe51"},"result":{"git_blob":"1a1dc7a5a3f6baaeae728d022113c5c9b8a1c799","bytes":2357897,"sha256":"a0b8d79855fad2ccd8dcb5a8f6baee2cd85935ea58447043d693a62621182fb2"},"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"documents":{"adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"}},"counts":{"prior_providers":189,"admitted":3,"providers":192,"entered":6,"rejected":3,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1125,"new_public_types":8,"new_ordered_audits":8},"observer_history":{"invocations":2,"completions":2,"valid":1,"first_invalid":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"valid_result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"}},"original_native_source_type_log_replays":0,"status":"ROOT_DATA_ADOPTION_COMPLETED_RATIFICATION_PENDING"}""") and
        observer_receipt32 == json.loads(r"""{"schema":"P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_RECEIPT_V1","source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"entry":{"git_blob":"b02f8308f123675dbdd2d8efc7951e43a784f068","bytes":1324,"sha256":"4618de5ee9befddce35190b7e3ad66ebef5e7cf274c53927f6dfcd19da965a78"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"first_invalid_history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"first_invalid_receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"actual_observer_invocations":2,"complete_results":2,"valid_results":1,"source_specific_invocations":1,"source_specific_complete_results":1,"original_job_log_requests":1,"original_source_type_provider_log_replays":0,"status":"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","comparisons":909,"findings":[],"candidates":[{"module":"P196.OriginalMotifNineLongCapEscape","source":{"git_blob":"a2351caf75daa5a1c986e78f8beed47591ae56eb","bytes":9469,"sha256":"543c1d223ea5d42156d4997a54eb60884e8ff109cd64521578fb42dde27fb0dc"},"object":{"bytes":272088,"git_blob":"76cb9eede51a5cbc3ae22310e90312aa8a2724f7","sha256":"0334826b9bb09a061a0afced406a8485fe2be0c26fd951c01434cd57212815f1"}},{"module":"P196.OriginalMotifScalarSignDebtCountersegments","source":{"git_blob":"d35e0acdede94f6e765a242d875cf0c4780a735b","bytes":34326,"sha256":"3de1692768d3073a47cfa9334972a86547dc211ba048d3f54716477a50325d99"},"object":{"bytes":501832,"git_blob":"413fe58b2ca83ad90be4a842c5bf80cf0afefc91","sha256":"9fd82e9a9e2a1cdc9e1d9a2f1822547f6a796a508dea511b524f5ff469040448"}},{"module":"P196.OriginalMotifScalarRightStockPositive","source":{"git_blob":"7b09e6de0c1345e2875261e4153e08d626ede6e2","bytes":10341,"sha256":"0bbdbddc41d12a761a6db231ebb8346b5422388df157b83a2ce972c908a1f596"},"object":{"bytes":583200,"git_blob":"8ba08aed3593a2e13678e1b15bca3a011ffbd6dd","sha256":"6cfd8bdc9cfa84b1800b33a20f113c045e52a35cec1c5e8560b98144d8417d82"}}],"admitted_full_types":8,"admitted_ordered_audits":8}""") and
        ratification32["adopter_actual_receipt"] == m["baseline"]["native32_adopter_actual_receipt"] and
        ratification32["observer_actual_receipt"] == m["baseline"]["native32_observer_actual_receipt"] and
        ratification32["adopter_source"] == adopter_receipt32["source"] and
        ratification32["adopter_peer"] == adopter_receipt32["peer"] and
        adopter_receipt32["documents"] == {"adoption":m["baseline"]["native32_adoption"],
            "current":m["baseline"]["current1125"],"providers":m["baseline"]["actual192"]} and
        adopter_receipt32["actual_adopter_invocations"] == adopter_receipt32["complete_adopter_results"] ==
            adopter_receipt32["distinct_adopter_results"] == 1 and
        adopter_receipt32["original_native_source_type_log_replays"] == 0 and
        observer_receipt32["source"] == adoption32["observer"] and
        observer_receipt32["plan"] == adoption32["observer_plan"] and
        observer_receipt32["peer"] == adoption32["observer_peer"] and
        observer_receipt32["input"] == adoption32["observer_input"] and
        observer_receipt32["result"] == adoption32["observer_result"] and
        observer_receipt32["custody"] == adoption32["custody"] and
        observer_receipt32["actual_observer_invocations"] == observer_receipt32["complete_results"] == 2 and
        observer_receipt32["valid_results"] == observer_receipt32["source_specific_invocations"] ==
            observer_receipt32["source_specific_complete_results"] == observer_receipt32["original_job_log_requests"] == 1 and
        observer_receipt32["original_source_type_provider_log_replays"] == 0,
        "One actual data-adopter result and truthful observer2/completions2/valid1")
    observer_entry32 = json.loads(get_blob(m["baseline"]["native32_observer_entry"]))
    original_log_receipt32 = json.loads(get_blob(m["baseline"]["native32_original_log_receipt"]))
    publication_entry32 = json.loads(get_blob(m["baseline"]["native32_publisher_entry"]))
    require(observer_entry32 == json.loads(r"""{"schema":"P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_ENTRY_V1","source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"first_invalid_history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"first_invalid_receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"source_specific_invocation":1,"total_observer_invocation":2,"automatic_retry_allowed":false,"original_source_type_provider_log_replays":0}""") and
        original_log_receipt32 == json.loads(r"""{"schema":"P196_NATIVE32_ORIGINAL_JOB_LOG_RECEIPT_V1","run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","requests":1,"log":{"git_blob":"49f17f9868d9fb4e01fcf2187ca3286a71e452b1","bytes":26158,"sha256":"f1de4cfe2e1be30461204de1822a1ecff266be93b8e182894a282f66ff82d231"},"status":"WHOLE_ORIGINAL_LOG_SAVED_NO_REPLAY"}""") and
        publication_entry32 == json.loads(r"""{"schema":"P196_NATIVE32_ACTUAL_PUBLISHER_ENTRY_V1","status":"ENTERED_ONCE","publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"stage":{"commit":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","tree":"a5a4feafff4b68693bb383f47903f4d4e9eda7bd","parent":"5f431e41585b9ec14e409434c4c98ddefe7047e2","paths":83,"attempt":1},"readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"peer":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"},"release":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"},"automatic_retry_allowed":false,"current_authority":{"providers":{"git_blob":"11fc3aa90981be17797434b21c3289033d1e1704","bytes":887413,"sha256":"160197a5959d2bc3f375739bdd4c161e5df5004c1285005d736ac2430cb66b57"},"current":{"git_blob":"cd21899b2f79034617dfeea1f617754d5743eacc","bytes":56845,"sha256":"4b42dcf511e63a789588011eea8042b8e3a8cc2708326f8abf220f925816f6a2"},"adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"ratification":{"git_blob":"542c111e2ab9176af5f3a49d3f2abb74261b1470","bytes":34027,"sha256":"833c0c4fb4c647847566af6ac2dd158f8c1143ec0f6e7db01b6ed9f51a6be339"}}}""") and
        observer_receipt32["entry"] == m["baseline"]["native32_observer_entry"] and
        observer_entry32["source"] == observer_receipt32["source"] and
        observer_entry32["input"] == observer_receipt32["input"] and
        observer_entry32["source_specific_invocation"] == original_log_receipt32["requests"] == 1 and
        observer_entry32["total_observer_invocation"] == 2 and
        observer_entry32["automatic_retry_allowed"] is False and
        publication_receipt32["entry"] == m["baseline"]["native32_publisher_entry"] and
        publication_entry32["automatic_retry_allowed"] is False and
        publication_receipt32["stage_checkpoint"] == publication_entry32["stage"] and
        publication_receipt32["parent_checks"][:5] == publication32["parent_preflight_basis"]["required_files"] and
        publication_receipt32["parent_checks"][5] == {"activation_absent":True},
        "Exact fresh observer entry, sole original log and immutable publisher entry")
    invalid_history32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_history"]))
    invalid_receipt32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_receipt"]))
    invalid_result32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observation"]))
    invalid_entry32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_entry"]))
    observer_repair_inverse32 = json.loads(get_blob(m["baseline"]["native32_observer_repair_inverse"]))
    require(invalid_history32 == json.loads(r"""{"schema":"P196_NATIVE32_FIRST_INVALID_OBSERVER_HISTORY_V1","status":"FIRST_ORIGINAL_OBSERVATION_COMPLETE_INVALID_EVIDENCE_NO_ADMISSIONS","source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"source_peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"whole_member_readback":{"git_blob":"7fc2af9fc762f7dc414336ac9c0ba70b240fb77d","bytes":21341,"sha256":"9e921743d1fd103cc48361b39e6786ed715c671ba94c49aa0ae9681962956727"},"physical_readback":{"git_blob":"ce064ba8dd63993018832512002fa81bd7cd78a2","bytes":34042,"sha256":"f9c5a2f23f18291a9478bf951b5a7e85a44fc5304fdf9a2fdca7e2de14aefdbc"},"origin":{"id":53238954648,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1,"job_name":"preserve-original-bytes","source_step":"Copy189 exact existing objects and verify frozen fresh Lean sources","job_id":164869482307},"execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":0,"original_job_log_requests":1,"adopter_invocations":0,"source_or_type_or_provider_replays":0},"comparisons":874,"findings":[{"check":"source command 0 same exact runtime path"},{"check":"source command 1 same exact runtime path"},{"check":"type command 1 same exact runtime path"},{"check":"type receipt command 1 same exact runtime path"},{"check":"source command 2 same exact runtime path"},{"check":"source command 3 same exact runtime path"},{"check":"type command 3 same exact runtime path"},{"check":"type receipt command 3 same exact runtime path"},{"check":"source command 4 same exact runtime path"},{"check":"type command 4 same exact runtime path"},{"check":"type receipt command 4 same exact runtime path"},{"check":"source command 5 same exact runtime path"}],"admitted_candidates":[],"admitted_source_count":0,"admitted_full_types":0,"admitted_ordered_audits":0,"correction":{"source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"inverse":{"git_blob":"f27e7d606a9dee0e36bde6786f999b03626605a0","bytes":62163,"sha256":"8ac2b3594bdedfd70869f281a682d41418f73490fd5197f221a1533f4511c86b"},"before_runtime_literal":"/native321-runtime-","after_runtime_literal":"/native311-runtime-","frozen_controller":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"},"whole_plan_unchanged":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"whole_input_unchanged":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"}},"current_authority":{"providers":{"git_blob":"11fc3aa90981be17797434b21c3289033d1e1704","bytes":887413,"sha256":"160197a5959d2bc3f375739bdd4c161e5df5004c1285005d736ac2430cb66b57"},"current":{"git_blob":"cd21899b2f79034617dfeea1f617754d5743eacc","bytes":56845,"sha256":"4b42dcf511e63a789588011eea8042b8e3a8cc2708326f8abf220f925816f6a2"},"adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"ratification":{"git_blob":"542c111e2ab9176af5f3a49d3f2abb74261b1470","bytes":34027,"sha256":"833c0c4fb4c647847566af6ac2dd158f8c1143ec0f6e7db01b6ed9f51a6be339"}},"successor_status":"PREPARED_UNINVOKED_PENDING_DISTINCT_ROOT_REVIEW","qualification":"The first completed observation is retained as invalid evidence. No admission follows from it. A distinct exact source successor fixes only the numeric runtime path; its later execution and validity must be recorded separately by Root."}""") and
        invalid_receipt32 == json.loads(r"""{"schema":"P196_NATIVE32_ACTUAL_OBSERVER_RECEIPT_V1","source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1,"status":"INVALID_EVIDENCE","comparisons":874,"findings":[{"check":"source command 0 same exact runtime path"},{"check":"source command 1 same exact runtime path"},{"check":"type command 1 same exact runtime path"},{"check":"type receipt command 1 same exact runtime path"},{"check":"source command 2 same exact runtime path"},{"check":"source command 3 same exact runtime path"},{"check":"type command 3 same exact runtime path"},{"check":"type receipt command 3 same exact runtime path"},{"check":"source command 4 same exact runtime path"},{"check":"type command 4 same exact runtime path"},{"check":"type receipt command 4 same exact runtime path"},{"check":"source command 5 same exact runtime path"}],"admitted_candidate_count":0,"admitted_full_types":0,"admitted_ordered_audits":0,"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"df58877147d6e6ff1d0aa1dd26eee09a1e1bcadd","bytes":32345,"sha256":"7f5f7e922f63a7d5814ad1d22c39c51da031644a023785cd28a5ec768fc8cec7"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":1,"module":"P196.OriginalMotifNineLongCapEscape","source":{"git_blob":"a2351caf75daa5a1c986e78f8beed47591ae56eb","bytes":9469,"sha256":"543c1d223ea5d42156d4997a54eb60884e8ff109cd64521578fb42dde27fb0dc"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"262e7c095cf8ea49d41131874f732b906f0b9639","bytes":3883,"sha256":"1ba2a4084250ade5ef3e2f900c0d1e7b9ef42b2a595872584dfdf2c823519f90"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":3,"module":"P196.OriginalMotifScalarSignDebtCountersegments","source":{"git_blob":"d35e0acdede94f6e765a242d875cf0c4780a735b","bytes":34326,"sha256":"3de1692768d3073a47cfa9334972a86547dc211ba048d3f54716477a50325d99"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":4,"module":"P196.OriginalMotifScalarRightStockPositive","source":{"git_blob":"7b09e6de0c1345e2875261e4153e08d626ede6e2","bytes":10341,"sha256":"0bbdbddc41d12a761a6db231ebb8346b5422388df157b83a2ce972c908a1f596"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":5,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"efa57d07e51a767073718f1ce1874c79e6cf1453","bytes":5310,"sha256":"523de6557e7aa1a93357f267a5f07bd096f7fc4ec0fa6104576c17d8ba107b4f"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]}""") and
        invalid_entry32 == json.loads(r"""{"schema":"P196_NATIVE32_ACTUAL_OBSERVER_ENTRY_V1","source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"run_id":53238954648,"job_id":164869482307,"invocation":1,"automatic_retry_allowed":false}""") and
        invalid_history32["result"] == invalid_receipt32["result"] == m["baseline"]["native32_first_invalid_observation"] and
        invalid_history32["receipt"] == m["baseline"]["native32_first_invalid_observer_receipt"] and
        invalid_history32["entry"] == m["baseline"]["native32_first_invalid_observer_entry"] and
        invalid_history32["plan"] == observer_receipt32["plan"] and
        invalid_history32["input"] == observer_receipt32["input"] and
        invalid_history32["execution"] == {"actual_observer_invocations":1,"complete_results":1,"valid_results":0,
            "original_job_log_requests":1,"adopter_invocations":0,"source_or_type_or_provider_replays":0} and
        invalid_result32["status"] == "INVALID_EVIDENCE" and invalid_result32["comparisons"] == 874 and
        invalid_result32["findings"] == invalid_history32["findings"] and len(invalid_result32["findings"]) == 12 and
        invalid_result32["admitted_candidates"] == [] and
        invalid_history32["admitted_source_count"] == invalid_history32["admitted_full_types"] ==
            invalid_history32["admitted_ordered_audits"] == 0 and
        adoption32["current_native32_observer_first_invalid"] == json.loads(r"""{"history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"comparisons":874,"findings":12,"actual_observer_invocations":1,"complete_results":1,"valid_results":0}""") and
        ratification32["current_native32_observer_first_invalid"] == adoption32["current_native32_observer_first_invalid"] and
        observer_receipt32["first_invalid_history"] == observer_entry32["first_invalid_history"] ==
            ratification32["first_invalid_observer_history"] == m["baseline"]["native32_first_invalid_observer_history"] and
        observer_receipt32["first_invalid_receipt"] == observer_entry32["first_invalid_receipt"] ==
            ratification32["first_invalid_observer_receipt"] == m["baseline"]["native32_first_invalid_observer_receipt"],
        "First completed invalid observation1/1/0 is preserved separately and grants no admission")
    require(adoption32["current_native32_observer_repair_inverse"] ==
            ratification32["current_native32_observer_repair_inverse"] ==
            invalid_history32["correction"]["inverse"] == m["baseline"]["native32_observer_repair_inverse"] and
        observer_repair_inverse32["before"] == invalid_history32["source"] and
        observer_repair_inverse32["after"] == adoption32["observer"] and
        observer_repair_inverse32["forward_exact"] is True and observer_repair_inverse32["inverse_exact"] is True and
        observer_repair_inverse32["before_utf8"].replace('"/native321-runtime-"','"/native311-runtime-"',1) ==
            observer_repair_inverse32["after_utf8"] and
        get_blob(invalid_history32["source"]).decode("utf-8") == observer_repair_inverse32["before_utf8"] and
        get_blob(adoption32["observer"]).decode("utf-8") == observer_repair_inverse32["after_utf8"],
        "Whole one-literal observer successor retains the original native311 runtime")
    valid_observation32 = json.loads(get_blob(adoption32["observer_result"]))
    require(valid_observation32["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        valid_observation32["comparisons"] == len(valid_observation32["checks"]) == 909 and
        valid_observation32["findings"] == [] and all(x["pass"] is True for x in valid_observation32["checks"]) and
        valid_observation32["plan"] == adoption32["observer_plan"] and
        valid_observation32["source_dispositions"] == adoption32["source_dispositions"] and
        valid_observation32["restored_providers"] == 189 and valid_observation32["selected_sources"] == 6 and
        valid_observation32["admitted_source_count"] == 3 and
        valid_observation32["admitted_full_types"] == valid_observation32["admitted_ordered_audits"] == 8,
        "Only the fresh valid909/0 observation supplies current admission evidence")
    member_readback32 = json.loads(get_blob(m["baseline"]["native32_member_readback"]))
    custody32 = json.loads(get_blob(m["baseline"]["native32_custody"]))
    require(member_readback32["schema"] == "P196_NATIVE32_CURRENT_WHOLE_MEMBER_READBACK_V1" and
        member_readback32["status"] == "ALL_CURRENT_ORIGINAL_BYTES_MATCH" and
        member_readback32["files"] == len(member_readback32["checks"]) == 71 and
        member_readback32["unique_blobs"] == 62 and member_readback32["mismatches"] == 0 and
        member_readback32["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback32["checks"]) == 1995998 and
        len({x["path"] for x in member_readback32["checks"]}) == 71 and
        len({x["pin"]["git_blob"] for x in member_readback32["checks"]}) == 62 and
        all(x["whole_bytes_matched"] is True for x in member_readback32["checks"]) and
        sum(1 for x in member_readback32["checks"] if x["path"].endswith(".olean")) == 6 and
        member_readback32["original_job_log_requests"] == 1 and member_readback32["compiler_replays"] == 0 and
        member_readback32["physical_checkpoint"]["commit"] == adoption32["physical_checkpoint"]["commit"] and
        custody32["current_member_readback"] == m["baseline"]["native32_member_readback"] and
        custody32["physical_checkpoint"] == member_readback32["physical_checkpoint"] and
        custody32["physical_readback"] == member_readback32["physical_readback"] ==
            m["baseline"]["native32_raw_evidence_checkpoint_readback"] and
        custody32["complete_current_member_access"] is True and
        custody32["documents"]["inventory"] == member_readback32["inventory"] == adoption32["inventory"] and
        custody32["original_job_log_receipt"] == m["baseline"]["native32_original_log_receipt"] and
        custody32["original_job_log"] == original_log_receipt32["log"] and
        custody32["original_endpoint_requests"] == 1 and custody32["old_original_endpoint_requests"] == 0 and
        adoption32["custody"] == m["baseline"]["native32_custody"],
        "All71 original members fully matched through exact whole_bytes_matched and physical_checkpoint selectors")
    raw_path_readback32 = json.loads(get_blob(m["baseline"]["native32_raw_evidence_checkpoint_readback"]))
    require(raw_path_readback32["status"] == "ALL_PATHS_MATCH" and raw_path_readback32["mismatches"] == 0 and
        raw_path_readback32["commit"] == member_readback32["physical_checkpoint"]["commit"] and
        raw_path_readback32["tree"] == member_readback32["physical_checkpoint"]["tree"] and
        raw_path_readback32["parent"] == member_readback32["physical_checkpoint"]["parent"] and
        raw_path_readback32["paths"] == len(raw_path_readback32["checks"]) and
        all(x["matched"] is True for x in raw_path_readback32["checks"]),
        "Whole exact original physical path readback")
    raw_member_paths32 = {x["path"]: x["sha"] for x in raw_path_readback32["checks"]}
    require(all(raw_member_paths32.get("research/checkpoints/494839-finite196-native32/original/" + x["path"]) == x["pin"]["git_blob"]
            for x in member_readback32["checks"]),
        "Every whole-read original member has its exact immutable physical placement")
    authority_readback32 = json.loads(get_blob(m["baseline"]["native32_adoption_checkpoint_readback"]))
    require(authority_readback32["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback32["status"] == "ALL_PATHS_MATCH" and
        authority_readback32["commit"] == m["baseline"]["native32_adoption_checkpoint"] and
        authority_readback32["mismatches"] == 0 and
        authority_readback32["paths"] == len(authority_readback32["checks"]) and
        all(x["matched"] is True for x in authority_readback32["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback32["checks"])
            for name in ("actual192","current1125","native32_adoption","native32_ratification","native32_adopter_actual_receipt","native32_observer_actual_receipt","native32_first_invalid_observer_history","native32_first_invalid_observer_receipt","native32_first_invalid_observation","native32_first_invalid_observer_entry","native32_observer_repair_inverse")),
        "Whole physical CP749 publication of the exact adopted authority")
    require(current32["excluded_source_ids"] == prior_manifest34["current_consumption"]["excluded_source_ids"] and
        prior_manifest34["current_consumption"]["authority"] == m["baseline"]["current1125"] and
        prior_manifest34["current_consumption"]["count"] == 1125,
        "Complete current1125 exclusion set")
    providers = providers33["providers"]

    zero33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_closure"]))
    require(zero33 == json.loads(r"""{"schema":"P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","status":"CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE","origin":{"run_id":53244583877,"job_id":164887472710,"head":"c7d813152210987f2211b5e3c85e12461c44b8c2","stage":"cd852e5fc8fb3dc24735437fd6c4732e1b4a9be6","attempt":1,"run_number":1},"publisher":{"entry":{"git_blob":"d4082a75720b39811ca9758313562dc27689fd49","bytes":1963,"sha256":"6573788da4a82f744a5424bc02f91065a4d0a59194a74ec0f148b951f34b297f"},"result":{"git_blob":"02b55a1a2619627ee18a85eefdf25e21a90fa262","bytes":349,"sha256":"c7d753fd2697c17bb79fd15497029f163e26225a6b6424408ca9fc16bf6cc7dc"},"receipt":{"git_blob":"d8f0b5f59c3462a7de1cbc72a1275c89e534f81b","bytes":876,"sha256":"02a451fa5799047adb9517f489f948ed2ded645b325321a9753aad95c7d6d952"}},"original":{"result":{"git_blob":"144a30582ac9a233bc6a6929f7ee90ea210e0ba9","bytes":1107,"sha256":"46d4efa74b3ed3f0e4ca99e9754d2b89c462c00d422e4fc7abef461ebd7128a7"},"inventory":{"git_blob":"7caf0eafdbe8ad88e144961933900b07456536fd","bytes":1214,"sha256":"3f7c030a055c6c93c88e53371e91008b9767f2c351081e2a94496596af05e9f7"},"raw_tree":"3083e5cce2d340a4b13cc888a3d1324d480498e7","log":{"git_blob":"f754f9d236244010623ce4d66cda9cc7bccb69a9","bytes":8848,"sha256":"6f2d6e93e2a37ee6078d243e5f50296ec28f11e65b1ee41cb81601dabf46845d"},"log_entry":{"git_blob":"c4957eed4f3d9e0e51775602ca52a7efb0451d4c","bytes":510,"sha256":"b5aa9ce3d284ca585d473ca9c945dd80c88227e313d8088d4655f1332866d042"},"log_receipt":{"git_blob":"781395a27faf51bef5996460d892031f9fafd6c4","bytes":689,"sha256":"da22aab633a0e4f81283d98ebe94f93309bab2698ba896c20700cc64dab6c051"},"files":[{"path":"ACTIVATE.json","pin":{"git_blob":"2b6695e212a5c2af73f8ceb608a621deaed78236","bytes":1247,"sha256":"63154ef85210b71810d73d0f81fe9be3bafa2ae4428041573fda646c33d7c767"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"c56cad2314940fb1c27ed618dd0f18d8e5c5f9ed","bytes":1306,"sha256":"365b8ef72ac8c695ed1294aa65105e3a756b075ee93194b196b57292ac4a93aa"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"45221245c21cdacdc23cac6e577b0dd59d255cee","bytes":1066,"sha256":"0fe4efb2b99a7d8cdb0d4786860a24db416d3872f8819e159e84953bd2efbc2f"}}]},"failure":{"automatic_retry_allowed":false,"consumed_markers":[],"error_type":"RuntimeError","message":"First189 complete provider rows literal plus three exact source/type-qualified object rows","traceback":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3957, in <module>\n    exit_code = main()\n                ^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3811, in main\n    m, providers = validate_inputs()\n                   ^^^^^^^^^^^^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3513, in validate_inputs\n    require(providers33[\"schema\"] == \"P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1\" and\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 26, in require\n    if not value: raise RuntimeError(message)\n                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^\nRuntimeError: First189 complete provider rows literal plus three exact source/type-qualified object rows\n"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false}],"execution":{"publisher_invocations":1,"controller_workflow_runs":1,"runtime_install_invocations":0,"prior_provider_compiler_invocations":0,"source_compiler_invocations":0,"imported_type_invocations":0,"original_log_requests":1,"actual_observer_invocations":0,"actual_adopter_invocations":0},"unchanged_authority":{"providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"object_bytes":103566304,"provider_count":192,"source_identity_count":1125},"new_adoption_created":false,"comparisons":14,"mismatches":0,"checks":[{"name":"actual original run and head","ok":true},{"name":"actual three-member inventory","ok":true},{"name":"whole exact original files","ok":true},{"name":"raw tree exactly original inventory","ok":true},{"name":"activation full value preserved under canonical serialization","ok":true},{"name":"original consumed markers empty","ok":true},{"name":"failure exact validation branch","ok":true},{"name":"validation before runtime, object restore and source loop","ok":true},{"name":"all fixed five source identities remain outside consumed1125","ok":true},{"name":"actual original-log request once","ok":true},{"name":"actual publisher once","ok":true},{"name":"existing authority exact unchanged","ok":true},{"name":"actual outer key differs from failed controller","ok":true},{"name":"no restored binary or source output in actual preserved inventory","ok":true}],"repair_obligation":"Correct only the erroneous outer prior185 key to actual prior189 in a fresh controller route; preserve nested historical prior185. The five untouched source bytes remain eligible for their first actual source entries. Native33 is closed and must never be replayed.","mathematical_status":"No new Lean result. Original196 and unrestricted original all-N DFA remain open."}"""),
        "Complete Root-closed Native33 zero-entry history remains exact")
    require(zero33["schema"] == "P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1" and
        zero33["status"] == "CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE" and
        zero33["mismatches"] == 0 and zero33["new_adoption_created"] is False and
        zero33["unchanged_authority"] == {"providers":m["baseline"]["actual192"],
            "current":m["baseline"]["current1125"],"adoption":m["baseline"]["native32_adoption"],
            "ratification":m["baseline"]["native32_ratification"],"object_bytes":103566304,
            "provider_count":192,"source_identity_count":1125} and
        zero33["execution"] == json.loads(r"""{"publisher_invocations":1,"controller_workflow_runs":1,"runtime_install_invocations":0,"prior_provider_compiler_invocations":0,"source_compiler_invocations":0,"imported_type_invocations":0,"original_log_requests":1,"actual_observer_invocations":0,"actual_adopter_invocations":0}"""),
        "Native33 has zero source/type/provider/runtime entries and no authority mutation")
    original_manifest33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_original_manifest"]))
    failure33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_failure"]))
    result33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_result"]))
    inventory33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_inventory"]))
    log_receipt33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_original_log_receipt"]))
    require(original_manifest33["build_order"] == prior_manifest34["build_order"] and
        original_manifest33["public_type_audits_by_module"] == prior_manifest34["public_type_audits_by_module"] and
        original_manifest33["counts"] == prior_manifest34["counts"] and
        zero33["source_dispositions"] == [{"index":i,"module":t["module"],"source":t["source"],
            "status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,
            "imported_type_invocations":0,"consumed":False} for i,t in enumerate(prior_manifest34["build_order"])] and
        all(t["source"]["git_blob"] not in current32["excluded_source_ids"] for t in prior_manifest34["build_order"]),
        "The same five exact source/type identities remain unconsumed")
    require(failure33 == zero33["failure"] and failure33["consumed_markers"] == [] and
        zero33["original"]["result"] == m["baseline"]["native33_zero_entry_result"] and
        zero33["original"]["inventory"] == m["baseline"]["native33_zero_entry_inventory"] and
        result33["controller"] == m["baseline"]["native33_zero_entry_original_controller"] and
        result33["manifest"] == m["baseline"]["native33_zero_entry_original_manifest"] and
        result33["raw_tree"] == inventory33["raw_tree"] == zero33["original"]["raw_tree"] and
        inventory33["files"] == zero33["original"]["files"] and
        inventory33["file_count"] == 3 and inventory33["total_bytes"] == 3619 and
        [x["path"] for x in inventory33["files"]] == ["ACTIVATE.json","ACTIVATION_CUSTODY.json","CONTROLLER_FAILURE.json"] and
        log_receipt33["actual_requests"] == 1 and log_receipt33["log"] == zero33["original"]["log"] and
        zero33["original"]["log_receipt"] == m["baseline"]["native33_zero_entry_original_log_receipt"],
        "Exact original pre-source failure, membership and sole saved log custody")

    adoption34 = json.loads(get_blob(m["baseline"]["native34_adoption"]))
    require(adoption34["schema"] == "P196_FINITE196_NATIVE34_ROOT_ADOPTION_V1" and
        adoption34["status"] == "VERIFIED_COMPLETE_NATIVE34_PARTITION" and
        adoption34["origin"] == json.loads(r"""{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","attempt":1,"run_number":1}""") and
        adoption34["prior_actual192"] == m["baseline"]["actual192"] and
        adoption34["prior_adoption"] == m["baseline"]["native32_adoption"] and
        adoption34["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption34["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption34["findings"] == [] and adoption34["complete_batch"] is True and
        adoption34["comparisons"] == 826 and
        len(adoption34["source_and_type_admissions"]) == 3 and
        len(adoption34["consumed"]) == 5 and len(adoption34["rejected_sources"]) == 2 and
        adoption34["uninvoked"] == adoption34["unresolved_sources"] == adoption34["no_source_entry"] == [] and
        adoption34["original_provider_count"] == 192 and adoption34["provider_count_after_admission"] == 195 and
        adoption34["prior_provider_scopes_unchanged"] is True and adoption34["provider_recompilations"] == 0 and
        adoption34["new_original_object_bytes"] == 2124296 and
        adoption34["binary_full_readback"] == m["baseline"]["native34_member_readback"],
        "Exact actual Native34 three-admission five-consumed mixed partition")
    require(adoption34["source_dispositions"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}]""") and
        adoption34["consumed"] == [row for row in adoption34["source_dispositions"] if row["consumed"] is True] and
        adoption34["rejected_sources"] == [adoption34["source_dispositions"][i] for i in [3,4]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption34["rejected_sources"]) and
        [row["index"] for row in adoption34["source_and_type_admissions"]] == [0,1,2] and
        all(row["module"] == prior_manifest34["build_order"][i]["module"] and
            row["source"] == prior_manifest34["build_order"][i]["source"]
            for i,row in enumerate(adoption34["source_dispositions"])),
        "Complete original five-source partition; exact three passes and two consumed rejects")
    scope_fields34 = json.loads(r"""["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"]""")
    expected_scopes34 = json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"driver":{"git_blob":"ee6ae840bc1392183d15b90b716266abd00fba7e","bytes":2598,"sha256":"ff02c62523b3a570185b3c6ee44886c1cd8287beb2c0b8e02cd22f08770e5a79"},"source_API":{"git_blob":"847ec6268635137919916d432df8f110bf371452","bytes":416883,"sha256":"8cc00208f8882cce3f6d57c5de8006bc9e04253e51ec44338237152a44b11de1"},"source_peer":{"git_blob":"e81a43e4a6fdf78b2cff7d8d06647e129dd40af6","bytes":8866,"sha256":"3d8038860126978c11bf896bd1e9e76c491cb8278886b739a318461c07e71c66"},"imports":["P196.OriginalMotifNineRightCore","P196.OriginalMotifNineCoreBirth","P196.OriginalMotifNineReturnSigns"],"public_types":3,"ordered_source_audits":["P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts","P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification","P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification"],"ordered_type_audits":["P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts","P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification","P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":1514544,"git_blob":"4e7396741b60eb8ab1063bd86914944e7612a555","sha256":"2dc3c9ebc8a853c60ed42a33139317dbd415f6947a45029c1ca38bcbdc1d7043"},"object_member":{"path":"source_0/OriginalMotifNineProductiveContraction.olean","pin":{"git_blob":"4e7396741b60eb8ab1063bd86914944e7612a555","bytes":1514544,"sha256":"2dc3c9ebc8a853c60ed42a33139317dbd415f6947a45029c1ca38bcbdc1d7043"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"874505ad9d3870e42f497f6620f4cd9183fe92ae","bytes":17344,"sha256":"dfc39539f4cd1f0112cff339ca0271a60d8609670e4111a022fb4b90795f8335"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"47479179b74ce7c6467266c9b710b0d16a00cbed","bytes":3203,"sha256":"cffc738da7232ef59364c4e5ecd45198486ce5b09c7ba4b116991ff50ddcc22a"},"started":{"git_blob":"7eb0b55c8d8283c425537c7330379cddf0a73f8c","bytes":379,"sha256":"da684da033d7b2dbb0954f5e0ef8edab43fc885b1b9c929e47726f9f9dace2c3"},"source_receipt":{"git_blob":"a38f888592de78cb6db759144d014bf926577b6d","bytes":1854,"sha256":"ec6239398783a9cc1734a2d5150a88904c7e8aabd62f3cfea466831e439981f2"},"qualified_receipt":{"git_blob":"bfbfc789287df071cb451611f166a18f8c9b9df1","bytes":4505,"sha256":"758fc8e93191ec46cbbc7538556dac70cdedef7864bbb7b7da5a76ca20e1693e"},"source_stdout":{"git_blob":"cd50ce6493c54698b0a6333764c08a77d2ad7f4b","bytes":789,"sha256":"35b96c9b201a4389dbf340dd81fc4c24985bb94ab2052d7f1ade837961a42d7b"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"e05a30fea996b234962f7867ac066fbad5b140ae","bytes":829,"sha256":"1a5cfdefe4069600a05cd06f6686c159e42165e21752894f20be29aeb66700fe"},"type_receipt":{"git_blob":"a3b3bd305d4f80850110129eb4d3423c78a40926","bytes":1969,"sha256":"67ffb5bfed95bb5885e0ba2cef5e4546922d8fec1d60f005252ed4cbeba7d3f2"},"type_stdout":{"git_blob":"b7d9f064cb8cc24ef6dd8b73cf12c6ebe834683d","bytes":3104,"sha256":"ff1b43d5169ce7c5d612662a0999e3f61396a05c214b3df55c258b55e9a2eda9"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","attempt":1,"run_number":1}},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"driver":{"git_blob":"618aab340457cb1b134aafa8ad92351696544c68","bytes":1110,"sha256":"5d8ae59f8182f12149868e6b0ec6a4d81198e0d45c55a55fdd1d623ca4deb3c1"},"source_API":{"git_blob":"d5f5c3c299be7bbc02cabb306eddbd729461d037","bytes":109025,"sha256":"8f009a59c0a32443e0687091a659bb6b296b16239c09a4a9e8315260f0f1213e"},"source_peer":{"git_blob":"0b454edf7f66e0a5fd664305fa3c486b14dd5616","bytes":7362,"sha256":"95a88dab5bb54344ec3f6d7f3c2cb45a6c0ec835a64ef42f2b372b7608a90923"},"imports":["P196.OriginalMotifNineLongCapEscape","P196.OriginalMotifNineRightCore"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return","P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return"],"ordered_type_audits":["P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return","P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return","axioms":["propext","Classical.choice","Quot.sound"]}],"object":{"bytes":176824,"git_blob":"fa04816786a99325bd29209c2832e8dd3f97065d","sha256":"4dafd02935928ca7086ee480cf4b8cfdc058526943ddf081277a26d31fa206b7"},"object_member":{"path":"source_1/OriginalMotifNineLongCapReturnedObstruction.olean","pin":{"git_blob":"fa04816786a99325bd29209c2832e8dd3f97065d","bytes":176824,"sha256":"4dafd02935928ca7086ee480cf4b8cfdc058526943ddf081277a26d31fa206b7"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"f762c3fc878adbeb6158f1c0312aae3ca9313f70","bytes":17352,"sha256":"d1ca7ebe02dd29c3f33a9dc882a034b7a0b8dc4ac2a4fd6b8120fb3b28c293ff"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"f2602fd27cd5e3eef15d7f35a5c9759cefa1be0c","bytes":2966,"sha256":"61eb6d65d7fe0c2e6a1f9d4cb5a6544baaaac970a4accb02a72a4996b4e0dc49"},"started":{"git_blob":"18c1c348c1fc724e862f4a1f04360c0678235fa6","bytes":383,"sha256":"64de5d5d78adef3556e078d56fc253bf3c9fe0698bb5e88459114de1acfb0d88"},"source_receipt":{"git_blob":"3aac2be735fad3be6db9af9ac4a7970e76cd37b5","bytes":1620,"sha256":"e675ad813542a359b00ebbd5dc000f5db7489da1da24cd045239c192ee39bb2d"},"qualified_receipt":{"git_blob":"d8161dc03b63976bc518752bd12dee6da80ca2aa","bytes":4011,"sha256":"f754f48a0d587fbc429bcf0efe39fa8eb88d1d76be35cd2fbadd3ba5b5b729aa"},"source_stdout":{"git_blob":"ba1f98d0af57b26f141dfcc54c52a045e561996f","bytes":284,"sha256":"bd085b4928b4ae56416a9cbaadc4ecbc54acf8f16a6ee18696c12a198452210e"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"ddb65b2fbbc8ebb1c399f4ddb53e2ede591ac688","bytes":834,"sha256":"f6bbab77df9a9e5b20d2a32c1c7b962b58a7c6a778c91b2bb03a0fb127efb037"},"type_receipt":{"git_blob":"94c321eafaef35f14c4d7a19b85b8d250a7b9f9b","bytes":1737,"sha256":"53443798dc346c97b88c36a89e80f17ccb808799b83c6806357b3b2ca9501ba9"},"type_stdout":{"git_blob":"ba1f98d0af57b26f141dfcc54c52a045e561996f","bytes":284,"sha256":"bd085b4928b4ae56416a9cbaadc4ecbc54acf8f16a6ee18696c12a198452210e"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","attempt":1,"run_number":1}},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"driver":{"git_blob":"538f94b515410f82c93a8aeb0a41909b4846c357","bytes":1398,"sha256":"e694da07b9e79cb0e7c35a2aacc07121f8587e56ad79ffce5b6f4d2804cd4771"},"source_API":{"git_blob":"31d024c07aa6568aca15a5784ddf4e204e5d944d","bytes":87930,"sha256":"bb66d299a694cb65fd2ec793f88bb170e188c819cdfe81892d21bd39be0cb702"},"source_peer":{"git_blob":"bcca41e0c66874afa54a58556a4a7b662e927bbc","bytes":8242,"sha256":"b7bf92d0ab0537995c8abdea4f362176feca3935a29949fd8bfadb6c10270973"},"imports":["P196.OriginalMotifScalarSignDebtCountersegments"],"public_types":2,"ordered_source_audits":["P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling","P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling"],"ordered_type_audits":["P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling","P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling","axioms":["propext","Quot.sound"]}],"object":{"bytes":432928,"git_blob":"a7cf6826aa06f0fb0c2d07b3645d069a5364ccd2","sha256":"3dd45fbec1eaed7f59824db37ad20b9fc3dc2f092cb11b8c733aa787b6231741"},"object_member":{"path":"source_2/OriginalMotifScalarRightPeelObstruction.olean","pin":{"git_blob":"a7cf6826aa06f0fb0c2d07b3645d069a5364ccd2","bytes":432928,"sha256":"3dd45fbec1eaed7f59824db37ad20b9fc3dc2f092cb11b8c733aa787b6231741"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"56023c484911ecb15ee8d1e55e61f89b00561649","bytes":17344,"sha256":"353ad8c0f29b97beac511e146ed3c2c3aa1a70df20e1bc8f89e16d0c1bd5bb4c"}},"scope":"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.","evidence":{"consumed":{"git_blob":"134187393e37391312a397e089158b24cb4055e2","bytes":2948,"sha256":"118a74354c4b0ae1ae4693fb54409ceea89c250de3b4522d981029cce309529c"},"started":{"git_blob":"1dfe51dca5b826d25cf3189df9ad3aa42f79860c","bytes":379,"sha256":"7a109f1274f2e5e797703f519f8c9a587761ec69ff2599283b86ca4aa49fd53e"},"source_receipt":{"git_blob":"5c2bd511c30f32f3d0906e970c45dd61ec4daae4","bytes":1580,"sha256":"d6847bbfc5bc23a51a21f5a49a60f1c63cf19e367d487ab515cd7632924a9e4d"},"qualified_receipt":{"git_blob":"686c15f101c46da86ad5112eb1494c83f910add2","bytes":3919,"sha256":"bfc357988b7529170233021839e40aff60cf75d4ec3954e83cc91ad47d767a0b"},"source_stdout":{"git_blob":"346d964ad329dbd0931945235602aeb7532e7eef","bytes":601,"sha256":"c5ac31eaff42b01ade82b4689932c3228107e7e32d11d6786aed8942da7cf66d"},"source_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"type_entry":{"git_blob":"54521038478c3180d2146ec6b6aaf186b1db2756","bytes":830,"sha256":"72ec01b93f9a09f0e27e59c9c136e577367a888ac0e6260a85a39b66e1f88a5d"},"type_receipt":{"git_blob":"8687a0ff7bb902add7f4c39b2fee312847a47460","bytes":1697,"sha256":"72a966c1bc03a9523931a3fdbabc7ad71abe6d71e7e8b3c64d0b3842db295f52"},"type_stdout":{"git_blob":"c10897827f970a803611086fd6d817b5efb829da","bytes":637,"sha256":"43ad179bdacf9fc68f5f901f4471ad022a373ea3274b2bfb3310a100f909f8c4"},"type_stderr":{"git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"}},"original_run":{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","attempt":1,"run_number":1}}]""")
    require([{k: row[k] for k in scope_fields34} for row in adoption34["source_and_type_admissions"]] == expected_scopes34 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption34["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption34["source_and_type_admissions"]) and
        sum(row["public_types"] for row in adoption34["source_and_type_admissions"]) == 7 and
        sum(len(row["ordered_type_audits"]) for row in adoption34["source_and_type_admissions"]) == 7 and
        sum(row["object"]["bytes"] for row in adoption34["source_and_type_admissions"]) == 2124296,
        "Exact complete source/type/API/peer/import/object/ordered-axiom scope")
    for admitted34 in adoption34["source_and_type_admissions"]:
        target34 = prior_manifest34["build_order"][admitted34["index"]]
        require(admitted34["module"] == target34["module"] and admitted34["source"] == target34["source"] and
            admitted34["driver"] == target34["public_type_audit"]["source"] and
            admitted34["source_API"] == target34["api"] and admitted34["source_peer"] == target34["peer"] and
            admitted34["imports"] == target34["imports"] and
            admitted34["public_types"] == target34["public_type_audit"]["public_type_count"] and
            admitted34["ordered_source_audits"] == target34["audits"],
            "Admitted source/type scopes match the complete original Native34 frozen manifest")
    require(adoption34["observer_execution"] == json.loads(r"""{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1}""") and
        adoption34["actual_observer_invocations"] == adoption34["complete_results"] ==
            adoption34["valid_results"] == adoption34["original_job_log_requests"] == 1 and
        adoption34["prior_native32_observer_execution"] == adoption32["observer_execution"] and
        adoption34["prior_native32_ratification"] == m["baseline"]["native32_ratification"] and
        adoption34["prior_native32_data_adopter_history"] == json.loads(r"""{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"7522c309ebedf79ca7b0fb92453610c7a1d438d6","bytes":2708,"sha256":"6b2a1ea0029add48a92fdeabd3638c054d764f45c73b06a4a8cbf938be4afd0c"}}""") and
        adoption34["prior_native32_publication_history"] == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"publisher_entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"actual_receipt_schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"initial_stage_checkpoint":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","initial_stage_readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"actual_activation_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_activation_head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"returned_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."}""") and
        adoption34["prior_native32_observer_history"] == json.loads(r"""{"first_invalid":{"history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"comparisons":874,"findings":12,"actual_observer_invocations":1,"complete_results":1,"valid_results":0},"source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"valid_result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"},"valid_receipt":{"git_blob":"88c976100f1711043b91ef99aa58205f5a3cccae","bytes":3566,"sha256":"cc4d81eba1bcc0725956b26688a386be1b1b4fd635c038e4bffbc800702e6457"},"valid_entry":{"git_blob":"b02f8308f123675dbdd2d8efc7951e43a784f068","bytes":1324,"sha256":"4618de5ee9befddce35190b7e3ad66ebef5e7cf274c53927f6dfcd19da965a78"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"origin":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1},"repair_inverse":{"git_blob":"f27e7d606a9dee0e36bde6786f999b03626605a0","bytes":62163,"sha256":"8ac2b3594bdedfd70869f281a682d41418f73490fd5197f221a1533f4511c86b"}}"""),
        "One current observation and log; complete earlier Native32 two-complete one-valid history")
    for old_history_key, old_history_value in adoption32.items():
        if old_history_key.startswith("prior_native"):
            require(adoption34[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption34["prior_native33_zero_entry_history"] ==
        {"closure":m["baseline"]["native33_zero_entry_closure"],"history":zero33} and
        zero33["new_adoption_created"] is False,
        "Native33 remains a separate zero-entry history without an invented adoption")
    current34 = json.loads(get_blob(m["baseline"]["current1130"]))
    ids34 = sorted(set(current32["excluded_source_ids"] +
        [row["source"]["git_blob"] for row in adoption34["consumed"]]))
    require(current34["schema"] == "P196_CURRENT_ORIGINAL1130_CONSUMPTION_V1" and
        current34["status"] == "ROOT_ADOPTED_CURRENT_EXACT1130" and
        current34["prior_context"] == m["baseline"]["current1125"] and current34["prior_count"] == 1125 and
        current34["native34_adoption"] == m["baseline"]["native34_adoption"] and
        current34["native34_observation"] == adoption34["observer_result"] and
        current34["count"] == 1130 and current34["count"] == 1130 and
        current34["excluded_source_ids"] == ids34 and len(set(ids34)) == 1130 and
        current34["entered_native34"] == adoption34["consumed"] and current34["entered_native34_count"] == 5 and
        current34["native34_uninvoked"] == current34["native34_unresolved"] == current34["native34_no_source_entry"] == [],
        "Exact previous1125 plus five genuinely consumed original source identities")
    providers35 = json.loads(get_blob(m["baseline"]["actual195"]))
    require(providers35["schema"] == "P196_ACTUAL195_QUALIFIED_PROVIDER_TABLE_V1" and
        providers35["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE34_PARTITION_ADOPTED" and
        providers35["retained_actual192"] == m["baseline"]["actual192"] and
        providers35["adoption"] == m["baseline"]["native34_adoption"] and
        providers35["current1130"] == m["baseline"]["current1130"] and
        providers35["providers"][:192] == providers33["providers"] and
        providers35["providers"][192:] == adoption34["source_and_type_admissions"] and
        len(providers35["providers"]) == 195 and
        len(providers35["providers"]) == 195 and
        sum(row["object"]["bytes"] for row in providers35["providers"]) == 105690600 and
        providers35["counts"] == json.loads(r"""{"prior_qualified":192,"new_source_and_type_admissions":3,"providers":195,"total_object_bytes":105690600,"new_object_bytes":2124296,"new_public_types":7,"new_ordered_audits":7}""") and
        providers35["binary_full_readback"] ==
            {"prior192":providers33["binary_full_readback"],"native34":adoption34["binary_full_readback"]},
        "First192 complete provider rows literal plus three exact source/type-qualified object rows")
    ratification34 = json.loads(get_blob(m["baseline"]["native34_ratification"]))
    require(ratification34["schema"] == "P196_NATIVE34_ROOT_RATIFICATION_V1" and
        ratification34["status"] == "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and
        ratification34["prior_authority"] ==
            {"providers":m["baseline"]["actual192"],"current":m["baseline"]["current1125"],
             "adoption":m["baseline"]["native32_adoption"],"ratification":m["baseline"]["native32_ratification"]} and
        ratification34["actual_authority"] ==
            {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],
             "adoption":m["baseline"]["native34_adoption"]} and
        ratification34["counts"] == json.loads(r"""{"prior_providers":192,"admitted":3,"providers":195,"entered":5,"rejected":2,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1130,"new_public_types":7,"new_ordered_audits":7,"object_bytes":105690600}""") and
        ratification34["execution"] == json.loads(r"""{"publisher":1,"native":1,"source":5,"imported_type":3,"original_job_log":1,"observer_invocations":1,"observer_completions":1,"valid_observations":1,"data_adopter":1}""") and
        ratification34["admitted"] == adoption34["source_and_type_admissions"] and
        ratification34["rejected"] == adoption34["rejected_sources"] and
        ratification34["historical_native33_zero_entry"] == m["baseline"]["native33_zero_entry_closure"] and
        ratification34["origin"] == json.loads(r"""{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","activation":{"git_blob":"7b843aefc47902e7a1458f57fd3c3e1cd86a4a6d","bytes":1247,"sha256":"90cfaa914e493fcd78e228db719c63cd4d8b55bf3544f742677a449ea8beb20f"}}""") and
        ratification34["actual_evidence"] == json.loads(r"""{"result":{"git_blob":"3e871892a2eb7e6dd387db65398384624cd97bdd","bytes":1109,"sha256":"d440ac4466bd4db4c0127a5c336fce6ab50e295afceda4bf2558b50ad539e711"},"inventory":{"git_blob":"b943bc774fe6d48fe13399ac8e503443df0a5c97","bytes":16713,"sha256":"c6f53a2e0f59d3f22422f71ed13accebe3a74b495c9d62c2361cccf47a235e41"},"batch":{"git_blob":"422491621de622f301903d769274b7355c6fb731","bytes":23954,"sha256":"47469a39248759d0d1c0c8ab6596cef9d9b654aad11e5d9493eb71c9bae66118"},"original_log":{"git_blob":"f23c4baca2efbf15b5ae5be44c4ba004fe5e5905","bytes":24183,"sha256":"9a647d8da0f398d368aa6a8f359544aadba66d3a315efcb09e61773b5a487458"},"original_log_receipt":{"git_blob":"7c1bb95d8e5314a046ef49da3e6d1d0be6b963d6","bytes":687,"sha256":"ee3d2b2504b5f0da8200a06b832ea2c3aaee102d3e94cd3ae2f3d6301d3bbbe1"},"whole_member_readback":{"git_blob":"4dd3404db841923d4f0a758b630483845da20120","bytes":19641,"sha256":"de5392da8a3f0b94a2656f63eed440452e498e5926faaaaca90ffc845d99e992"},"physical_checkpoint":"f619c1585de249489301914affebd67529fd4aee"}""") and
        ratification34["original196"] == json.loads("\"OPEN\"") and
        ratification34["unrestricted_all_N_DFA"] == json.loads("\"OPEN\"") and
        ratification34["closed_routes"] == json.loads("\"All34 and earlier publisher/native/source/type/original-log/observer/adopter routes closed. Immutable recorded byte reads remain available; only changed fresh sources can be considered for another native batch.\""),
        "Exact current Root ratification with the actual execution-field schema and unchanged mathematical limits")
    adopter_receipt34 = json.loads(get_blob(m["baseline"]["native34_adopter_actual_receipt"]))
    adopter_entry34 = json.loads(get_blob(m["baseline"]["native34_adopter_entry"]))
    adopter_peer34 = json.loads(get_blob(m["baseline"]["native34_adopter_peer"]))
    require(adopter_receipt34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_ADOPTER_RECEIPT_V1","status":"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION","entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"source":{"git_blob":"4f3f01d1ef4a4c5c62c18330d0371207e8f8c7ea","bytes":160985,"sha256":"4e5fd802f8bc1cdefa82219bc1aad3313b6c09b21665f83e931457dbcbef02e4"},"input":{"git_blob":"2ee00e5300135040b2f7e857eebf4f8a83f4ae94","bytes":4086092,"sha256":"ca8008c83d8919b506ec3770fec60d5c88929244d2efc000eec1838976e880c5"},"Root_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_adopter_invocations":1,"completed_adopter_invocations":1,"counts":{"prior_providers":192,"admitted":3,"providers":195,"entered":5,"rejected":2,"uninvoked":0,"unresolved":0,"no_source_entry":0,"exclusions":1130,"new_public_types":7,"new_ordered_audits":7},"documents":{"adoption":{"git_blob":"8165ae6057d58b97b9396f20ee3917bb332d1dcc","bytes":106731,"sha256":"b9e779448ed44ba629f2a54e85ac6828eba22bf1a7505d6167086f75f4b275ca"},"current":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"}},"actual_native_or_observer_invocations":0,"actual_original_endpoint_requests":0}""") and
        adopter_entry34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_ADOPTER_ENTRY_V1","status":"ENTERING_REVIEWED_DATA_ADOPTER_ONCE","source":{"git_blob":"4f3f01d1ef4a4c5c62c18330d0371207e8f8c7ea","bytes":160985,"sha256":"4e5fd802f8bc1cdefa82219bc1aad3313b6c09b21665f83e931457dbcbef02e4"},"bindings":{"git_blob":"66ccb2862b9d1c30a65235f8a77f815a959ad3a1","bytes":60962,"sha256":"147abe452047d9053f67b48e07f2b7ab4e9de3be13cdc7f2116f1afd24f54b2e"},"input":{"git_blob":"2ee00e5300135040b2f7e857eebf4f8a83f4ae94","bytes":4086092,"sha256":"ca8008c83d8919b506ec3770fec60d5c88929244d2efc000eec1838976e880c5"},"Root_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_observation":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"prior_providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"prior_current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"native_invocations_authorized":0,"original_endpoint_requests_authorized":0}""") and
        adopter_receipt34["entry"] == m["baseline"]["native34_adopter_entry"] and
        adopter_receipt34["result"] == m["baseline"]["native34_adopter_result"] and
        adopter_receipt34["Root_peer"] == adopter_entry34["Root_peer"] == m["baseline"]["native34_adopter_peer"] and
        adopter_receipt34["actual_adopter_invocations"] == adopter_receipt34["completed_adopter_invocations"] == 1 and
        adopter_receipt34["documents"] ==
            {"adoption":m["baseline"]["native34_adoption"],"current":m["baseline"]["current1130"],
             "providers":m["baseline"]["actual195"]} and
        adopter_entry34["actual_observation"] == adoption34["observer_result"] and
        adopter_entry34["prior_providers"] == m["baseline"]["actual192"] and
        adopter_entry34["prior_current"] == m["baseline"]["current1125"] and
        adopter_peer34["status"] == "CLOSED_EXACT_ACTUAL_DATA_ADOPTER" and
        adopter_peer34["findings"] == [] and adopter_peer34["comparisons"] == 1567 and
        adopter_peer34["subject"]["source"] == adopter_entry34["source"] and
        adopter_peer34["subject"]["bindings"] == adopter_entry34["bindings"] and
        adopter_peer34["subject"]["input"] == adopter_entry34["input"] and
        ratification34["adopter"] == json.loads(r"""{"source":{"git_blob":"4f3f01d1ef4a4c5c62c18330d0371207e8f8c7ea","bytes":160985,"sha256":"4e5fd802f8bc1cdefa82219bc1aad3313b6c09b21665f83e931457dbcbef02e4"},"Root_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"}}"""),
        "Exactly one actual completed data-only adopter with complete unchanged result-document pins")
    observer_receipt34 = json.loads(get_blob(m["baseline"]["native34_observer_actual_receipt"]))
    observer_entry34 = json.loads(get_blob(m["baseline"]["native34_observer_entry"]))
    observation34 = json.loads(get_blob(adoption34["observer_result"]))
    require(observer_receipt34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_OBSERVER_RECEIPT_V1","status":"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","entry":{"git_blob":"5e23c273edf7402504a2c8b8be7ec5ffd9a96376","bytes":1164,"sha256":"bcf7ca0b5f463c6a216d21d756477c6b257d60dba9bc4d7e283d2438bc587939"},"result":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"actual_observer_invocations":1,"completed_observer_invocations":1,"valid_observations":1,"comparisons":826,"findings":[],"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}],"admitted_source_candidates":3,"admitted_full_type_candidates":7,"admitted_ordered_audit_candidates":7,"actual_compiler_invocations":0,"actual_original_endpoint_requests":0,"actual_adopter_invocations":0}""") and
        observer_entry34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_OBSERVER_ENTRY_V1","status":"ENTERING_REVIEWED_CURRENT_BYTE_OBSERVER_ONCE","source":{"git_blob":"757c039a5c77f2fa96421f462982375c402f8d4f","bytes":29366,"sha256":"7bbb7d014ed2b970976d8b77ab891b354cc349f1b815de64b18e769bd5d2bd94"},"plan":{"git_blob":"b66747af1020d87d76e4a6c2bdef3e364c7d620f","bytes":404664,"sha256":"da0078fc92ff09d96a1550843f64e2d64d18e3c8dd6d115b92bf95d9586b713b"},"input":{"git_blob":"f8a41047480779a0a5e254b0555695b6e1e99519","bytes":43551,"sha256":"a9c756b49d1f70635a09049d6e934277ce384ad88421ab6a01574e54f4157ec1"},"Root_peer":{"git_blob":"593b1487c3dbbd94f99d70c6070b8730b3bd1e75","bytes":2160,"sha256":"60ceac52001bd1d18046ea5c9eb909ea09cd080eee7ec2aad7a6879a491c77fe"},"whole_member_readback":{"git_blob":"4dd3404db841923d4f0a758b630483845da20120","bytes":19641,"sha256":"de5392da8a3f0b94a2656f63eed440452e498e5926faaaaca90ffc845d99e992"},"run_id":53246998944,"job_id":164895268444,"compiler_invocations_authorized":0,"old_endpoint_requests_authorized":0}""") and
        observer_receipt34["entry"] == m["baseline"]["native34_observer_entry"] and
        observer_receipt34["result"] == adoption34["observer_result"] and
        observer_receipt34["actual_observer_invocations"] ==
            observer_receipt34["completed_observer_invocations"] == observer_receipt34["valid_observations"] == 1 and
        observer_entry34["source"] == adoption34["observer"] == m["baseline"]["native34_observer"] and
        observer_entry34["plan"] == adoption34["observer_plan"] == m["baseline"]["native34_observer_plan"] and
        observer_entry34["input"] == adoption34["observer_input"] == m["baseline"]["native34_observer_input"] and
        observer_entry34["Root_peer"] == adoption34["observer_peer"] == m["baseline"]["native34_observer_peer"] and
        observer_entry34["whole_member_readback"] == m["baseline"]["native34_member_readback"] and
        ratification34["observer"] == json.loads(r"""{"source":{"git_blob":"757c039a5c77f2fa96421f462982375c402f8d4f","bytes":29366,"sha256":"7bbb7d014ed2b970976d8b77ab891b354cc349f1b815de64b18e769bd5d2bd94"},"plan":{"git_blob":"b66747af1020d87d76e4a6c2bdef3e364c7d620f","bytes":404664,"sha256":"da0078fc92ff09d96a1550843f64e2d64d18e3c8dd6d115b92bf95d9586b713b"},"Root_peer":{"git_blob":"593b1487c3dbbd94f99d70c6070b8730b3bd1e75","bytes":2160,"sha256":"60ceac52001bd1d18046ea5c9eb909ea09cd080eee7ec2aad7a6879a491c77fe"},"entry":{"git_blob":"5e23c273edf7402504a2c8b8be7ec5ffd9a96376","bytes":1164,"sha256":"bcf7ca0b5f463c6a216d21d756477c6b257d60dba9bc4d7e283d2438bc587939"},"result":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"receipt":{"git_blob":"8a396962874ef27d826b979784de043f551b7996","bytes":2730,"sha256":"d95881d0a79e9ea52a814ade0b7c95fe183664c8a0b8ebc1d696bd900fbe7c28"}}""") and
        observation34["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        observation34["comparisons"] == 826 and observation34["findings"] == [] and
        observation34["complete_batch"] is True and observation34["all_current_members_read"] is True and
        observation34["restored_providers"] == 192 and observation34["selected_sources"] == 5 and
        observation34["current_member_count"] == 64 and
        observation34["admitted_source_count"] == 3 and observation34["admitted_full_types"] == 7 and
        observation34["admitted_ordered_audits"] == 7 and
        observation34["source_dispositions"] == adoption34["source_dispositions"] and
        observation34["admitted_candidates"] == json.loads(r"""[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"object":{"bytes":1514544,"git_blob":"4e7396741b60eb8ab1063bd86914944e7612a555","sha256":"2dc3c9ebc8a853c60ed42a33139317dbd415f6947a45029c1ca38bcbdc1d7043"},"driver":{"git_blob":"ee6ae840bc1392183d15b90b716266abd00fba7e","bytes":2598,"sha256":"ff02c62523b3a570185b3c6ee44886c1cd8287beb2c0b8e02cd22f08770e5a79"},"public_type_count":3,"ordered_audits":["P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts","P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification","P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification","axioms":["propext","Classical.choice","Quot.sound"]}],"source_receipt":{"git_blob":"a38f888592de78cb6db759144d014bf926577b6d","bytes":1854,"sha256":"ec6239398783a9cc1734a2d5150a88904c7e8aabd62f3cfea466831e439981f2"},"qualified_receipt":{"git_blob":"bfbfc789287df071cb451611f166a18f8c9b9df1","bytes":4505,"sha256":"758fc8e93191ec46cbbc7538556dac70cdedef7864bbb7b7da5a76ca20e1693e"},"type_receipt":{"git_blob":"a3b3bd305d4f80850110129eb4d3423c78a40926","bytes":1969,"sha256":"67ffb5bfed95bb5885e0ba2cef5e4546922d8fec1d60f005252ed4cbeba7d3f2"},"object_member":{"path":"source_0/OriginalMotifNineProductiveContraction.olean","pin":{"git_blob":"4e7396741b60eb8ab1063bd86914944e7612a555","bytes":1514544,"sha256":"2dc3c9ebc8a853c60ed42a33139317dbd415f6947a45029c1ca38bcbdc1d7043"}},"type_object_member":{"path":"source_0_public_types/Audit.olean","pin":{"git_blob":"874505ad9d3870e42f497f6620f4cd9183fe92ae","bytes":17344,"sha256":"dfc39539f4cd1f0112cff339ca0271a60d8609670e4111a022fb4b90795f8335"}},"qualification":"Actual fresh source PASS plus full imported-type PASS; copied provider scopes unchanged."},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"object":{"bytes":176824,"git_blob":"fa04816786a99325bd29209c2832e8dd3f97065d","sha256":"4dafd02935928ca7086ee480cf4b8cfdc058526943ddf081277a26d31fa206b7"},"driver":{"git_blob":"618aab340457cb1b134aafa8ad92351696544c68","bytes":1110,"sha256":"5d8ae59f8182f12149868e6b0ec6a4d81198e0d45c55a55fdd1d623ca4deb3c1"},"public_type_count":2,"ordered_audits":["P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return","P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return"],"printed_axioms":[{"declaration":"P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return","axioms":["propext","Classical.choice","Quot.sound"]},{"declaration":"P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return","axioms":["propext","Classical.choice","Quot.sound"]}],"source_receipt":{"git_blob":"3aac2be735fad3be6db9af9ac4a7970e76cd37b5","bytes":1620,"sha256":"e675ad813542a359b00ebbd5dc000f5db7489da1da24cd045239c192ee39bb2d"},"qualified_receipt":{"git_blob":"d8161dc03b63976bc518752bd12dee6da80ca2aa","bytes":4011,"sha256":"f754f48a0d587fbc429bcf0efe39fa8eb88d1d76be35cd2fbadd3ba5b5b729aa"},"type_receipt":{"git_blob":"94c321eafaef35f14c4d7a19b85b8d250a7b9f9b","bytes":1737,"sha256":"53443798dc346c97b88c36a89e80f17ccb808799b83c6806357b3b2ca9501ba9"},"object_member":{"path":"source_1/OriginalMotifNineLongCapReturnedObstruction.olean","pin":{"git_blob":"fa04816786a99325bd29209c2832e8dd3f97065d","bytes":176824,"sha256":"4dafd02935928ca7086ee480cf4b8cfdc058526943ddf081277a26d31fa206b7"}},"type_object_member":{"path":"source_1_public_types/Audit.olean","pin":{"git_blob":"f762c3fc878adbeb6158f1c0312aae3ca9313f70","bytes":17352,"sha256":"d1ca7ebe02dd29c3f33a9dc882a034b7a0b8dc4ac2a4fd6b8120fb3b28c293ff"}},"qualification":"Actual fresh source PASS plus full imported-type PASS; copied provider scopes unchanged."},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"object":{"bytes":432928,"git_blob":"a7cf6826aa06f0fb0c2d07b3645d069a5364ccd2","sha256":"3dd45fbec1eaed7f59824db37ad20b9fc3dc2f092cb11b8c733aa787b6231741"},"driver":{"git_blob":"538f94b515410f82c93a8aeb0a41909b4846c357","bytes":1398,"sha256":"e694da07b9e79cb0e7c35a2aacc07121f8587e56ad79ffce5b6f4d2804cd4771"},"public_type_count":2,"ordered_audits":["P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling","P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling"],"printed_axioms":[{"declaration":"P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling","axioms":["propext","Quot.sound"]},{"declaration":"P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling","axioms":["propext","Quot.sound"]}],"source_receipt":{"git_blob":"5c2bd511c30f32f3d0906e970c45dd61ec4daae4","bytes":1580,"sha256":"d6847bbfc5bc23a51a21f5a49a60f1c63cf19e367d487ab515cd7632924a9e4d"},"qualified_receipt":{"git_blob":"686c15f101c46da86ad5112eb1494c83f910add2","bytes":3919,"sha256":"bfc357988b7529170233021839e40aff60cf75d4ec3954e83cc91ad47d767a0b"},"type_receipt":{"git_blob":"8687a0ff7bb902add7f4c39b2fee312847a47460","bytes":1697,"sha256":"72a966c1bc03a9523931a3fdbabc7ad71abe6d71e7e8b3c64d0b3842db295f52"},"object_member":{"path":"source_2/OriginalMotifScalarRightPeelObstruction.olean","pin":{"git_blob":"a7cf6826aa06f0fb0c2d07b3645d069a5364ccd2","bytes":432928,"sha256":"3dd45fbec1eaed7f59824db37ad20b9fc3dc2f092cb11b8c733aa787b6231741"}},"type_object_member":{"path":"source_2_public_types/Audit.olean","pin":{"git_blob":"56023c484911ecb15ee8d1e55e61f89b00561649","bytes":17344,"sha256":"353ad8c0f29b97beac511e146ed3c2c3aa1a70df20e1bc8f89e16d0c1bd5bb4c"}},"qualification":"Actual fresh source PASS plus full imported-type PASS; copied provider scopes unchanged."}]"""),
        "Exact one completed valid current observation; genuine whole current-byte candidate partition")
    member_readback34 = json.loads(get_blob(m["baseline"]["native34_member_readback"]))
    custody34 = json.loads(get_blob(m["baseline"]["native34_custody"]))
    inventory34 = json.loads(get_blob(adoption34["inventory"]))
    raw_path_readback34 = json.loads(get_blob(m["baseline"]["native34_raw_evidence_checkpoint_readback"]))
    require(member_readback34["schema"] == "P196_NATIVE34_ORIGINAL_MEMBER_WHOLE_BYTE_READBACK_V1" and
        member_readback34["status"] == "ALL_ORIGINAL_MEMBERS_FULLY_READ_AND_HASH_MATCHED" and
        member_readback34["checkpoint_commit"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        member_readback34["inventory"] == adoption34["inventory"] and
        member_readback34["files"] == inventory34["file_count"] == 64 and
        member_readback34["unique_blob_reads"] == 56 and
        member_readback34["total_bytes"] == inventory34["total_bytes"] == 2739172 and
        member_readback34["findings"] == [] and len(member_readback34["checks"]) == 64 and
        all(row["whole_member_hash_verified"] is True for row in member_readback34["checks"]) and
        [{"path":row["path"],"pin":row["pin"]} for row in member_readback34["checks"]] == inventory34["files"] and
        len({row["pin"]["git_blob"] for row in member_readback34["checks"]}) == 56 and
        sum(row["pin"]["bytes"] for row in member_readback34["checks"]) == 2739172 and
        custody34 == json.loads(r"""{"schema":"P196_FINITE196_NATIVE34_ROOT_CUSTODY_V1","status":"ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE","repository":"taco-jpg/p196-algorithm","run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","documents":{"run":{"git_blob":"f8da70d379174fc9d5d203a5c3d6e7461014f866","bytes":13887,"sha256":"82a72e9c8af7119404f128ea0ca60380098e0809e77b0c1f9d60dc25aead6ab6"},"jobs":{"git_blob":"7e3e0779285dc83cf0b7d1fbe9a868e29788112f","bytes":2529,"sha256":"6f28159359b84ecd60dbe0eafce738cd42938ee92c1400b0b458d02fb0a5d8ce"},"result":{"git_blob":"3e871892a2eb7e6dd387db65398384624cd97bdd","bytes":1109,"sha256":"d440ac4466bd4db4c0127a5c336fce6ab50e295afceda4bf2558b50ad539e711"},"inventory":{"git_blob":"b943bc774fe6d48fe13399ac8e503443df0a5c97","bytes":16713,"sha256":"c6f53a2e0f59d3f22422f71ed13accebe3a74b495c9d62c2361cccf47a235e41"},"activation":{"git_blob":"7b843aefc47902e7a1458f57fd3c3e1cd86a4a6d","bytes":1247,"sha256":"90cfaa914e493fcd78e228db719c63cd4d8b55bf3544f742677a449ea8beb20f"}},"original_job_log":{"git_blob":"f23c4baca2efbf15b5ae5be44c4ba004fe5e5905","bytes":24183,"sha256":"9a647d8da0f398d368aa6a8f359544aadba66d3a315efcb09e61773b5a487458"},"result_record":{"pin":{"bytes":1109,"git_blob":"3e871892a2eb7e6dd387db65398384624cd97bdd","sha256":"d440ac4466bd4db4c0127a5c336fce6ab50e295afceda4bf2558b50ad539e711"},"result":{"attempt":1,"controller":{"bytes":536747,"git_blob":"1e533506d333e09948666d9e3d199bd854fd41f0","sha256":"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce"},"git_ref_changes":0,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","inventory":{"bytes":16713,"git_blob":"b943bc774fe6d48fe13399ac8e503443df0a5c97","sha256":"c6f53a2e0f59d3f22422f71ed13accebe3a74b495c9d62c2361cccf47a235e41"},"manifest":{"bytes":136737,"git_blob":"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10","sha256":"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6"},"members":64,"native_exit_code":1,"native_qualification":"Only actual source PASS plus full-type PASS is eligible for adoption.","old_original_endpoint_requests":0,"publication_counts":{"blob_creates":8,"tree_creates":1},"raw_tree":"8b6c866d8beecf6ca61026d3672a5f2bddcc4ed3","run_id":53246998944,"run_number":1,"schema":"P196_FINITE196_NATIVE34_RESULT_V1","status":"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE"}},"complete_current_member_access":true,"whole_member_readback":{"git_blob":"4dd3404db841923d4f0a758b630483845da20120","bytes":19641,"sha256":"de5392da8a3f0b94a2656f63eed440452e498e5926faaaaca90ffc845d99e992"},"physical_checkpoint":"f619c1585de249489301914affebd67529fd4aee"}""") and
        custody34["whole_member_readback"] == m["baseline"]["native34_member_readback"] and
        custody34["physical_checkpoint"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        adoption34["physical_checkpoint"] ==
            {"commit":m["baseline"]["native34_raw_evidence_checkpoint"],"raw_tree":inventory34["raw_tree"]} and
        adoption34["physical_readback"] == m["baseline"]["native34_member_readback"] and
        raw_path_readback34["status"] == "ALL_PATHS_MATCH" and raw_path_readback34["mismatches"] == 0 and
        raw_path_readback34["commit"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        all(row["matched"] is True for row in raw_path_readback34["checks"]),
        "All64 original current members whole-read and hash-matched; exact physical and custody schemas")
    raw_prefix34 = "research/checkpoints/494839-finite196-native34/original/"
    raw_paths34 = {row["path"][len(raw_prefix34):]:row["sha"] for row in raw_path_readback34["checks"]
        if row["path"].startswith(raw_prefix34)}
    require(raw_paths34 == {row["path"]:row["pin"]["git_blob"] for row in inventory34["files"]},
        "Exactly64 physically preserved original members, separate from evidence companions")
    member_pins34 = [row["pin"] for row in member_readback34["checks"]]
    for admitted34 in adoption34["source_and_type_admissions"]:
        require(all(pin in member_pins34 for pin in admitted34["evidence"].values()) and
            admitted34["object"] in member_pins34,
            "Every admitted original source/type receipt, output and object belongs to the full current inventory")
    original_log_receipt34 = json.loads(get_blob(m["baseline"]["native34_original_log_receipt"]))
    require(original_log_receipt34 == json.loads(r"""{"schema":"P196_ORIGINAL_JOB_LOG_REQUEST_RECEIPT_V1","entry":{"git_blob":"9affde6cd571b21465da07730be83a33630af625","bytes":312,"sha256":"75f1d942b20ace67ac9a55d38274a18ac644b2145456aa1c3e840d3e950fdc16"},"result":{"git_blob":"673da6846135b45987d264ba8f78febec312bf6b","bytes":25884,"sha256":"34f2ddf699be604a7db233a72a39c899fd9dc591df817ae5ddc42429fc0865c1"},"log":{"git_blob":"f23c4baca2efbf15b5ae5be44c4ba004fe5e5905","bytes":24183,"sha256":"9a647d8da0f398d368aa6a8f359544aadba66d3a315efcb09e61773b5a487458"},"actual_requests":1,"status":"ORIGINAL_LOG_SAVED","automatic_retry_allowed":false}""") and
        original_log_receipt34["actual_requests"] == 1 and
        original_log_receipt34["log"] == ratification34["actual_evidence"]["original_log"],
        "Exactly one original job-log request; no inherited readback-route zero overrides it")
    publication_receipt34 = json.loads(get_blob(m["baseline"]["native34_publication_receipt"]))
    publication_entry34 = json.loads(get_blob(m["baseline"]["native34_publisher_entry"]))
    publication_result34 = json.loads(get_blob(m["baseline"]["native34_publisher_result"]))
    publication34 = adoption34["current_native34_publication_history"]
    require(publication_receipt34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1","status":"ACTIVATION_PUBLISHED","entry":{"git_blob":"6fca13cb5433571fcfefd6edcc31e456fc851d36","bytes":988,"sha256":"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839"},"result":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"publisher_actual_invocations":1,"activation":{"git_blob":"7b843aefc47902e7a1458f57fd3c3e1cd86a4a6d","bytes":1247,"sha256":"90cfaa914e493fcd78e228db719c63cd4d8b55bf3544f742677a449ea8beb20f"},"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","candidate":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","automatic_retry_allowed":false}""") and
        publication_entry34 == json.loads(r"""{"schema":"P196_NATIVE34_ACTUAL_PUBLISHER_ENTRY_V1","status":"ENTERING_EXACT_PUBLISHER_ONCE","publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"peer":{"git_blob":"5ca340b74961c52ab8b4418876292a70a8d29175","bytes":4422,"sha256":"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd"},"release":{"git_blob":"bbfccc954bee12e430ad0c1535fa01aff23b0539","bytes":2999,"sha256":"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0"},"stage_readback":{"git_blob":"c1cac16bc79c10aeba33aeef2674b29bd13a62be","bytes":18105,"sha256":"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1"},"stage_commit":"fb8455d7c41cab45537f9f031881cf66c4e1accc","prior_routes_closed":"Native33 and all earlier routes","automatic_retry_allowed":false}""") and
        publication_result34 == json.loads(r"""{"parent":"086d7eb2d3838f3eadda07e191a174e11d95ced2","commit":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","activation":{"git_blob":"7b843aefc47902e7a1458f57fd3c3e1cd86a4a6d","bytes":1247,"sha256":"90cfaa914e493fcd78e228db719c63cd4d8b55bf3544f742677a449ea8beb20f"},"checks":6,"ref":{"success":true}}""") and
        publication_receipt34["entry"] == m["baseline"]["native34_publisher_entry"] and
        publication_receipt34["result"] == m["baseline"]["native34_publisher_result"] and
        publication_receipt34["publisher_actual_invocations"] == 1 and
        publication34 == json.loads(r"""{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"publisher_entry":{"git_blob":"6fca13cb5433571fcfefd6edcc31e456fc851d36","bytes":988,"sha256":"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839"},"actual_receipt_schema":"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"publication_result_reference":{"record":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"path":["result"]},"initial_stage_checkpoint":"fb8455d7c41cab45537f9f031881cf66c4e1accc","initial_stage_readback":{"git_blob":"c1cac16bc79c10aeba33aeef2674b29bd13a62be","bytes":18105,"sha256":"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1"},"actual_activation_parent":"086d7eb2d3838f3eadda07e191a174e11d95ced2","actual_activation_head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"returned_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native34/CONTROLLER.py","pin":{"git_blob":"1e533506d333e09948666d9e3d199bd854fd41f0","bytes":536747,"sha256":"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native34/MANIFEST.json","pin":{"git_blob":"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10","bytes":136737,"sha256":"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native34-once.yml","pin":{"git_blob":"0458ea6dd30b754c68e7cf8859b20532139dc551","bytes":2733,"sha256":"4f2ec74cd9a753c9a9970439e8cb8884a5bffbeeb08f1be720010b0ed897c272"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native34/PEER.json","pin":{"git_blob":"5ca340b74961c52ab8b4418876292a70a8d29175","bytes":4422,"sha256":"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd"}},{"name":"release","path":"research/checkpoints/494839-finite196-native34/ROOT_RELEASE.json","pin":{"git_blob":"bbfccc954bee12e430ad0c1535fa01aff23b0539","bytes":2999,"sha256":"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0"}}],"activation_absent_required":true,"raw_parent_check_rows_retained":false},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred."}""") and
        publication34["publisher_invocations"] == publication34["actual_native_activations"] == 1 and
        publication34["activation_receipt"] == m["baseline"]["native34_publication_receipt"] and
        publication34["publisher_entry"] == m["baseline"]["native34_publisher_entry"] and
        publication34["publication_result"]["record"] == m["baseline"]["native34_publisher_result"] and
        publication_result34["parent"] == adoption34["origin"]["stage"] and
        publication_result34["commit"] == adoption34["origin"]["head"] and
        publication_result34["activation"] == ratification34["origin"]["activation"] and
        publication_result34["checks"] == 6 and publication_result34["ref"]["success"] is True,
        "Exact one actual publisher/native activation with a separately pinned full result")
    authority_readback34 = json.loads(get_blob(m["baseline"]["native34_adoption_checkpoint_readback"]))
    require(authority_readback34["status"] == "ALL_PATHS_MATCH" and
        authority_readback34["commit"] == m["baseline"]["native34_adoption_checkpoint"] and
        authority_readback34["paths"] == 126 and authority_readback34["mismatches"] == 0 and
        all(row["matched"] is True for row in authority_readback34["checks"]),
        "Actual195 authority physically checkpointed with complete exact path readback")
    authority_paths34 = json.loads(r"""{"actual195":"research/checkpoints/494839-finite196-native34/adopted/PROVIDERS195.json","current1130":"research/checkpoints/494839-finite196-native34/adopted/CURRENT1130.json","native34_adoption":"research/checkpoints/494839-finite196-native34/adopted/ADOPTION.json","native34_ratification":"research/checkpoints/494839-finite196-native34/adopted/RATIFICATION.json","native34_adopter_actual_receipt":"research/checkpoints/494839-finite196-native34/adopter/actual/RECEIPT.json"}""")
    for authority_key34, authority_path34 in authority_paths34.items():
        require(any(row["path"] == authority_path34 and row["sha"] == m["baseline"][authority_key34]["git_blob"] and
            row["matched"] is True for row in authority_readback34["checks"]),
            "Exact physically preserved actual Native34 authority " + authority_key34)
    require(current34["excluded_source_ids"] == prior_manifest37["current_consumption"]["excluded_source_ids"] and
        prior_manifest37["current_consumption"]["authority"] == m["baseline"]["current1130"] and
        prior_manifest37["current_consumption"]["count"] == 1130,
        "The complete current1130 exclusion ledger is retained in exact prior_manifest37")
    providers = providers35["providers"]

    zero35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_closure"]))
    failure35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_failure"]))
    manifest35 = json.loads(get_blob(m["baseline"]["native35_original_manifest"]))
    readback35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_checkpoint_readback"]))
    require(zero35 == json.loads("{\"schema\":\"P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1\",\"status\":\"ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY\",\"origin\":{\"run_id\":53253813352,\"job_id\":164916941478,\"head\":\"fa4bf094ca0f1810e5234c7949218b627f57faf1\",\"stage\":\"cb110040087b1bf74963f7cd925877afa402877b\",\"attempt\":1,\"run_number\":1},\"controller\":{\"git_blob\":\"c89f1f96aa951ae50c89f5de7330083b3dde539a\",\"bytes\":603432,\"sha256\":\"bffa13c4353c4b42278b82e1d2e27fb2da64aeadc8794759540eba43629864e4\"},\"manifest\":{\"git_blob\":\"3fba4c9cbbd50a7f470f47accdddd4205f682221\",\"bytes\":155923,\"sha256\":\"39f51317cff458378176ac0b4d0628ce59d890988b8f240bfa2709030f207a7f\"},\"workflow\":{\"git_blob\":\"52f12e683c95eb859f11cd34f8ae8ad932c77af5\",\"bytes\":2733,\"sha256\":\"e6d267a06be22680c0602d27cbd777a6dfecda11ca347bc6823b54261335ba38\"},\"publisher_entry\":{\"git_blob\":\"6170f7333145b143cc549a6342cd260ddd789075\",\"bytes\":1684,\"sha256\":\"554047a190ae29a37a6b4b00df638a9de4afedb9ddc8ae8bfcaa6a1e0ad8564b\"},\"publisher_result\":{\"git_blob\":\"783f860a617437aec5bbeaf7ad1b370da1028c2d\",\"bytes\":349,\"sha256\":\"1d819a8da19a05f64cd83997dde19a1c2c3596e9f498a2d2797a4d41ccfae2d5\"},\"publisher_receipt\":{\"git_blob\":\"af71a596dc0fb98b88e5c81c6ab8f83e5a00ca25\",\"bytes\":798,\"sha256\":\"0bb1a9a23fd7235acb7ea50fb894163bcd5464108670281920496ea2855b948c\"},\"activation\":{\"git_blob\":\"3c5946e57dc4287d46d2ab9f8f4d1723474b5bb5\",\"bytes\":1247,\"sha256\":\"0626daa7938bd219d7eec7684f4953ff9e165c881d11ee32ce9a17c79c019d67\"},\"Root_peer\":{\"git_blob\":\"d8456cae016bbd1839bd666f5f9b338951b5864b\",\"bytes\":2493,\"sha256\":\"cbb716364f6c7df0bd9f9c55a28c0e3ff91c19b815362ea485acd4216dbf185e\"},\"Root_release\":{\"git_blob\":\"6484ddb0977d8239d3b7fe2978b0bf887dc0d9f4\",\"bytes\":2330,\"sha256\":\"9e696c9e48c1f7e376e6a0e6d5e1437aeabce6b26ca23d89ebc65573abb9ebfb\"},\"stage_checkpoint\":{\"commit\":\"09db1be61660184d02b40b3dc78e54c1df7ef91d\",\"tree\":\"dba07c7759240fa6ecb3c1eb6488f0fe0df9a323\",\"parent\":\"553f5bcbc126e4762080750edfaa46d8558c6eba\",\"paths\":124,\"attempt\":1},\"stage_readback\":{\"git_blob\":\"5694d6c77ba7352d7185bf1779400612082d324b\",\"bytes\":24914,\"sha256\":\"dd0809f41eafc6b5eed0c21320e74b9bbc855a26b4bf2f3612ff3d7453d060ad\"},\"failure\":{\"git_blob\":\"a2cd8bbe2bb049d470e0c3fbabf6599c3e9f6e00\",\"bytes\":1728,\"sha256\":\"77b34d167bc9372ae74dd7f291ab024de48d1cd9394779157402a59d23db7d2c\"},\"original_log\":{\"git_blob\":\"b2e2f9611619f7e0752234a2dac8b3749409da03\",\"bytes\":6714,\"sha256\":\"14a908a15c9c03af14e78a9df8f16dd5e22932852d30188dc56035840e22144c\"},\"original_log_entry\":{\"git_blob\":\"cb3d592f34d0e00db5b278d50cd4c13494f2d020\",\"bytes\":343,\"sha256\":\"c36d5de65e8151fe22192bb43dfe1540855136f0fa8e8cc3f9e4ed88d6a02a8e\"},\"original_log_receipt\":{\"git_blob\":\"999c490d594ccf6bc985dff00d62c6da84752a4d\",\"bytes\":733,\"sha256\":\"24aa4a902df0f58ee6b8a5ab21ae0166473df74207ac7a789fd10f8a13ccbbf8\"},\"source_dispositions\":[{\"index\":0,\"module\":\"P196.OriginalMotifScalarMinimumStockReset\",\"source\":{\"git_blob\":\"4286866b144b40aa3a6bee4e8eaff28c57918ef8\",\"bytes\":31331,\"sha256\":\"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8\"},\"driver\":{\"git_blob\":\"12595008b0a4c6cea6c1428755853e732e381ae4\",\"bytes\":1297,\"sha256\":\"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarMinimumStockNormalization\",\"source\":{\"git_blob\":\"09508d9cef59830f9196bf6f8c7c64751864ef4d\",\"bytes\":25667,\"sha256\":\"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d\"},\"driver\":{\"git_blob\":\"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7\",\"bytes\":1961,\"sha256\":\"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":2,\"module\":\"P196.OriginalMotifNinePrefixBoundary\",\"source\":{\"git_blob\":\"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77\",\"bytes\":27476,\"sha256\":\"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785\"},\"driver\":{\"git_blob\":\"1680fa3ed904240485361266e533235039d42efa\",\"bytes\":1733,\"sha256\":\"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":3,\"module\":\"P196.OriginalMotifNineCapWindow\",\"source\":{\"git_blob\":\"79471d27c1ffc183b5772b119012d9e4a9804da4\",\"bytes\":14008,\"sha256\":\"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570\"},\"driver\":{\"git_blob\":\"de0ee556bc9794630d1d913fd41e5defd6613968\",\"bytes\":3016,\"sha256\":\"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarNonresetAnchor\",\"source\":{\"git_blob\":\"c102939a922236f76aabd3906d6cb5fc5ded2a79\",\"bytes\":18045,\"sha256\":\"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab\"},\"driver\":{\"git_blob\":\"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb\",\"bytes\":1409,\"sha256\":\"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":5,\"module\":\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"source\":{\"git_blob\":\"86dda912dbaba1bce65862cd6bda4451515cbeef\",\"bytes\":16554,\"sha256\":\"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c\"},\"driver\":{\"git_blob\":\"f59eae67552280e69e6b06cd8b05cde0f940b557\",\"bytes\":1420,\"sha256\":\"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":6,\"module\":\"P196.OriginalMotifNineCapWindowReset\",\"source\":{\"git_blob\":\"f4d077dc7ea489a214806c4676fa45fba50aa056\",\"bytes\":5478,\"sha256\":\"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c\"},\"driver\":{\"git_blob\":\"3cc5ba1db506ae8611c8ca8be92620385214a702\",\"bytes\":2367,\"sha256\":\"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":7,\"module\":\"P196.OriginalMotifNineInwardDrift\",\"source\":{\"git_blob\":\"9865c99f75564f125363d54e661603fefaa32609\",\"bytes\":25108,\"sha256\":\"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224\"},\"driver\":{\"git_blob\":\"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708\",\"bytes\":2034,\"sha256\":\"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false},{\"index\":8,\"module\":\"P196.OriginalMotifNineAnchorTransition\",\"source\":{\"git_blob\":\"cbab3518f902009c8cbea692bb6b93ccce4345a1\",\"bytes\":9868,\"sha256\":\"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c\"},\"driver\":{\"git_blob\":\"933148ff42615f5e85a187e726544cbb8db2ec9c\",\"bytes\":2165,\"sha256\":\"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f\"},\"status\":\"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE\",\"consumed\":false}],\"counts\":{\"selected_sources\":9,\"consumed_sources\":0,\"source_compiler_invocations\":0,\"imported_type_compiler_invocations\":0,\"admitted_sources\":0,\"rejected_sources\":0,\"proven_unentered_sources\":9,\"unresolved_sources\":0,\"provider_restore_invocations\":0,\"runtime_install_invocations\":0},\"unchanged_authority\":{\"providers\":{\"git_blob\":\"c440817a18a48edc104b80ad1e46a1a5bb7876d4\",\"bytes\":922424,\"sha256\":\"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726\"},\"current\":{\"git_blob\":\"8d49f36a94befa61ec1b9ee963a1f650aff904fb\",\"bytes\":57393,\"sha256\":\"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b\"},\"ratification\":{\"git_blob\":\"f2335638e6efdea803cab5cdc39f8da62b1a8e40\",\"bytes\":24306,\"sha256\":\"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d\"}},\"execution\":{\"publisher_invocations\":1,\"actual_native_job_activations\":1,\"controller_successful_execution\":0,\"source\":0,\"type\":0,\"provider\":0,\"runtime\":0,\"original_job_log_requests\":1,\"observer_invocations\":0,\"adopter_invocations\":0,\"prior_source_replays\":0},\"closed_routes\":[\"native35 publisher\",\"native35 original job log\",\"native35 actual run\"],\"uninvoked_observer_preparation\":{\"source\":{\"git_blob\":\"2b0fb462a2ba48af39ee18f03cc39beeead94dea\",\"bytes\":29366,\"sha256\":\"b26d5f04abc7acc11411b600bb267d989d8b5477d3ad8fd5cad5f6916852c3c1\"},\"plan\":{\"git_blob\":\"875299a3683815a3dda9e26a2a03e71e0b98e670\",\"bytes\":500823,\"sha256\":\"bf8581aefa8be9508b0a28337027cb9b1840e59166e30783ed086306eedf0065\"},\"API\":{\"git_blob\":\"36de687c179f9b1e9db0a308208e7a6855243822\",\"bytes\":5264,\"sha256\":\"aca70a9f0a4318b9f28861b89e73bfd059a84ca1619549ccbbe11ebc6ba96b71\"},\"map\":{\"git_blob\":\"f0441fd81bdba205ccdeaa034bb6f39181ab784c\",\"bytes\":4022,\"sha256\":\"05673af7e38472a992bf6c2322a27746dd7aab5f4fd35663d18e7ce3abc4ea7f\"},\"append\":{\"git_blob\":\"f9fac1f863b6bce3da0a9e756192f3930135f775\",\"bytes\":1204,\"sha256\":\"a63700eb1eafb82f2431834446b70e4dae6cc2bfdf44d98fc645080ade294c40\"},\"status\":\"STATIC_UNBOUND_UNINVOKED\"},\"qualification\":\"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor, with measured controller quote repair and original35 failure retained. This record changes neither actual195 providers nor current1130.\",\"original196\":\"OPEN\",\"unrestricted_all_N_DFA\":\"OPEN\",\"findings\":[]}") and
        failure35 == json.loads("{\"schema\":\"P196_NATIVE35_ROOT_CONTROLLER_PARSE_FAILURE_V1\",\"status\":\"ORIGINAL_CONTROLLER_SYNTAX_ERROR_BEFORE_ANY_EXECUTION\",\"origin\":{\"run_id\":53253813352,\"job_id\":164916941478,\"head\":\"fa4bf094ca0f1810e5234c7949218b627f57faf1\",\"stage\":\"cb110040087b1bf74963f7cd925877afa402877b\",\"attempt\":1,\"run_number\":1},\"controller\":{\"git_blob\":\"c89f1f96aa951ae50c89f5de7330083b3dde539a\",\"bytes\":603432,\"sha256\":\"bffa13c4353c4b42278b82e1d2e27fb2da64aeadc8794759540eba43629864e4\"},\"original_log\":{\"git_blob\":\"b2e2f9611619f7e0752234a2dac8b3749409da03\",\"bytes\":6714,\"sha256\":\"14a908a15c9c03af14e78a9df8f16dd5e22932852d30188dc56035840e22144c\"},\"original_log_receipt\":{\"git_blob\":\"999c490d594ccf6bc985dff00d62c6da84752a4d\",\"bytes\":733,\"sha256\":\"24aa4a902df0f58ee6b8a5ab21ae0166473df74207ac7a789fd10f8a13ccbbf8\"},\"diagnostic\":{\"line\":3849,\"source_line\":\"        ratification34[\\\"original196\\\"] == json.loads(r\\\"\\\"\\\"\\\"OPEN\\\"\\\"\\\"\\\") and\",\"exception\":\"SyntaxError: unterminated string literal (detected at line 3849)\"},\"proof_of_no_entry\":\"Python compiles the complete module before executing any statement. The original process failed at parsing the pinned controller. No activation_guard, validate_inputs, provider restoration, runtime install, source/type process, exporter, observer or adopter could have executed.\",\"original_output_directory_created\":false,\"original_result_present\":false,\"original_inventory_present\":false,\"original_artifact_present\":false,\"qualification\":\"No original result/inventory/partition is reconstructed or invented from this parse failure.\"}") and
        zero35["schema"] == "P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1" and
        zero35["status"] == "ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY" and
        zero35["findings"] == [] and
        zero35["controller"] == failure35["controller"] == m["baseline"]["native35_original_controller"] and
        zero35["manifest"] == m["baseline"]["native35_original_manifest"] and
        zero35["workflow"] == m["baseline"]["native35_original_workflow"] and
        zero35["failure"] == m["baseline"]["native35_zero_entry_failure"] and
        failure35["status"] == "ORIGINAL_CONTROLLER_SYNTAX_ERROR_BEFORE_ANY_EXECUTION" and
        failure35["original_output_directory_created"] is False and
        failure35["original_result_present"] is False and failure35["original_inventory_present"] is False and
        failure35["original_artifact_present"] is False,
        "Exact closed original35 parse-only failure; no invented member evidence or admission")
    require(zero35["unchanged_authority"] ==
        {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],
         "ratification":m["baseline"]["native34_ratification"]} and
        zero35["counts"] == json.loads("{\"selected_sources\":9,\"consumed_sources\":0,\"source_compiler_invocations\":0,\"imported_type_compiler_invocations\":0,\"admitted_sources\":0,\"rejected_sources\":0,\"proven_unentered_sources\":9,\"unresolved_sources\":0,\"provider_restore_invocations\":0,\"runtime_install_invocations\":0}") and
        zero35["execution"] == json.loads("{\"publisher_invocations\":1,\"actual_native_job_activations\":1,\"controller_successful_execution\":0,\"source\":0,\"type\":0,\"provider\":0,\"runtime\":0,\"original_job_log_requests\":1,\"observer_invocations\":0,\"adopter_invocations\":0,\"prior_source_replays\":0}") and
        zero35["execution"]["original_job_log_requests"] == 1 and
        zero35["execution"]["observer_invocations"] == zero35["execution"]["adopter_invocations"] == 0 and
        zero35["execution"]["controller_successful_execution"] == 0 and
        manifest35["build_order"] == prior_manifest37["build_order"] and
        manifest35["public_type_audits_by_module"] == prior_manifest37["public_type_audits_by_module"] and
        manifest35["counts"] == prior_manifest37["counts"] and
        manifest35["runtime"] == m["runtime"] and manifest35["limits"] == m["limits"] and
        manifest35["current_consumption"] == prior_manifest37["current_consumption"] and
        zero35["source_dispositions"] ==
            [{"index":t["index"],"module":t["module"],"source":t["source"],
              "driver":t["public_type_audit"]["source"],"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE",
              "consumed":False} for t in prior_manifest37["build_order"]] and
        all(t["source"]["git_blob"] not in current34["excluded_source_ids"] for t in prior_manifest37["build_order"]) and
        m["native35_zero_entry_history"] ==
            {"closure":m["baseline"]["native35_zero_entry_closure"],"history":zero35,
             "new_adoption_created":False,"normal_observer_invoked":False,"old_original_route":"CLOSED_NO_REENTRY"},
        "Same exact nine untouched source/type pairs; actual195/current1130 remains literal")
    require(readback35["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        readback35["status"] == "ALL_PATHS_MATCH" and
        readback35["commit"] == m["baseline"]["native35_zero_entry_checkpoint"] and
        readback35["paths"] == 24 and readback35["mismatches"] == 0 and
        all(row["matched"] is True for row in readback35["checks"]) and
        any(row["path"] == "research/checkpoints/494839-finite196-native35/ZERO_ENTRY_CLOSURE.json" and
            row["sha"] == m["baseline"]["native35_zero_entry_closure"]["git_blob"] for row in readback35["checks"]) and
        any(row["path"] == "research/checkpoints/494839-finite196-native35/PARSE_FAILURE.json" and
            row["sha"] == m["baseline"]["native35_zero_entry_failure"]["git_blob"] for row in readback35["checks"]),
        "Complete physical original35 failure history remains separate from the unchanged adopted authority")

    zero36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_closure"]))
    failure36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_failure"]))
    result36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_result"]))
    inventory36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_inventory"]))
    member_readback36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_member_readback"]))
    manifest36 = json.loads(get_blob(m["baseline"]["native36_original_manifest"]))
    log_receipt36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_original_log_receipt"]))
    checkpoint_readback36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_checkpoint_readback"]))
    require(zero36 == json.loads("{\"schema\":\"P196_NATIVE36_ROOT_ZERO_ENTRY_CLOSURE_V1\",\"status\":\"ROOT_CLOSED_ORIGINAL_INPUT_VALIDATION_FAILURE_ZERO_SOURCE_ENTRY\",\"origin\":{\"run_id\":53255552287,\"job_id\":164922483606,\"head\":\"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2\",\"stage\":\"774bb783bda9613c1aa33c860c489ea584baaa11\",\"attempt\":1,\"run_number\":1},\"controller\":{\"git_blob\":\"5777c99887759199a13e8719143af0bec197bce7\",\"bytes\":619345,\"sha256\":\"95c23ed9cb8b3436c43d9e0b147d29d18a01e648d7d6f1c2a2471c0733d58fc8\"},\"manifest\":{\"git_blob\":\"ac905541e82e3de66b5da22e2ff3c345ecdd8b98\",\"bytes\":171064,\"sha256\":\"de866295cbbb3f13457827c0b05017b793e3e7d4a7e860f1bfc176c4199d1d65\"},\"workflow\":{\"git_blob\":\"12ae7a531392488ac8cf02d4f38a9be41bf76e61\",\"bytes\":3114,\"sha256\":\"0c573b2d6087d61f62971d0fba00a4e3110eb7ab41395ae119990a34bd3cd9a8\"},\"publisher_entry\":{\"git_blob\":\"102f75e4eff5cc06982dd204d34e587e412f6c43\",\"bytes\":1815,\"sha256\":\"8fb383ce47ce9ac923d53e7d44706f3d0380a362df3555c043393480b8d3c7c0\"},\"publisher_result\":{\"git_blob\":\"ff3bb19324a2b75a734531a41d11ab98e5f718ab\",\"bytes\":349,\"sha256\":\"6afcbdce85c5714e7db10b1ec45cd22bbcf4cf6cf0480c8404517765c39ec726\"},\"publisher_receipt\":{\"git_blob\":\"e4cc235d73599bafa9c8501c479abde3ee57e4e1\",\"bytes\":789,\"sha256\":\"4afef99a2b0e8bc7562b32d3b462127a9b8eb03b932b5b78b32b3dc2154f1df4\"},\"activation\":{\"bytes\":1247,\"git_blob\":\"215d5d159bc6f15dbd217d413d0ba4abae06967f\",\"sha256\":\"540be3f4da9882d8ccc30ad5beb4876d6973d70646c4567591410ec04c8e3629\"},\"Root_peer\":{\"git_blob\":\"455507769e38f08668d5eb48e7fc90e689fdf10f\",\"bytes\":3351,\"sha256\":\"53759f24ae51b788fe9a60c15a839d02b862481262820c0590a68d820b29ad82\"},\"Root_release\":{\"git_blob\":\"c338e38056eed3251771dfc9dd4161a6b40cfd81\",\"bytes\":2761,\"sha256\":\"14bc37a39cf5f0863c71465432829c5d4ebeb214e120d53a62774ece4ba28552\"},\"stage_checkpoint\":{\"commit\":\"774bb783bda9613c1aa33c860c489ea584baaa11\",\"tree\":\"e250c9d511ce732a1f2ec9bada8e4f0d0c64c72b\",\"parent\":\"b4cc7ee9ff554f74e436a529a2e45ff4e0597bd9\",\"paths\":90,\"attempt\":1},\"stage_readback\":{\"git_blob\":\"192117ba9add27b42f1f0b01bafe9085cce86375\",\"bytes\":16939,\"sha256\":\"51abf3d32d51f1eca168362d823b2f92f444e1257b302888af096699c63b9234\"},\"original_log\":{\"git_blob\":\"a50250be472cc07c1689d0cd02773f33553deefa\",\"bytes\":9674,\"sha256\":\"de91e0be9b6381419c54f666f443b75a94c6b790ff2b8d03a4c28950092d8d3e\"},\"original_log_entry\":{\"git_blob\":\"3ec77744d83e22d8415d71a391f61f86198f9eb3\",\"bytes\":302,\"sha256\":\"c7f6d7f226a60720c3f886bbe134183714006454ee2021880c732e973431839a\"},\"original_log_receipt\":{\"git_blob\":\"20f7fb8691081838be1b4dfe48d0c5cdc581f617\",\"bytes\":733,\"sha256\":\"81ea78c9a99f120d467f9ba1b66c6931e1d66f639d9d1515906e9632542049cf\"},\"original_result\":{\"git_blob\":\"8825d117f21d7088c04cb40275524dfe46e3fe09\",\"bytes\":1107,\"sha256\":\"a56bf8656e165090d6e96f197f7128670bf5dbe62d7580217db492f45102484b\"},\"original_inventory\":{\"git_blob\":\"d9f71c9bd6146ebcbb8a0ccde7c5610d731c47e2\",\"bytes\":1214,\"sha256\":\"f1d41deee6c37e87b75b19b779960df0d181928dba55829d1c63b5fcdea7b1d1\"},\"raw_tree\":\"7c38a0a055f6719d99fcb193d687232de7098ef1\",\"original_members\":[{\"path\":\"ACTIVATE.json\",\"pin\":{\"git_blob\":\"c00c1e363e4a278120fed364b272b2b9e17d0d74\",\"bytes\":1247,\"sha256\":\"0b445ae823ab3017fd5f0c8492ca7ee6da1ade8c79f6a98c259e93b098499206\"}},{\"path\":\"ACTIVATION_CUSTODY.json\",\"pin\":{\"git_blob\":\"65c0cdbd07425fea78bc6b98861c46627337041c\",\"bytes\":1306,\"sha256\":\"c6083da116e9c26e0fdb2528434fa24a1c6795fc24ab663da6704f5bb8a4e4ee\"}},{\"path\":\"CONTROLLER_FAILURE.json\",\"pin\":{\"git_blob\":\"3488976f8e31e271241ceb32a53b76ed18705d2b\",\"bytes\":3394,\"sha256\":\"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e\"}}],\"member_readback\":{\"git_blob\":\"af6d032978bf3668394a8dfcb45d50000acb187f\",\"bytes\":2285,\"sha256\":\"e11b91f187b7918b0cf0337c5a8c0040d5ae979d584f9d9eb8a6a528cd6d17dc\"},\"original_failure\":{\"git_blob\":\"3488976f8e31e271241ceb32a53b76ed18705d2b\",\"bytes\":3394,\"sha256\":\"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e\"},\"failure_classification\":{\"stage\":\"validate_inputs\",\"message\":\"Exact one completed valid current observation; genuine whole current-byte candidate partition\",\"consumed_markers\":[],\"source_vs_result_binding\":{\"manifest_field\":\"baseline.native34_observer\",\"actual\":{\"git_blob\":\"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326\",\"bytes\":89131,\"sha256\":\"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f\"},\"required_source_git_blob\":\"757c039a5c77f2fa96421f462982375c402f8d4f\"},\"call_order\":\"validation failed before write preflight, restore_qualified, install_runtime, source loop, or type audit; CURRENT_MANIFEST assignment is last in validate_inputs and was not reached\"},\"source_dispositions\":[{\"index\":0,\"module\":\"P196.OriginalMotifScalarMinimumStockReset\",\"source\":{\"git_blob\":\"4286866b144b40aa3a6bee4e8eaff28c57918ef8\",\"bytes\":31331,\"sha256\":\"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8\"},\"driver\":{\"git_blob\":\"12595008b0a4c6cea6c1428755853e732e381ae4\",\"bytes\":1297,\"sha256\":\"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarMinimumStockNormalization\",\"source\":{\"git_blob\":\"09508d9cef59830f9196bf6f8c7c64751864ef4d\",\"bytes\":25667,\"sha256\":\"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d\"},\"driver\":{\"git_blob\":\"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7\",\"bytes\":1961,\"sha256\":\"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":2,\"module\":\"P196.OriginalMotifNinePrefixBoundary\",\"source\":{\"git_blob\":\"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77\",\"bytes\":27476,\"sha256\":\"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785\"},\"driver\":{\"git_blob\":\"1680fa3ed904240485361266e533235039d42efa\",\"bytes\":1733,\"sha256\":\"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":3,\"module\":\"P196.OriginalMotifNineCapWindow\",\"source\":{\"git_blob\":\"79471d27c1ffc183b5772b119012d9e4a9804da4\",\"bytes\":14008,\"sha256\":\"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570\"},\"driver\":{\"git_blob\":\"de0ee556bc9794630d1d913fd41e5defd6613968\",\"bytes\":3016,\"sha256\":\"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarNonresetAnchor\",\"source\":{\"git_blob\":\"c102939a922236f76aabd3906d6cb5fc5ded2a79\",\"bytes\":18045,\"sha256\":\"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab\"},\"driver\":{\"git_blob\":\"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb\",\"bytes\":1409,\"sha256\":\"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":5,\"module\":\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"source\":{\"git_blob\":\"86dda912dbaba1bce65862cd6bda4451515cbeef\",\"bytes\":16554,\"sha256\":\"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c\"},\"driver\":{\"git_blob\":\"f59eae67552280e69e6b06cd8b05cde0f940b557\",\"bytes\":1420,\"sha256\":\"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":6,\"module\":\"P196.OriginalMotifNineCapWindowReset\",\"source\":{\"git_blob\":\"f4d077dc7ea489a214806c4676fa45fba50aa056\",\"bytes\":5478,\"sha256\":\"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c\"},\"driver\":{\"git_blob\":\"3cc5ba1db506ae8611c8ca8be92620385214a702\",\"bytes\":2367,\"sha256\":\"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":7,\"module\":\"P196.OriginalMotifNineInwardDrift\",\"source\":{\"git_blob\":\"9865c99f75564f125363d54e661603fefaa32609\",\"bytes\":25108,\"sha256\":\"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224\"},\"driver\":{\"git_blob\":\"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708\",\"bytes\":2034,\"sha256\":\"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false},{\"index\":8,\"module\":\"P196.OriginalMotifNineAnchorTransition\",\"source\":{\"git_blob\":\"cbab3518f902009c8cbea692bb6b93ccce4345a1\",\"bytes\":9868,\"sha256\":\"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c\"},\"driver\":{\"git_blob\":\"933148ff42615f5e85a187e726544cbb8db2ec9c\",\"bytes\":2165,\"sha256\":\"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f\"},\"status\":\"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE\",\"consumed\":false}],\"counts\":{\"selected_sources\":9,\"consumed_sources\":0,\"source_compiler_invocations\":0,\"imported_type_compiler_invocations\":0,\"admitted_sources\":0,\"rejected_sources\":0,\"proven_unentered_sources\":9,\"unresolved_sources\":0,\"provider_restore_invocations\":0,\"runtime_install_invocations\":0},\"unchanged_authority\":{\"providers\":{\"git_blob\":\"c440817a18a48edc104b80ad1e46a1a5bb7876d4\",\"bytes\":922424,\"sha256\":\"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726\"},\"current\":{\"git_blob\":\"8d49f36a94befa61ec1b9ee963a1f650aff904fb\",\"bytes\":57393,\"sha256\":\"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b\"},\"ratification\":{\"git_blob\":\"f2335638e6efdea803cab5cdc39f8da62b1a8e40\",\"bytes\":24306,\"sha256\":\"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d\"}},\"execution\":{\"publisher_invocations\":1,\"actual_native_job_activations\":1,\"controller_invocations\":1,\"controller_successful_execution\":0,\"source\":0,\"type\":0,\"provider\":0,\"runtime\":0,\"original_job_log_requests\":1,\"observer_invocations\":0,\"adopter_invocations\":0,\"prior_source_replays\":0},\"closed_routes\":[\"native36 publisher\",\"native36 original job log\",\"native36 actual run\"],\"uninvoked_observer_preparation\":{\"source_git_blob\":\"cc022362147c273851ade5555aae2abc5d8638a7\",\"plan_git_blob\":\"5181a5e0ed980d3ca53df5015e9661d3a075106c\",\"status\":\"STATIC_UNBOUND_UNINVOKED\"},\"qualification\":\"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor after real data-only evaluation of the complete validate_inputs body. The original36 three members, result, inventory and log remain literal. No normal batch observer or adopter is invoked because no source or type process entered. Actual195/current1130 unchanged.\",\"original196\":\"OPEN\",\"unrestricted_all_N_DFA\":\"OPEN\",\"findings\":[]}"),
        "Whole exact Root-closed Native36 validation failure; no inferred source or type entry")
    require(failure36 == json.loads("{\"automatic_retry_allowed\":false,\"consumed_markers\":[],\"error_type\":\"RuntimeError\",\"message\":\"Exact one completed valid current observation; genuine whole current-byte candidate partition\",\"traceback\":\"Traceback (most recent call last):\\n  File \\\"/home/runner/work/_temp/p196-finite196-native36-controller.py\\\", line 4286, in <module>\\n    exit_code = main()\\n                ^^^^^^\\n  File \\\"/home/runner/work/_temp/p196-finite196-native36-controller.py\\\", line 4140, in main\\n    m, providers = validate_inputs()\\n                   ^^^^^^^^^^^^^^^^^\\n  File \\\"/home/runner/work/_temp/p196-finite196-native36-controller.py\\\", line 3878, in validate_inputs\\n    require(observer_receipt34 == json.loads(r\\\"\\\"\\\"{\\\"schema\\\":\\\"P196_NATIVE34_ACTUAL_OBSERVER_RECEIPT_V1\\\",\\\"status\\\":\\\"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES\\\",\\\"entry\\\":{\\\"git_blob\\\":\\\"5e23c273edf7402504a2c8b8be7ec5ffd9a96376\\\",\\\"bytes\\\":1164,\\\"sha256\\\":\\\"bcf7ca0b5f463c6a216d21d756477c6b257d60dba9bc4d7e283d2438bc587939\\\"},\\\"result\\\":{\\\"git_blob\\\":\\\"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326\\\",\\\"bytes\\\":89131,\\\"sha256\\\":\\\"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f\\\"},\\\"actual_observer_invocations\\\":1,\\\"completed_observer_invocations\\\":1,\\\"valid_observations\\\":1,\\\"comparisons\\\":826,\\\"findings\\\":[],\\\"source_dispositions\\\":[{\\\"index\\\":0,\\\"module\\\":\\\"P196.OriginalMotifNineProductiveContraction\\\",\\\"source\\\":{\\\"git_blob\\\":\\\"27b7ad77b00fa49c6b3b44d74e212230205d1e51\\\",\\\"bytes\\\":32370,\\\"sha256\\\":\\\"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c\\\"},\\\"status\\\":\\\"SOURCE_AND_TYPE_PASS_CANDIDATE\\\",\\\"consumed\\\":true},{\\\"index\\\":1,\\\"module\\\":\\\"P196.OriginalMotifNineLongCapReturnedObstruction\\\",\\\"source\\\":{\\\"git_blob\\\":\\\"ba4d892764a25c0f45e9c0b1e5a474a891bc2906\\\",\\\"bytes\\\":3891,\\\"sha256\\\":\\\"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353\\\"},\\\"status\\\":\\\"SOURCE_AND_TYPE_PASS_CANDIDATE\\\",\\\"consumed\\\":true},{\\\"index\\\":2,\\\"module\\\":\\\"P196.OriginalMotifScalarRightPeelObstruction\\\",\\\"source\\\":{\\\"git_blob\\\":\\\"507f5a179143870b850e60f6ed736411a47694e4\\\",\\\"bytes\\\":5326,\\\"sha256\\\":\\\"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c\\\"},\\\"status\\\":\\\"SOURCE_AND_TYPE_PASS_CANDIDATE\\\",\\\"consumed\\\":true},{\\\"index\\\":3,\\\"module\\\":\\\"P196.OriginalMotifNineInwardDrift\\\",\\\"source\\\":{\\\"git_blob\\\":\\\"95f931e38b8907dd483605fd1ab61492a3323811\\\",\\\"bytes\\\":23184,\\\"sha256\\\":\\\"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc\\\"},\\\"status\\\":\\\"SOURCE_REJECTED\\\",\\\"consumed\\\":true,\\\"admitted\\\":false},{\\\"index\\\":4,\\\"module\\\":\\\"P196.OriginalMotifNineAnchorTransition\\\",\\\"source\\\":{\\\"git_blob\\\":\\\"763f5d618b19a896d14ce171aba05cf6829102e8\\\",\\\"bytes\\\":9698,\\\"sha256\\\":\\\"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73\\\"},\\\"status\\\":\\\"SOURCE_REJECTED\\\",\\\"consumed\\\":true,\\\"admitted\\\":false}],\\\"admitted_source_candidates\\\":3,\\\"admitted_full_type_candidates\\\":7,\\\"admitted_ordered_audit_candidates\\\":7,\\\"actual_compiler_invocations\\\":0,\\\"actual_original_endpoint_requests\\\":0,\\\"actual_adopter_invocations\\\":0}\\\"\\\"\\\") and\\n  File \\\"/home/runner/work/_temp/p196-finite196-native36-controller.py\\\", line 26, in require\\n    if not value: raise RuntimeError(message)\\n                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^\\nRuntimeError: Exact one completed valid current observation; genuine whole current-byte candidate partition\\n\"}") and
        failure36["error_type"] == "RuntimeError" and
        failure36["message"] == "Exact one completed valid current observation; genuine whole current-byte candidate partition" and
        failure36["consumed_markers"] == [] and failure36["automatic_retry_allowed"] is False,
        "Measured source-versus-result binding failure remains literal")
    require(result36 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE36_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\",\"run_id\":53255552287,\"head\":\"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2\",\"attempt\":1,\"run_number\":1,\"native_exit_code\":1,\"manifest\":{\"git_blob\":\"ac905541e82e3de66b5da22e2ff3c345ecdd8b98\",\"bytes\":171064,\"sha256\":\"de866295cbbb3f13457827c0b05017b793e3e7d4a7e860f1bfc176c4199d1d65\"},\"controller\":{\"git_blob\":\"5777c99887759199a13e8719143af0bec197bce7\",\"bytes\":619345,\"sha256\":\"95c23ed9cb8b3436c43d9e0b147d29d18a01e648d7d6f1c2a2471c0733d58fc8\"},\"inventory\":{\"git_blob\":\"d9f71c9bd6146ebcbb8a0ccde7c5610d731c47e2\",\"bytes\":1214,\"sha256\":\"f1d41deee6c37e87b75b19b779960df0d181928dba55829d1c63b5fcdea7b1d1\"},\"raw_tree\":\"7c38a0a055f6719d99fcb193d687232de7098ef1\",\"members\":3,\"publication_counts\":{\"blob_creates\":1,\"tree_creates\":1},\"git_ref_changes\":0,\"old_original_endpoint_requests\":0,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\"}") and inventory36 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE36_ORIGINAL_MEMBER_INVENTORY_V1\",\"status\":\"ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED\",\"run_id\":53255552287,\"head\":\"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2\",\"native_exit_code\":1,\"raw_tree\":\"7c38a0a055f6719d99fcb193d687232de7098ef1\",\"files\":[{\"path\":\"ACTIVATE.json\",\"pin\":{\"git_blob\":\"c00c1e363e4a278120fed364b272b2b9e17d0d74\",\"bytes\":1247,\"sha256\":\"0b445ae823ab3017fd5f0c8492ca7ee6da1ade8c79f6a98c259e93b098499206\"}},{\"path\":\"ACTIVATION_CUSTODY.json\",\"pin\":{\"git_blob\":\"65c0cdbd07425fea78bc6b98861c46627337041c\",\"bytes\":1306,\"sha256\":\"c6083da116e9c26e0fdb2528434fa24a1c6795fc24ab663da6704f5bb8a4e4ee\"}},{\"path\":\"CONTROLLER_FAILURE.json\",\"pin\":{\"git_blob\":\"3488976f8e31e271241ceb32a53b76ed18705d2b\",\"bytes\":3394,\"sha256\":\"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e\"}}],\"file_count\":3,\"unique_blob_count\":3,\"total_bytes\":5947,\"prior_provider_binaries_in_current_artifact\":0,\"prior_provider_qualification_unchanged\":true}") and
        result36["inventory"] == m["baseline"]["native36_zero_entry_inventory"] and
        result36["raw_tree"] == inventory36["raw_tree"] == zero36["raw_tree"] and
        result36["members"] == inventory36["file_count"] == inventory36["unique_blob_count"] == 3 and
        inventory36["files"] == zero36["original_members"] and inventory36["total_bytes"] == 5947,
        "Exact three original Native36 files; no invented batch/source/type evidence")
    require(member_readback36 == json.loads("{\"schema\":\"P196_NATIVE36_ORIGINAL_MEMBER_WHOLE_BYTE_READBACK_V1\",\"status\":\"ALL_ORIGINAL_MEMBERS_FULLY_READ_AND_HASH_MATCHED\",\"result\":{\"git_blob\":\"8825d117f21d7088c04cb40275524dfe46e3fe09\",\"bytes\":1107,\"sha256\":\"a56bf8656e165090d6e96f197f7128670bf5dbe62d7580217db492f45102484b\"},\"inventory\":{\"git_blob\":\"d9f71c9bd6146ebcbb8a0ccde7c5610d731c47e2\",\"bytes\":1214,\"sha256\":\"f1d41deee6c37e87b75b19b779960df0d181928dba55829d1c63b5fcdea7b1d1\"},\"raw_tree\":\"7c38a0a055f6719d99fcb193d687232de7098ef1\",\"files\":3,\"unique_blob_reads\":3,\"total_bytes\":5947,\"members\":[{\"path\":\"ACTIVATE.json\",\"pin\":{\"git_blob\":\"c00c1e363e4a278120fed364b272b2b9e17d0d74\",\"bytes\":1247,\"sha256\":\"0b445ae823ab3017fd5f0c8492ca7ee6da1ade8c79f6a98c259e93b098499206\"}},{\"path\":\"ACTIVATION_CUSTODY.json\",\"pin\":{\"git_blob\":\"65c0cdbd07425fea78bc6b98861c46627337041c\",\"bytes\":1306,\"sha256\":\"c6083da116e9c26e0fdb2528434fa24a1c6795fc24ab663da6704f5bb8a4e4ee\"}},{\"path\":\"CONTROLLER_FAILURE.json\",\"pin\":{\"git_blob\":\"3488976f8e31e271241ceb32a53b76ed18705d2b\",\"bytes\":3394,\"sha256\":\"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e\"}}],\"comparisons\":11,\"checks\":[{\"name\":\"Complete exact original tree\",\"pass\":true},{\"name\":\"Whole bytes ACTIVATE.json\",\"pass\":true},{\"name\":\"Whole bytes ACTIVATION_CUSTODY.json\",\"pass\":true},{\"name\":\"Whole bytes CONTROLLER_FAILURE.json\",\"pass\":true},{\"name\":\"Inventory complete\",\"pass\":true},{\"name\":\"Actual result pins\",\"pass\":true},{\"name\":\"Exact original failure\",\"pass\":true},{\"name\":\"Validation precedes provider restore/runtime/source\",\"pass\":true},{\"name\":\"No native entry in validation\",\"pass\":true},{\"name\":\"Original activation custody\",\"pass\":true},{\"name\":\"No source members\",\"pass\":true}],\"findings\":[]}") and
        member_readback36["members"] == inventory36["files"] and
        member_readback36["result"] == m["baseline"]["native36_zero_entry_result"] and
        member_readback36["inventory"] == m["baseline"]["native36_zero_entry_inventory"] and
        member_readback36["findings"] == [] and all(row["pass"] is True for row in member_readback36["checks"]),
        "Whole original36 bytes remain read/hash-qualified independently of source qualification")
    for original_member36 in inventory36["files"]:
        get_blob(original_member36["pin"])
    require(manifest36["build_order"] == prior_manifest37["build_order"] and
        manifest36["public_type_audits_by_module"] == prior_manifest37["public_type_audits_by_module"] and
        manifest36["counts"] == prior_manifest37["counts"] and manifest36["limits"] == m["limits"] and
        manifest36["runtime"] == m["runtime"] and manifest36["current_consumption"] == prior_manifest37["current_consumption"] and
        zero36["unchanged_authority"] == {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],"ratification":m["baseline"]["native34_ratification"]} and
        zero36["source_dispositions"] == [{"index":t["index"],"module":t["module"],"source":t["source"],"driver":t["public_type_audit"]["source"],"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":False} for t in prior_manifest37["build_order"]] and
        all(row["source"]["git_blob"] not in prior_manifest37["current_consumption"]["excluded_source_ids"] for row in zero36["source_dispositions"]) and
        m["native36_zero_entry_history"] == {"closure":m["baseline"]["native36_zero_entry_closure"],"history":zero36,"new_adoption_created":False,"normal_observer_invoked":False,"old_original_route":"CLOSED_NO_REENTRY"},
        "Same nine untouched mathematical source/type packets and literal actual195 authority")
    require(log_receipt36 == json.loads("{\"schema\":\"P196_NATIVE36_ORIGINAL_LOG_RECEIPT_V1\",\"origin\":{\"run_id\":53255552287,\"job_id\":164922483606,\"head\":\"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2\",\"stage\":\"774bb783bda9613c1aa33c860c489ea584baaa11\",\"attempt\":1,\"run_number\":1},\"entry\":{\"git_blob\":\"3ec77744d83e22d8415d71a391f61f86198f9eb3\",\"bytes\":302,\"sha256\":\"c7f6d7f226a60720c3f886bbe134183714006454ee2021880c732e973431839a\"},\"original_log\":{\"git_blob\":\"a50250be472cc07c1689d0cd02773f33553deefa\",\"bytes\":9674,\"sha256\":\"de91e0be9b6381419c54f666f443b75a94c6b790ff2b8d03a4c28950092d8d3e\"},\"actual_requests\":1,\"complete_results\":1,\"status\":\"COMPLETE_ORIGINAL_JOB_LOG\"}") and
        log_receipt36["actual_requests"] == log_receipt36["complete_results"] == 1 and
        log_receipt36["original_log"] == zero36["original_log"] and
        zero36["execution"]["observer_invocations"] == zero36["execution"]["adopter_invocations"] == 0,
        "Original36 log acquired once; no old observer/adopter or normal-source replay")
    require(checkpoint_readback36["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        checkpoint_readback36["status"] == "ALL_PATHS_MATCH" and
        checkpoint_readback36["commit"] == m["baseline"]["native36_zero_entry_checkpoint"] and
        checkpoint_readback36["paths"] == 125 and checkpoint_readback36["mismatches"] == 0 and
        all(row["matched"] is True for row in checkpoint_readback36["checks"]),
        "Complete physical CP762 original36 failure history")
    physical_history_paths36 = json.loads("{\"native36_zero_entry_closure\":\"research/checkpoints/494839-finite196-native36/ZERO_ENTRY_CLOSURE.json\",\"native36_zero_entry_failure\":\"research/checkpoints/494839-finite196-native36/original/CONTROLLER_FAILURE.json\",\"native36_zero_entry_result\":\"research/checkpoints/494839-finite196-native36/original/RESULT.json\",\"native36_zero_entry_inventory\":\"research/checkpoints/494839-finite196-native36/original/INVENTORY.json\",\"native36_zero_entry_member_readback\":\"research/checkpoints/494839-finite196-native36/ORIGINAL_MEMBER_READBACK.json\"}")
    for history_key36, history_path36 in physical_history_paths36.items():
        require(any(row["path"] == history_path36 and row["sha"] == m["baseline"][history_key36]["git_blob"] and row["matched"] is True for row in checkpoint_readback36["checks"]),
            "Exact physical Native36 zero-entry history " + history_key36)

    prior_manifest38 = json.loads(get_blob(m["baseline"]["native38_original_manifest"]))
    # Actual Native37 authority; previous zero-entry scopes use exact prior_manifest37.
    adoption37 = json.loads(get_blob(m["baseline"]["native37_adoption"]))
    observation37 = json.loads(get_blob(m["baseline"]["native37_observation"]))
    observer_entry37 = json.loads(get_blob(m["baseline"]["native37_observer_entry"]))
    observer_receipt37 = json.loads(get_blob(m["baseline"]["native37_observer_actual_receipt"]))
    observer_peer37 = json.loads(get_blob(m["baseline"]["native37_observer_peer"]))
    observer_plan37 = json.loads(get_blob(m["baseline"]["native37_observer_plan"]))
    require(prior_manifest37["schema"] == "P196_FINITE196_NATIVE37_MANIFEST_V1" and
        prior_manifest37["counts"] == json.loads("{\"copied_providers\":195,\"copied_object_bytes\":105690600,\"new_sources\":9,\"source_bytes\":173535,\"drivers\":9,\"driver_bytes\":17402,\"public_types\":28,\"ordered_audits\":28}") and
        prior_manifest37["current_consumption"] == {"authority":m["baseline"]["current1130"],"count":1130,"excluded_source_ids":current34["excluded_source_ids"]} and
        prior_manifest37["baseline"]["actual195"] == m["baseline"]["actual195"] and
        prior_manifest37["baseline"]["native34_adoption"] == m["baseline"]["native34_adoption"] and
        prior_manifest37["baseline"]["native34_ratification"] == m["baseline"]["native34_ratification"],
        "Exact original Native37 frozen nine-source manifest and actual195 authority")
    require(adoption37["schema"] == "P196_FINITE196_NATIVE37_ROOT_ADOPTION_V1" and
        adoption37["status"] == "VERIFIED_COMPLETE_NATIVE37_PARTITION" and
        adoption37["origin"] == json.loads("{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1}") and
        adoption37["prior_actual195"] == m["baseline"]["actual195"] and
        adoption37["prior_adoption"] == m["baseline"]["native34_adoption"] and
        adoption37["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption37["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption37["findings"] == [] and adoption37["complete_batch"] is True and adoption37["comparisons"] == 1018 and
        adoption37["original_provider_count"] == 195 and adoption37["provider_count_after_admission"] == 198 and
        adoption37["prior_provider_scopes_unchanged"] is True and adoption37["provider_recompilations"] == 0 and
        adoption37["new_original_object_bytes"] == 3859552 and
        adoption37["binary_full_readback"] == m["baseline"]["native37_member_readback"],
        "Exact actual Native37 three-admission seven-consumed complete mixed partition")
    require(adoption37["source_dispositions"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarMinimumStockReset\",\"source\":{\"git_blob\":\"4286866b144b40aa3a6bee4e8eaff28c57918ef8\",\"bytes\":31331,\"sha256\":\"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarMinimumStockNormalization\",\"source\":{\"git_blob\":\"09508d9cef59830f9196bf6f8c7c64751864ef4d\",\"bytes\":25667,\"sha256\":\"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d\"},\"status\":\"EXPLICIT_UNINVOKED\",\"consumed\":false},{\"index\":2,\"module\":\"P196.OriginalMotifNinePrefixBoundary\",\"source\":{\"git_blob\":\"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77\",\"bytes\":27476,\"sha256\":\"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":3,\"module\":\"P196.OriginalMotifNineCapWindow\",\"source\":{\"git_blob\":\"79471d27c1ffc183b5772b119012d9e4a9804da4\",\"bytes\":14008,\"sha256\":\"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarNonresetAnchor\",\"source\":{\"git_blob\":\"c102939a922236f76aabd3906d6cb5fc5ded2a79\",\"bytes\":18045,\"sha256\":\"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":5,\"module\":\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"source\":{\"git_blob\":\"86dda912dbaba1bce65862cd6bda4451515cbeef\",\"bytes\":16554,\"sha256\":\"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":6,\"module\":\"P196.OriginalMotifNineCapWindowReset\",\"source\":{\"git_blob\":\"f4d077dc7ea489a214806c4676fa45fba50aa056\",\"bytes\":5478,\"sha256\":\"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c\"},\"status\":\"EXPLICIT_UNINVOKED\",\"consumed\":false},{\"index\":7,\"module\":\"P196.OriginalMotifNineInwardDrift\",\"source\":{\"git_blob\":\"9865c99f75564f125363d54e661603fefaa32609\",\"bytes\":25108,\"sha256\":\"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":8,\"module\":\"P196.OriginalMotifNineAnchorTransition\",\"source\":{\"git_blob\":\"cbab3518f902009c8cbea692bb6b93ccce4345a1\",\"bytes\":9868,\"sha256\":\"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true}]") and
        adoption37["consumed"] == [row for row in adoption37["source_dispositions"] if row["consumed"] is True] and
        adoption37["rejected_sources"] == [adoption37["source_dispositions"][i] for i in [0,3,4,5]] and
        adoption37["uninvoked"] == [adoption37["source_dispositions"][i] for i in [1,6]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption37["rejected_sources"]) and
        all(row["status"] == "EXPLICIT_UNINVOKED" and row["consumed"] is False for row in adoption37["uninvoked"]) and
        adoption37["unresolved_sources"] == adoption37["no_source_entry"] == [] and
        [row["index"] for row in adoption37["source_and_type_admissions"]] == [2,7,8] and
        all(row["index"] == i and row["module"] == prior_manifest37["build_order"][i]["module"] and
            row["source"] == prior_manifest37["build_order"][i]["source"] for i,row in enumerate(adoption37["source_dispositions"])),
        "All nine original dispositions: seven consumed, four rejected, two explicitly uninvoked")
    scope_fields37 = json.loads("[\"index\",\"module\",\"source\",\"driver\",\"source_API\",\"source_peer\",\"imports\",\"public_types\",\"ordered_source_audits\",\"ordered_type_audits\",\"printed_axioms\",\"object\",\"object_member\",\"type_object_member\",\"scope\",\"evidence\",\"original_run\"]")
    expected_scopes37 = json.loads("[{\"index\":2,\"module\":\"P196.OriginalMotifNinePrefixBoundary\",\"source\":{\"git_blob\":\"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77\",\"bytes\":27476,\"sha256\":\"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785\"},\"driver\":{\"git_blob\":\"1680fa3ed904240485361266e533235039d42efa\",\"bytes\":1733,\"sha256\":\"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427\"},\"source_API\":{\"git_blob\":\"a347bcabcc50e5e516a08148ebc950652bdfc46a\",\"bytes\":172944,\"sha256\":\"cd5d283dfea48f43a238dc507391eeca287e469c5622d6db4596c5d274dbce69\"},\"source_peer\":{\"git_blob\":\"c1fccf010e53610d59223ed78616f28461b4f182\",\"bytes\":8308,\"sha256\":\"53855ed0aeeb503e82d70e8fd59006b3eb8a2c9a49ba40c160c36d3952241b06\"},\"imports\":[\"P196.OriginalMotifNineReturnSigns\"],\"public_types\":6,\"ordered_source_audits\":[\"P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition\",\"P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic\",\"P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last\",\"P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last\",\"P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle\",\"P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic\"],\"ordered_type_audits\":[\"P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition\",\"P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic\",\"P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last\",\"P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last\",\"P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle\",\"P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic\"],\"printed_axioms\":[{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition\",\"axioms\":[]},{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic\",\"axioms\":[]},{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last\",\"axioms\":[\"propext\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last\",\"axioms\":[\"propext\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle\",\"axioms\":[\"propext\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic\",\"axioms\":[\"propext\",\"Quot.sound\"]}],\"object\":{\"bytes\":1511016,\"git_blob\":\"b2fca1e62cafb7318cbfe91061bc71ef0e8c4a30\",\"sha256\":\"8755422a59c07069b5dbf8fd44cd2fcb71dd3f30fd704bd763935aad1f1c6067\"},\"object_member\":{\"path\":\"source_2/OriginalMotifNinePrefixBoundary.olean\",\"pin\":{\"git_blob\":\"b2fca1e62cafb7318cbfe91061bc71ef0e8c4a30\",\"bytes\":1511016,\"sha256\":\"8755422a59c07069b5dbf8fd44cd2fcb71dd3f30fd704bd763935aad1f1c6067\"}},\"type_object_member\":{\"path\":\"source_2_public_types/Audit.olean\",\"pin\":{\"git_blob\":\"715457d346fcc7a5d2f7b87ae50aa3beca627a4c\",\"bytes\":17336,\"sha256\":\"4455509016dff9150cb7ed82af8464ace05be1293f3fe206a2c1c2557a4eb9c6\"}},\"scope\":\"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.\",\"evidence\":{\"consumed\":{\"git_blob\":\"1003768686430b5c9fb5d9865124b929a0aebfc1\",\"bytes\":3347,\"sha256\":\"02c45d15402562fc3e2fb463e4ff21dc10b95cfa3c1defbc56ea0ac046eec317\"},\"started\":{\"git_blob\":\"9e6a0b1771d74095dcce7a7947462ab28950657c\",\"bytes\":372,\"sha256\":\"07f7cfa2293bf1d89908cbe259f87968b85e06b2b612817a2fa29294774129e8\"},\"source_receipt\":{\"git_blob\":\"86360b4a984ab543f96b4135cd133fe1ec406a0f\",\"bytes\":2081,\"sha256\":\"949f12e9ba8c52d855392293881b26659d509872bda2f3e8d4e3c6d06416b96d\"},\"qualified_receipt\":{\"git_blob\":\"8650cc9c060275a97426bedd21c3b791739ac446\",\"bytes\":5001,\"sha256\":\"e7830af1c718bb3a4bd6684d8671ffb9a6db4c0732c3417f5ea6e2fb1e4d004f\"},\"source_stdout\":{\"git_blob\":\"9bd980ddbbb3b5e7ebc7027f47cd032bdb623dfb\",\"bytes\":603,\"sha256\":\"1321a62bde4ad9d0348bc285fa1914584d8af925a187520ab8db3e8c15086feb\"},\"source_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"},\"type_entry\":{\"git_blob\":\"e5ec73c917130def42ebb85bf7fcb5dc5ee18507\",\"bytes\":822,\"sha256\":\"bdd465822744b4654672cc81e90a07b03e3d2bf420157bacb142dfdf180c148e\"},\"type_receipt\":{\"git_blob\":\"2742c7600de9415e39f49d3a53ce0d1e35103115\",\"bytes\":2197,\"sha256\":\"245f16e1de470fb3b4ea6a5fe10deffe08531c09262a2aff9af4e5fc84bb402e\"},\"type_stdout\":{\"git_blob\":\"9fb65a5c8d80a4680efe164dfd1f31ef8db81237\",\"bytes\":2054,\"sha256\":\"dfce182971d9370c988c93dc89e2096e431176f0f592b21bbd9e2eea0712bb4a\"},\"type_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}},\"original_run\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1}},{\"index\":7,\"module\":\"P196.OriginalMotifNineInwardDrift\",\"source\":{\"git_blob\":\"9865c99f75564f125363d54e661603fefaa32609\",\"bytes\":25108,\"sha256\":\"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224\"},\"driver\":{\"git_blob\":\"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708\",\"bytes\":2034,\"sha256\":\"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761\"},\"source_API\":{\"git_blob\":\"e52c600ec8575840e771db5b7bd73dbd18581b2b\",\"bytes\":320712,\"sha256\":\"4ae14aa621f0e4fe650c14ef692c3aa743ef8c39c6ae2f84691b90cc4b743156\"},\"source_peer\":{\"git_blob\":\"bf64e958f06724d08f1e900648444acf8577debd\",\"bytes\":5422,\"sha256\":\"89e416f3d93fc17c713497284e82b704b44a1450dee1f4db4c1ce8e3803db8fd\"},\"imports\":[\"P196.OriginalMotifNineProductiveContraction\"],\"public_types\":3,\"ordered_source_audits\":[\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward\",\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign\",\"P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch\"],\"ordered_type_audits\":[\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward\",\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign\",\"P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch\"],\"printed_axioms\":[{\"declaration\":\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward\",\"axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign\",\"axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch\",\"axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]}],\"object\":{\"bytes\":1473272,\"git_blob\":\"160e7db44fdc774357d102ba46c44465b0a7d2be\",\"sha256\":\"7d703ea33b8c8fb2c770cc02be518306e9685126541506de47e447659072b210\"},\"object_member\":{\"path\":\"source_7/OriginalMotifNineInwardDrift.olean\",\"pin\":{\"git_blob\":\"160e7db44fdc774357d102ba46c44465b0a7d2be\",\"bytes\":1473272,\"sha256\":\"7d703ea33b8c8fb2c770cc02be518306e9685126541506de47e447659072b210\"}},\"type_object_member\":{\"path\":\"source_7_public_types/Audit.olean\",\"pin\":{\"git_blob\":\"59768de27467580a7a4688434851347b7cccb2e0\",\"bytes\":17336,\"sha256\":\"58a874fe6869680c855837d17b0a01e32890453efbae80b40ad46b51dd07d2b2\"}},\"scope\":\"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.\",\"evidence\":{\"consumed\":{\"git_blob\":\"2f0a04d47110c945417c76b9a8838f76e2578c67\",\"bytes\":2981,\"sha256\":\"6c58403020e6328527fb01e0ebd829f1b06b4862ad99839986514d09f36e7dce\"},\"started\":{\"git_blob\":\"d8d539740b2b3c60482e709a253daac3c275e407\",\"bytes\":369,\"sha256\":\"31d6f5bebe35510e736cbbdf945d3c668e0a82bfc25cc0d80786c71c7ac37c50\"},\"source_receipt\":{\"git_blob\":\"a88002b98109afdd37ad3f4785624d1fa64b14b1\",\"bytes\":1803,\"sha256\":\"f3ab6387659cc0fcd3d816f8a6f130f8f617b1fe2fc58b1ceb4b1c95bae34e93\"},\"qualified_receipt\":{\"git_blob\":\"9df2decd127b030678d27cf709d3a10bf7e42e13\",\"bytes\":4394,\"sha256\":\"51a31f38c11a29bd8c1f05b15ab9509f42081bdc288acc0844d08d9da3d6464d\"},\"source_stdout\":{\"git_blob\":\"f5d5a828fb40afded45bb9a05dd58d94f95de413\",\"bytes\":413,\"sha256\":\"3d4dcf433399e3c5eb5eec05d205e40274c8531e5cf283233c8e656c912f81a6\"},\"source_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"},\"type_entry\":{\"git_blob\":\"5da9495520351a9b2d724ff1bba973ebca9276d0\",\"bytes\":819,\"sha256\":\"5c56dd91ae1e3612b2770f605c004ffa0be82b5aa38f44c4fbe423eb86a1fea6\"},\"type_receipt\":{\"git_blob\":\"c1b74a6f99fbcd0286ff988eddcd68a39efb2e2c\",\"bytes\":1919,\"sha256\":\"5ee7b7755d7db9bd96b1f4a1e69c0a67d70b95540d2e8483e0662957168e0d16\"},\"type_stdout\":{\"git_blob\":\"44c3f03ae4efd26e4e330a124460a00256dbfffb\",\"bytes\":2934,\"sha256\":\"f8fe1f02165705d9fa449a0fad08a07f0a48bb3f82354d27b053562619bdd0e1\"},\"type_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}},\"original_run\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1}},{\"index\":8,\"module\":\"P196.OriginalMotifNineAnchorTransition\",\"source\":{\"git_blob\":\"cbab3518f902009c8cbea692bb6b93ccce4345a1\",\"bytes\":9868,\"sha256\":\"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c\"},\"driver\":{\"git_blob\":\"933148ff42615f5e85a187e726544cbb8db2ec9c\",\"bytes\":2165,\"sha256\":\"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f\"},\"source_API\":{\"git_blob\":\"fd50703d94e19827867ace2e4831e6b1a3c9c104\",\"bytes\":178457,\"sha256\":\"ca059b4e08aedbfbc5e2b1a84c27bd7eafb264e75a5e343f39a5ce25d321721a\"},\"source_peer\":{\"git_blob\":\"9fd60d97b761a2751632bbd3ff6eb769e0f3344f\",\"bytes\":8002,\"sha256\":\"c1d71dc1fff46dabe9cac72c866fea54455f6bda993172c956e5cb9140430538\"},\"imports\":[\"P196.OriginalMotifNineReturnSigns\"],\"public_types\":4,\"ordered_source_audits\":[\"P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign\",\"P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign\",\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor\",\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor\"],\"ordered_type_audits\":[\"P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign\",\"P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign\",\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor\",\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor\"],\"printed_axioms\":[{\"declaration\":\"P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign\",\"axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign\",\"axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor\",\"axioms\":[\"propext\",\"Quot.sound\"]},{\"declaration\":\"P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor\",\"axioms\":[\"propext\",\"Quot.sound\"]}],\"object\":{\"bytes\":875264,\"git_blob\":\"b092215f98a5e131ddc27d2493b4e990e55bf62a\",\"sha256\":\"57c55fb83c8b470fb6e38ad463ff4780f0a191d0600530ccd585fb453f811ff6\"},\"object_member\":{\"path\":\"source_8/OriginalMotifNineAnchorTransition.olean\",\"pin\":{\"git_blob\":\"b092215f98a5e131ddc27d2493b4e990e55bf62a\",\"bytes\":875264,\"sha256\":\"57c55fb83c8b470fb6e38ad463ff4780f0a191d0600530ccd585fb453f811ff6\"}},\"type_object_member\":{\"path\":\"source_8_public_types/Audit.olean\",\"pin\":{\"git_blob\":\"cca4b4b0f60c16503cd22a6b4a3853f6f4d5f62a\",\"bytes\":17344,\"sha256\":\"89b53b9abb30d3c01674362a95127f3dd4dc2bd44b76f185a0ed39e4938a31c4\"}},\"scope\":\"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.\",\"evidence\":{\"consumed\":{\"git_blob\":\"2248fd0a74f6e37f17a74c84f3f8a79988356f7d\",\"bytes\":3105,\"sha256\":\"08d9795e8657a679eac4e4aa7129db2d8d0ad4619899f21dc06d92b8711b0c38\"},\"started\":{\"git_blob\":\"376051f8b79036e21b2e1e8ff129d59e5e871bc7\",\"bytes\":373,\"sha256\":\"379ef721815ffecc2788addd724b5b23090040f4fb1a20678f89a1025ff209ec\"},\"source_receipt\":{\"git_blob\":\"c548185114f651415814c0e4237b555d04745114\",\"bytes\":1922,\"sha256\":\"afa4b94ba1191a3b6ce571ded08e2a8deb3c9fa2928136daf06e1f7cf11777e9\"},\"qualified_receipt\":{\"git_blob\":\"1bac7048c6447c0038b2dd719a1dd37dc7b04c8d\",\"bytes\":4661,\"sha256\":\"8f179466c6a1ec30249a097d29cb0e235297651200dbe257f09634e244010d78\"},\"source_stdout\":{\"git_blob\":\"c14192c7ebe648c6db6e62bf1639380ea4928cc5\",\"bytes\":476,\"sha256\":\"47c64d1f68f6cb25e75f8dd991daa72a9e67f47aa1c4be764108be3f80a3b20c\"},\"source_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"},\"type_entry\":{\"git_blob\":\"930150c13fd7df94151e2d68f197c81c1428db43\",\"bytes\":824,\"sha256\":\"128c926a44156881afcf30567d123a52fd0bddd32e8e1a800ee1fd61bda16cd1\"},\"type_receipt\":{\"git_blob\":\"d0b6d0b5734cdd509244d01b0b83c5b41b537157\",\"bytes\":2039,\"sha256\":\"9e17f2e87a94a5f8ac616c2b2ab3bd0573d65cd7a75a6966f45a89d786f495a0\"},\"type_stdout\":{\"git_blob\":\"604def3fab98459edb0aa1bcf51a194f6f2f9018\",\"bytes\":4347,\"sha256\":\"3d85012d6eee5c2b0bf3de720240fd72f03fa2e0431ff13464da79e3049450df\"},\"type_stderr\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}},\"original_run\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1}}]")
    require([{k: row[k] for k in scope_fields37} for row in adoption37["source_and_type_admissions"]] == expected_scopes37 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption37["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption37["source_and_type_admissions"]) and
        sum(row["public_types"] for row in adoption37["source_and_type_admissions"]) == 13 and
        sum(len(row["ordered_type_audits"]) for row in adoption37["source_and_type_admissions"]) == 13 and
        sum(row["object"]["bytes"] for row in adoption37["source_and_type_admissions"]) == 3859552,
        "Exact complete source/type/API/peer/import/object and ordered-axiom scope")
    require(observation37["schema"] == "P196_FINITE196_NATIVE37_OBSERVATION_V1" and
        observation37["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        observation37["findings"] == [] and observation37["comparisons"] == 1018 and observation37["complete_batch"] is True and
        observation37["restored_providers"] == 195 and observation37["selected_sources"] == 9 and
        observation37["admitted_source_count"] == 3 and observation37["admitted_full_types"] == observation37["admitted_ordered_audits"] == 13 and
        observation37["all_current_members_read"] is True and observation37["current_member_count"] == 80 and
        observation37["actual_native_or_provider_execution_by_observer"] == observation37["old_original_endpoint_requests"] == 0 and
        observation37["source_dispositions"] == adoption37["source_dispositions"] and
        observation37["plan"] == m["baseline"]["native37_observer_plan"] and
        observation37["run_id"] == adoption37["origin"]["run_id"] and observation37["job_id"] == adoption37["origin"]["job_id"] and
        observation37["head"] == adoption37["origin"]["head"] and len(observation37["admitted_candidates"]) == 3,
        "One valid complete current observation binds all eighty original members")
    for admitted37, candidate37 in zip(adoption37["source_and_type_admissions"], observation37["admitted_candidates"]):
        target37 = prior_manifest37["build_order"][admitted37["index"]]
        require(admitted37["index"] == candidate37["index"] and admitted37["module"] == target37["module"] == candidate37["module"] and
            admitted37["source"] == target37["source"] == candidate37["source"] and
            admitted37["driver"] == target37["public_type_audit"]["source"] == candidate37["driver"] and
            admitted37["source_API"] == target37["api"] and admitted37["source_peer"] == target37["peer"] and
            admitted37["imports"] == target37["imports"] and
            admitted37["public_types"] == target37["public_type_audit"]["public_type_count"] == candidate37["public_type_count"] and
            admitted37["ordered_source_audits"] == target37["audits"] == candidate37["ordered_audits"] and
            admitted37["printed_axioms"] == candidate37["printed_axioms"] and admitted37["object"] == candidate37["object"] and
            admitted37["object_member"] == candidate37["object_member"] and admitted37["type_object_member"] == candidate37["type_object_member"] and
            all(admitted37["evidence"][k] == candidate37[k] for k in ["source_receipt","qualified_receipt","type_receipt"]),
            "Actual admitted full-type and original object contracts match the complete frozen subject")
    require(adoption37["observer_execution"] == json.loads("{\"actual_observer_invocations\":1,\"complete_results\":1,\"valid_results\":1,\"original_job_log_requests\":1}") and
        adoption37["actual_observer_invocations"] == adoption37["complete_results"] == adoption37["valid_results"] == adoption37["original_job_log_requests"] == 1 and
        adoption37["observer"] == m["baseline"]["native37_observer"] and adoption37["observer_result"] == m["baseline"]["native37_observation"] and
        adoption37["observer_plan"] == m["baseline"]["native37_observer_plan"] and adoption37["observer_input"] == m["baseline"]["native37_observer_input"] and
        adoption37["observer_peer"] == m["baseline"]["native37_observer_peer"] and
        adoption37["actual_observer_receipt"] == m["baseline"]["native37_observer_actual_receipt"],
        "Observer SOURCE and RESULT remain distinct; one valid completion and one original log")
    require(observer_entry37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_OBSERVER_ENTRY_V1\",\"status\":\"ROOT_BOUND_OBSERVER_ENTERING\",\"subject\":{\"source\":{\"git_blob\":\"551e0afd1d7e889ff5d9fdac8388546198044401\",\"bytes\":29366,\"sha256\":\"5ab72c70a467b63c143cd83a3af66114a2773cd972484d1ae8167adbc68427d0\"},\"plan\":{\"git_blob\":\"1f6931afcef999259673b22c86cabd352825a3d0\",\"bytes\":545016,\"sha256\":\"bcb2ad5b18ed5592b518e2605e75ea6998d04a287e529bda0644866134975261\"},\"schema\":{\"git_blob\":\"c24b89a9b46540c51db78c1d84bff9b451a0648d\",\"bytes\":7248,\"sha256\":\"e71902f59ce606cbebdd49b27d2917ce93e14f55c0420c23e25e0ec3769ffea0\"},\"interface\":{\"git_blob\":\"13a36bc141eb3f5e456ed9f59cb3fc899c07cc9a\",\"bytes\":10340,\"sha256\":\"a14541930ad7c987e72a144fd4482dad35fa43e0d3925d50daff8925817aac7c\"}},\"peer\":{\"git_blob\":\"7381b1eb0b10a161f9cbb78e190f9e1293b6c89d\",\"bytes\":2123,\"sha256\":\"d4d4f3193b547d6590522a8bd00d77609b75d2bacfd46b1999c9234d1272ee00\"},\"input\":{\"git_blob\":\"b5bd077ec9e3685b7f004e9d27f52ece7bdd63c8\",\"bytes\":48358,\"sha256\":\"ffc11a6210740dbef49049e7a77007a3e483e2d07e49815ffd96c4c660a0eb17\"},\"origin\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1},\"current_member_readback\":{\"git_blob\":\"aa80013adcc74b2140504e54adb122fa94eff8dd\",\"bytes\":4448,\"sha256\":\"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4\"},\"observation_invocations\":1,\"old_original_endpoint_requests\":0,\"source_type_provider_invocations\":0}") and observer_receipt37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_OBSERVER_INVOCATION_RECEIPT_V1\",\"status\":\"COMPLETED\",\"entry\":{\"git_blob\":\"19bddbb3424cb082c0620301e118c8a2acab5306\",\"bytes\":1773,\"sha256\":\"fb163b9febd2654ba66150ed8740d6766bb16ed97e131f3331ae4c79c05a0e35\"},\"source\":{\"git_blob\":\"551e0afd1d7e889ff5d9fdac8388546198044401\",\"bytes\":29366,\"sha256\":\"5ab72c70a467b63c143cd83a3af66114a2773cd972484d1ae8167adbc68427d0\"},\"plan\":{\"git_blob\":\"1f6931afcef999259673b22c86cabd352825a3d0\",\"bytes\":545016,\"sha256\":\"bcb2ad5b18ed5592b518e2605e75ea6998d04a287e529bda0644866134975261\"},\"input\":{\"git_blob\":\"b5bd077ec9e3685b7f004e9d27f52ece7bdd63c8\",\"bytes\":48358,\"sha256\":\"ffc11a6210740dbef49049e7a77007a3e483e2d07e49815ffd96c4c660a0eb17\"},\"peer\":{\"git_blob\":\"7381b1eb0b10a161f9cbb78e190f9e1293b6c89d\",\"bytes\":2123,\"sha256\":\"d4d4f3193b547d6590522a8bd00d77609b75d2bacfd46b1999c9234d1272ee00\"},\"result\":{\"git_blob\":\"115ad2b0925d1317d6d5f0ae269dbecac9a62c7b\",\"bytes\":108968,\"sha256\":\"d453da7733e01542272137ccd5b75ecab8e650c2d7c219ad86efd7eae569b64e\"},\"observer_invocations\":1,\"actual_member_reads\":80,\"old_original_endpoint_requests\":0,\"source_type_provider_invocations\":0,\"findings\":[]}") and
        observer_peer37["status"] == "CLOSED_COMPACT_FINITE196_NATIVE37_OBSERVER" and observer_peer37["findings"] == [] and observer_peer37["comparisons"] == 191 and
        observer_entry37["subject"] == observer_peer37["subject"] and observer_entry37["subject"]["source"] == m["baseline"]["native37_observer"] and
        observer_entry37["origin"] == adoption37["origin"] and observer_receipt37["source"] == observer_entry37["subject"]["source"] and
        observer_receipt37["result"] == m["baseline"]["native37_observation"] and observer_receipt37["observer_invocations"] == 1 and
        observer_receipt37["actual_member_reads"] == 80 and observer_receipt37["source_type_provider_invocations"] == observer_receipt37["old_original_endpoint_requests"] == 0,
        "Compact actual observer entry and receipt selectors retain exact current evidence")
    require(observer_plan37["frozen"]["manifest"] == m["baseline"]["native37_original_manifest"] and
        observer_plan37["frozen"]["controller"] == m["baseline"]["native37_original_controller"] and
        observer_plan37["counts"] == prior_manifest37["counts"] and observer_plan37["targets"] == prior_manifest37["build_order"] and
        observer_plan37["expected_run"] == json.loads("{\"id\":53257872869,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1,\"job_name\":\"preserve-original-bytes\",\"source_step\":\"Copy195 exact existing objects and verify frozen fresh Lean sources\",\"job_id\":164929822729}") and
        observer_plan37["current_publication_history"] == adoption37["current_native37_publication_history"],
        "Exact observer plan binds original controls and origin")
    for old_history_key37, old_history_value37 in adoption34.items():
        if old_history_key37.startswith("prior_native"):
            require(adoption37[old_history_key37] == old_history_value37, "Literal retained earlier history " + old_history_key37)
    require(adoption37["prior_native34_observer_execution"] == adoption34["observer_execution"] and
        adoption37["prior_native34_ratification"] == m["baseline"]["native34_ratification"] and
        adoption37["prior_native34_closed_routes"] == ratification34["closed_routes"] and
        adoption37["prior_native34_data_adopter_history"] == json.loads("{\"entry\":{\"git_blob\":\"31eb648892d48e23111a5747ca747c3cbe8ea97e\",\"bytes\":1486,\"sha256\":\"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae\"},\"result\":{\"git_blob\":\"1bde0f1e2b545fd26981f99394c5350dac6fc4bf\",\"bytes\":2424651,\"sha256\":\"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc\"},\"receipt\":{\"git_blob\":\"a83c4d29f26b72781e37697b39f4a6bd774fb3de\",\"bytes\":2044,\"sha256\":\"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b\"},\"Root_peer\":{\"git_blob\":\"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d\",\"bytes\":2098,\"sha256\":\"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4\"},\"actual_invocations\":1,\"complete_results\":1,\"distinct_results\":1}") and
        adoption37["prior_native34_publication_history"] == json.loads("{\"publisher_invocations\":1,\"actual_native_activations\":1,\"activation_receipt\":{\"git_blob\":\"8629cc8059ed8a2587245a80100f75c7d5240130\",\"bytes\":875,\"sha256\":\"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a\"},\"publisher_entry\":{\"git_blob\":\"6fca13cb5433571fcfefd6edcc31e456fc851d36\",\"bytes\":988,\"sha256\":\"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839\"},\"actual_receipt_schema\":\"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1\",\"publication_result\":{\"record\":{\"git_blob\":\"f8e8a9b6dc37976effa604997f02277293cdcd34\",\"bytes\":349,\"sha256\":\"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef\"},\"path\":[]},\"publication_result_reference\":{\"record\":{\"git_blob\":\"8629cc8059ed8a2587245a80100f75c7d5240130\",\"bytes\":875,\"sha256\":\"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a\"},\"path\":[\"result\"]},\"initial_stage_checkpoint\":\"fb8455d7c41cab45537f9f031881cf66c4e1accc\",\"initial_stage_readback\":{\"git_blob\":\"c1cac16bc79c10aeba33aeef2674b29bd13a62be\",\"bytes\":18105,\"sha256\":\"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1\"},\"actual_activation_parent\":\"086d7eb2d3838f3eadda07e191a174e11d95ced2\",\"actual_activation_head\":\"f472c69bb9c5b7dcae47317c86b0e300b89ef399\",\"successful_publisher_checks\":6,\"automatic_retry\":false,\"parent_preflight_basis\":{\"publisher\":{\"git_blob\":\"5b54da48c35331876f808941b5f231bb3432771c\",\"bytes\":5163,\"sha256\":\"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf\"},\"returned_result\":{\"record\":{\"git_blob\":\"f8e8a9b6dc37976effa604997f02277293cdcd34\",\"bytes\":349,\"sha256\":\"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef\"},\"path\":[]},\"successful_checks\":6,\"required_files\":[{\"name\":\"controller\",\"path\":\"research/checkpoints/494839-finite196-native34/CONTROLLER.py\",\"pin\":{\"git_blob\":\"1e533506d333e09948666d9e3d199bd854fd41f0\",\"bytes\":536747,\"sha256\":\"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce\"}},{\"name\":\"manifest\",\"path\":\"research/checkpoints/494839-finite196-native34/MANIFEST.json\",\"pin\":{\"git_blob\":\"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10\",\"bytes\":136737,\"sha256\":\"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6\"}},{\"name\":\"workflow\",\"path\":\".github/workflows/research-494839-finite196-native34-once.yml\",\"pin\":{\"git_blob\":\"0458ea6dd30b754c68e7cf8859b20532139dc551\",\"bytes\":2733,\"sha256\":\"4f2ec74cd9a753c9a9970439e8cb8884a5bffbeeb08f1be720010b0ed897c272\"}},{\"name\":\"peer\",\"path\":\"research/checkpoints/494839-finite196-native34/PEER.json\",\"pin\":{\"git_blob\":\"5ca340b74961c52ab8b4418876292a70a8d29175\",\"bytes\":4422,\"sha256\":\"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd\"}},{\"name\":\"release\",\"path\":\"research/checkpoints/494839-finite196-native34/ROOT_RELEASE.json\",\"pin\":{\"git_blob\":\"bbfccc954bee12e430ad0c1535fa01aff23b0539\",\"bytes\":2999,\"sha256\":\"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0\"}}],\"activation_absent_required\":true,\"raw_parent_check_rows_retained\":false},\"origin_basis\":\"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.\",\"qualification\":\"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred.\"}") and
        adoption37["prior_native35_zero_entry_history"] == {"closure":m["baseline"]["native35_zero_entry_closure"],"history":zero35,"new_adoption_created":False,"observer_invoked":False,"adopter_invoked":False} and
        adoption37["prior_native36_zero_entry_history"] == {"closure":m["baseline"]["native36_zero_entry_closure"],"history":zero36,"new_adoption_created":False,"observer_invoked":False,"adopter_invoked":False} and
        adoption37["global_status"] == adoption34["global_status"] and adoption37["closed_original_routes"] == adoption34["closed_original_routes"] and
        adoption37["additional_prior_closed_routes"] == adoption34["additional_prior_closed_routes"],
        "Actual34 and separate zero-entry35/36 retain every older authority and execution history")
    current37 = json.loads(get_blob(m["baseline"]["current1137"]))
    ids37 = sorted(set(current34["excluded_source_ids"] + [row["source"]["git_blob"] for row in adoption37["consumed"]]))
    require(current37["schema"] == "P196_CURRENT_ORIGINAL1137_CONSUMPTION_V1" and
        current37["status"] == "ROOT_ADOPTED_CURRENT_EXACT1137" and current37["prior_context"] == m["baseline"]["current1130"] and
        current37["prior_count"] == 1130 and current37["native37_adoption"] == m["baseline"]["native37_adoption"] and
        current37["native37_observation"] == m["baseline"]["native37_observation"] and
        current37["native37_inventory"] == observation37["documents"]["inventory"] and
        current37["count"] == prior_manifest38["current_consumption"]["count"] == 1137 and current37["excluded_source_ids"] == ids37 and len(set(ids37)) == 1137 and
        current37["entered_native37"] == adoption37["consumed"] and current37["entered_native37_count"] == 7 and
        current37["native37_uninvoked"] == adoption37["uninvoked"] and current37["native37_unresolved"] == current37["native37_no_source_entry"] == [] and
        all(row["source"]["git_blob"] not in ids37 for row in adoption37["uninvoked"]),
        "Exact previous1130 plus seven consumed identities; two original uninvoked identities remain eligible")
    providers38 = json.loads(get_blob(m["baseline"]["actual198"]))
    require(providers38["schema"] == "P196_ACTUAL198_QUALIFIED_PROVIDER_TABLE_V1" and
        providers38["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE37_PARTITION_ADOPTED" and
        providers38["retained_actual195"] == m["baseline"]["actual195"] and providers38["adoption"] == m["baseline"]["native37_adoption"] and
        providers38["current1137"] == m["baseline"]["current1137"] and providers38["providers"][:195] == providers35["providers"] and
        providers38["providers"][195:] == adoption37["source_and_type_admissions"] and
        len(providers38["providers"]) == prior_manifest38["counts"]["copied_providers"] == 198 and
        sum(row["object"]["bytes"] for row in providers38["providers"]) == prior_manifest38["counts"]["copied_object_bytes"] == 109550152 and
        providers38["counts"] == json.loads("{\"prior_qualified\":195,\"new_source_and_type_admissions\":3,\"providers\":198,\"total_object_bytes\":109550152,\"new_object_bytes\":3859552,\"new_public_types\":13,\"new_ordered_audits\":13}") and
        providers38["binary_full_readback"] == {"prior195":providers35["binary_full_readback"],"native37":adoption37["binary_full_readback"]},
        "First195 complete rows literal plus three qualified objects; exact prior195/native37 outer binary custody")
    ratification37 = json.loads(get_blob(m["baseline"]["native37_ratification"]))
    require(ratification37["schema"] == "P196_NATIVE37_ROOT_RATIFICATION_V1" and
        ratification37["status"] == "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and
        ratification37["prior_authority"] == {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],"adoption":m["baseline"]["native34_adoption"],"ratification":m["baseline"]["native34_ratification"]} and
        ratification37["actual_authority"] == {"providers":m["baseline"]["actual198"],"current":m["baseline"]["current1137"],"adoption":m["baseline"]["native37_adoption"]} and
        ratification37["origin"] == adoption37["origin"] and ratification37["counts"] == json.loads("{\"prior_providers\":195,\"admitted\":3,\"providers\":198,\"entered\":7,\"rejected\":4,\"uninvoked\":2,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1137,\"new_public_types\":13,\"new_ordered_audits\":13,\"object_bytes\":109550152}") and
        ratification37["execution"] == json.loads("{\"publisher\":1,\"native\":1,\"source\":7,\"imported_type\":3,\"original_job_log\":1,\"observer_invocations\":1,\"observer_completions\":1,\"valid_observations\":1,\"data_adopter\":1}") and
        ratification37["closed_routes"] == json.loads("\"Native37 original publisher/native/source/type/original-log/observer/adopter entries are closed. Exact recorded immutable bytes remain readable. Only fresh corrected or explicitly uninvoked sources can enter a new batch.\"") and
        ratification37["original196"] == json.loads("\"OPEN\"") and ratification37["unrestricted_all_N_DFA"] == json.loads("\"OPEN\""),
        "Exact Root actual198 ratification; original routes closed and broader obligations still open")
    require(ratification37["observer"] == json.loads("{\"source\":{\"git_blob\":\"551e0afd1d7e889ff5d9fdac8388546198044401\",\"bytes\":29366,\"sha256\":\"5ab72c70a467b63c143cd83a3af66114a2773cd972484d1ae8167adbc68427d0\"},\"plan\":{\"git_blob\":\"1f6931afcef999259673b22c86cabd352825a3d0\",\"bytes\":545016,\"sha256\":\"bcb2ad5b18ed5592b518e2605e75ea6998d04a287e529bda0644866134975261\"},\"Root_peer\":{\"git_blob\":\"7381b1eb0b10a161f9cbb78e190f9e1293b6c89d\",\"bytes\":2123,\"sha256\":\"d4d4f3193b547d6590522a8bd00d77609b75d2bacfd46b1999c9234d1272ee00\"},\"entry\":{\"git_blob\":\"19bddbb3424cb082c0620301e118c8a2acab5306\",\"bytes\":1773,\"sha256\":\"fb163b9febd2654ba66150ed8740d6766bb16ed97e131f3331ae4c79c05a0e35\"},\"input\":{\"git_blob\":\"b5bd077ec9e3685b7f004e9d27f52ece7bdd63c8\",\"bytes\":48358,\"sha256\":\"ffc11a6210740dbef49049e7a77007a3e483e2d07e49815ffd96c4c660a0eb17\"},\"result\":{\"git_blob\":\"115ad2b0925d1317d6d5f0ae269dbecac9a62c7b\",\"bytes\":108968,\"sha256\":\"d453da7733e01542272137ccd5b75ecab8e650c2d7c219ad86efd7eae569b64e\"},\"receipt\":{\"git_blob\":\"24e3330285000a80b1a40792d8933e521ca8845f\",\"bytes\":1328,\"sha256\":\"ebda7b797ea81e84f9039681c49bc41880f3040833fcda46ad6f017a6a999ffb\"}}") and ratification37["adopter"] == json.loads("{\"source\":{\"git_blob\":\"14f1089bcdc41b700646ca0fc6b88eee919c4283\",\"bytes\":251730,\"sha256\":\"986413a1c9835775be7fa6aa6f3faa6220353fd553aed4716881873a0cf8d857\"},\"Root_peer\":{\"git_blob\":\"4f3293f5ca707328684e5b5b745ea14ba68d8734\",\"bytes\":2002,\"sha256\":\"e74a06d377e17bf773ba848bbc07f12ba4a85f6edc6896f7270f13421e8678be\"},\"entry\":{\"git_blob\":\"f3cdaaec5224527285241db9bf9867ff66e639cd\",\"bytes\":1731,\"sha256\":\"95cad8b2e55e562f1ba28160ae715c2a45d154dbdadbe4a40a8016fd767cce41\"},\"input\":{\"git_blob\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"bytes\":10157989,\"sha256\":\"dbc1e38c7a3e4edc29238fad2d9eb8088755b9c32cbb3952717b38b513612375\"},\"input_readback\":{\"git_blob\":\"cbc9b3cdd0cfd496be16ab87ebbdc7fb1510e076\",\"bytes\":2051,\"sha256\":\"83d02ec81b2350c75c3e975a67a29099f1731d8919379f2be77f5a1f45ff58eb\"},\"result\":{\"git_blob\":\"ea6543459b6c7ccfc5d13ba7ffed652acd358bb0\",\"bytes\":2586748,\"sha256\":\"fe1661ca7d7c3e0c738c0e8a6741e3bbd6af7fe74336c1cb7be944a2f7fdf716\"},\"receipt\":{\"git_blob\":\"351fa2d4952139aba57cffbc33b717f2a3bb4695\",\"bytes\":2483,\"sha256\":\"cb950afe99fbcbb6d19342444c29091f5779f9ec0c7f344b1112fd02b998275e\"}}") and
        ratification37["actual_evidence"] == json.loads("{\"member_readback\":{\"git_blob\":\"aa80013adcc74b2140504e54adb122fa94eff8dd\",\"bytes\":4448,\"sha256\":\"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4\"},\"initial_member_readback\":{\"git_blob\":\"e2423e09166233b31430dc0a6ffc0635b906930f\",\"bytes\":25235,\"sha256\":\"4e0b908ce4ce9302be86fb33d16cc1cbbb6067329cf39ef087bd7a379d2c96a0\"},\"physical_readback\":{\"git_blob\":\"31e2f651994822cfeb0edc28dee921ff550007af\",\"bytes\":37842,\"sha256\":\"c34a6cdc4d4f80427482ca35b26daf5e1676f0cb885c412b88ff35e6c1d44a13\"},\"companion_readback\":{\"git_blob\":\"9f9b68bb15d1c893ef1dc8fe3b816eb3e825df7f\",\"bytes\":6100,\"sha256\":\"117f527f0e09318d07a6e875f5834d3e80030ef178b7c8d50ec3406420abe012\"},\"original_log_entry\":{\"git_blob\":\"86d7a0e30b57a48fc9f697a6204984554be5dc73\",\"bytes\":404,\"sha256\":\"f1b675c44f26ee760762a053fcf113afd096e4511c456b01b6d81441dda1bb99\"},\"original_log_receipt\":{\"git_blob\":\"7c44a80d41ad6c6f11d18cfa8e51b83cb6e97607\",\"bytes\":885,\"sha256\":\"d2314bb1f2add8fa7be7c1da46179da7031dd9ac308b6857c7c1f9231e4624f8\"}}") and
        ratification37["observer"]["source"] == m["baseline"]["native37_observer"] and
        ratification37["observer"]["result"] == m["baseline"]["native37_observation"] and
        ratification37["adopter"]["source"] == m["baseline"]["native37_adopter"] and
        ratification37["adopter"]["result"] == m["baseline"]["native37_adopter_result"],
        "Actual observer and adopter SOURCE/RESULT identities are distinct exact roles")
    adopter_entry37 = json.loads(get_blob(m["baseline"]["native37_adopter_entry"]))
    adopter_receipt37 = json.loads(get_blob(m["baseline"]["native37_adopter_actual_receipt"]))
    adopter_peer37 = json.loads(get_blob(m["baseline"]["native37_adopter_peer"]))
    adopter_result37 = json.loads(get_blob(m["baseline"]["native37_adopter_result"]))
    adopter_input_map37 = json.loads(get_blob(m["baseline"]["native37_adopter_input_map"]))
    adopter_input_readback37 = json.loads(get_blob(m["baseline"]["native37_adopter_input_readback"]))
    require(adopter_entry37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_ADOPTER_ENTRY_V1\",\"status\":\"ROOT_DATA_ADOPTER_ENTERING\",\"source\":{\"git_blob\":\"14f1089bcdc41b700646ca0fc6b88eee919c4283\",\"bytes\":251730,\"sha256\":\"986413a1c9835775be7fa6aa6f3faa6220353fd553aed4716881873a0cf8d857\"},\"bindings\":{\"git_blob\":\"a770e1c80a1c6e7e81ede46e751f78030df859c1\",\"bytes\":96691,\"sha256\":\"a9b1b4d742f4774812a85d7c8be4fceb809abb6c0f17ce7372ac472b4e8f8c26\"},\"Root_peer\":{\"git_blob\":\"4f3293f5ca707328684e5b5b745ea14ba68d8734\",\"bytes\":2002,\"sha256\":\"e74a06d377e17bf773ba848bbc07f12ba4a85f6edc6896f7270f13421e8678be\"},\"input\":{\"git_blob\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"bytes\":10157989,\"sha256\":\"dbc1e38c7a3e4edc29238fad2d9eb8088755b9c32cbb3952717b38b513612375\"},\"input_map\":{\"git_blob\":\"246c639a73b90e637f56dbbc86886e029613b1f0\",\"bytes\":7362,\"sha256\":\"a4628536fa87dc3a18fb5ad2d5b3b031edb94e5721dc1cedf33c24a04fbbad48\"},\"input_readback\":{\"git_blob\":\"cbc9b3cdd0cfd496be16ab87ebbdc7fb1510e076\",\"bytes\":2051,\"sha256\":\"83d02ec81b2350c75c3e975a67a29099f1731d8919379f2be77f5a1f45ff58eb\"},\"origin\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1},\"expected_observation\":{\"git_blob\":\"115ad2b0925d1317d6d5f0ae269dbecac9a62c7b\",\"bytes\":108968,\"sha256\":\"d453da7733e01542272137ccd5b75ecab8e650c2d7c219ad86efd7eae569b64e\"},\"invocations\":1,\"mode\":\"SYNCHRONOUS_DATA_ONLY\",\"source_type_provider_observer_original_invocations\":0}") and adopter_receipt37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_ADOPTER_RECEIPT_V1\",\"status\":\"COMPLETED_EXACT_DATA_ADOPTION_RESULT\",\"source\":{\"git_blob\":\"14f1089bcdc41b700646ca0fc6b88eee919c4283\",\"bytes\":251730,\"sha256\":\"986413a1c9835775be7fa6aa6f3faa6220353fd553aed4716881873a0cf8d857\"},\"Root_peer\":{\"git_blob\":\"4f3293f5ca707328684e5b5b745ea14ba68d8734\",\"bytes\":2002,\"sha256\":\"e74a06d377e17bf773ba848bbc07f12ba4a85f6edc6896f7270f13421e8678be\"},\"entry\":{\"git_blob\":\"f3cdaaec5224527285241db9bf9867ff66e639cd\",\"bytes\":1731,\"sha256\":\"95cad8b2e55e562f1ba28160ae715c2a45d154dbdadbe4a40a8016fd767cce41\"},\"input\":{\"git_blob\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"bytes\":10157989,\"sha256\":\"dbc1e38c7a3e4edc29238fad2d9eb8088755b9c32cbb3952717b38b513612375\"},\"input_readback\":{\"git_blob\":\"cbc9b3cdd0cfd496be16ab87ebbdc7fb1510e076\",\"bytes\":2051,\"sha256\":\"83d02ec81b2350c75c3e975a67a29099f1731d8919379f2be77f5a1f45ff58eb\"},\"result\":{\"git_blob\":\"ea6543459b6c7ccfc5d13ba7ffed652acd358bb0\",\"bytes\":2586748,\"sha256\":\"fe1661ca7d7c3e0c738c0e8a6741e3bbd6af7fe74336c1cb7be944a2f7fdf716\"},\"postcheck\":{\"git_blob\":\"d5981c9c58adc36c3c3b60e62709496c96a9d437\",\"bytes\":3437,\"sha256\":\"ea16ae5217c81d79764577952c8d47573bc930e62110630e027c63d430fd4362\"},\"outputs\":{\"adoption\":{\"git_blob\":\"0073d038944cbeb0fcccc1c230921d9e7c093cc6\",\"bytes\":158428,\"sha256\":\"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156\"},\"current\":{\"git_blob\":\"515846d200c49c85ae5ffaa0242478ae18f7cd28\",\"bytes\":59167,\"sha256\":\"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354\"},\"providers\":{\"git_blob\":\"48a45485177cff28e70bd2680792dee4f2c797cd\",\"bytes\":941324,\"sha256\":\"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c\"}},\"counts\":{\"prior_providers\":195,\"admitted\":3,\"providers\":198,\"entered\":7,\"rejected\":4,\"uninvoked\":2,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1137,\"new_public_types\":13,\"new_ordered_audits\":13},\"execution\":{\"data_adopter_invocations\":1,\"completions\":1,\"distinct_results\":1,\"observer\":0,\"native\":0,\"source_type\":0,\"provider\":0,\"original_endpoints\":0,\"refs\":0}}") and
        adopter_peer37["status"] == "CLOSED_EXACT_DATA_ONLY_ADOPTER" and adopter_peer37["findings"] == [] and adopter_peer37["comparisons"] == 2156 and
        adopter_peer37["subject"]["source"] == m["baseline"]["native37_adopter"] and
        adopter_peer37["subject"]["bindings"] == m["baseline"]["native37_adopter_bindings"] and
        adopter_peer37["subject"]["input_map"] == m["baseline"]["native37_adopter_input_map"] and
        adopter_entry37["source"] == adopter_receipt37["source"] == m["baseline"]["native37_adopter"] and
        adopter_entry37["Root_peer"] == adopter_receipt37["Root_peer"] == m["baseline"]["native37_adopter_peer"] and
        adopter_entry37["expected_observation"] == m["baseline"]["native37_observation"] and
        adopter_receipt37["outputs"] == {"adoption":m["baseline"]["native37_adoption"],"current":m["baseline"]["current1137"],"providers":m["baseline"]["actual198"]},
        "Exact reviewed actual data-adopter entry and completed receipt")
    require(adopter_result37["schema"] == "P196_FINITE196_NATIVE37_ADOPTION_BUILDER_RESULT_V1" and
        adopter_result37["status"] == "DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION" and
        adopter_result37["counts"] == adopter_receipt37["counts"] == json.loads("{\"prior_providers\":195,\"admitted\":3,\"providers\":198,\"entered\":7,\"rejected\":4,\"uninvoked\":2,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1137,\"new_public_types\":13,\"new_ordered_audits\":13}") and
        adopter_result37["complete_batch"] is True and adopter_result37["execution"] == json.loads("{\"observer\":0,\"native\":0,\"provider\":0,\"source\":0,\"driver\":0,\"original_endpoints\":0,\"refs\":0,\"writes\":0}") and
        adopter_receipt37["execution"] == json.loads("{\"data_adopter_invocations\":1,\"completions\":1,\"distinct_results\":1,\"observer\":0,\"native\":0,\"source_type\":0,\"provider\":0,\"original_endpoints\":0,\"refs\":0}"),
        "One completed data evaluation; no observer/native/source/provider/ref execution by adopter")
    output_documents37 = {"providers":providers38,"current":current37,"adoption":adoption37}
    output_pins37 = {"providers":m["baseline"]["actual198"],"current":m["baseline"]["current1137"],"adoption":m["baseline"]["native37_adoption"]}
    for output_name37, output_value37 in output_documents37.items():
        output_wrapper37 = adopter_result37["documents"][output_name37]
        require(output_wrapper37["pin"] == output_pins37[output_name37] and
            output_wrapper37["data"] == json.loads(output_wrapper37["raw"]) == output_value37,
            "Complete actual output equals published authority " + output_name37)
        check(output_wrapper37["raw"].encode("utf-8"),output_pins37[output_name37],"Exact actual output bytes " + output_name37)
    require(adopter_input_map37["source"] == m["baseline"]["native37_adopter"] and
        adopter_input_map37["bindings"] == m["baseline"]["native37_adopter_bindings"] and len(adopter_input_map37["documents"]) == 33 and
        sum(row["bytes"] for row in adopter_input_map37["documents"].values()) == 9170605 and
        adopter_input_map37["documents"]["observation"] == m["baseline"]["native37_observation"] and
        adopter_input_map37["documents"]["prior_providers"] == m["baseline"]["actual195"] and
        adopter_input_map37["documents"]["prior_consumption"] == m["baseline"]["current1130"] and
        adopter_input_map37["documents"]["prior_adoption"] == m["baseline"]["native34_adoption"] and
        adopter_input_readback37 == json.loads("{\"schema\":\"P196_NATIVE37_FULL_INPUT_RANGED_READBACK_V1\",\"status\":\"ALL_FULL_INPUT_LINES_MATCH\",\"commit\":\"bd9d3a02cab2eb0d4230bdf6a0a2be1a07819358\",\"input\":{\"git_blob\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"bytes\":10157989,\"sha256\":\"dbc1e38c7a3e4edc29238fad2d9eb8088755b9c32cbb3952717b38b513612375\"},\"ranges\":[{\"start_line\":1,\"end_line\":49,\"bytes\":1882409,\"exact\":true,\"eof_newline_from_blob_identity\":false,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true},{\"start_line\":50,\"end_line\":145,\"bytes\":201423,\"exact\":true,\"eof_newline_from_blob_identity\":false,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true},{\"start_line\":146,\"end_line\":146,\"bytes\":4616534,\"exact\":true,\"eof_newline_from_blob_identity\":false,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true},{\"start_line\":147,\"end_line\":169,\"bytes\":4601,\"exact\":true,\"eof_newline_from_blob_identity\":false,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true},{\"start_line\":170,\"end_line\":170,\"bytes\":2653792,\"exact\":true,\"eof_newline_from_blob_identity\":false,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true},{\"start_line\":171,\"end_line\":270,\"bytes\":799224,\"exact\":false,\"eof_newline_from_blob_identity\":true,\"sha\":\"dd39edea277352865eaf3234fb80898a8d8f1816\",\"matched\":true}],\"whole_constituent_documents\":33,\"whole_constituent_document_bytes\":9170605,\"mismatches\":0,\"scope\":\"Exact original canonical input is covered by contiguous1-based ranges. Every returned range has the full expected Git blob SHA and literal text equality, including final newline if returned.\"}") and
        adopter_input_readback37["input"] == adopter_entry37["input"] and adopter_input_readback37["mismatches"] == 0 and
        all(row["matched"] is True for row in adopter_input_readback37["ranges"]),
        "Large actual input is pinned and fully range-read; immutable map hydration avoids nested input transport")
    member_readback37 = json.loads(get_blob(m["baseline"]["native37_member_readback"]))
    initial_member_readback37 = json.loads(get_blob(m["baseline"]["native37_initial_member_readback"]))
    physical_readback37 = json.loads(get_blob(m["baseline"]["native37_raw_evidence_checkpoint_readback"]))
    companion_readback37 = json.loads(get_blob(m["baseline"]["native37_companion_checkpoint_readback"]))
    inventory37 = json.loads(get_blob(m["baseline"]["native37_inventory"]))
    original_result37 = json.loads(get_blob(m["baseline"]["native37_original_result"]))
    custody37 = json.loads(get_blob(m["baseline"]["native37_custody"]))
    require(original_result37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\",\"run_id\":53257872869,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"attempt\":1,\"run_number\":1,\"native_exit_code\":1,\"manifest\":{\"git_blob\":\"5d13713f6f22a8053fb27dc0f8e498d1e10e1b01\",\"bytes\":188666,\"sha256\":\"8c019b0fba48b50c18b833c5bf32e07aa4db80650e1cb28a11ad7a707f2467e5\"},\"controller\":{\"git_blob\":\"69b2565c49610139f982431bc10092ac14d07c60\",\"bytes\":644379,\"sha256\":\"47bdbf5c0e1384aac01a21a543a35d1d3ec947e44a0a54ff134158ed3392ba41\"},\"inventory\":{\"git_blob\":\"b5b796a6139266d98c68e523bc0782eb05717605\",\"bytes\":20685,\"sha256\":\"fbd7dbae489d4100c54d6bf6476179fac0866333793b438f0e0d7303f5037005\"},\"raw_tree\":\"ce8ada427945f82035321611caaa69e279a045e9\",\"members\":80,\"publication_counts\":{\"blob_creates\":8,\"tree_creates\":1},\"git_ref_changes\":0,\"old_original_endpoint_requests\":0,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\"}") and
        original_result37["status"] == "NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE" and original_result37["native_exit_code"] == 1 and
        original_result37["manifest"] == m["baseline"]["native37_original_manifest"] and
        original_result37["controller"] == m["baseline"]["native37_original_controller"] and
        original_result37["inventory"] == m["baseline"]["native37_inventory"] and
        original_result37["members"] == 80 and original_result37["git_ref_changes"] == original_result37["old_original_endpoint_requests"] == 0,
        "Original terminal failure is preserved with the complete valid partial partition")
    require(inventory37["schema"] == "P196_FINITE196_NATIVE37_ORIGINAL_MEMBER_INVENTORY_V1" and
        inventory37["status"] == "ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED" and
        inventory37["raw_tree"] == original_result37["raw_tree"] and
        inventory37["file_count"] == len(inventory37["files"]) == 80 and
        inventory37["unique_blob_count"] == len({row["pin"]["git_blob"] for row in inventory37["files"]}) == 71 and
        inventory37["total_bytes"] == sum(row["pin"]["bytes"] for row in inventory37["files"]) == 4643036,
        "Complete eighty-member original inventory and byte counts")
    require(member_readback37 == json.loads("{\"schema\":\"P196_NATIVE37_COMPLETE_ORIGINAL_MEMBER_READBACK_V1\",\"status\":\"ALL_80_ORIGINAL_MEMBERS_WHOLE_BYTE_VERIFIED\",\"origin\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1},\"commit\":\"c5618937904040b9c93fa60519789bd2e1f90ee3\",\"checkpoint_readback\":{\"git_blob\":\"31e2f651994822cfeb0edc28dee921ff550007af\",\"bytes\":37842,\"sha256\":\"c34a6cdc4d4f80427482ca35b26daf5e1676f0cb885c412b88ff35e6c1d44a13\"},\"result\":{\"git_blob\":\"b90ab8c4456a69956d8cc2271b9ed5b18338d038\",\"bytes\":1109,\"sha256\":\"2c780f03749c9065b39b13c98dea805146b2ac3252407d4fff5b19b01265ca2d\"},\"inventory\":{\"git_blob\":\"b5b796a6139266d98c68e523bc0782eb05717605\",\"bytes\":20685,\"sha256\":\"fbd7dbae489d4100c54d6bf6476179fac0866333793b438f0e0d7303f5037005\"},\"raw_tree\":\"ce8ada427945f82035321611caaa69e279a045e9\",\"text_readback\":{\"git_blob\":\"e2423e09166233b31430dc0a6ffc0635b906930f\",\"bytes\":25235,\"sha256\":\"4e0b908ce4ce9302be86fb33d16cc1cbbb6067329cf39ef087bd7a379d2c96a0\"},\"whole_text_members\":74,\"whole_binary_members\":6,\"total_members\":80,\"total_bytes\":4643036,\"binary_checks\":[{\"path\":\"source_2/OriginalMotifNinePrefixBoundary.olean\",\"expected\":{\"git_blob\":\"b2fca1e62cafb7318cbfe91061bc71ef0e8c4a30\",\"bytes\":1511016,\"sha256\":\"8755422a59c07069b5dbf8fd44cd2fcb71dd3f30fd704bd763935aad1f1c6067\"},\"actual\":{\"git_blob\":\"b2fca1e62cafb7318cbfe91061bc71ef0e8c4a30\",\"bytes\":1511016,\"sha256\":\"8755422a59c07069b5dbf8fd44cd2fcb71dd3f30fd704bd763935aad1f1c6067\"},\"matched\":true},{\"path\":\"source_2_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"715457d346fcc7a5d2f7b87ae50aa3beca627a4c\",\"bytes\":17336,\"sha256\":\"4455509016dff9150cb7ed82af8464ace05be1293f3fe206a2c1c2557a4eb9c6\"},\"actual\":{\"git_blob\":\"715457d346fcc7a5d2f7b87ae50aa3beca627a4c\",\"bytes\":17336,\"sha256\":\"4455509016dff9150cb7ed82af8464ace05be1293f3fe206a2c1c2557a4eb9c6\"},\"matched\":true},{\"path\":\"source_7/OriginalMotifNineInwardDrift.olean\",\"expected\":{\"git_blob\":\"160e7db44fdc774357d102ba46c44465b0a7d2be\",\"bytes\":1473272,\"sha256\":\"7d703ea33b8c8fb2c770cc02be518306e9685126541506de47e447659072b210\"},\"actual\":{\"git_blob\":\"160e7db44fdc774357d102ba46c44465b0a7d2be\",\"bytes\":1473272,\"sha256\":\"7d703ea33b8c8fb2c770cc02be518306e9685126541506de47e447659072b210\"},\"matched\":true},{\"path\":\"source_7_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"59768de27467580a7a4688434851347b7cccb2e0\",\"bytes\":17336,\"sha256\":\"58a874fe6869680c855837d17b0a01e32890453efbae80b40ad46b51dd07d2b2\"},\"actual\":{\"git_blob\":\"59768de27467580a7a4688434851347b7cccb2e0\",\"bytes\":17336,\"sha256\":\"58a874fe6869680c855837d17b0a01e32890453efbae80b40ad46b51dd07d2b2\"},\"matched\":true},{\"path\":\"source_8/OriginalMotifNineAnchorTransition.olean\",\"expected\":{\"git_blob\":\"b092215f98a5e131ddc27d2493b4e990e55bf62a\",\"bytes\":875264,\"sha256\":\"57c55fb83c8b470fb6e38ad463ff4780f0a191d0600530ccd585fb453f811ff6\"},\"actual\":{\"git_blob\":\"b092215f98a5e131ddc27d2493b4e990e55bf62a\",\"bytes\":875264,\"sha256\":\"57c55fb83c8b470fb6e38ad463ff4780f0a191d0600530ccd585fb453f811ff6\"},\"matched\":true},{\"path\":\"source_8_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"cca4b4b0f60c16503cd22a6b4a3853f6f4d5f62a\",\"bytes\":17344,\"sha256\":\"89b53b9abb30d3c01674362a95127f3dd4dc2bd44b76f185a0ed39e4938a31c4\"},\"actual\":{\"git_blob\":\"cca4b4b0f60c16503cd22a6b4a3853f6f4d5f62a\",\"bytes\":17344,\"sha256\":\"89b53b9abb30d3c01674362a95127f3dd4dc2bd44b76f185a0ed39e4938a31c4\"},\"matched\":true}],\"source_compiler_invocations_by_reader\":0,\"type_compiler_invocations_by_reader\":0,\"original_log_retrievals_by_reader\":0}") and
        member_readback37["origin"] == adoption37["origin"] and
        member_readback37["result"] == m["baseline"]["native37_original_result"] and
        member_readback37["inventory"] == m["baseline"]["native37_inventory"] and
        member_readback37["text_readback"] == m["baseline"]["native37_initial_member_readback"] and
        member_readback37["commit"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        member_readback37["checkpoint_readback"] == m["baseline"]["native37_raw_evidence_checkpoint_readback"] and
        member_readback37["total_members"] == 80 and member_readback37["total_bytes"] == 4643036,
        "Exact completed whole-byte readback retains seventy-four text plus six binary members")
    inventory_pins37 = {row["path"]:row["pin"] for row in inventory37["files"]}
    initial_rows37 = {row["path"]:row for row in initial_member_readback37["checks"]}
    binary_rows37 = {row["path"]:row for row in member_readback37["binary_checks"]}
    require(initial_member_readback37["schema"] == "P196_NATIVE37_INITIAL_ORIGINAL_MEMBER_READBACK_V1" and
        initial_member_readback37["origin"] == adoption37["origin"] and
        initial_member_readback37["inventory"] == m["baseline"]["native37_inventory"] and
        initial_member_readback37["raw_tree"] == inventory37["raw_tree"] and
        initial_member_readback37["whole_text_members"] == 74 and initial_member_readback37["binary_members_pending_physical_base64_read"] == 6 and
        len(initial_member_readback37["checks"]) == len(initial_rows37) == len(inventory_pins37) == 80 and
        set(initial_rows37) == set(inventory_pins37) and len(binary_rows37) == len(member_readback37["binary_checks"]) == 6 and
        sum(row["pin"]["bytes"] for row in inventory37["files"] if row["path"] in binary_rows37) == 3911568 and
        sum(1 for row in initial_member_readback37["checks"] if row["text_readback"] is True) == 74 and
        sum(1 for row in initial_member_readback37["checks"] if row["text_readback"] is None) == 6,
        "Initial pending binary records are retained and completed by six exact later whole-byte matches")
    for member_path37, member_pin37 in inventory_pins37.items():
        initial_row37 = initial_rows37[member_path37]
        require(initial_row37["pin"] == member_pin37 and initial_row37["tree_match"] is True,
            "Exact original tree and full inventory identity " + member_path37)
        if member_path37 in binary_rows37:
            binary_row37 = binary_rows37[member_path37]
            require(initial_row37["text_readback"] is None and binary_row37["expected"] == binary_row37["actual"] == member_pin37 and
                binary_row37["matched"] is True, "Complete original binary readback " + member_path37)
        else:
            require(initial_row37["text_readback"] is True, "Complete original text readback " + member_path37)
    physical_rows37 = {row["path"]:row for row in physical_readback37["checks"]}
    require(physical_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        physical_readback37["status"] == "ALL_PATHS_MATCH" and physical_readback37["mismatches"] == 0 and
        physical_readback37["commit"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        physical_readback37["paths"] == len(physical_readback37["checks"]) == len(physical_rows37) == 192 and
        all(row["matched"] is True for row in physical_readback37["checks"]) and
        companion_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        companion_readback37["status"] == "ALL_PATHS_MATCH" and companion_readback37["mismatches"] == 0 and
        companion_readback37["commit"] == m["baseline"]["native37_companion_checkpoint"] and
        companion_readback37["paths"] == len(companion_readback37["checks"]) == 31 and
        all(row["matched"] is True for row in companion_readback37["checks"]),
        "Original evidence and later metadata checkpoints both have complete exact path readback")
    for member_path37, member_pin37 in inventory_pins37.items():
        physical_row37 = physical_rows37["research/checkpoints/494839-finite196-native37/original/" + member_path37]
        require(physical_row37["sha"] == member_pin37["git_blob"] and physical_row37["matched"] is True,
            "Every original member is physically preserved " + member_path37)
    require(custody37 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE37_ROOT_CUSTODY_V1\",\"status\":\"ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE\",\"repository\":\"taco-jpg/p196-algorithm\",\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1,\"documents\":{\"run\":{\"git_blob\":\"e8e5135b30242fa91fc6042a67b6043a22dba995\",\"bytes\":13887,\"sha256\":\"4cc6716f5fd3cb4674c493acfcf972b56ae8b2d55b0fce67e362e1fd36b57628\"},\"jobs\":{\"git_blob\":\"93459ccb19bf5d6be9c0fc3fac255162bc6a110b\",\"bytes\":2529,\"sha256\":\"922ee5c0cc5ff7d2ab84ef36648f63b4750d016ed1ce250de9bafbd7906c2e26\"},\"result\":{\"git_blob\":\"b90ab8c4456a69956d8cc2271b9ed5b18338d038\",\"bytes\":1109,\"sha256\":\"2c780f03749c9065b39b13c98dea805146b2ac3252407d4fff5b19b01265ca2d\"},\"inventory\":{\"git_blob\":\"b5b796a6139266d98c68e523bc0782eb05717605\",\"bytes\":20685,\"sha256\":\"fbd7dbae489d4100c54d6bf6476179fac0866333793b438f0e0d7303f5037005\"},\"activation\":{\"git_blob\":\"60dd0a69cb53af1e52cf8167f58c4c518b833d83\",\"bytes\":1247,\"sha256\":\"396c830b5c6ed1cfafa81da432089ff9dc61f31fc4650b34312e9c0da28d473a\"}},\"original_job_log\":{\"git_blob\":\"09782eccd30cda13bb1c00cdd9cf65b1b48538af\",\"bytes\":28900,\"sha256\":\"7270fd3ddcb20c5479488c9d1ea69471f44d76150ac8a67baa32d2012cf25d2a\"},\"complete_current_member_access\":true,\"result_record\":{\"pin\":{\"bytes\":1109,\"git_blob\":\"b90ab8c4456a69956d8cc2271b9ed5b18338d038\",\"sha256\":\"2c780f03749c9065b39b13c98dea805146b2ac3252407d4fff5b19b01265ca2d\"},\"result\":{\"attempt\":1,\"controller\":{\"bytes\":644379,\"git_blob\":\"69b2565c49610139f982431bc10092ac14d07c60\",\"sha256\":\"47bdbf5c0e1384aac01a21a543a35d1d3ec947e44a0a54ff134158ed3392ba41\"},\"git_ref_changes\":0,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"inventory\":{\"bytes\":20685,\"git_blob\":\"b5b796a6139266d98c68e523bc0782eb05717605\",\"sha256\":\"fbd7dbae489d4100c54d6bf6476179fac0866333793b438f0e0d7303f5037005\"},\"manifest\":{\"bytes\":188666,\"git_blob\":\"5d13713f6f22a8053fb27dc0f8e498d1e10e1b01\",\"sha256\":\"8c019b0fba48b50c18b833c5bf32e07aa4db80650e1cb28a11ad7a707f2467e5\"},\"members\":80,\"native_exit_code\":1,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\",\"old_original_endpoint_requests\":0,\"publication_counts\":{\"blob_creates\":8,\"tree_creates\":1},\"raw_tree\":\"ce8ada427945f82035321611caaa69e279a045e9\",\"run_id\":53257872869,\"run_number\":1,\"schema\":\"P196_FINITE196_NATIVE37_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\"}},\"complete_member_readback\":{\"git_blob\":\"aa80013adcc74b2140504e54adb122fa94eff8dd\",\"bytes\":4448,\"sha256\":\"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4\"},\"physical_checkpoint\":\"c5618937904040b9c93fa60519789bd2e1f90ee3\",\"physical_path_readback\":{\"git_blob\":\"31e2f651994822cfeb0edc28dee921ff550007af\",\"bytes\":37842,\"sha256\":\"c34a6cdc4d4f80427482ca35b26daf5e1676f0cb885c412b88ff35e6c1d44a13\"},\"original_job_log_requests\":1,\"source_compiler_invocations_by_custody\":0,\"type_compiler_invocations_by_custody\":0}") and
        set(custody37["documents"]) == {"run", "jobs", "result", "inventory", "activation"} and
        set(observation37["documents"]) == (set(custody37["documents"]) | {"custody"}) and
        custody37["documents"] == {k: observation37["documents"][k] for k in ("run", "jobs", "result", "inventory", "activation")} and
        observation37["documents"]["custody"] == m["baseline"]["native37_custody"] and
        custody37["complete_current_member_access"] is True and
        custody37["complete_member_readback"] == m["baseline"]["native37_member_readback"] and
        custody37["physical_checkpoint"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        custody37["physical_path_readback"] == m["baseline"]["native37_raw_evidence_checkpoint_readback"] and
        custody37["result_record"] == {"pin":m["baseline"]["native37_original_result"],"result":original_result37} and
        custody37["original_job_log_requests"] == 1 and
        custody37["source_compiler_invocations_by_custody"] == custody37["type_compiler_invocations_by_custody"] == 0,
        "Exact current custody selectors bind original bytes and sole original log")
    original_log_entry37 = json.loads(get_blob(m["baseline"]["native37_original_log_entry"]))
    original_log_receipt37 = json.loads(get_blob(m["baseline"]["native37_original_log_receipt"]))
    require(original_log_entry37 == json.loads("{\"schema\":\"P196_NATIVE37_ROOT_ORIGINAL_LOG_ENTRY_V1\",\"origin\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1},\"operation\":\"ONE_COMPLETE_ORIGINAL_JOB_LOG_READ\",\"automatic_retry\":false,\"compiler_invocations_by_reader\":0}") and original_log_receipt37 == json.loads("{\"schema\":\"P196_NATIVE37_ROOT_ORIGINAL_LOG_RECEIPT_V1\",\"origin\":{\"run_id\":53257872869,\"job_id\":164929822729,\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"stage\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"attempt\":1,\"run_number\":1},\"entry\":{\"git_blob\":\"86d7a0e30b57a48fc9f697a6204984554be5dc73\",\"bytes\":404,\"sha256\":\"f1b675c44f26ee760762a053fcf113afd096e4511c456b01b6d81441dda1bb99\"},\"log\":{\"git_blob\":\"09782eccd30cda13bb1c00cdd9cf65b1b48538af\",\"bytes\":28900,\"sha256\":\"7270fd3ddcb20c5479488c9d1ea69471f44d76150ac8a67baa32d2012cf25d2a\"},\"complete_original_job_log_requests\":1,\"original_result_marker_count\":1,\"source_type_provider_invocations_by_reader\":0,\"qualification\":\"Original terminal evidence read only; no source or type admission inferred from job status.\"}") and
        original_log_entry37["origin"] == original_log_receipt37["origin"] == adoption37["origin"] and
        original_log_receipt37["entry"] == m["baseline"]["native37_original_log_entry"] and
        original_log_receipt37["log"] == custody37["original_job_log"] and
        original_log_receipt37["complete_original_job_log_requests"] == original_log_receipt37["original_result_marker_count"] == 1 and
        original_log_receipt37["source_type_provider_invocations_by_reader"] == 0,
        "One completed original job-log request; no endpoint replay")
    publisher_entry37 = json.loads(get_blob(m["baseline"]["native37_publisher_entry"]))
    publication_receipt37 = json.loads(get_blob(m["baseline"]["native37_publication_receipt"]))
    publisher_result37 = json.loads(get_blob(m["baseline"]["native37_publisher_result"]))
    require(publisher_entry37 == json.loads("{\"schema\":\"P196_NATIVE37_ROOT_PUBLISHER_ENTRY_V1\",\"status\":\"ROOT_ENTERING_REVIEWED_FIXED_NINE_PUBLISHER_ONCE\",\"publisher\":{\"git_blob\":\"a85abd2904e292e1912f298aa5c6584193e811a1\",\"bytes\":5163,\"sha256\":\"581fba6eb4d4aafac5d6f36d87e745b84039379c2e6d6359e9844f4eb977eb3a\"},\"controller\":{\"git_blob\":\"69b2565c49610139f982431bc10092ac14d07c60\",\"bytes\":644379,\"sha256\":\"47bdbf5c0e1384aac01a21a543a35d1d3ec947e44a0a54ff134158ed3392ba41\"},\"manifest\":{\"git_blob\":\"5d13713f6f22a8053fb27dc0f8e498d1e10e1b01\",\"bytes\":188666,\"sha256\":\"8c019b0fba48b50c18b833c5bf32e07aa4db80650e1cb28a11ad7a707f2467e5\"},\"workflow\":{\"git_blob\":\"ecb20cc28d0e816aedce152cb6a0e8d519c68abc\",\"bytes\":3114,\"sha256\":\"b1fa62a925c2ffddb4f2c7fde08f100a8a743c73eb685cbff606bf9edc2d60f2\"},\"peer\":{\"git_blob\":\"9a8d920ffcbfdf470132fe40fc15d19a39e5fd68\",\"bytes\":4719,\"sha256\":\"7155e02a0545ccc071c04494fb2301c92b940a5588b1634e40f907004daba583\"},\"release\":{\"git_blob\":\"adf04dcda42b80a4cd5812f3fe01f42b330e0cd3\",\"bytes\":2817,\"sha256\":\"abf05c862ddadb87484a3a5fabceda80793fb331d5bffa51b195e7e613e298b8\"},\"stage\":{\"commit\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"tree\":\"baa8acf730a9104b9398eb79a7170ccab8c7325e\",\"parent\":\"06b23eb07a43d397c1bd6da4086de7ab611569ee\",\"paths\":93,\"attempt\":1},\"stage_readback\":{\"git_blob\":\"a0fa8ba09d4460fbeb326127471e4bcb5840fac1\",\"bytes\":17740,\"sha256\":\"7fd5c069a0f6099c5043ec06e60c7a98778cfaee91d53ceb9984218b3e7d3c56\"},\"actual_full_Python_validation\":{\"git_blob\":\"94643af7806fcdd6fc34b3e714891f7baf90ec9a\",\"bytes\":4052,\"sha256\":\"201ad1e99b9e2a1bf5b5a9899c166944f8203755ca259d739e5b8fefdacce0aa\"},\"source_count\":9,\"full_public_types\":28,\"ordered_audits\":28,\"provider_recompiles\":0,\"automatic_retry_allowed\":false}") and publication_receipt37 == json.loads("{\"schema\":\"P196_NATIVE37_ROOT_PUBLISHER_RECEIPT_V1\",\"entry\":{\"git_blob\":\"082de52bf14f19bcb88eb4624f0d44b4c4161aec\",\"bytes\":1958,\"sha256\":\"483feaad6e4394cb721db58020970efd0291cd5e1f79cbb05ad791f49e098603\"},\"result\":{\"git_blob\":\"9017f1e28d1fc814edf47cedfedece010a7c8965\",\"bytes\":349,\"sha256\":\"a8409b9afd5b6585247a80cd395c2ce4a5d0c3b909678a84a36f7cefa534857c\"},\"publisher_invocations\":1,\"publication_successful\":true,\"activation\":{\"git_blob\":\"60dd0a69cb53af1e52cf8167f58c4c518b833d83\",\"bytes\":1247,\"sha256\":\"396c830b5c6ed1cfafa81da432089ff9dc61f31fc4650b34312e9c0da28d473a\"},\"head\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"actual_parent\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"source_type_calls_by_publisher\":0,\"old_original_endpoint_requests\":0,\"findings\":[]}") and
        publisher_result37 == json.loads("{\"parent\":\"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed\",\"commit\":\"6eb629de7f4bba90658a8d8b06033bddc0bcf978\",\"activation\":{\"git_blob\":\"60dd0a69cb53af1e52cf8167f58c4c518b833d83\",\"bytes\":1247,\"sha256\":\"396c830b5c6ed1cfafa81da432089ff9dc61f31fc4650b34312e9c0da28d473a\"},\"checks\":6,\"ref\":{\"success\":true}}") and
        publisher_entry37["manifest"] == m["baseline"]["native37_original_manifest"] and
        publisher_entry37["controller"] == m["baseline"]["native37_original_controller"] and
        publisher_entry37["workflow"] == m["baseline"]["native37_original_workflow"] and
        publication_receipt37["entry"] == m["baseline"]["native37_publisher_entry"] and
        publication_receipt37["result"] == m["baseline"]["native37_publisher_result"] and
        publication_receipt37["head"] == publisher_result37["commit"] == adoption37["origin"]["head"] and
        publication_receipt37["actual_parent"] == publisher_result37["parent"] == adoption37["origin"]["stage"] and
        publication_receipt37["activation"] == publisher_result37["activation"] == observation37["documents"]["activation"] and
        publication_receipt37["publisher_invocations"] == 1 and publication_receipt37["publication_successful"] is True and
        publication_receipt37["source_type_calls_by_publisher"] == publication_receipt37["old_original_endpoint_requests"] == 0 and
        publication_receipt37["findings"] == [],
        "One actual publisher and native activation; separate immutable result pin remains exact")
    authority_readback37 = json.loads(get_blob(m["baseline"]["native37_adoption_checkpoint_readback"]))
    authority_rows37 = {row["path"]:row for row in authority_readback37["checks"]}
    require(authority_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback37["status"] == "ALL_PATHS_MATCH" and authority_readback37["mismatches"] == 0 and
        authority_readback37["commit"] == m["baseline"]["native37_adoption_checkpoint"] and
        authority_readback37["paths"] == len(authority_readback37["checks"]) == len(authority_rows37) == 101 and
        all(row["matched"] is True for row in authority_readback37["checks"]),
        "Actual198 authority is physically published with complete path readback")
    authority_paths37 = {"ADOPTION.json":"native37_adoption","ACTUAL198.json":"actual198","CURRENT1137.json":"current1137",
        "ROOT_RATIFICATION.json":"native37_ratification","adopter/RECEIPT.json":"native37_adopter_actual_receipt"}
    for authority_path37, authority_key37 in authority_paths37.items():
        authority_row37 = authority_rows37["research/checkpoints/494839-finite196-native37/" + authority_path37]
        require(authority_row37["sha"] == m["baseline"][authority_key37]["git_blob"] and authority_row37["matched"] is True,
            "Published exact actual198 authority " + authority_path37)
    require(prior_manifest38["current_consumption"] == {"authority":m["baseline"]["current1137"],"count":1137,"excluded_source_ids":ids37} and
        len(prior_manifest38["build_order"]) == prior_manifest38["counts"]["new_sources"] == 12 and
        all(t["source"]["git_blob"] not in ids37 for t in prior_manifest38["build_order"]),
        "Fresh fixed twelve-source intake excludes every one of1137 consumed identities")
    providers = providers38["providers"]

    prior_manifest39 = json.loads(get_blob(m["baseline"]["native39_original_manifest"]))
    # Actual Native38 authority: five admissions, two held source objects, two source failures, three uninvoked.
    authority_pins39 = json.loads("{\"actual203\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"},\"current1146\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"native38_adoption\":{\"git_blob\":\"40beae33185cf5555ee5dd74b31c00fd40a6952f\",\"bytes\":205090,\"sha256\":\"f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045\"},\"native38_ratification\":{\"git_blob\":\"fc1a66577164b5c8c53653af342ec54fffa8b0a5\",\"bytes\":44537,\"sha256\":\"2c21a79bda4236b339b7b13c03066bb4fcbffd0a59007966657d8b5bfbe4b6b4\"},\"actual198\":{\"git_blob\":\"48a45485177cff28e70bd2680792dee4f2c797cd\",\"bytes\":941324,\"sha256\":\"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c\"},\"current1137\":{\"git_blob\":\"515846d200c49c85ae5ffaa0242478ae18f7cd28\",\"bytes\":59167,\"sha256\":\"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354\"},\"native37_adoption\":{\"git_blob\":\"0073d038944cbeb0fcccc1c230921d9e7c093cc6\",\"bytes\":158428,\"sha256\":\"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156\"},\"native37_ratification\":{\"git_blob\":\"69b346ba5c663901e5eb73da2717a3b9cc0562a0\",\"bytes\":27473,\"sha256\":\"ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086\"},\"native38_original_manifest\":{\"git_blob\":\"3853121ac95cb98a3ac86d5300a0cd61964cf0ee\",\"bytes\":207399,\"sha256\":\"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b\"},\"native38_observation\":{\"git_blob\":\"82704e637aa51d06abc1155e2daaf76b3c85ce2d\",\"bytes\":164617,\"sha256\":\"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0\"},\"native38_observer_plan\":{\"git_blob\":\"b50d4ae873ae389b4b4dc26d6336f47941338e72\",\"bytes\":623921,\"sha256\":\"82a7ed41a29575f0dceb5aca2d481b47f6a5c0fd6b9cd52a0663230dc9fa7264\"},\"native38_observer_input\":{\"git_blob\":\"56ea96396c4b61bf91127ef07e303035ddc4b747\",\"bytes\":58331,\"sha256\":\"47b9b6ba3c87a1597b5d48ce71e4d1b816578ace65d25d47bf937cf6f595aebd\"},\"native38_observer_peer\":{\"git_blob\":\"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385\",\"bytes\":2383,\"sha256\":\"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490\"},\"native38_observer_entry\":{\"git_blob\":\"1c6d38864f67d92f2a66e656d533c032afd5bf4f\",\"bytes\":1221,\"sha256\":\"23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6\"},\"native38_observer_actual_receipt\":{\"git_blob\":\"6e87a2f7f426125c728dfdf6bd4df8b187b9a013\",\"bytes\":1818,\"sha256\":\"0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2\"},\"native38_custody\":{\"git_blob\":\"aac6a27eb2db7a5c16595acb473b9a1af8eaeee3\",\"bytes\":3609,\"sha256\":\"c7d89499f6d3e6cef734fc17b6dd758c3270f77623527d65528505290ddfd012\"},\"native38_inventory\":{\"git_blob\":\"a7c613adbf6fc1d4646a5c3fb446085ba8f8ae4c\",\"bytes\":31248,\"sha256\":\"da0b04c153200eaf7fcb8b95896e9ffc601141ca8d7bfb44b000e14bc228b793\"},\"native38_original_result\":{\"git_blob\":\"236c128ef123a7dd6c4d2b25c882586fb4c32a09\",\"bytes\":1111,\"sha256\":\"7156030eefec626df34237284fb598cb61ec056caaf5882da8fb178435fc941b\"},\"native38_original_run_record\":{\"git_blob\":\"454a7eaeeaca77bac959516176c0862722079cfb\",\"bytes\":13887,\"sha256\":\"51ae82ef01ddb84828b2e6c5c8498b156c357eea11f6366ee9395614d803830e\"},\"native38_original_jobs_record\":{\"git_blob\":\"1ce37776e9294abc2e5c2bd7fd2708ef6390aca3\",\"bytes\":1081,\"sha256\":\"abb076a924539910c0a03e001df891a529d329e2ba5ea41e9019f6e8233bae78\"},\"native38_original_activation\":{\"git_blob\":\"17155b69951f54774af6c785f535265c1e08f79f\",\"bytes\":1248,\"sha256\":\"250eed1b54701106c72c7af78790fa15135ffd17054d2a8e52fee0fec2303c7f\"},\"native38_member_readback\":{\"git_blob\":\"965b6266b2c23273325bafe7f9e8125732db68b9\",\"bytes\":7448,\"sha256\":\"dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc\"},\"native38_initial_member_readback\":{\"git_blob\":\"e63e93de471b4e24300c6aa6ddbd60a052d2624b\",\"bytes\":38052,\"sha256\":\"f352556c34212224ae2b50c092e11925f14ea124e5f958c453fb05fea7ae6fe5\"},\"native38_raw_evidence_checkpoint_readback\":{\"git_blob\":\"da42852ebcb81da960a071a65707a5e541632c3b\",\"bytes\":51825,\"sha256\":\"7998061e1fcdae96b75bf6822a9d5cd5c5e58ec86d8e8a9f71ff4acb3469ec2d\"},\"native38_companion_checkpoint_readback\":{\"git_blob\":\"e6d9a09e1cacc4bcf97206e7fb5738263e9372d5\",\"bytes\":25835,\"sha256\":\"a42ee877e7c7db6a9e557b74d4bacca74084be800ee231ba15950aed57425047\"},\"native38_publisher_entry\":{\"git_blob\":\"daf661c45bd411c5ca3d3ec0864b13ac26bc7a02\",\"bytes\":1112,\"sha256\":\"e531db5056379a392cfc25df9aebb2ed690f01eee69b21d3af667eace79d48c3\"},\"native38_publication_receipt\":{\"git_blob\":\"1b7808397ea88cdee3eae00ebb3b3a6b3520fd7e\",\"bytes\":874,\"sha256\":\"13682989526bf8a8e9125075d6df7f8ff008c15fab7ff48f8dfab0a50d0d8475\"},\"native38_publisher_result\":{\"git_blob\":\"2f819df3691cbbee52d9f3fb7f50a0beffe1edf2\",\"bytes\":349,\"sha256\":\"d45952aa1649ac9e78285ca84fe4bb9765e1a0539321853a824593e2c43176e0\"},\"native38_original_log_entry\":{\"git_blob\":\"988aabed213d4f9094c1db547ce23c86a3cb287f\",\"bytes\":266,\"sha256\":\"ef30f1a70913ca9a1ae2fb2257edea9a4acac6a3eda44845dabe83f314e38db2\"},\"native38_original_log_receipt\":{\"git_blob\":\"5d7e6843932c56a61aadd3fc4e29d34c8b388e60\",\"bytes\":885,\"sha256\":\"99ba2738db3c867a6c7ab03e3db44bd9a10c9defa6df2956ff543d515a6b4c04\"},\"native38_adopter_input_map\":{\"git_blob\":\"9891035de0398b4da740f0519fd5c5c0530b3705\",\"bytes\":15970,\"sha256\":\"5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135\"},\"native38_adopter_peer\":{\"git_blob\":\"30583dbdee09024e5c44b70c066ebf07023e4188\",\"bytes\":4130,\"sha256\":\"50838b0090f1fe4b2953394ee0b8704c7f5b66eee6ee4c95d5fc2d5ae1637a76\"},\"native38_adopter_entry\":{\"git_blob\":\"d7c4cb60ac2098468121cb6822035013829b990c\",\"bytes\":2454,\"sha256\":\"0fe0e29005d59d24f96ccd9d26612e3e4033baf35459be2b37357dd9bdc22032\"},\"native38_adopter_actual_receipt\":{\"git_blob\":\"f8662c4945657fbbb2cea8d04d4436b65bbb61ec\",\"bytes\":2056,\"sha256\":\"a6f0ad61b4197b5a09ab13d434700718dcc28a9f80ba17b5075e5de9731aa5e7\"},\"native38_adopter_result\":{\"git_blob\":\"94c35cf8901d5ff751eb4711cd333579c24515e3\",\"bytes\":2760109,\"sha256\":\"92396b8d3b75296e4ca02f57730a56fe590dea5742a51b650cde9058577776f6\"},\"native38_root_postcheck\":{\"git_blob\":\"f949bbcf1f44d636aaad725d8aaefae2d80ccda6\",\"bytes\":5755,\"sha256\":\"b099d332f576918583db3db770ef7d5fc4a085d9f77e40f5f7041bebb79a88f2\"},\"native38_held_qualified_0\":{\"git_blob\":\"07978c785218878d04bd5c940fb8762fc7669f6b\",\"bytes\":3314,\"sha256\":\"01ea8f19b6ed895a14c4f285160b54fdb1288f3e361a5479d3403abf6d6855ed\"},\"native38_held_qualified_1\":{\"git_blob\":\"f9b4f6a584c25362ffa2e5c62ac9c14b8ecb5894\",\"bytes\":3298,\"sha256\":\"b4768383e441528ea80157de096070cd6ff42fa2fb5ee7a2741ea37c58192278\"},\"native38_observer\":{\"git_blob\":\"9293091ec008cf02c41481481c7d772187996a28\",\"bytes\":29366,\"sha256\":\"6a76204b2135f12c1fce8c58b88bbc24bf9cf13301c1d2c222d577f4c1535ff0\"},\"native38_adopter\":{\"git_blob\":\"aafadb57176f594f08c7bb6fc3fc91d6e3d29221\",\"bytes\":395804,\"sha256\":\"35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf\"},\"native38_adopter_bindings\":{\"git_blob\":\"772291f1fdf432d00f365b7cde9c2b0b2e4950a8\",\"bytes\":113614,\"sha256\":\"983d1122b9492beaff20d3a0be86efc20bf9e54eed2ba7947d65b1c8235f3a0a\"},\"native38_original_controller\":{\"git_blob\":\"aaa13a5c341e06f18dccea4ea6a696ebca93dd35\",\"bytes\":724292,\"sha256\":\"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd\"},\"native38_original_workflow\":{\"git_blob\":\"614777a96226cf92b8b362cdc0b48e6e6bddcbc1\",\"bytes\":3114,\"sha256\":\"2086d00d127eaaa61cbe71835dc8baebeaa29ee70362863fbf1994149309f717\"},\"native38_raw_evidence_checkpoint\":\"0306594866c1ee64f9885885cc5c2287fb8c4460\",\"native38_companion_checkpoint\":\"af15ed7076c89708a4375eb8f1eeeb33073da964\"}")
    require(all(m["baseline"].get(k) == v for k,v in authority_pins39.items()), "Exact actual203 authority role bindings; held205 is not used")
    providers39 = json.loads(get_blob(m["baseline"]["actual203"]))
    current38 = json.loads(get_blob(m["baseline"]["current1146"]))
    adoption38 = json.loads(get_blob(m["baseline"]["native38_adoption"]))
    ratification38 = json.loads(get_blob(m["baseline"]["native38_ratification"]))
    prior_providers39 = json.loads(get_blob(m["baseline"]["actual198"]))
    prior_current39 = json.loads(get_blob(m["baseline"]["current1137"]))
    prior_adoption39 = json.loads(get_blob(m["baseline"]["native37_adoption"]))
    prior_ratification39 = json.loads(get_blob(m["baseline"]["native37_ratification"]))
    loaded_prior_manifest38 = json.loads(get_blob(m["baseline"]["native38_original_manifest"]))
    observation38 = json.loads(get_blob(m["baseline"]["native38_observation"]))
    observer_plan38 = json.loads(get_blob(m["baseline"]["native38_observer_plan"]))
    observer_input38 = json.loads(get_blob(m["baseline"]["native38_observer_input"]))
    observer_peer38 = json.loads(get_blob(m["baseline"]["native38_observer_peer"]))
    observer_entry38 = json.loads(get_blob(m["baseline"]["native38_observer_entry"]))
    observer_receipt38 = json.loads(get_blob(m["baseline"]["native38_observer_actual_receipt"]))
    custody38 = json.loads(get_blob(m["baseline"]["native38_custody"]))
    inventory38 = json.loads(get_blob(m["baseline"]["native38_inventory"]))
    original_result38 = json.loads(get_blob(m["baseline"]["native38_original_result"]))
    original_run38 = json.loads(get_blob(m["baseline"]["native38_original_run_record"]))
    original_jobs38 = json.loads(get_blob(m["baseline"]["native38_original_jobs_record"]))
    activation38 = json.loads(get_blob(m["baseline"]["native38_original_activation"]))
    member_readback38 = json.loads(get_blob(m["baseline"]["native38_member_readback"]))
    initial_member_readback38 = json.loads(get_blob(m["baseline"]["native38_initial_member_readback"]))
    physical_readback38 = json.loads(get_blob(m["baseline"]["native38_raw_evidence_checkpoint_readback"]))
    companion_readback38 = json.loads(get_blob(m["baseline"]["native38_companion_checkpoint_readback"]))
    publisher_entry38 = json.loads(get_blob(m["baseline"]["native38_publisher_entry"]))
    publication_receipt38 = json.loads(get_blob(m["baseline"]["native38_publication_receipt"]))
    publisher_result38 = json.loads(get_blob(m["baseline"]["native38_publisher_result"]))
    original_log_entry38 = json.loads(get_blob(m["baseline"]["native38_original_log_entry"]))
    original_log_receipt38 = json.loads(get_blob(m["baseline"]["native38_original_log_receipt"]))
    adopter_input_map38 = json.loads(get_blob(m["baseline"]["native38_adopter_input_map"]))
    adopter_peer38 = json.loads(get_blob(m["baseline"]["native38_adopter_peer"]))
    adopter_entry38 = json.loads(get_blob(m["baseline"]["native38_adopter_entry"]))
    adopter_receipt38 = json.loads(get_blob(m["baseline"]["native38_adopter_actual_receipt"]))
    adopter_result38 = json.loads(get_blob(m["baseline"]["native38_adopter_result"]))
    postcheck38 = json.loads(get_blob(m["baseline"]["native38_root_postcheck"]))
    held_qualified_038 = json.loads(get_blob(m["baseline"]["native38_held_qualified_0"]))
    held_qualified_138 = json.loads(get_blob(m["baseline"]["native38_held_qualified_1"]))
    require(prior_manifest38 == loaded_prior_manifest38 and prior_manifest38["schema"] == "P196_FINITE196_NATIVE38_MANIFEST_V1" and prior_manifest38["counts"] == json.loads("{\"copied_providers\":198,\"copied_object_bytes\":109550152,\"new_sources\":12,\"source_bytes\":171762,\"drivers\":12,\"driver_bytes\":21834,\"public_types\":26,\"ordered_audits\":26}") and prior_manifest38["current_consumption"] == {"authority":m["baseline"]["current1137"],"count":1137,"excluded_source_ids":prior_current39["excluded_source_ids"]}, "Exact prior twelve-source manifest; historical198 intake remains literal")
    require(prior_manifest38["baseline"]["actual198"] == m["baseline"]["actual198"] and prior_manifest38["baseline"]["native37_adoption"] == m["baseline"]["native37_adoption"] and prior_manifest38["baseline"]["native37_ratification"] == m["baseline"]["native37_ratification"] and m["runtime"] == prior_manifest38["runtime"], "Historical actual198 and exact native311 runtime are retained")
    require(adoption38["schema"] == "P196_FINITE196_NATIVE38_ROOT_ADOPTION_V1" and adoption38["status"] == "VERIFIED_COMPLETE_NATIVE38_PARTITION" and adoption38["origin"] == json.loads("{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1}") and adoption38["findings"] == [] and adoption38["complete_batch"] is True and adoption38["comparisons"] == 1528 and adoption38["prior_actual198"] == m["baseline"]["actual198"] and adoption38["prior_adoption"] == m["baseline"]["native37_adoption"], "Exact actual Native38 Root adoption and prior authority")
    require(adoption38["original_provider_count"] == 198 and adoption38["provider_count_after_admission"] == 203 and adoption38["prior_provider_scopes_unchanged"] is True and adoption38["provider_recompilations"] == 0 and adoption38["new_original_object_bytes"] == 3997984 and adoption38["binary_full_readback"] == m["baseline"]["native38_member_readback"], "Five qualified additions; no prior proof recompilation")
    require(adoption38["source_dispositions"] == observation38["source_dispositions"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarMinimumStockReset\",\"source\":{\"git_blob\":\"5576d54f0f3993679455ff7969753b19bb5c1b36\",\"bytes\":31343,\"sha256\":\"7da6635f452ae2a0551338340ca0f5485a2648e58a4f0549d3aecab6f74aed35\"},\"status\":\"SOURCE_PASS_TYPE_REJECTED\",\"consumed\":true,\"held_object\":{\"bytes\":1728832,\"git_blob\":\"a713f30f2e3e6ad099f0e921161f369efa413312\",\"sha256\":\"e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3\"},\"admitted\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarNonresetAnchor\",\"source\":{\"git_blob\":\"a0a9b2125dd89e8891420cf595988be8e808435e\",\"bytes\":18037,\"sha256\":\"1c77cd6ca353a6bc10cd1fcddb950fc86a6ba3a73faabbe89c5e347ab2306db4\"},\"status\":\"SOURCE_PASS_TYPE_REJECTED\",\"consumed\":true,\"held_object\":{\"bytes\":799464,\"git_blob\":\"7e884e1b23f1440f1d3b0db34773c99640fefa6f\",\"sha256\":\"a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7\"},\"admitted\":false},{\"index\":2,\"module\":\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"source\":{\"git_blob\":\"bad2754a97802472953df8258a299cea47b12cc3\",\"bytes\":16622,\"sha256\":\"8c83b151ec2caca8bbab0611b9dd85c2a098e76db711b32cab0234eb809ca947\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":3,\"module\":\"P196.OriginalMotifNineCapWindow\",\"source\":{\"git_blob\":\"db02d08451deb1f17a8f8e03e57fe1c2ff304274\",\"bytes\":14161,\"sha256\":\"fece3b60e688d28dc8df12c095151c20c8fedfdc46769539a625521916a3cd8c\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":4,\"module\":\"P196.OriginalMotifScalarMinimumStockNormalization\",\"source\":{\"git_blob\":\"c42b2f322a6b47a73f9028a6fdeda02dacfcb5c4\",\"bytes\":25679,\"sha256\":\"7f83ebcb1f0ba2572c8dda9cfc6eb3bf24e5bc8b518a5191d9bd096e2e8614d2\"},\"status\":\"EXPLICIT_UNINVOKED\",\"consumed\":false},{\"index\":5,\"module\":\"P196.OriginalMotifNineCapWindowReset\",\"source\":{\"git_blob\":\"f4d077dc7ea489a214806c4676fa45fba50aa056\",\"bytes\":5478,\"sha256\":\"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":6,\"module\":\"P196.OriginalMotifRawSplitPotential\",\"source\":{\"git_blob\":\"e735f77fae3712e2d885d2034f240f2ecfc33839\",\"bytes\":5724,\"sha256\":\"8432b31dac31d43b14b836c2186583ea5d536aaa744619159006be977f669ae8\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":7,\"module\":\"P196.OriginalMotifNineRawCapWindow\",\"source\":{\"git_blob\":\"9ad2e32e7acfd4de899b7b86146e6dca6916fc8c\",\"bytes\":13766,\"sha256\":\"70dcb3d7e1579a8c7db6b33c4303f547a2ead3a162bd5ba7d52ce7ded695f507\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":8,\"module\":\"P196.OriginalMotifScalarAliasLanguage\",\"source\":{\"git_blob\":\"a858d5a800fd17ba8c1aac5a6325294e3fce04f7\",\"bytes\":18775,\"sha256\":\"32454741e070ead97bef56589fd61bd65e08a58d7cde23d86e0305fbf718f7dc\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":9,\"module\":\"P196.OriginalMotifScalarAliasPrefix\",\"source\":{\"git_blob\":\"43a26c57350a8e77ffe3ff9156b3d1e1a6412263\",\"bytes\":13929,\"sha256\":\"a8beafd4bb2ee5f95cb4cb8b6c1ba28c404b263569c0a183fad4e9691c88d65a\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":10,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"EXPLICIT_UNINVOKED\",\"consumed\":false},{\"index\":11,\"module\":\"P196.OriginalMotifScalarAliasTerminalExit\",\"source\":{\"git_blob\":\"c3f3610e1285a93c44b0d327641fd67f1f64b13c\",\"bytes\":4314,\"sha256\":\"9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0\"},\"status\":\"EXPLICIT_UNINVOKED\",\"consumed\":false}]") and len(adoption38["source_dispositions"]) == 12 and all(row["index"] == i and row["module"] == prior_manifest38["build_order"][i]["module"] and row["source"] == prior_manifest38["build_order"][i]["source"] for i,row in enumerate(adoption38["source_dispositions"])), "All twelve exact original source identities and mixed dispositions")
    require(adoption38["consumed"] == [row for row in adoption38["source_dispositions"] if row["consumed"] is True] and [row["index"] for row in adoption38["consumed"]] == [0,1,2,3,5,6,7,8,9] and adoption38["rejected_sources"] == [adoption38["source_dispositions"][i] for i in [0,1,8,9]] and adoption38["source_rejected_only"] == [adoption38["source_dispositions"][i] for i in [8,9]], "Nine entered sources; held type failures remain distinct from two source failures")
    require(adoption38["uninvoked"] == [adoption38["source_dispositions"][i] for i in [4,10,11]] and all(row["status"] == "EXPLICIT_UNINVOKED" and row["consumed"] is False for row in adoption38["uninvoked"]) and adoption38["unresolved_sources"] == adoption38["no_source_entry"] == [], "Three explicitly uninvoked sources remain fresh; no unresolved partition")
    require([row["index"] for row in adoption38["source_and_type_admissions"]] == [2,3,5,6,7] and all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and row["original_run"] == adoption38["origin"] and row["ordered_source_audits"] == row["ordered_type_audits"] and [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"]) for row in adoption38["source_and_type_admissions"]), "Only original source plus full imported-type PASS permits admission")
    require(sum(row["public_types"] for row in adoption38["source_and_type_admissions"]) == sum(len(row["ordered_source_audits"]) for row in adoption38["source_and_type_admissions"]) == 17 and sum(row["object"]["bytes"] for row in adoption38["source_and_type_admissions"]) == 3997984, "Exact seventeen new full types/audits and five original objects")
    observed_candidates38 = {row["index"]:row for row in observation38["admitted_candidates"]}
    for admitted38 in adoption38["source_and_type_admissions"]:
        observed38 = observed_candidates38[admitted38["index"]]
        selected38 = prior_manifest38["build_order"][admitted38["index"]]
        require(all(admitted38[k] == observed38[k] for k in ("index","module","source","driver","object","object_member","type_object_member","printed_axioms")) and admitted38["public_types"] == observed38["public_type_count"] == selected38["public_type_audit"]["public_type_count"] and admitted38["ordered_source_audits"] == observed38["ordered_audits"] == selected38["audits"] and admitted38["source"] == selected38["source"] and admitted38["driver"] == selected38["public_type_audit"]["source"] and admitted38["source_API"] == selected38["api"] and admitted38["source_peer"] == selected38["peer"] and admitted38["imports"] == selected38["imports"], "Exact admitted scope joins original full source/type evidence "+admitted38["module"])
    require([row["index"] for row in adoption38["held_source_objects"]] == [0,1] and adoption38["held_source_recompilation_authorized"] is False and all(row["admitted"] is False and row["source_consumed"] is True and row["source_replay_authorized"] is False for row in adoption38["held_source_objects"]) and sum(row["object"]["bytes"] for row in adoption38["held_source_objects"]) == 2528296, "Both held original objects remain outside actual203 and source replay is forbidden")
    for held38, qualified_held38 in zip(adoption38["held_source_objects"],(held_qualified_038,held_qualified_138)):
        require(qualified_held38["source"] == held38["source"] and qualified_held38["status"] == "IMPORT_TYPE_AUDIT_REJECTED" and qualified_held38["usable_fresh_object"] is False and qualified_held38["original"]["status"] == "PASS" and qualified_held38["original"]["exit_code"] == 0 and qualified_held38["original"]["candidate_object"] == held38["object"] and qualified_held38["imported_type_audit"]["status"] == "REJECTED" and qualified_held38["imported_type_audit"]["exit_code"] != 0, "A QUALIFIED_RECEIPT filename does not promote a held object")
    require(providers39["schema"] == "P196_ACTUAL203_QUALIFIED_PROVIDER_TABLE_V1" and providers39["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE38_PARTITION_ADOPTED" and providers39["retained_actual198"] == m["baseline"]["actual198"] and providers39["adoption"] == m["baseline"]["native38_adoption"] and providers39["current1146"] == m["baseline"]["current1146"], "Exact current provider authority identity")
    require(providers39["providers"][:198] == prior_providers39["providers"] and providers39["providers"][198:] == adoption38["source_and_type_admissions"] and len(providers39["providers"]) == 203 and providers39["counts"] == json.loads("{\"prior_qualified\":198,\"new_source_and_type_admissions\":5,\"providers\":203,\"total_object_bytes\":113548136,\"new_object_bytes\":3997984,\"new_public_types\":17,\"new_ordered_audits\":17}") and sum(row["object"]["bytes"] for row in providers39["providers"]) == 113548136, "First198 complete rows literal; exact five appended scopes and total object bytes")
    require(len({row["module"] for row in providers39["providers"]}) == len({row["source"]["git_blob"] for row in providers39["providers"]}) == 203 and providers39["binary_full_readback"] == {"prior198":prior_providers39["binary_full_readback"],"native38":adoption38["binary_full_readback"]}, "Exact prior198/native38 binary custody and distinct provider identities")
    require(all(held["source"]["git_blob"] not in {row["source"]["git_blob"] for row in providers39["providers"]} for held in adoption38["held_source_objects"]), "Held Reset and Anchor objects are not providers in this fixed203 intake")
    require(current38["schema"] == "P196_CURRENT_ORIGINAL1146_CONSUMPTION_V1" and current38["status"] == "ROOT_ADOPTED_CURRENT_EXACT1146" and current38["prior_context"] == m["baseline"]["current1137"] and current38["prior_count"] == 1137 and current38["native38_adoption"] == m["baseline"]["native38_adoption"] and current38["native38_observation"] == m["baseline"]["native38_observation"] and current38["native38_inventory"] == m["baseline"]["native38_inventory"], "Exact current1146 consumed-source authority")
    ids38 = current38["excluded_source_ids"]
    require(ids38 == sorted(set(prior_current39["excluded_source_ids"]) | {row["source"]["git_blob"] for row in adoption38["consumed"]}) and len(ids38) == len(set(ids38)) == current38["count"] == 1146 and current38["entered_native38"] == adoption38["consumed"] and current38["entered_native38_count"] == 9 and current38["native38_uninvoked"] == adoption38["uninvoked"] and current38["native38_unresolved"] == current38["native38_no_source_entry"] == [], "Exact nine-source consumed union; explicit uninvoked sources excluded from consumption")
    require(all(row["source"]["git_blob"] not in ids38 for row in adoption38["uninvoked"]) and current38["source_or_provider_or_audit_execution_by_author"] == current38["historical_registry_or_ledger_writes"] == current38["original_endpoint_requests"] == 0, "Consumption preserves fresh uninvoked sources without source/registry replay")
    require(ratification38["schema"] == "P196_NATIVE38_ROOT_RATIFICATION_V1" and ratification38["status"] == "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and ratification38["prior_authority"] == json.loads("{\"providers198\":{\"git_blob\":\"48a45485177cff28e70bd2680792dee4f2c797cd\",\"bytes\":941324,\"sha256\":\"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c\"},\"current1137\":{\"git_blob\":\"515846d200c49c85ae5ffaa0242478ae18f7cd28\",\"bytes\":59167,\"sha256\":\"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354\"},\"adoption37\":{\"git_blob\":\"0073d038944cbeb0fcccc1c230921d9e7c093cc6\",\"bytes\":158428,\"sha256\":\"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156\"},\"ratification37\":{\"git_blob\":\"69b346ba5c663901e5eb73da2717a3b9cc0562a0\",\"bytes\":27473,\"sha256\":\"ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086\"},\"object_bytes\":109550152}") and ratification38["actual_authority"] == {"adoption":m["baseline"]["native38_adoption"],"current":m["baseline"]["current1146"],"providers":m["baseline"]["actual203"]} and ratification38["origin"] == adoption38["origin"] and ratification38["counts"] == json.loads("{\"prior_providers\":198,\"admitted\":5,\"providers\":203,\"entered\":9,\"rejected\":4,\"source_rejected\":2,\"held_source_objects\":2,\"held_source_object_bytes\":2528296,\"uninvoked\":3,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1146,\"new_public_types\":17,\"new_ordered_audits\":17,\"object_bytes\":113548136}") and ratification38["execution"] == json.loads("{\"publisher\":1,\"native\":1,\"source\":9,\"imported_type\":7,\"original_job_log\":1,\"observer_invocations\":1,\"observer_completions\":1,\"valid_observations\":1,\"data_adopter\":1}"), "Root ratification has the actual38 schema and exact mixed-partition counts")
    require(ratification38["observer"] == json.loads("{\"result\":{\"git_blob\":\"82704e637aa51d06abc1155e2daaf76b3c85ce2d\",\"bytes\":164617,\"sha256\":\"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0\"},\"entry\":{\"git_blob\":\"1c6d38864f67d92f2a66e656d533c032afd5bf4f\",\"bytes\":1221,\"sha256\":\"23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6\"},\"peer\":{\"git_blob\":\"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385\",\"bytes\":2383,\"sha256\":\"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490\"},\"receipt\":{\"git_blob\":\"6e87a2f7f426125c728dfdf6bd4df8b187b9a013\",\"bytes\":1818,\"sha256\":\"0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2\"},\"actual_invocations\":1,\"complete_results\":1,\"valid_results\":1}") and ratification38["adopter"] == json.loads("{\"source\":{\"git_blob\":\"aafadb57176f594f08c7bb6fc3fc91d6e3d29221\",\"bytes\":395804,\"sha256\":\"35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf\"},\"bindings\":{\"git_blob\":\"772291f1fdf432d00f365b7cde9c2b0b2e4950a8\",\"bytes\":113614,\"sha256\":\"983d1122b9492beaff20d3a0be86efc20bf9e54eed2ba7947d65b1c8235f3a0a\"},\"input_map\":{\"git_blob\":\"9891035de0398b4da740f0519fd5c5c0530b3705\",\"bytes\":15970,\"sha256\":\"5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135\"},\"peer\":{\"git_blob\":\"30583dbdee09024e5c44b70c066ebf07023e4188\",\"bytes\":4130,\"sha256\":\"50838b0090f1fe4b2953394ee0b8704c7f5b66eee6ee4c95d5fc2d5ae1637a76\"},\"entry\":{\"git_blob\":\"d7c4cb60ac2098468121cb6822035013829b990c\",\"bytes\":2454,\"sha256\":\"0fe0e29005d59d24f96ccd9d26612e3e4033baf35459be2b37357dd9bdc22032\"},\"result\":{\"git_blob\":\"94c35cf8901d5ff751eb4711cd333579c24515e3\",\"bytes\":2760109,\"sha256\":\"92396b8d3b75296e4ca02f57730a56fe590dea5742a51b650cde9058577776f6\"},\"receipt\":{\"git_blob\":\"f8662c4945657fbbb2cea8d04d4436b65bbb61ec\",\"bytes\":2056,\"sha256\":\"a6f0ad61b4197b5a09ab13d434700718dcc28a9f80ba17b5075e5de9731aa5e7\"},\"actual_invocations\":1,\"complete_results\":1,\"valid_results\":1}") and ratification38["actual_evidence"] == json.loads("{\"origin\":{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1},\"observation\":{\"git_blob\":\"82704e637aa51d06abc1155e2daaf76b3c85ce2d\",\"bytes\":164617,\"sha256\":\"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0\"},\"observer_entry\":{\"git_blob\":\"1c6d38864f67d92f2a66e656d533c032afd5bf4f\",\"bytes\":1221,\"sha256\":\"23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6\"},\"observer_peer\":{\"git_blob\":\"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385\",\"bytes\":2383,\"sha256\":\"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490\"},\"observer_receipt\":{\"git_blob\":\"6e87a2f7f426125c728dfdf6bd4df8b187b9a013\",\"bytes\":1818,\"sha256\":\"0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2\"},\"current_members\":121,\"current_bytes\":7427868,\"whole_text_members\":109,\"whole_binary_members\":12,\"complete_member_readback\":{\"git_blob\":\"965b6266b2c23273325bafe7f9e8125732db68b9\",\"bytes\":7448,\"sha256\":\"dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc\"},\"original_checkpoint\":{\"commit\":\"0306594866c1ee64f9885885cc5c2287fb8c4460\",\"tree\":\"4b47645ef38ebdf35a679718f49d4419f7a35c5d\",\"parent\":\"04f3b9d7bf9c22cd04a04927cd2585f6b5fb3a82\",\"paths\":262},\"companion_checkpoint\":{\"commit\":\"af15ed7076c89708a4375eb8f1eeeb33073da964\",\"tree\":\"22c32f85052e2f6f9ac5af27b2511dcd3a4de8fb\",\"parent\":\"96ce54285471d7cf05383d934220c0089052bbaa\",\"paths\":128},\"raw_tree_metadata\":{\"git_blob\":\"a0e438e9f6afa35838ecec246b1d1e57bb25dac1\",\"bytes\":41713,\"sha256\":\"468dd1fd3f60c7c60c60318dc5aa1ab896a51e18b41474174ab8215cf7c8c0dc\"}}") and ratification38["closed_routes"] == json.loads("\"Native38 original publisher/native/source/type/original-log/observer/adopter entries are closed. Exact immutable bytes remain readable. Both held original source objects require a separate corrected TYPE-ONLY qualification; their source replay is forbidden. Only fresh corrected or explicitly uninvoked sources may enter a fresh source batch.\"") and ratification38["original196"] == "OPEN" and ratification38["unrestricted_all_N_DFA"] == "OPEN" and adoption38["global_status"] == json.loads("{\"Decimal196Conjecture\":\"OPEN\",\"unrestricted_original_no_finite_DFA\":\"OPEN\",\"actual_certificate\":\"NONE\"}"), "Exact completed observer/adopter custody; broader mathematical claims remain open")
    require(observation38["schema"] == "P196_FINITE196_NATIVE38_OBSERVATION_V1" and observation38["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and observation38["comparisons"] == 1528 and observation38["findings"] == [] and len(observation38["checks"]) == 1528 and observation38["complete_batch"] is True and observation38["restored_providers"] == 198 and observation38["selected_sources"] == 12 and observation38["admitted_source_count"] == len(observation38["admitted_candidates"]) == 5 and observation38["admitted_full_types"] == observation38["admitted_ordered_audits"] == 17 and observation38["all_current_members_read"] is True and observation38["current_member_count"] == 121, "Complete observed Native38 mixed partition")
    require(observer_receipt38 == json.loads("{\"schema\":\"P196_ROOT_NATIVE38_OBSERVER_ACTUAL_RECEIPT_V1\",\"status\":\"COMPLETED_ONCE\",\"source\":{\"git_blob\":\"9293091ec008cf02c41481481c7d772187996a28\",\"bytes\":29366,\"sha256\":\"6a76204b2135f12c1fce8c58b88bbc24bf9cf13301c1d2c222d577f4c1535ff0\"},\"plan\":{\"git_blob\":\"b50d4ae873ae389b4b4dc26d6336f47941338e72\",\"bytes\":623921,\"sha256\":\"82a7ed41a29575f0dceb5aca2d481b47f6a5c0fd6b9cd52a0663230dc9fa7264\"},\"input\":{\"git_blob\":\"56ea96396c4b61bf91127ef07e303035ddc4b747\",\"bytes\":58331,\"sha256\":\"47b9b6ba3c87a1597b5d48ce71e4d1b816578ace65d25d47bf937cf6f595aebd\"},\"entry\":{\"git_blob\":\"1c6d38864f67d92f2a66e656d533c032afd5bf4f\",\"bytes\":1221,\"sha256\":\"23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6\"},\"peer\":{\"git_blob\":\"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385\",\"bytes\":2383,\"sha256\":\"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490\"},\"observation\":{\"git_blob\":\"82704e637aa51d06abc1155e2daaf76b3c85ce2d\",\"bytes\":164617,\"sha256\":\"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0\"},\"origin\":{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1},\"comparisons\":1528,\"findings\":[],\"complete_batch\":true,\"current_members\":121,\"admitted_candidate_count\":5,\"admitted_full_types\":17,\"observer_invocations\":1,\"source_type_provider_invocations\":0,\"old_original_endpoint_requests\":0,\"ref_mutations\":0,\"automatic_retry_allowed\":false,\"qualification\":\"Five source/full-type candidates only; Root data adoption remains separate.\"}") and observer_entry38 == json.loads("{\"schema\":\"P196_ROOT_NATIVE38_OBSERVER_ENTRY_V1\",\"status\":\"ENTERING_EXACT_OBSERVER_ONCE\",\"source\":{\"git_blob\":\"9293091ec008cf02c41481481c7d772187996a28\",\"bytes\":29366,\"sha256\":\"6a76204b2135f12c1fce8c58b88bbc24bf9cf13301c1d2c222d577f4c1535ff0\"},\"plan\":{\"git_blob\":\"b50d4ae873ae389b4b4dc26d6336f47941338e72\",\"bytes\":623921,\"sha256\":\"82a7ed41a29575f0dceb5aca2d481b47f6a5c0fd6b9cd52a0663230dc9fa7264\"},\"input\":{\"git_blob\":\"56ea96396c4b61bf91127ef07e303035ddc4b747\",\"bytes\":58331,\"sha256\":\"47b9b6ba3c87a1597b5d48ce71e4d1b816578ace65d25d47bf937cf6f595aebd\"},\"peer\":{\"git_blob\":\"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385\",\"bytes\":2383,\"sha256\":\"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490\"},\"origin\":{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1},\"whole_current_members\":121,\"whole_current_bytes\":7427868,\"source_type_provider_invocations\":0,\"old_original_endpoint_requests\":0,\"automatic_retry_allowed\":false}") and observer_peer38["findings"] == [] and observer_peer38["source"] == observer_entry38["source"] == observer_receipt38["source"] == adoption38["observer"] == m["baseline"]["native38_observer"] and observer_peer38["plan"] == observer_entry38["plan"] == observer_receipt38["plan"] == observation38["plan"] == m["baseline"]["native38_observer_plan"] and observer_peer38["input"] == observer_entry38["input"] == observer_receipt38["input"] == m["baseline"]["native38_observer_input"] and observer_receipt38["observation"] == m["baseline"]["native38_observation"] and observer_receipt38["peer"] == observer_entry38["peer"] == m["baseline"]["native38_observer_peer"], "Compact observer entry/receipt fields bind SOURCE, PLAN, INPUT and RESULT separately")
    require(observer_plan38["schema"] == "P196_FINITE196_NATIVE38_OBSERVER_PLAN_V1" and observer_input38["schema"] == "P196_FINITE196_NATIVE38_OBSERVER_INPUT_V1" and observation38["actual_native_or_provider_execution_by_observer"] == observation38["old_original_endpoint_requests"] == 0 and adoption38["observer_execution"] == json.loads("{\"actual_observer_invocations\":1,\"complete_results\":1,\"valid_results\":1,\"original_job_log_requests\":1}"), "Prior observer is data-only; its pinned input and plan are complete")
    require(original_result38 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE38_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\",\"run_id\":53265041620,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"attempt\":1,\"run_number\":1,\"native_exit_code\":1,\"manifest\":{\"git_blob\":\"3853121ac95cb98a3ac86d5300a0cd61964cf0ee\",\"bytes\":207399,\"sha256\":\"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b\"},\"controller\":{\"git_blob\":\"aaa13a5c341e06f18dccea4ea6a696ebca93dd35\",\"bytes\":724292,\"sha256\":\"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd\"},\"inventory\":{\"git_blob\":\"a7c613adbf6fc1d4646a5c3fb446085ba8f8ae4c\",\"bytes\":31248,\"sha256\":\"da0b04c153200eaf7fcb8b95896e9ffc601141ca8d7bfb44b000e14bc228b793\"},\"raw_tree\":\"72abfba76ba78af81ce3a1d101d1ff92ff45deb3\",\"members\":121,\"publication_counts\":{\"blob_creates\":14,\"tree_creates\":1},\"git_ref_changes\":0,\"old_original_endpoint_requests\":0,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\"}") and original_result38["manifest"] == m["baseline"]["native38_original_manifest"] and original_result38["controller"] == m["baseline"]["native38_original_controller"] and original_result38["inventory"] == m["baseline"]["native38_inventory"] and original_result38["members"] == 121, "Preserved original terminal failure is not replaced by a new run")
    require(original_run38["id"] == observation38["run_id"] == adoption38["origin"]["run_id"] and original_run38["head_sha"] == observation38["head"] == adoption38["origin"]["head"] and original_run38["run_attempt"] == adoption38["origin"]["attempt"] == 1 and original_run38["status"] == "completed" and original_run38["conclusion"] == "failure" and len(original_jobs38["jobs"]) == 1 and original_jobs38["jobs"][0]["id"] == observation38["job_id"] == adoption38["origin"]["job_id"] and original_jobs38["jobs"][0]["run_id"] == original_run38["id"], "Complete run record and original job authenticate the single terminal origin")
    require(inventory38["schema"] == "P196_FINITE196_NATIVE38_ORIGINAL_MEMBER_INVENTORY_V1" and inventory38["status"] == "ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED" and inventory38["raw_tree"] == original_result38["raw_tree"] and inventory38["file_count"] == len(inventory38["files"]) == 121 and inventory38["unique_blob_count"] == len({row["pin"]["git_blob"] for row in inventory38["files"]}) == 103 and inventory38["total_bytes"] == sum(row["pin"]["bytes"] for row in inventory38["files"]) == 7427868, "Complete121 original members and exact byte custody")
    require(member_readback38 == json.loads("{\"schema\":\"P196_NATIVE38_COMPLETE_ORIGINAL_MEMBER_READBACK_V1\",\"status\":\"ALL_121_ORIGINAL_MEMBERS_WHOLE_BYTE_VERIFIED\",\"origin\":{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1},\"commit\":\"0306594866c1ee64f9885885cc5c2287fb8c4460\",\"checkpoint_readback\":{\"git_blob\":\"da42852ebcb81da960a071a65707a5e541632c3b\",\"bytes\":51825,\"sha256\":\"7998061e1fcdae96b75bf6822a9d5cd5c5e58ec86d8e8a9f71ff4acb3469ec2d\"},\"result\":{\"git_blob\":\"236c128ef123a7dd6c4d2b25c882586fb4c32a09\",\"bytes\":1111,\"sha256\":\"7156030eefec626df34237284fb598cb61ec056caaf5882da8fb178435fc941b\"},\"inventory\":{\"git_blob\":\"a7c613adbf6fc1d4646a5c3fb446085ba8f8ae4c\",\"bytes\":31248,\"sha256\":\"da0b04c153200eaf7fcb8b95896e9ffc601141ca8d7bfb44b000e14bc228b793\"},\"raw_tree\":\"72abfba76ba78af81ce3a1d101d1ff92ff45deb3\",\"text_readback\":{\"git_blob\":\"e63e93de471b4e24300c6aa6ddbd60a052d2624b\",\"bytes\":38052,\"sha256\":\"f352556c34212224ae2b50c092e11925f14ea124e5f958c453fb05fea7ae6fe5\"},\"whole_text_members\":109,\"whole_binary_members\":12,\"total_members\":121,\"total_bytes\":7427868,\"binary_checks\":[{\"path\":\"source_2_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"fe514c6e05a95b6779b4f7822b5a2d565613eee4\",\"bytes\":17344,\"sha256\":\"237985ed6678ce2478ffef147a1fb60c58fbee2aa64664195d39fb61e6ebd71c\"},\"actual\":{\"git_blob\":\"fe514c6e05a95b6779b4f7822b5a2d565613eee4\",\"bytes\":17344,\"sha256\":\"237985ed6678ce2478ffef147a1fb60c58fbee2aa64664195d39fb61e6ebd71c\"},\"matched\":true},{\"path\":\"source_6_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"6782700f073845ba1135223b0c21cc449bd35c0b\",\"bytes\":17336,\"sha256\":\"b0e524c06abd0f8630ddac1c149b3154b9fe5e8e3eeffa0b2e074ef4baa7ad7d\"},\"actual\":{\"git_blob\":\"6782700f073845ba1135223b0c21cc449bd35c0b\",\"bytes\":17336,\"sha256\":\"b0e524c06abd0f8630ddac1c149b3154b9fe5e8e3eeffa0b2e074ef4baa7ad7d\"},\"matched\":true},{\"path\":\"source_3_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"b65afce40d902de45a0a76cbfc3d5eca1a42bb9b\",\"bytes\":17336,\"sha256\":\"fa7e2df011e2b2fc55bb2d002cea2d277f109b9f14f07ac0a462ba9995234f90\"},\"actual\":{\"git_blob\":\"b65afce40d902de45a0a76cbfc3d5eca1a42bb9b\",\"bytes\":17336,\"sha256\":\"fa7e2df011e2b2fc55bb2d002cea2d277f109b9f14f07ac0a462ba9995234f90\"},\"matched\":true},{\"path\":\"source_2/OriginalMotifScalarTwoPrefixObstruction.olean\",\"expected\":{\"git_blob\":\"babeb9bcc016356b46f9442e29fe9dc536acabad\",\"bytes\":948168,\"sha256\":\"9e1392f6a1d8009430e5367d3a5b7da4ab204c3af3707baf8f0729e1a7c82570\"},\"actual\":{\"git_blob\":\"babeb9bcc016356b46f9442e29fe9dc536acabad\",\"bytes\":948168,\"sha256\":\"9e1392f6a1d8009430e5367d3a5b7da4ab204c3af3707baf8f0729e1a7c82570\"},\"matched\":true},{\"path\":\"source_7_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"28f68bb852a23327de509c9b23d3d0afa82c269d\",\"bytes\":17336,\"sha256\":\"46f1f70c816ad3dfbc0617b4d48215764736648dedbc35370a2e195c67654bf9\"},\"actual\":{\"git_blob\":\"28f68bb852a23327de509c9b23d3d0afa82c269d\",\"bytes\":17336,\"sha256\":\"46f1f70c816ad3dfbc0617b4d48215764736648dedbc35370a2e195c67654bf9\"},\"matched\":true},{\"path\":\"source_3/OriginalMotifNineCapWindow.olean\",\"expected\":{\"git_blob\":\"8ed10c9518262f9afccad1e36b1fe607f76d4089\",\"bytes\":756120,\"sha256\":\"ea46ef7e51c82ff6ecf5b2ed3f02885dbe33ee689885f1f6dedaeaf2562219c9\"},\"actual\":{\"git_blob\":\"8ed10c9518262f9afccad1e36b1fe607f76d4089\",\"bytes\":756120,\"sha256\":\"ea46ef7e51c82ff6ecf5b2ed3f02885dbe33ee689885f1f6dedaeaf2562219c9\"},\"matched\":true},{\"path\":\"source_1/OriginalMotifScalarNonresetAnchor.olean\",\"expected\":{\"git_blob\":\"7e884e1b23f1440f1d3b0db34773c99640fefa6f\",\"bytes\":799464,\"sha256\":\"a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7\"},\"actual\":{\"git_blob\":\"7e884e1b23f1440f1d3b0db34773c99640fefa6f\",\"bytes\":799464,\"sha256\":\"a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7\"},\"matched\":true},{\"path\":\"source_5/OriginalMotifNineCapWindowReset.olean\",\"expected\":{\"git_blob\":\"6ea995237fea643434a2b3eab6f870982d39288b\",\"bytes\":460064,\"sha256\":\"3201e3765baae9044a35074e8631517a1c51d0628a4549d2501f914f70ed4cf6\"},\"actual\":{\"git_blob\":\"6ea995237fea643434a2b3eab6f870982d39288b\",\"bytes\":460064,\"sha256\":\"3201e3765baae9044a35074e8631517a1c51d0628a4549d2501f914f70ed4cf6\"},\"matched\":true},{\"path\":\"source_6/OriginalMotifRawSplitPotential.olean\",\"expected\":{\"git_blob\":\"de67684b364933357cdebe947690d569875b584c\",\"bytes\":443304,\"sha256\":\"4a17f156882c5a01f0fe414a101a52f2d333d854b62865aacb5d83a60e5e20e9\"},\"actual\":{\"git_blob\":\"de67684b364933357cdebe947690d569875b584c\",\"bytes\":443304,\"sha256\":\"4a17f156882c5a01f0fe414a101a52f2d333d854b62865aacb5d83a60e5e20e9\"},\"matched\":true},{\"path\":\"source_0/OriginalMotifScalarMinimumStockReset.olean\",\"expected\":{\"git_blob\":\"a713f30f2e3e6ad099f0e921161f369efa413312\",\"bytes\":1728832,\"sha256\":\"e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3\"},\"actual\":{\"git_blob\":\"a713f30f2e3e6ad099f0e921161f369efa413312\",\"bytes\":1728832,\"sha256\":\"e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3\"},\"matched\":true},{\"path\":\"source_7/OriginalMotifNineRawCapWindow.olean\",\"expected\":{\"git_blob\":\"a25f51f96cebed6260d7021d46eb4b6416aadd40\",\"bytes\":1390328,\"sha256\":\"9e9af7511ea0c290a7d7f15e0590845cdd3bf0686d77af2288216b6ecb289179\"},\"actual\":{\"git_blob\":\"a25f51f96cebed6260d7021d46eb4b6416aadd40\",\"bytes\":1390328,\"sha256\":\"9e9af7511ea0c290a7d7f15e0590845cdd3bf0686d77af2288216b6ecb289179\"},\"matched\":true},{\"path\":\"source_5_public_types/Audit.olean\",\"expected\":{\"git_blob\":\"16b15cbc82bae31be300f1302998da63602ecfc0\",\"bytes\":17336,\"sha256\":\"dba21b7cc735baf35b4372add2690db61fc73aae52509d3d91c9f8ff1680c408\"},\"actual\":{\"git_blob\":\"16b15cbc82bae31be300f1302998da63602ecfc0\",\"bytes\":17336,\"sha256\":\"dba21b7cc735baf35b4372add2690db61fc73aae52509d3d91c9f8ff1680c408\"},\"matched\":true}],\"source_compiler_invocations_by_reader\":0,\"type_compiler_invocations_by_reader\":0,\"original_log_retrievals_by_reader\":0}") and member_readback38["origin"] == adoption38["origin"] and member_readback38["inventory"] == m["baseline"]["native38_inventory"] and member_readback38["result"] == m["baseline"]["native38_original_result"] and member_readback38["text_readback"] == m["baseline"]["native38_initial_member_readback"] and member_readback38["checkpoint_readback"] == m["baseline"]["native38_raw_evidence_checkpoint_readback"] and member_readback38["commit"] == m["baseline"]["native38_raw_evidence_checkpoint"], "Complete109-text plus12-binary member readback")
    inventory_pins38 = {row["path"]:row["pin"] for row in inventory38["files"]}
    initial_rows38 = {row["path"]:row for row in initial_member_readback38["checks"]}
    binary_rows38 = {row["path"]:row for row in member_readback38["binary_checks"]}
    require(initial_member_readback38["schema"] == "P196_NATIVE38_INITIAL_ORIGINAL_MEMBER_READBACK_V1" and initial_member_readback38["origin"] == adoption38["origin"] and initial_member_readback38["inventory"] == m["baseline"]["native38_inventory"] and initial_member_readback38["raw_tree"] == inventory38["raw_tree"] and initial_member_readback38["whole_text_members"] == 109 and initial_member_readback38["binary_members_pending_physical_base64_read"] == 0 and len(initial_rows38) == len(initial_member_readback38["checks"]) == len(inventory_pins38) == 121 and set(initial_rows38) == set(inventory_pins38) and len(binary_rows38) == len(member_readback38["binary_checks"]) == 12 and sum(row["text_readback"] is True for row in initial_member_readback38["checks"]) == 109 and sum(row["text_readback"] is None for row in initial_member_readback38["checks"]) == 12, "Current initial record uses pending0 while retaining twelve binary-null row markers")
    for path38,pin38 in inventory_pins38.items():
        initial38 = initial_rows38[path38]
        require(initial38["pin"] == pin38 and initial38["tree_match"] is True, "Exact original member pin "+path38)
        if path38 in binary_rows38:
            require(initial38["text_readback"] is None and binary_rows38[path38]["expected"] == binary_rows38[path38]["actual"] == pin38 and binary_rows38[path38]["matched"] is True, "Complete original binary custody "+path38)
        else:
            require(initial38["text_readback"] is True, "Complete original text custody "+path38)
    require(physical_readback38["schema"] == companion_readback38["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and physical_readback38["status"] == companion_readback38["status"] == "ALL_PATHS_MATCH" and physical_readback38["mismatches"] == companion_readback38["mismatches"] == 0 and physical_readback38["commit"] == m["baseline"]["native38_raw_evidence_checkpoint"] and companion_readback38["commit"] == m["baseline"]["native38_companion_checkpoint"] and physical_readback38["paths"] == len(physical_readback38["checks"]) == 262 and companion_readback38["paths"] == len(companion_readback38["checks"]) == 128 and all(row["matched"] is True for row in physical_readback38["checks"]+companion_readback38["checks"]), "Original and companion physical checkpoint readbacks are complete")
    physical_rows38 = {row["path"]:row for row in physical_readback38["checks"]}
    for path38,pin38 in inventory_pins38.items():
        physical38 = physical_rows38["research/checkpoints/494839-finite196-native38/original/"+path38]
        require(physical38["sha"] == pin38["git_blob"] and physical38["matched"] is True, "Every original member has exact physical custody "+path38)
    require(custody38 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE38_ROOT_CUSTODY_V1\",\"status\":\"ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE\",\"repository\":\"taco-jpg/p196-algorithm\",\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1,\"documents\":{\"run\":{\"git_blob\":\"454a7eaeeaca77bac959516176c0862722079cfb\",\"bytes\":13887,\"sha256\":\"51ae82ef01ddb84828b2e6c5c8498b156c357eea11f6366ee9395614d803830e\"},\"jobs\":{\"git_blob\":\"1ce37776e9294abc2e5c2bd7fd2708ef6390aca3\",\"bytes\":1081,\"sha256\":\"abb076a924539910c0a03e001df891a529d329e2ba5ea41e9019f6e8233bae78\"},\"result\":{\"git_blob\":\"236c128ef123a7dd6c4d2b25c882586fb4c32a09\",\"bytes\":1111,\"sha256\":\"7156030eefec626df34237284fb598cb61ec056caaf5882da8fb178435fc941b\"},\"inventory\":{\"git_blob\":\"a7c613adbf6fc1d4646a5c3fb446085ba8f8ae4c\",\"bytes\":31248,\"sha256\":\"da0b04c153200eaf7fcb8b95896e9ffc601141ca8d7bfb44b000e14bc228b793\"},\"activation\":{\"git_blob\":\"17155b69951f54774af6c785f535265c1e08f79f\",\"bytes\":1248,\"sha256\":\"250eed1b54701106c72c7af78790fa15135ffd17054d2a8e52fee0fec2303c7f\"}},\"original_job_log\":{\"git_blob\":\"22c4864f2ad35105de7fc27da709ec7b6dec7bc0\",\"bytes\":39761,\"sha256\":\"2aec7bd0d8066d800968c9fed2dcb24a16dc2e9ca9706d279eb8c894d49ec2c8\"},\"complete_current_member_access\":true,\"result_record\":{\"pin\":{\"git_blob\":\"236c128ef123a7dd6c4d2b25c882586fb4c32a09\",\"bytes\":1111,\"sha256\":\"7156030eefec626df34237284fb598cb61ec056caaf5882da8fb178435fc941b\"},\"result\":{\"schema\":\"P196_FINITE196_NATIVE38_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\",\"run_id\":53265041620,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"attempt\":1,\"run_number\":1,\"native_exit_code\":1,\"manifest\":{\"git_blob\":\"3853121ac95cb98a3ac86d5300a0cd61964cf0ee\",\"bytes\":207399,\"sha256\":\"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b\"},\"controller\":{\"git_blob\":\"aaa13a5c341e06f18dccea4ea6a696ebca93dd35\",\"bytes\":724292,\"sha256\":\"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd\"},\"inventory\":{\"git_blob\":\"a7c613adbf6fc1d4646a5c3fb446085ba8f8ae4c\",\"bytes\":31248,\"sha256\":\"da0b04c153200eaf7fcb8b95896e9ffc601141ca8d7bfb44b000e14bc228b793\"},\"raw_tree\":\"72abfba76ba78af81ce3a1d101d1ff92ff45deb3\",\"members\":121,\"publication_counts\":{\"blob_creates\":14,\"tree_creates\":1},\"git_ref_changes\":0,\"old_original_endpoint_requests\":0,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\"}},\"complete_member_readback\":{\"git_blob\":\"965b6266b2c23273325bafe7f9e8125732db68b9\",\"bytes\":7448,\"sha256\":\"dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc\"},\"physical_checkpoint\":\"0306594866c1ee64f9885885cc5c2287fb8c4460\",\"physical_path_readback\":{\"git_blob\":\"da42852ebcb81da960a071a65707a5e541632c3b\",\"bytes\":51825,\"sha256\":\"7998061e1fcdae96b75bf6822a9d5cd5c5e58ec86d8e8a9f71ff4acb3469ec2d\"},\"original_job_log_requests\":1,\"source_compiler_invocations_by_custody\":0,\"type_compiler_invocations_by_custody\":0}") and set(custody38["documents"]) == {"run","jobs","result","inventory","activation"} and set(observation38["documents"]) == set(custody38["documents"]) | {"custody"} and custody38["documents"] == {k:observation38["documents"][k] for k in ("run","jobs","result","inventory","activation")} and observation38["documents"]["custody"] == m["baseline"]["native38_custody"] and custody38["result_record"] == {"pin":m["baseline"]["native38_original_result"],"result":original_result38}, "Exact five-key custody projection and separate observer custody pin")
    require(custody38["complete_current_member_access"] is True and custody38["complete_member_readback"] == m["baseline"]["native38_member_readback"] and custody38["physical_checkpoint"] == m["baseline"]["native38_raw_evidence_checkpoint"] and custody38["physical_path_readback"] == m["baseline"]["native38_raw_evidence_checkpoint_readback"] and custody38["original_job_log_requests"] == 1 and custody38["source_compiler_invocations_by_custody"] == custody38["type_compiler_invocations_by_custody"] == 0, "Whole current custody remains read-only")
    require(original_log_entry38 == json.loads("{\"schema\":\"P196_NATIVE38_ORIGINAL_LOG_ENTRY_V1\",\"status\":\"ENTERING_ONCE\",\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"attempt\":1,\"original_job_log_requests\":1,\"automatic_retry\":false}") and original_log_receipt38 == json.loads("{\"schema\":\"P196_NATIVE38_ROOT_ORIGINAL_LOG_RECEIPT_V1\",\"origin\":{\"run_id\":53265041620,\"job_id\":164952460534,\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"attempt\":1,\"run_number\":1},\"entry\":{\"git_blob\":\"988aabed213d4f9094c1db547ce23c86a3cb287f\",\"bytes\":266,\"sha256\":\"ef30f1a70913ca9a1ae2fb2257edea9a4acac6a3eda44845dabe83f314e38db2\"},\"log\":{\"git_blob\":\"22c4864f2ad35105de7fc27da709ec7b6dec7bc0\",\"bytes\":39761,\"sha256\":\"2aec7bd0d8066d800968c9fed2dcb24a16dc2e9ca9706d279eb8c894d49ec2c8\"},\"complete_original_job_log_requests\":1,\"original_result_marker_count\":1,\"source_type_provider_invocations_by_reader\":0,\"qualification\":\"Original terminal evidence read only; no source or type admission inferred from job status.\"}") and original_log_receipt38["origin"] == adoption38["origin"] and original_log_receipt38["entry"] == m["baseline"]["native38_original_log_entry"] and original_log_receipt38["log"] == custody38["original_job_log"] and original_log_receipt38["complete_original_job_log_requests"] == original_log_receipt38["original_result_marker_count"] == 1 and original_log_receipt38["source_type_provider_invocations_by_reader"] == 0, "Sole original log receipt retained without another endpoint request")
    require(publisher_entry38 == json.loads("{\"schema\":\"P196_NATIVE38_ROOT_PUBLISHER_ENTRY_V1\",\"status\":\"ENTERING_REVIEWED_ACTIVATION_PUBLISHER\",\"publisher\":{\"git_blob\":\"2029afd894fcb8ad300d68a66ef521ed6f325fc4\",\"bytes\":5163,\"sha256\":\"4d3104c9b19da81184dac996b047152aa840f1b1a9629b32bb2e06241ae025e2\"},\"stage\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"stage_readback\":{\"git_blob\":\"74c96b6a4ea2fefd808fef64099fcaa8506bbbe4\",\"bytes\":8603,\"sha256\":\"8626dcbf09e2788b8714db099e48a3e0a2bb3c877f2d80c02b0c2454d02739c4\"},\"peer\":{\"git_blob\":\"bbfcabe3edfc9151e278879cff6ef8e47c409aed\",\"bytes\":2603,\"sha256\":\"823c785fe089b910c505664644a25dbe73afcb2c5899a32a3c27b12e208699ef\"},\"release\":{\"git_blob\":\"43b42b3be4934ce50109b7b8fff7d74919d1c59c\",\"bytes\":1677,\"sha256\":\"cf56a84141a378ab80bd36806858b4e0351a850cedf388dcd15082238b60c369\"},\"actual_data_gate\":{\"git_blob\":\"62cc0fac2e49dc6f2b73233f09323adf935c568e\",\"bytes\":2705,\"sha256\":\"508c0544a778ad0dd5a940397a705ae17c76de5d4b30c4993bb53c8e678a4dfc\"},\"native_activation_calls\":1}") and publication_receipt38 == json.loads("{\"schema\":\"P196_NATIVE38_ROOT_PUBLISHER_RECEIPT_V1\",\"entry\":{\"git_blob\":\"daf661c45bd411c5ca3d3ec0864b13ac26bc7a02\",\"bytes\":1112,\"sha256\":\"e531db5056379a392cfc25df9aebb2ed690f01eee69b21d3af667eace79d48c3\"},\"result\":{\"git_blob\":\"2f819df3691cbbee52d9f3fb7f50a0beffe1edf2\",\"bytes\":349,\"sha256\":\"d45952aa1649ac9e78285ca84fe4bb9765e1a0539321853a824593e2c43176e0\"},\"publisher_invocations\":1,\"publication_successful\":true,\"activation\":{\"git_blob\":\"17155b69951f54774af6c785f535265c1e08f79f\",\"bytes\":1248,\"sha256\":\"250eed1b54701106c72c7af78790fa15135ffd17054d2a8e52fee0fec2303c7f\"},\"head\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"actual_parent\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"source_type_calls_by_publisher\":0,\"old_original_endpoint_requests\":0,\"findings\":[]}") and publisher_result38 == json.loads("{\"parent\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"commit\":\"6a0a014ce25c0f13b89bcfec6028ac997f1277c1\",\"activation\":{\"git_blob\":\"17155b69951f54774af6c785f535265c1e08f79f\",\"bytes\":1248,\"sha256\":\"250eed1b54701106c72c7af78790fa15135ffd17054d2a8e52fee0fec2303c7f\"},\"checks\":6,\"ref\":{\"success\":true}}") and publication_receipt38["entry"] == m["baseline"]["native38_publisher_entry"] and publication_receipt38["result"] == m["baseline"]["native38_publisher_result"] and publication_receipt38["head"] == publisher_result38["commit"] == adoption38["origin"]["head"] and publication_receipt38["actual_parent"] == publisher_result38["parent"] == adoption38["origin"]["stage"] and publication_receipt38["activation"] == publisher_result38["activation"] == m["baseline"]["native38_original_activation"], "Separate compact publication entry/result/receipt identities and current native origin")
    require(activation38 == json.loads("{\"schema\":\"P196_FINITE196_NATIVE38_ACTIVATION_V1\",\"status\":\"ROOT_ACTIVATED_FIXED_FRESH_SOURCES\",\"controller\":{\"git_blob\":\"aaa13a5c341e06f18dccea4ea6a696ebca93dd35\",\"bytes\":724292,\"sha256\":\"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd\"},\"manifest\":{\"git_blob\":\"3853121ac95cb98a3ac86d5300a0cd61964cf0ee\",\"bytes\":207399,\"sha256\":\"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b\"},\"workflow\":{\"git_blob\":\"614777a96226cf92b8b362cdc0b48e6e6bddcbc1\",\"bytes\":3114,\"sha256\":\"2086d00d127eaaa61cbe71835dc8baebeaa29ee70362863fbf1994149309f717\"},\"stage_commit\":\"0cbef239c02adc97514cf8df9af3b3e014baa50b\",\"peer\":{\"git_blob\":\"bbfcabe3edfc9151e278879cff6ef8e47c409aed\",\"bytes\":2603,\"sha256\":\"823c785fe089b910c505664644a25dbe73afcb2c5899a32a3c27b12e208699ef\"},\"release\":{\"git_blob\":\"43b42b3be4934ce50109b7b8fff7d74919d1c59c\",\"bytes\":1677,\"sha256\":\"cf56a84141a378ab80bd36806858b4e0351a850cedf388dcd15082238b60c369\"},\"automatic_retry_allowed\":false,\"source_count\":12,\"full_public_type_count\":26,\"ordered_audit_count\":26,\"prior_provider_compiler_invocations_authorized\":0}") and activation38["manifest"] == m["baseline"]["native38_original_manifest"] and activation38["controller"] == m["baseline"]["native38_original_controller"] and activation38["workflow"] == m["baseline"]["native38_original_workflow"] and activation38["stage_commit"] == adoption38["origin"]["stage"] and activation38["source_count"] == 12 and activation38["full_public_type_count"] == activation38["ordered_audit_count"] == 26 and activation38["prior_provider_compiler_invocations_authorized"] == 0, "Frozen original twelve-source activation is preserved")
    require(adopter_entry38 == json.loads("{\"schema\":\"P196_NATIVE38_DATA_ADOPTER_ROOT_ENTRY_V1\",\"status\":\"ENTERING_SINGLE_DATA_ONLY_BUILDER\",\"owner\":\"Root494839\",\"source\":{\"git_blob\":\"aafadb57176f594f08c7bb6fc3fc91d6e3d29221\",\"bytes\":395804,\"sha256\":\"35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf\"},\"bindings\":{\"git_blob\":\"772291f1fdf432d00f365b7cde9c2b0b2e4950a8\",\"bytes\":113614,\"sha256\":\"983d1122b9492beaff20d3a0be86efc20bf9e54eed2ba7947d65b1c8235f3a0a\"},\"input_map\":{\"git_blob\":\"9891035de0398b4da740f0519fd5c5c0530b3705\",\"bytes\":15970,\"sha256\":\"5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135\"},\"interface\":{\"git_blob\":\"5fafd829798dc4860a6579b0e2fc597d1286d9d2\",\"bytes\":10517,\"sha256\":\"4650a01662b738f68cf38a7f14a5bf81db43969b433fc3176fccbed823143b6a\"},\"root_peer\":{\"git_blob\":\"30583dbdee09024e5c44b70c066ebf07023e4188\",\"bytes\":4130,\"sha256\":\"50838b0090f1fe4b2953394ee0b8704c7f5b66eee6ee4c95d5fc2d5ae1637a76\"},\"entrypoint\":\"buildFinite196Native38Adoption(input)\",\"prior_authority\":{\"providers198\":{\"git_blob\":\"48a45485177cff28e70bd2680792dee4f2c797cd\",\"bytes\":941324,\"sha256\":\"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c\"},\"current1137\":{\"git_blob\":\"515846d200c49c85ae5ffaa0242478ae18f7cd28\",\"bytes\":59167,\"sha256\":\"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354\"},\"adoption37\":{\"git_blob\":\"0073d038944cbeb0fcccc1c230921d9e7c093cc6\",\"bytes\":158428,\"sha256\":\"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156\"},\"ratification37\":{\"git_blob\":\"69b346ba5c663901e5eb73da2717a3b9cc0562a0\",\"bytes\":27473,\"sha256\":\"ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086\"},\"object_bytes\":109550152},\"current_observer\":{\"git_blob\":\"82704e637aa51d06abc1155e2daaf76b3c85ce2d\",\"bytes\":164617,\"sha256\":\"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0\"},\"execution_before_entry\":{\"adopter\":0,\"observer\":0,\"native\":0,\"source\":0,\"type\":0,\"original_endpoints\":0,\"refs\":0},\"authorization\":\"Single data-only builder invocation after exact static review; output remains pending Root postcheck, publication and ratification.\"}") and adopter_receipt38 == json.loads("{\"schema\":\"P196_NATIVE38_DATA_ADOPTER_ROOT_RECEIPT_V1\",\"status\":\"COMPLETED_ONCE_ALL_OUTPUTS_PUBLISHED_AND_READBACK\",\"source\":{\"git_blob\":\"aafadb57176f594f08c7bb6fc3fc91d6e3d29221\",\"bytes\":395804,\"sha256\":\"35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf\"},\"entry\":{\"git_blob\":\"d7c4cb60ac2098468121cb6822035013829b990c\",\"bytes\":2454,\"sha256\":\"0fe0e29005d59d24f96ccd9d26612e3e4033baf35459be2b37357dd9bdc22032\"},\"root_peer\":{\"git_blob\":\"30583dbdee09024e5c44b70c066ebf07023e4188\",\"bytes\":4130,\"sha256\":\"50838b0090f1fe4b2953394ee0b8704c7f5b66eee6ee4c95d5fc2d5ae1637a76\"},\"input_map\":{\"git_blob\":\"9891035de0398b4da740f0519fd5c5c0530b3705\",\"bytes\":15970,\"sha256\":\"5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135\"},\"result\":{\"git_blob\":\"94c35cf8901d5ff751eb4711cd333579c24515e3\",\"bytes\":2760109,\"sha256\":\"92396b8d3b75296e4ca02f57730a56fe590dea5742a51b650cde9058577776f6\"},\"postcheck\":{\"git_blob\":\"f949bbcf1f44d636aaad725d8aaefae2d80ccda6\",\"bytes\":5755,\"sha256\":\"b099d332f576918583db3db770ef7d5fc4a085d9f77e40f5f7041bebb79a88f2\"},\"outputs\":{\"adoption\":{\"git_blob\":\"40beae33185cf5555ee5dd74b31c00fd40a6952f\",\"bytes\":205090,\"sha256\":\"f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045\"},\"current\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"providers\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"}},\"actual_invocations\":1,\"complete_results\":1,\"valid_results\":1,\"execution\":{\"observer\":0,\"native\":0,\"provider\":0,\"source\":0,\"driver\":0,\"original_endpoints\":0,\"refs\":0,\"writes\":0}}") and adopter_entry38["source"] == adopter_receipt38["source"] == m["baseline"]["native38_adopter"] and adopter_entry38["root_peer"] == adopter_receipt38["root_peer"] == m["baseline"]["native38_adopter_peer"] and adopter_entry38["input_map"] == adopter_receipt38["input_map"] == m["baseline"]["native38_adopter_input_map"] and adopter_receipt38["result"] == m["baseline"]["native38_adopter_result"] and adopter_receipt38["outputs"] == ratification38["actual_authority"], "Current lowercase root_peer and compact adopter output selectors are exact")
    require(adopter_peer38["findings"] == [] and adopter_peer38["comparisons"] == 2574 and adopter_peer38["source"] == m["baseline"]["native38_adopter"] and adopter_peer38["bindings"] == m["baseline"]["native38_adopter_bindings"] and adopter_peer38["input_map"] == m["baseline"]["native38_adopter_input_map"] and adopter_input_map38["source"] == m["baseline"]["native38_adopter"] and adopter_input_map38["bindings"] == m["baseline"]["native38_adopter_bindings"] and len(adopter_input_map38["documents"]) == 38 and adopter_input_map38["documents"]["observation"] == m["baseline"]["native38_observation"] and adopter_input_map38["documents"]["prior_providers"] == m["baseline"]["actual198"] and adopter_input_map38["documents"]["prior_consumption"] == m["baseline"]["current1137"], "Exact reviewed data-only adopter and hydrated current metadata roles")
    require(adopter_result38["schema"] == "P196_FINITE196_NATIVE38_ADOPTION_BUILDER_RESULT_V1" and adopter_result38["status"] == "DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION" and adopter_result38["complete_batch"] is True and adopter_result38["counts"] == json.loads("{\"prior_providers\":198,\"admitted\":5,\"providers\":203,\"entered\":9,\"rejected\":4,\"source_rejected\":2,\"held_source_objects\":2,\"held_source_object_bytes\":2528296,\"uninvoked\":3,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1146,\"new_public_types\":17,\"new_ordered_audits\":17}") and adopter_result38["execution"] == adopter_receipt38["execution"] == json.loads("{\"observer\":0,\"native\":0,\"provider\":0,\"source\":0,\"driver\":0,\"original_endpoints\":0,\"refs\":0,\"writes\":0}") and adopter_receipt38["actual_invocations"] == adopter_receipt38["complete_results"] == adopter_receipt38["valid_results"] == 1, "One completed data-only derivation; no observer/native/source/provider/ref action")
    authority_outputs38 = {"adoption":adoption38,"current":current38,"providers":providers39}
    for name38,value38 in authority_outputs38.items():
        wrapper38 = adopter_result38["documents"][name38]
        require(wrapper38["pin"] == ratification38["actual_authority"][name38] and wrapper38["data"] == json.loads(wrapper38["raw"]) == value38, "Complete actual output equals current authority "+name38)
        check(wrapper38["raw"].encode("utf-8"), wrapper38["pin"], "Whole actual authority output "+name38)
    require(postcheck38 == json.loads("{\"schema\":\"P196_NATIVE38_ROOT_POSTCHECK_V1\",\"status\":\"PASS\",\"comparisons\":44,\"findings\":[],\"checks\":[{\"name\":\"adoption complete pin\",\"pass\":true},{\"name\":\"adoption canonical data\",\"pass\":true},{\"name\":\"current complete pin\",\"pass\":true},{\"name\":\"current canonical data\",\"pass\":true},{\"name\":\"providers complete pin\",\"pass\":true},{\"name\":\"providers canonical data\",\"pass\":true},{\"name\":\"provider count\",\"pass\":true},{\"name\":\"complete original198 rows\",\"pass\":true},{\"name\":\"new indexes\",\"pass\":true},{\"name\":\"consumed count\",\"pass\":true},{\"name\":\"exact sorted consumed union\",\"pass\":true},{\"name\":\"new source entries\",\"pass\":true},{\"name\":\"uninvoked indexes\",\"pass\":true},{\"name\":\"held indexes\",\"pass\":true},{\"name\":\"source rejected indexes\",\"pass\":true},{\"name\":\"held source flags\",\"pass\":true},{\"name\":\"held originals excluded\",\"pass\":true},{\"name\":\"uninvoked not consumed\",\"pass\":true},{\"name\":\"all provider modules unique\",\"pass\":true},{\"name\":\"all provider sources unique\",\"pass\":true},{\"name\":\"new object bytes\",\"pass\":true},{\"name\":\"all object bytes\",\"pass\":true},{\"name\":\"new public types\",\"pass\":true},{\"name\":\"provider adoption binding\",\"pass\":true},{\"name\":\"current adoption binding\",\"pass\":true},{\"name\":\"pool current binding\",\"pass\":true},{\"name\":\"global claims unchanged\",\"pass\":true},{\"name\":\"complete batch\",\"pass\":true},{\"name\":\"builder execution boundary\",\"pass\":true},{\"name\":\"P196.OriginalMotifScalarTwoPrefixObstruction source/object\",\"pass\":true},{\"name\":\"P196.OriginalMotifScalarTwoPrefixObstruction original axiom audits\",\"pass\":true},{\"name\":\"P196.OriginalMotifScalarTwoPrefixObstruction source/type object members\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindow source/object\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindow original axiom audits\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindow source/type object members\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindowReset source/object\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindowReset original axiom audits\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineCapWindowReset source/type object members\",\"pass\":true},{\"name\":\"P196.OriginalMotifRawSplitPotential source/object\",\"pass\":true},{\"name\":\"P196.OriginalMotifRawSplitPotential original axiom audits\",\"pass\":true},{\"name\":\"P196.OriginalMotifRawSplitPotential source/type object members\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineRawCapWindow source/object\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineRawCapWindow original axiom audits\",\"pass\":true},{\"name\":\"P196.OriginalMotifNineRawCapWindow source/type object members\",\"pass\":true}],\"source\":{\"git_blob\":\"aafadb57176f594f08c7bb6fc3fc91d6e3d29221\",\"bytes\":395804,\"sha256\":\"35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf\"},\"entry\":{\"git_blob\":\"d7c4cb60ac2098468121cb6822035013829b990c\",\"bytes\":2454,\"sha256\":\"0fe0e29005d59d24f96ccd9d26612e3e4033baf35459be2b37357dd9bdc22032\"},\"prior_authority\":{\"providers198\":{\"git_blob\":\"48a45485177cff28e70bd2680792dee4f2c797cd\",\"bytes\":941324,\"sha256\":\"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c\"},\"current1137\":{\"git_blob\":\"515846d200c49c85ae5ffaa0242478ae18f7cd28\",\"bytes\":59167,\"sha256\":\"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354\"},\"adoption37\":{\"git_blob\":\"0073d038944cbeb0fcccc1c230921d9e7c093cc6\",\"bytes\":158428,\"sha256\":\"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156\"},\"ratification37\":{\"git_blob\":\"69b346ba5c663901e5eb73da2717a3b9cc0562a0\",\"bytes\":27473,\"sha256\":\"ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086\"},\"object_bytes\":109550152},\"outputs\":{\"adoption\":{\"git_blob\":\"40beae33185cf5555ee5dd74b31c00fd40a6952f\",\"bytes\":205090,\"sha256\":\"f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045\"},\"current\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"providers\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"}},\"actual_builder_invocations\":1,\"scope\":\"Independent direct checks of derived append, prior literal preservation, original receipt joins, exact consumption and held exclusions.\"}") and postcheck38["status"] == "PASS" and postcheck38["comparisons"] == 44 and postcheck38["findings"] == [] and all(row["pass"] is True for row in postcheck38["checks"]) and postcheck38["outputs"] == ratification38["actual_authority"] and postcheck38["actual_builder_invocations"] == 1 and adopter_receipt38["postcheck"] == ratification38["postcheck"] == m["baseline"]["native38_root_postcheck"], "Independent Root postcheck binds all three final authority documents")
    fresh_targets39 = json.loads("[{\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"driver\":{\"git_blob\":\"b289cee6ce0db51cd35fabd1a62dc86d3a09aa4f\",\"bytes\":2404,\"sha256\":\"2b250a15cfce8531bb01c457480f87d0c5a1ca522192a00d219aaf2aef8937b0\"},\"API\":{\"git_blob\":\"4c73174876b60f00abe4d075606d0b1ae9a2d585\",\"bytes\":73943,\"sha256\":\"b9307714c879da50d926f1d46d7143a670b6344cafdaa4885e76aa1fcb2e327a\"},\"peer_git_blob\":\"4634bae16acb7b8d099701bef8c71bf40514cfde\",\"types\":3,\"audits\":[\"P196.OriginalMotifScalarCoreProjection.scalarCore\",\"P196.OriginalMotifScalarCoreProjection.scalar_core_edge\",\"P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection\"]},{\"module\":\"P196.OriginalMotifScalarAliasLanguage\",\"source\":{\"git_blob\":\"f5475936c1a91b7ed22612a3f5c728dd27379cac\",\"bytes\":18827,\"sha256\":\"9fc06edfdd8a5274730194611dbfafa0adec159d4e6b86df9826cc797602bb8f\"},\"driver\":{\"git_blob\":\"7dff2d7629ba1a7010e3523946043e25b9ad10bb\",\"bytes\":1503,\"sha256\":\"316c1e78dc84d9cc1b716f06f7f0539eaceace728a88988d3429c7d18c27d7c6\"},\"API\":{\"git_blob\":\"4db991e81e90de0bfe306fb9039d94b6055482a3\",\"bytes\":154099,\"sha256\":\"5826e5715442694a141c03c39ae92dc53242a7cb33ae0579f3e4f11a12a74467\"},\"peer_git_blob\":\"b33d024de351e007d32062e49de61c829ca5c68d\",\"types\":2,\"audits\":[\"P196.OriginalMotifScalarAliasLanguage.scalar_alias_language_growth_zero\",\"P196.OriginalMotifScalarAliasLanguage.returned_scalar_alias_language_flat\"]},{\"module\":\"P196.OriginalMotifScalarAliasPrefix\",\"source\":{\"git_blob\":\"0dc9de78cabaa1d044b4b17d20ffb601058761ac\",\"bytes\":13937,\"sha256\":\"8ef7c5799163f547dc7a438cbb35fb8fd5c768b657fe3333c7d2fcf8b2f9a510\"},\"driver\":{\"git_blob\":\"a0d8d3e10123f1c89db4bacd3482ac3aa0e681b5\",\"bytes\":1869,\"sha256\":\"6abb12a259c6555829dfd765515c805f2858772f4b4528bb5ffeadef2af2d1f4\"},\"API\":{\"git_blob\":\"6e7441c2e8b9dbcd1d90b15c1f6c7b1e3f500e0c\",\"bytes\":120045,\"sha256\":\"bd8d8d8e47d6e38e7209082c569b6a4c498b81916cb24f9627911a8d54a37b52\"},\"peer_git_blob\":\"dd9f614cb87b8467d6c1ef99eec4b004cc4c9da2\",\"types\":2,\"audits\":[\"P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_prefix\",\"P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_first_exit\"]},{\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"driver\":{\"git_blob\":\"0776e546a529e47e3b8332ebbe8b2abfbad2143f\",\"bytes\":1454,\"sha256\":\"872eab222a53df9baea48ea39f42468aa2c5d5ca0572443887dadeedcab2d859\"},\"API\":{\"git_blob\":\"6e3de02d2fb385cc7eeec3c858eb57ab2d331863\",\"bytes\":34362,\"sha256\":\"6754a6f652d0336c6876fe2bdb3873403e6a3549ba8f152f91b657b9488e9444\"},\"peer_git_blob\":\"2fbb89d27094b3e3ee9cd453c82212dabc14d36b\",\"types\":1,\"audits\":[\"P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape\"]},{\"module\":\"P196.OriginalMotifScalarAliasTerminalExit\",\"source\":{\"git_blob\":\"c3f3610e1285a93c44b0d327641fd67f1f64b13c\",\"bytes\":4314,\"sha256\":\"9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0\"},\"driver\":{\"git_blob\":\"65a0e4cddb21c77c7980f3d4910cab876719adb9\",\"bytes\":1246,\"sha256\":\"1ccb8d3c41c032139c48e1c91f32bd5d820f93c188648398b93baaa8a653f4b3\"},\"API\":{\"git_blob\":\"ffdb4a5aded49b99ecfdd58d31ae4baa452810da\",\"bytes\":35150,\"sha256\":\"f5e22b8f92fe5b7670ee79895afece0799c3a296f2029b2919a46bf9a69042f4\"},\"peer_git_blob\":\"87054dc42c6ac8cf58b4fd5d4236eab5a688cf92\",\"types\":1,\"audits\":[\"P196.OriginalMotifScalarAliasTerminalExit.scalar_growth_alias_terminal_exit\"]},{\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"driver\":{\"git_blob\":\"06537045fb3d5e5508241f79ceabdd1f9afb70c9\",\"bytes\":1428,\"sha256\":\"5768a046e0c588ac67385bdf6219e79f5b2df70892d6433699dd72bf28bf88ab\"},\"API\":{\"git_blob\":\"baf6a63a7f401ef0ef75580ba763c5c3fa13339e\",\"bytes\":74324,\"sha256\":\"664b23f7449ec81aa449fcd64cdf3a2aa9fbfb6f8c3feeb53ef7edc6985255e4\"},\"peer_git_blob\":\"1d185ebe63531205c81c2eabca7dada68a93002f\",\"types\":2,\"audits\":[\"P196.OriginalMotifScalarSuffixCycleCountermodel.SuffixEdge\",\"P196.OriginalMotifScalarSuffixCycleCountermodel.remaining_empty_contact_suffix_cycle\"]}]")
    require(prior_manifest39["current_consumption"] == {"authority":m["baseline"]["current1146"],"count":1146,"excluded_source_ids":ids38} and prior_manifest39["current_consumption"]["count"] == 1146 and len(prior_manifest39["build_order"]) == prior_manifest39["counts"]["new_sources"] == 6 and prior_manifest39["counts"]["copied_providers"] == 203 and prior_manifest39["counts"]["copied_object_bytes"] == 113548136, "Current203/current1146 is the sole fresh six-source authority")
    require(all(t["source"]["git_blob"] not in ids38 for t in prior_manifest39["build_order"]) and sum(t["source"]["bytes"] for t in prior_manifest39["build_order"]) == prior_manifest39["counts"]["source_bytes"] == 67060 and sum(t["public_type_audit"]["source"]["bytes"] for t in prior_manifest39["build_order"]) == prior_manifest39["counts"]["driver_bytes"] == 9904 and sum(t["public_type_audit"]["public_type_count"] for t in prior_manifest39["build_order"]) == prior_manifest39["counts"]["public_types"] == 11 and sum(len(t["audits"]) for t in prior_manifest39["build_order"]) == prior_manifest39["counts"]["ordered_audits"] == 11, "Exact source/driver byte and full-type/audit counts; all six source identities are fresh")
    for selected39,expected39 in zip(prior_manifest39["build_order"],fresh_targets39):
        require(selected39["module"] == expected39["module"] and selected39["source"] == expected39["source"] and selected39["public_type_audit"]["source"] == expected39["driver"] and selected39["api"] == expected39["API"] and selected39["peer"]["git_blob"] == expected39["peer_git_blob"] and selected39["public_type_audit"]["public_type_count"] == expected39["types"] and selected39["audits"] == selected39["public_type_audit"]["audits"] == expected39["audits"], "Exact fixed fresh mathematical tuple "+expected39["module"])
    providers = providers39["providers"]

    # Exact physical publication of actual203, current1146 and Native38 ratification.
    authority_readback38 = json.loads(get_blob(m["baseline"]["native38_adoption_checkpoint_readback"]))
    require(authority_readback38["status"] == "ALL_PATHS_MATCH" and authority_readback38["mismatches"] == 0 and
        authority_readback38["commit"] == m["baseline"]["native38_adoption_checkpoint"] == "ee6f4d294a0c48823374ce05a67e537c81bdd369" and
        authority_readback38["paths"] == len(authority_readback38["checks"]) == 52 and all(x["matched"] is True for x in authority_readback38["checks"]),
        "Actual203 provider/current/adoption/ratification physical checkpoint is exact")
    authority_rows38 = {x["path"]:x for x in authority_readback38["checks"]}
    authority_paths38 = {"ACTUAL203.json":"actual203","CURRENT1146.json":"current1146","ADOPTION.json":"native38_adoption","RATIFICATION.json":"native38_ratification"}
    for authority_path38,authority_role38 in authority_paths38.items():
        require(authority_rows38["research/checkpoints/494839-finite196-native38/adopter/"+authority_path38]["sha"] == m["baseline"][authority_role38]["git_blob"],
            "Exact physically published Native38 authority "+authority_path38)

    # Actual208/current1152: literal205 union plus three original Native39 source/full-type admissions.
    # The caller separately owns current selection, counts, freshness and physical CP786 gates.
    authority_pins40 = json.loads("{\"actual208\":{\"git_blob\":\"5c02bc85ea89d156b13a87a9adda8f4354e00a81\",\"bytes\":1022569,\"sha256\":\"3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44\"},\"current1152\":{\"git_blob\":\"7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e\",\"bytes\":59061,\"sha256\":\"ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103\"},\"native39_adoption\":{\"git_blob\":\"8843d99bc6258ca00f6188f90d9ddbd5f164b9b7\",\"bytes\":168480,\"sha256\":\"9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc\"},\"native39_ratification\":{\"git_blob\":\"145036d268356df02364348933ddbc81fd285c4a\",\"bytes\":3110,\"sha256\":\"05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860\"},\"actual203\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"},\"current1146\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"native38_adoption\":{\"git_blob\":\"40beae33185cf5555ee5dd74b31c00fd40a6952f\",\"bytes\":205090,\"sha256\":\"f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045\"},\"native38_ratification\":{\"git_blob\":\"fc1a66577164b5c8c53653af342ec54fffa8b0a5\",\"bytes\":44537,\"sha256\":\"2c21a79bda4236b339b7b13c03066bb4fcbffd0a59007966657d8b5bfbe4b6b4\"},\"actual205\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"held_native38_type1_adoption\":{\"git_blob\":\"37c3df9a24fc0458a585657f88404e9e1859115b\",\"bytes\":166837,\"sha256\":\"3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe\"},\"held_native38_type1_ratification\":{\"git_blob\":\"321e5ec02bb23b2536c6dfbe8f1d014714c1d727\",\"bytes\":2337,\"sha256\":\"9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b\"},\"native39_original_manifest\":{\"git_blob\":\"83c9073f215236cd82bf77551be30ace8cae495d\",\"bytes\":205934,\"sha256\":\"2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22\"},\"native39_original_controller\":{\"git_blob\":\"ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df\",\"bytes\":804086,\"sha256\":\"afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe\"},\"native39_observation\":{\"git_blob\":\"f713c86235ea3ad0f1d38f6972f5d5f16be52e1f\",\"bytes\":96648,\"sha256\":\"d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0\"},\"native39_observer_plan\":{\"git_blob\":\"0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6\",\"bytes\":705842,\"sha256\":\"18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef\"},\"native39_observer_input\":{\"git_blob\":\"cb3d2683d7c24d59dd193eea2506b8746b8d4958\",\"bytes\":42462,\"sha256\":\"d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6\"},\"native39_observer_peer\":{\"git_blob\":\"c7e5c002e92a328267a1ab187f24b053605f2ae2\",\"bytes\":2783,\"sha256\":\"2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882\"},\"native39_observer_entry\":{\"git_blob\":\"4783e75d8d7aed43c53402ed29ce18c79a5ef55d\",\"bytes\":1263,\"sha256\":\"cdedad6e93554962e8798154141ae087098ec2470e715517be1c23e08c4513cf\"},\"native39_observer_actual_receipt\":{\"git_blob\":\"93b71d10e8bee0267d78cca68e261368e350ceb2\",\"bytes\":4181,\"sha256\":\"cea0e0d5363463b32ada8c80918013f3f514daec11076966b98b0803eff5f5bb\"},\"native39_custody\":{\"git_blob\":\"2e8955e7566e3c52d4103b524b9805469c33951d\",\"bytes\":3328,\"sha256\":\"3f3f5b74a94901e5de1fddd44f13ecff5f330b066a4958b780e8d9386ae854ee\"},\"native39_inventory\":{\"git_blob\":\"fced16a7efb244c72ae91334ee8efb5ca14b6dd5\",\"bytes\":18444,\"sha256\":\"7560d52a5c706a3fc6c954926915e0d5e30b0b4cbdb1c303eb3d87612b1c0a51\"},\"native39_original_result\":{\"git_blob\":\"d85ef6859996bf94804b56c9f62213580167f121\",\"bytes\":1109,\"sha256\":\"f813d271cba6149537d57c052be60a87b6a28bd54a2428161df04cf3b8b355c9\"},\"native39_original_run_record\":{\"git_blob\":\"16f5bb076e9ac8276bad5ef1c93fc7bc27d40f76\",\"bytes\":12558,\"sha256\":\"921537d04777616bc7af181c1ee5ae73568ee396e5d4103d28f3c220b0e49e07\"},\"native39_original_jobs_record\":{\"git_blob\":\"a3242187d92e7e9c63082cc2e87f129576417e1f\",\"bytes\":1081,\"sha256\":\"ebbf89330f84ef0fc28e8a45cecf28009891b0e13add6a0d1616b898eb755507\"},\"native39_original_activation\":{\"git_blob\":\"1907bf18f6eb847d3addbb17e2f6c15d58638bd6\",\"bytes\":1247,\"sha256\":\"d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535\"},\"native39_saved_activation\":{\"git_blob\":\"c0918a695a39adfaaafa9b42f3fd81d9fe812ee2\",\"bytes\":1247,\"sha256\":\"72e3384508601e0def8254d539057cea305fbda96764b173b2ab4eccadac9743\"},\"native39_original_batch\":{\"git_blob\":\"c134e419cf8b370f7cce396026cf3ff79d1b4c8b\",\"bytes\":23641,\"sha256\":\"b7622c3b0fadafc704f8254f20e4ac6456ffa1dd2de2613fa16d9defb2b14847\"},\"native39_member_readback\":{\"git_blob\":\"a5f4b3b40ecf8b0635e22d54f3264ce3543620d0\",\"bytes\":21077,\"sha256\":\"0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11\"},\"native39_raw_evidence_checkpoint_readback\":{\"git_blob\":\"52e3edd8b0428524618742ce85817102a5f6e770\",\"bytes\":27465,\"sha256\":\"8b36455ec2f852383acdaf2b27b24c17d14273c99db00f66422a6c91cb572b1f\"},\"native39_companion_checkpoint_readback\":{\"git_blob\":\"b4680846b98f1a0c7260237fdbeace86136a8ee5\",\"bytes\":39384,\"sha256\":\"61fe44aa38b895a73f9d1f2e24ba897220196ca64f528cb5c86830212eae5c92\"},\"native39_original_log_entry\":{\"git_blob\":\"40e1d5d53104eb6f9dd1f2c88adff57854677baa\",\"bytes\":296,\"sha256\":\"3f99f1c0f486bc3b76e892b964d0f928fcaddb6c8cb76f7bf3ece01c5726f1cd\"},\"native39_original_job_log\":{\"git_blob\":\"acb0ce78516de25c3744f304b9f3946f4b6fc058\",\"bytes\":26949,\"sha256\":\"020dd3eb9677d964b246dcd1abd3ca556c3b4143a786050bfa37c0c87dcec992\"},\"native39_publisher_entry\":{\"git_blob\":\"a4e08d2d919bd7d794332299bf36de8de47d540d\",\"bytes\":1573,\"sha256\":\"d5889cb6f4f308443cda84e162aac7dbb2384cfd9b3be178f025c1a352f279ab\"},\"native39_publication_receipt\":{\"git_blob\":\"6246b8d472fc9f4707ec24061a4a1aa5f111fac5\",\"bytes\":1098,\"sha256\":\"2586e2b45c94a8b6de27048f56602c97a5dc9e05952a3eb7520f008638529be4\"},\"native39_publisher_result\":{\"git_blob\":\"838fa33767d18dd9562d894101f8bbf7601b5710\",\"bytes\":349,\"sha256\":\"d0294d27c2963ead727e666c349bb55599bfe9cb8f1f18437c0c293ebaa91123\"},\"native39_adopter_input_map\":{\"git_blob\":\"99682579cf3fb5a3741993d14e8fce1b9363ecc3\",\"bytes\":24315,\"sha256\":\"891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f\"},\"native39_adopter_peer\":{\"git_blob\":\"6d912de0c3bcd7106ea42988da5572f13c6bb104\",\"bytes\":3665,\"sha256\":\"07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41\"},\"native39_adopter_entry\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"native39_adopter_actual_receipt\":{\"git_blob\":\"048989df316e58a1756ade2fd81563e79a0920db\",\"bytes\":2568,\"sha256\":\"06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76\"},\"native39_adopter_result\":{\"git_blob\":\"096278af827dc2cface6971f1a218404ddf6199b\",\"bytes\":2788723,\"sha256\":\"9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7\"},\"native39_root_postcheck\":{\"git_blob\":\"08e643da1e9bc377827f431467da48ddf7ca5812\",\"bytes\":2014,\"sha256\":\"624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442\"},\"native39_observer\":{\"git_blob\":\"da5406d8d01667516999b6206360305a39d0705d\",\"bytes\":30536,\"sha256\":\"433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e\"},\"native39_adopter\":{\"git_blob\":\"1895784ad6bfb8515c5b91b0442c2087c771a0d8\",\"bytes\":561396,\"sha256\":\"ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e\"},\"native39_adopter_bindings\":{\"git_blob\":\"d59fe39ca0d948980ee66b32ef8cb084ef13438e\",\"bytes\":112826,\"sha256\":\"6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18\"},\"native39_adopter_interface\":{\"git_blob\":\"01cae16e54c37a25b453df052b1c43e9b73ef7b9\",\"bytes\":10042,\"sha256\":\"244051c6ffd9e39e0cf4c6e22a2a20f4058e05c73cf64153fb4f1c26d598ec81\"},\"native39_original_publisher\":{\"git_blob\":\"fc22743f1fd773ec684749f8615f36a8f3855f60\",\"bytes\":5163,\"sha256\":\"12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9\"},\"native39_initial_stage_readback\":{\"git_blob\":\"9cbbfadd7d7524210b7f7158679d05c9f98e14fc\",\"bytes\":15007,\"sha256\":\"08b68e35439e8427af429a6a984ac52fa5762515712718127d6f04c23dcff118\"},\"native39_raw_evidence_checkpoint\":\"bc9f769940675fea88691903ad510fb8ad4da4dd\",\"native39_companion_checkpoint\":\"61d08dbeb69b49112e5dc6c8b862389da0fb39f4\",\"native39_adoption_checkpoint\":\"fb3cb6773aceedc891e05fce494fe2872992a7fb\",\"native39_adoption_checkpoint_readback\":{\"git_blob\":\"65bd284f60a8f35ffd491596416d0092f8a50313\",\"bytes\":4495,\"sha256\":\"87a6d2805bbbf5e7e8b464a8e6d1c101933a9bc875d9db07382088adf71972c0\"}}")
    require(all(m["baseline"].get(k) == v for k,v in authority_pins40.items()), "Exact actual208 authority baseline pins")
    providers40 = json.loads(get_blob(m["baseline"]["actual208"]))
    n40_current1152 = json.loads(get_blob(m["baseline"]["current1152"]))
    n40_adoption39 = json.loads(get_blob(m["baseline"]["native39_adoption"]))
    n40_ratification39 = json.loads(get_blob(m["baseline"]["native39_ratification"]))
    n40_prior_providers203 = json.loads(get_blob(m["baseline"]["actual203"]))
    n40_prior_current1146 = json.loads(get_blob(m["baseline"]["current1146"]))
    n40_prior_adoption38 = json.loads(get_blob(m["baseline"]["native38_adoption"]))
    n40_prior_ratification38 = json.loads(get_blob(m["baseline"]["native38_ratification"]))
    n40_prior_providers205 = json.loads(get_blob(m["baseline"]["actual205"]))
    n40_prior_held_adoption = json.loads(get_blob(m["baseline"]["held_native38_type1_adoption"]))
    n40_prior_held_ratification = json.loads(get_blob(m["baseline"]["held_native38_type1_ratification"]))
    n40_prior_manifest39 = json.loads(get_blob(m["baseline"]["native39_original_manifest"]))
    n40_prior_controller39 = get_blob(m["baseline"]["native39_original_controller"]).decode("utf-8")
    n40_observation = json.loads(get_blob(m["baseline"]["native39_observation"]))
    n40_observer_plan = json.loads(get_blob(m["baseline"]["native39_observer_plan"]))
    n40_observer_input = json.loads(get_blob(m["baseline"]["native39_observer_input"]))
    n40_observer_peer = json.loads(get_blob(m["baseline"]["native39_observer_peer"]))
    n40_observer_entry = json.loads(get_blob(m["baseline"]["native39_observer_entry"]))
    n40_observer_receipt = json.loads(get_blob(m["baseline"]["native39_observer_actual_receipt"]))
    n40_custody = json.loads(get_blob(m["baseline"]["native39_custody"]))
    n40_inventory = json.loads(get_blob(m["baseline"]["native39_inventory"]))
    n40_original_result = json.loads(get_blob(m["baseline"]["native39_original_result"]))
    n40_run = json.loads(get_blob(m["baseline"]["native39_original_run_record"]))
    n40_jobs = json.loads(get_blob(m["baseline"]["native39_original_jobs_record"]))
    n40_activation = json.loads(get_blob(m["baseline"]["native39_original_activation"]))
    n40_activation_saved = json.loads(get_blob(m["baseline"]["native39_saved_activation"]))
    n40_original_batch = json.loads(get_blob(m["baseline"]["native39_original_batch"]))
    n40_member_readback = json.loads(get_blob(m["baseline"]["native39_member_readback"]))
    n40_physical_readback = json.loads(get_blob(m["baseline"]["native39_raw_evidence_checkpoint_readback"]))
    n40_companion_readback = json.loads(get_blob(m["baseline"]["native39_companion_checkpoint_readback"]))
    n40_original_log_entry = json.loads(get_blob(m["baseline"]["native39_original_log_entry"]))
    n40_original_log_text = get_blob(m["baseline"]["native39_original_job_log"]).decode("utf-8")
    n40_publication_entry = json.loads(get_blob(m["baseline"]["native39_publisher_entry"]))
    n40_publication_receipt = json.loads(get_blob(m["baseline"]["native39_publication_receipt"]))
    n40_publication_result = json.loads(get_blob(m["baseline"]["native39_publisher_result"]))
    n40_adopter_input_map = json.loads(get_blob(m["baseline"]["native39_adopter_input_map"]))
    n40_adopter_peer = json.loads(get_blob(m["baseline"]["native39_adopter_peer"]))
    n40_adopter_entry = json.loads(get_blob(m["baseline"]["native39_adopter_entry"]))
    n40_adopter_receipt = json.loads(get_blob(m["baseline"]["native39_adopter_actual_receipt"]))
    n40_adopter_result = json.loads(get_blob(m["baseline"]["native39_adopter_result"]))
    n40_postcheck = json.loads(get_blob(m["baseline"]["native39_root_postcheck"]))
    require(prior_manifest39 == n40_prior_manifest39, "Caller preloads whole original Native39 manifest")
    require(n40_prior_manifest39["schema"] == json.loads("\"P196_FINITE196_NATIVE39_MANIFEST_V1\""), "prior_manifest39.schema")
    require(n40_prior_manifest39["counts"] == json.loads("{\"copied_providers\":203,\"copied_object_bytes\":113548136,\"new_sources\":6,\"source_bytes\":67060,\"drivers\":6,\"driver_bytes\":9904,\"public_types\":11,\"ordered_audits\":11}"), "prior_manifest39.counts")
    require(n40_prior_manifest39["baseline"]["actual203"] == m["baseline"]["actual203"], "Original203 baseline actual203")
    require(n40_prior_manifest39["baseline"]["current1146"] == m["baseline"]["current1146"], "Original203 baseline current1146")
    require(n40_prior_manifest39["baseline"]["native38_adoption"] == m["baseline"]["native38_adoption"], "Original203 baseline native38_adoption")
    require(n40_prior_manifest39["baseline"]["native38_ratification"] == m["baseline"]["native38_ratification"], "Original203 baseline native38_ratification")
    require(m["runtime"] == n40_prior_manifest39["runtime"], "Official native311 runtime remains literal")
    require(n40_adoption39["schema"] == json.loads("\"P196_FINITE196_NATIVE39_ROOT_ADOPTION_V1\""), "adoption39.schema")
    require(n40_adoption39["status"] == json.loads("\"VERIFIED_COMPLETE_NATIVE39_PARTITION\""), "adoption39.status")
    require(n40_adoption39["origin"] == json.loads("{\"run_id\":53275728977,\"job_id\":164986580658,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"stage\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"attempt\":1,\"run_number\":1}"), "adoption39.origin")
    require(n40_adoption39["complete_batch"] == json.loads("true"), "adoption39.complete_batch")
    require(n40_adoption39["complete_partition"] == json.loads("true"), "adoption39.complete_partition")
    require(n40_adoption39["prior_provider_scopes_unchanged"] == json.loads("true"), "adoption39.prior_provider_scopes_unchanged")
    require(n40_adoption39["first205_complete_rows_literal"] == json.loads("true"), "adoption39.first205_complete_rows_literal")
    require(n40_adoption39["comparisons"] == json.loads("916"), "adoption39.comparisons")
    require(n40_adoption39["findings"] == json.loads("[]"), "adoption39.findings")
    require(n40_adoption39["original_provider_count"] == json.loads("203"), "adoption39.original_provider_count")
    require(n40_adoption39["admission_base_provider_count"] == json.loads("205"), "adoption39.admission_base_provider_count")
    require(n40_adoption39["provider_count_after_admission"] == json.loads("208"), "adoption39.provider_count_after_admission")
    require(n40_adoption39["new_original_object_bytes"] == json.loads("3289096"), "adoption39.new_original_object_bytes")
    require(n40_adoption39["provider_recompilations"] == json.loads("0"), "adoption39.provider_recompilations")
    require(n40_adoption39["original_failed_held_driver_credit"] == json.loads("0"), "adoption39.original_failed_held_driver_credit")
    require(n40_adoption39["held_source_consumption_delta"] == json.loads("0"), "adoption39.held_source_consumption_delta")
    require(n40_adoption39["prior_actual203"] == m["baseline"]["actual203"], "adoption39 exact pin prior_actual203")
    require(n40_adoption39["prior_current1146"] == m["baseline"]["current1146"], "adoption39 exact pin prior_current1146")
    require(n40_adoption39["prior_native38_adoption"] == m["baseline"]["native38_adoption"], "adoption39 exact pin prior_native38_adoption")
    require(n40_adoption39["prior_native38_ratification"] == m["baseline"]["native38_ratification"], "adoption39 exact pin prior_native38_ratification")
    require(n40_adoption39["prior_actual205"] == m["baseline"]["actual205"], "adoption39 exact pin prior_actual205")
    require(n40_adoption39["prior_held_type_adoption"] == m["baseline"]["held_native38_type1_adoption"], "adoption39 exact pin prior_held_type_adoption")
    require(n40_adoption39["prior_held_type_ratification"] == m["baseline"]["held_native38_type1_ratification"], "adoption39 exact pin prior_held_type_ratification")
    require(n40_adoption39["inventory"] == m["baseline"]["native39_inventory"], "adoption39 exact pin inventory")
    require(n40_adoption39["custody"] == m["baseline"]["native39_custody"], "adoption39 exact pin custody")
    require(n40_adoption39["observer_plan"] == m["baseline"]["native39_observer_plan"], "adoption39 exact pin observer_plan")
    require(n40_adoption39["observer_input"] == m["baseline"]["native39_observer_input"], "adoption39 exact pin observer_input")
    require(n40_adoption39["observer_result"] == m["baseline"]["native39_observation"], "adoption39 exact pin observer_result")
    require(n40_adoption39["observer_peer"] == m["baseline"]["native39_observer_peer"], "adoption39 exact pin observer_peer")
    require(n40_adoption39["actual_observer_entry"] == m["baseline"]["native39_observer_entry"], "adoption39 exact pin actual_observer_entry")
    require(n40_adoption39["actual_observer_receipt"] == m["baseline"]["native39_observer_actual_receipt"], "adoption39 exact pin actual_observer_receipt")
    require(n40_adoption39["observer"] == m["baseline"]["native39_observer"], "Observer source and result remain separate")
    require(n40_adoption39["original_execution_authority"] == json.loads("{\"providers\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"},\"current\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"adoption\":{\"git_blob\":\"40beae33185cf5555ee5dd74b31c00fd40a6952f\",\"bytes\":205090,\"sha256\":\"f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045\"},\"ratification\":{\"git_blob\":\"fc1a66577164b5c8c53653af342ec54fffa8b0a5\",\"bytes\":44537,\"sha256\":\"2c21a79bda4236b339b7b13c03066bb4fcbffd0a59007966657d8b5bfbe4b6b4\"},\"provider_count\":203,\"total_object_bytes\":113548136,\"manifest\":{\"git_blob\":\"83c9073f215236cd82bf77551be30ace8cae495d\",\"bytes\":205934,\"sha256\":\"2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22\"}}"), "Original203 execution authority is unchanged by205")
    require(n40_adoption39["concurrent_held_qualification_union"] == json.loads("{\"providers\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"adoption\":{\"git_blob\":\"37c3df9a24fc0458a585657f88404e9e1859115b\",\"bytes\":166837,\"sha256\":\"3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe\"},\"ratification\":{\"git_blob\":\"321e5ec02bb23b2536c6dfbe8f1d014714c1d727\",\"bytes\":2337,\"sha256\":\"9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b\"},\"provider_count\":205,\"total_object_bytes\":116076432,\"complete_first203_rows_literal\":true,\"exact_two_observed_held_rows_literal\":true,\"current1146_pin_unchanged\":true,\"source_consumption_delta\":0,\"held_source_or_prior_provider_recompilations\":0,\"disjoint_from_all_six_native39_source_identities\":true}"), "Separate205 held union retains exact provenance")
    retained_history_keys40 = json.loads("[\"prior_native32_observer_history\",\"prior_native33_zero_entry_history\",\"prior_native34_observer_execution\",\"prior_native34_ratification\",\"prior_native34_closed_routes\",\"prior_native34_data_adopter_history\",\"prior_native34_publication_history\",\"prior_native35_zero_entry_history\",\"prior_native36_zero_entry_history\",\"prior_native37_observer_execution\",\"prior_native37_ratification\",\"prior_native37_closed_routes\",\"prior_native37_data_adopter_history\",\"prior_native37_publication_history\",\"prior_native37_complete_validation_preflight\",\"prior_native32_observer_execution\",\"prior_native32_ratification\",\"prior_native32_data_adopter_history\",\"prior_native32_publication_history\",\"prior_native31_observer_execution\",\"prior_native31_ratification\",\"prior_native31_data_adopter_history\",\"prior_native31_publication_history\",\"prior_native30_observer_execution\",\"prior_native30_ratification\",\"prior_native30_data_adopter_history\",\"prior_native30_publication_history\",\"prior_native29_observer_execution\",\"prior_native29_ratification\",\"prior_native29_data_adopter_history\",\"prior_native29_publication_history\",\"prior_native28_observer_execution\",\"prior_native28_ratification\",\"prior_native28_data_adopter_history\",\"prior_native28_publication_history\",\"prior_native27_observer_execution\",\"prior_native27_ratification\",\"prior_native27_data_adopter_history\",\"prior_native27_publication_history\",\"prior_native26_observer_execution\",\"prior_native26_ratification\",\"prior_native26_data_adopter_history\",\"prior_native26_publication_history\",\"prior_native24_observer_execution\",\"prior_native24_ratification\",\"prior_native24_data_adopter_history\",\"prior_native24_publication_history\",\"prior_native25_zero_entry_history\",\"prior_native23_observer_execution\",\"prior_native23_ratification\",\"prior_native23_publication_history\",\"prior_native22_observer_execution\",\"prior_native22_ratification\",\"prior_native21_observer_execution\",\"prior_native21_ratification\",\"prior_native20_observer_execution\",\"prior_native20_ratification\",\"prior_native19_observer_execution\",\"prior_native19_ratification\",\"prior_native18_observer_execution\",\"prior_native18_ratification\",\"prior_native17_observer_execution\",\"prior_native17_ratification\",\"prior_native16_observer_execution\",\"prior_native16_observer_error_history\",\"prior_native16_ratification\",\"prior_native12_adoption\",\"prior_held_base_safety_adoption\",\"prior_provider_scopes_unchanged\"]")
    require(all(n40_adoption39[k] == n40_prior_adoption38[k] for k in retained_history_keys40), "All shared earlier historical fields are literal")
    require(n40_adoption39["source_dispositions"] == n40_observation["source_dispositions"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarAliasLanguage\",\"source\":{\"git_blob\":\"f5475936c1a91b7ed22612a3f5c728dd27379cac\",\"bytes\":18827,\"sha256\":\"9fc06edfdd8a5274730194611dbfafa0adec159d4e6b86df9826cc797602bb8f\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":2,\"module\":\"P196.OriginalMotifScalarAliasPrefix\",\"source\":{\"git_blob\":\"0dc9de78cabaa1d044b4b17d20ffb601058761ac\",\"bytes\":13937,\"sha256\":\"8ef7c5799163f547dc7a438cbb35fb8fd5c768b657fe3333c7d2fcf8b2f9a510\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":3,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarAliasTerminalExit\",\"source\":{\"git_blob\":\"c3f3610e1285a93c44b0d327641fd67f1f64b13c\",\"bytes\":4314,\"sha256\":\"9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":5,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false}]"), "All six dispositions match observed original identities")
    require(n40_adoption39["consumed"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarAliasLanguage\",\"source\":{\"git_blob\":\"f5475936c1a91b7ed22612a3f5c728dd27379cac\",\"bytes\":18827,\"sha256\":\"9fc06edfdd8a5274730194611dbfafa0adec159d4e6b86df9826cc797602bb8f\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":2,\"module\":\"P196.OriginalMotifScalarAliasPrefix\",\"source\":{\"git_blob\":\"0dc9de78cabaa1d044b4b17d20ffb601058761ac\",\"bytes\":13937,\"sha256\":\"8ef7c5799163f547dc7a438cbb35fb8fd5c768b657fe3333c7d2fcf8b2f9a510\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":3,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarAliasTerminalExit\",\"source\":{\"git_blob\":\"c3f3610e1285a93c44b0d327641fd67f1f64b13c\",\"bytes\":4314,\"sha256\":\"9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":5,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false}]"), "All six original source identities consumed")
    require(n40_adoption39["rejected_sources"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":3,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":5,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false}]"), "Exact three source rejections rejected_sources")
    require(n40_adoption39["source_rejected_only"] == json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":3,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":5,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false}]"), "Exact three source rejections source_rejected_only")
    require(n40_adoption39["uninvoked"] == json.loads("[]"), "No inferred credit from uninvoked")
    require(n40_adoption39["unresolved_sources"] == json.loads("[]"), "No inferred credit from unresolved_sources")
    require(n40_adoption39["no_source_entry"] == json.loads("[]"), "No inferred credit from no_source_entry")
    require(n40_adoption39["held_source_objects"] == json.loads("[]"), "No inferred credit from held_source_objects")
    require(n40_adoption39["held_source_recompilation_authorized"] == json.loads("false"), "No held source replay")
    require([r["index"] for r in n40_adoption39["source_and_type_admissions"]] == [1,2,4], "Only Language Prefix Terminal admitted")
    require(n40_adoption39["source_dispositions"][0]["source"] == n40_prior_manifest39["build_order"][0]["source"], "Disposition source 0")
    require(n40_adoption39["source_dispositions"][0]["module"] == n40_prior_manifest39["build_order"][0]["module"], "Disposition module 0")
    require(n40_adoption39["source_dispositions"][0]["index"] == json.loads("0"), "Disposition order 0")
    require(n40_adoption39["source_dispositions"][0]["consumed"] == json.loads("true"), "Consumption 0")
    require(n40_adoption39["source_dispositions"][1]["source"] == n40_prior_manifest39["build_order"][1]["source"], "Disposition source 1")
    require(n40_adoption39["source_dispositions"][1]["module"] == n40_prior_manifest39["build_order"][1]["module"], "Disposition module 1")
    require(n40_adoption39["source_dispositions"][1]["index"] == json.loads("1"), "Disposition order 1")
    require(n40_adoption39["source_dispositions"][1]["consumed"] == json.loads("true"), "Consumption 1")
    require(n40_adoption39["source_dispositions"][2]["source"] == n40_prior_manifest39["build_order"][2]["source"], "Disposition source 2")
    require(n40_adoption39["source_dispositions"][2]["module"] == n40_prior_manifest39["build_order"][2]["module"], "Disposition module 2")
    require(n40_adoption39["source_dispositions"][2]["index"] == json.loads("2"), "Disposition order 2")
    require(n40_adoption39["source_dispositions"][2]["consumed"] == json.loads("true"), "Consumption 2")
    require(n40_adoption39["source_dispositions"][3]["source"] == n40_prior_manifest39["build_order"][3]["source"], "Disposition source 3")
    require(n40_adoption39["source_dispositions"][3]["module"] == n40_prior_manifest39["build_order"][3]["module"], "Disposition module 3")
    require(n40_adoption39["source_dispositions"][3]["index"] == json.loads("3"), "Disposition order 3")
    require(n40_adoption39["source_dispositions"][3]["consumed"] == json.loads("true"), "Consumption 3")
    require(n40_adoption39["source_dispositions"][4]["source"] == n40_prior_manifest39["build_order"][4]["source"], "Disposition source 4")
    require(n40_adoption39["source_dispositions"][4]["module"] == n40_prior_manifest39["build_order"][4]["module"], "Disposition module 4")
    require(n40_adoption39["source_dispositions"][4]["index"] == json.loads("4"), "Disposition order 4")
    require(n40_adoption39["source_dispositions"][4]["consumed"] == json.loads("true"), "Consumption 4")
    require(n40_adoption39["source_dispositions"][5]["source"] == n40_prior_manifest39["build_order"][5]["source"], "Disposition source 5")
    require(n40_adoption39["source_dispositions"][5]["module"] == n40_prior_manifest39["build_order"][5]["module"], "Disposition module 5")
    require(n40_adoption39["source_dispositions"][5]["index"] == json.loads("5"), "Disposition order 5")
    require(n40_adoption39["source_dispositions"][5]["consumed"] == json.loads("true"), "Consumption 5")
    require(n40_adoption39["source_and_type_admissions"][0]["index"] == n40_observation["admitted_candidates"][0]["index"], "Admission/observation 1 index")
    require(n40_adoption39["source_and_type_admissions"][0]["module"] == n40_observation["admitted_candidates"][0]["module"], "Admission/observation 1 module")
    require(n40_adoption39["source_and_type_admissions"][0]["source"] == n40_observation["admitted_candidates"][0]["source"], "Admission/observation 1 source")
    require(n40_adoption39["source_and_type_admissions"][0]["driver"] == n40_observation["admitted_candidates"][0]["driver"], "Admission/observation 1 driver")
    require(n40_adoption39["source_and_type_admissions"][0]["object"] == n40_observation["admitted_candidates"][0]["object"], "Admission/observation 1 object")
    require(n40_adoption39["source_and_type_admissions"][0]["object_member"] == n40_observation["admitted_candidates"][0]["object_member"], "Admission/observation 1 object_member")
    require(n40_adoption39["source_and_type_admissions"][0]["type_object_member"] == n40_observation["admitted_candidates"][0]["type_object_member"], "Admission/observation 1 type_object_member")
    require(n40_adoption39["source_and_type_admissions"][0]["printed_axioms"] == n40_observation["admitted_candidates"][0]["printed_axioms"], "Admission/observation 1 printed_axioms")
    require(n40_adoption39["source_and_type_admissions"][0]["module"] == n40_prior_manifest39["build_order"][1]["module"], "Admission module 1")
    require(n40_adoption39["source_and_type_admissions"][0]["source"] == n40_prior_manifest39["build_order"][1]["source"], "Admission source 1")
    require(n40_adoption39["source_and_type_admissions"][0]["driver"] == n40_prior_manifest39["build_order"][1]["public_type_audit"]["source"], "Admission full imported driver 1")
    require(n40_adoption39["source_and_type_admissions"][0]["source_API"] == n40_prior_manifest39["build_order"][1]["api"], "Admission original API 1")
    require(n40_adoption39["source_and_type_admissions"][0]["source_peer"] == n40_prior_manifest39["build_order"][1]["peer"], "Admission original peer 1")
    require(n40_adoption39["source_and_type_admissions"][0]["imports"] == n40_prior_manifest39["build_order"][1]["imports"], "Admission complete import scope 1")
    require(n40_adoption39["source_and_type_admissions"][0]["public_types"] == n40_observation["admitted_candidates"][0]["public_type_count"] == n40_prior_manifest39["build_order"][1]["public_type_audit"]["public_type_count"], "Admission full public count 1")
    require(n40_adoption39["source_and_type_admissions"][0]["ordered_source_audits"] == n40_adoption39["source_and_type_admissions"][0]["ordered_type_audits"] == n40_observation["admitted_candidates"][0]["ordered_audits"] == n40_prior_manifest39["build_order"][1]["audits"] == n40_prior_manifest39["build_order"][1]["public_type_audit"]["audits"], "Exact source/type audit order 1")
    require(n40_adoption39["source_and_type_admissions"][0]["status"] == json.loads("\"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS\""), "Source and full types passed 1")
    require(n40_adoption39["source_and_type_admissions"][0]["original_run"] == n40_adoption39["origin"], "Admission actual run 1")
    require([x["declaration"] for x in n40_adoption39["source_and_type_admissions"][0]["printed_axioms"]] == n40_adoption39["source_and_type_admissions"][0]["ordered_source_audits"] and all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in n40_adoption39["source_and_type_admissions"][0]["printed_axioms"]), "Standard axioms with exact declaration order 1")
    require(n40_adoption39["source_and_type_admissions"][0]["object"] == n40_adoption39["source_and_type_admissions"][0]["object_member"]["pin"] == n40_inventory["files"][15]["pin"], "Actual whole source object 1")
    require(n40_adoption39["source_and_type_admissions"][0]["type_object_member"]["pin"] == n40_inventory["files"][25]["pin"], "Actual whole type object 1")
    require(n40_adoption39["source_and_type_admissions"][1]["index"] == n40_observation["admitted_candidates"][1]["index"], "Admission/observation 2 index")
    require(n40_adoption39["source_and_type_admissions"][1]["module"] == n40_observation["admitted_candidates"][1]["module"], "Admission/observation 2 module")
    require(n40_adoption39["source_and_type_admissions"][1]["source"] == n40_observation["admitted_candidates"][1]["source"], "Admission/observation 2 source")
    require(n40_adoption39["source_and_type_admissions"][1]["driver"] == n40_observation["admitted_candidates"][1]["driver"], "Admission/observation 2 driver")
    require(n40_adoption39["source_and_type_admissions"][1]["object"] == n40_observation["admitted_candidates"][1]["object"], "Admission/observation 2 object")
    require(n40_adoption39["source_and_type_admissions"][1]["object_member"] == n40_observation["admitted_candidates"][1]["object_member"], "Admission/observation 2 object_member")
    require(n40_adoption39["source_and_type_admissions"][1]["type_object_member"] == n40_observation["admitted_candidates"][1]["type_object_member"], "Admission/observation 2 type_object_member")
    require(n40_adoption39["source_and_type_admissions"][1]["printed_axioms"] == n40_observation["admitted_candidates"][1]["printed_axioms"], "Admission/observation 2 printed_axioms")
    require(n40_adoption39["source_and_type_admissions"][1]["module"] == n40_prior_manifest39["build_order"][2]["module"], "Admission module 2")
    require(n40_adoption39["source_and_type_admissions"][1]["source"] == n40_prior_manifest39["build_order"][2]["source"], "Admission source 2")
    require(n40_adoption39["source_and_type_admissions"][1]["driver"] == n40_prior_manifest39["build_order"][2]["public_type_audit"]["source"], "Admission full imported driver 2")
    require(n40_adoption39["source_and_type_admissions"][1]["source_API"] == n40_prior_manifest39["build_order"][2]["api"], "Admission original API 2")
    require(n40_adoption39["source_and_type_admissions"][1]["source_peer"] == n40_prior_manifest39["build_order"][2]["peer"], "Admission original peer 2")
    require(n40_adoption39["source_and_type_admissions"][1]["imports"] == n40_prior_manifest39["build_order"][2]["imports"], "Admission complete import scope 2")
    require(n40_adoption39["source_and_type_admissions"][1]["public_types"] == n40_observation["admitted_candidates"][1]["public_type_count"] == n40_prior_manifest39["build_order"][2]["public_type_audit"]["public_type_count"], "Admission full public count 2")
    require(n40_adoption39["source_and_type_admissions"][1]["ordered_source_audits"] == n40_adoption39["source_and_type_admissions"][1]["ordered_type_audits"] == n40_observation["admitted_candidates"][1]["ordered_audits"] == n40_prior_manifest39["build_order"][2]["audits"] == n40_prior_manifest39["build_order"][2]["public_type_audit"]["audits"], "Exact source/type audit order 2")
    require(n40_adoption39["source_and_type_admissions"][1]["status"] == json.loads("\"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS\""), "Source and full types passed 2")
    require(n40_adoption39["source_and_type_admissions"][1]["original_run"] == n40_adoption39["origin"], "Admission actual run 2")
    require([x["declaration"] for x in n40_adoption39["source_and_type_admissions"][1]["printed_axioms"]] == n40_adoption39["source_and_type_admissions"][1]["ordered_source_audits"] and all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in n40_adoption39["source_and_type_admissions"][1]["printed_axioms"]), "Standard axioms with exact declaration order 2")
    require(n40_adoption39["source_and_type_admissions"][1]["object"] == n40_adoption39["source_and_type_admissions"][1]["object_member"]["pin"] == n40_inventory["files"][29]["pin"], "Actual whole source object 2")
    require(n40_adoption39["source_and_type_admissions"][1]["type_object_member"]["pin"] == n40_inventory["files"][39]["pin"], "Actual whole type object 2")
    require(n40_adoption39["source_and_type_admissions"][2]["index"] == n40_observation["admitted_candidates"][2]["index"], "Admission/observation 4 index")
    require(n40_adoption39["source_and_type_admissions"][2]["module"] == n40_observation["admitted_candidates"][2]["module"], "Admission/observation 4 module")
    require(n40_adoption39["source_and_type_admissions"][2]["source"] == n40_observation["admitted_candidates"][2]["source"], "Admission/observation 4 source")
    require(n40_adoption39["source_and_type_admissions"][2]["driver"] == n40_observation["admitted_candidates"][2]["driver"], "Admission/observation 4 driver")
    require(n40_adoption39["source_and_type_admissions"][2]["object"] == n40_observation["admitted_candidates"][2]["object"], "Admission/observation 4 object")
    require(n40_adoption39["source_and_type_admissions"][2]["object_member"] == n40_observation["admitted_candidates"][2]["object_member"], "Admission/observation 4 object_member")
    require(n40_adoption39["source_and_type_admissions"][2]["type_object_member"] == n40_observation["admitted_candidates"][2]["type_object_member"], "Admission/observation 4 type_object_member")
    require(n40_adoption39["source_and_type_admissions"][2]["printed_axioms"] == n40_observation["admitted_candidates"][2]["printed_axioms"], "Admission/observation 4 printed_axioms")
    require(n40_adoption39["source_and_type_admissions"][2]["module"] == n40_prior_manifest39["build_order"][4]["module"], "Admission module 4")
    require(n40_adoption39["source_and_type_admissions"][2]["source"] == n40_prior_manifest39["build_order"][4]["source"], "Admission source 4")
    require(n40_adoption39["source_and_type_admissions"][2]["driver"] == n40_prior_manifest39["build_order"][4]["public_type_audit"]["source"], "Admission full imported driver 4")
    require(n40_adoption39["source_and_type_admissions"][2]["source_API"] == n40_prior_manifest39["build_order"][4]["api"], "Admission original API 4")
    require(n40_adoption39["source_and_type_admissions"][2]["source_peer"] == n40_prior_manifest39["build_order"][4]["peer"], "Admission original peer 4")
    require(n40_adoption39["source_and_type_admissions"][2]["imports"] == n40_prior_manifest39["build_order"][4]["imports"], "Admission complete import scope 4")
    require(n40_adoption39["source_and_type_admissions"][2]["public_types"] == n40_observation["admitted_candidates"][2]["public_type_count"] == n40_prior_manifest39["build_order"][4]["public_type_audit"]["public_type_count"], "Admission full public count 4")
    require(n40_adoption39["source_and_type_admissions"][2]["ordered_source_audits"] == n40_adoption39["source_and_type_admissions"][2]["ordered_type_audits"] == n40_observation["admitted_candidates"][2]["ordered_audits"] == n40_prior_manifest39["build_order"][4]["audits"] == n40_prior_manifest39["build_order"][4]["public_type_audit"]["audits"], "Exact source/type audit order 4")
    require(n40_adoption39["source_and_type_admissions"][2]["status"] == json.loads("\"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS\""), "Source and full types passed 4")
    require(n40_adoption39["source_and_type_admissions"][2]["original_run"] == n40_adoption39["origin"], "Admission actual run 4")
    require([x["declaration"] for x in n40_adoption39["source_and_type_admissions"][2]["printed_axioms"]] == n40_adoption39["source_and_type_admissions"][2]["ordered_source_audits"] and all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in n40_adoption39["source_and_type_admissions"][2]["printed_axioms"]), "Standard axioms with exact declaration order 4")
    require(n40_adoption39["source_and_type_admissions"][2]["object"] == n40_adoption39["source_and_type_admissions"][2]["object_member"]["pin"] == n40_inventory["files"][50]["pin"], "Actual whole source object 4")
    require(n40_adoption39["source_and_type_admissions"][2]["type_object_member"]["pin"] == n40_inventory["files"][60]["pin"], "Actual whole type object 4")
    require(sum(r["public_types"] for r in n40_adoption39["source_and_type_admissions"]) == 5 and sum(len(r["ordered_source_audits"]) for r in n40_adoption39["source_and_type_admissions"]) == 5 and sum(r["object"]["bytes"] for r in n40_adoption39["source_and_type_admissions"]) == 3289096, "Three objects five complete types five audits")
    require(n40_prior_providers205["schema"] == json.loads("\"P196_ACTUAL205_QUALIFIED_PROVIDER_TABLE_V1\""), "prior_providers205.schema")
    require(n40_prior_providers205["status"] == json.loads("\"ACTUAL_COMPLETE_HELD_NATIVE38_TYPE1_PARTITION_ADOPTED\""), "prior_providers205.status")
    require(n40_prior_providers205["counts"] == json.loads("{\"prior_qualified\":203,\"new_held_source_and_corrected_type_admissions\":2,\"providers\":205,\"total_object_bytes\":116076432,\"newly_qualified_existing_object_bytes\":2528296,\"new_source_objects\":0,\"new_public_types\":2,\"new_ordered_audits\":2,\"new_source_consumptions\":0}"), "prior_providers205.counts")
    require(n40_prior_providers205["retained_actual203"] == m["baseline"]["actual203"], "prior_providers205 exact pin retained_actual203")
    require(n40_prior_providers205["adoption"] == m["baseline"]["held_native38_type1_adoption"], "prior_providers205 exact pin adoption")
    require(n40_prior_providers205["current1146"] == m["baseline"]["current1146"], "prior_providers205 exact pin current1146")
    require(n40_prior_providers205["providers"][:203] == n40_prior_providers203["providers"] and n40_prior_providers205["providers"][203:] == n40_prior_held_adoption["source_and_type_admissions"] and len(n40_prior_providers205["providers"]) == 205, "All203 rows and two separately corrected-type rows remain literal")
    require(n40_prior_held_adoption["source_recompilations"] == json.loads("0"), "prior_held_adoption.source_recompilations")
    require(n40_prior_held_adoption["provider_recompilations"] == json.loads("0"), "prior_held_adoption.provider_recompilations")
    require(n40_prior_held_adoption["imported_driver_reexecutions_by_builder"] == json.loads("0"), "prior_held_adoption.imported_driver_reexecutions_by_builder")
    require(n40_prior_held_adoption["original_endpoint_requests"] == json.loads("0"), "prior_held_adoption.original_endpoint_requests")
    require(n40_prior_held_adoption["original_failed_driver_credit"] == json.loads("0"), "prior_held_adoption.original_failed_driver_credit")
    require(n40_prior_held_adoption["current_source_consumption"] == json.loads("{\"before\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"after\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"count\":1146,\"delta\":0,\"raw_bytes_unchanged\":true}"), "prior_held_adoption.current_source_consumption")
    require(all(r["status"] == "ACTUAL_ORIGINAL_SOURCE_AND_SEPARATE_CORRECTED_TYPES_PASS" and r["source_consumption_delta"] == r["source_recompilations"] == r["provider_recompilations"] == r["old_failed_driver_credit"] == 0 and r["ordered_source_audits"] == r["ordered_type_audits"] for r in n40_prior_held_adoption["source_and_type_admissions"]), "Held original proof and corrected full-type provenance remain separate")
    require(n40_prior_held_ratification == json.loads("{\"schema\":\"P196_HELD_NATIVE38_TYPE1_ROOT_RATIFICATION_V1\",\"status\":\"ROOT_RATIFIED_ACTUAL205_CURRENT1146\",\"source\":{\"git_blob\":\"7f777539972c74570fa629d31f3dda73e02772ec\",\"bytes\":35279,\"sha256\":\"c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315\"},\"peer\":{\"git_blob\":\"c4e86498541b4d8793fc246cf26c581e505d28ff\",\"bytes\":3041,\"sha256\":\"fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87\"},\"adoption\":{\"git_blob\":\"37c3df9a24fc0458a585657f88404e9e1859115b\",\"bytes\":166837,\"sha256\":\"3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe\"},\"providers\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"current\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"entry\":{\"git_blob\":\"80ff31268e2ef613e0febb0f227fb531bfa7d0c8\",\"bytes\":1141,\"sha256\":\"b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c\"},\"result\":{\"git_blob\":\"5e0eb848b38544fd5e2799c90e97e59217acfc0f\",\"bytes\":1330762,\"sha256\":\"62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de\"},\"receipt\":{\"git_blob\":\"fb052d169b5765891a0f200b3810a2e3ee8c8b2c\",\"bytes\":1949,\"sha256\":\"01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e\"},\"postcheck\":{\"git_blob\":\"861d82abec98a2638b9899e699b6dd66bd32546a\",\"bytes\":2575,\"sha256\":\"efbd41415b5aacfd9dd12dcac5b4f14fee376bc34c5b3bd5c30b4814ae34528f\"},\"provider_count\":205,\"source_exclusion_count\":1146,\"total_object_bytes\":116076432,\"original196\":\"OPEN\",\"unrestricted_all_N_DFA\":\"OPEN\",\"qualification\":\"Two previously held original source objects now have separate complete corrected type proofs and original custody; original203 rows and current1146 raw bytes remain unchanged. Pending Native39 results are not yet adopted.\",\"execution\":{\"adopter\":1,\"observer_replay\":0,\"source_replay\":0,\"type_replay\":0,\"provider_recompile\":0,\"original_endpoint_requests\":0},\"findings\":[]}"), "Whole Root205 ratification")
    require(n40_prior_held_ratification["adoption"] == m["baseline"]["held_native38_type1_adoption"], "prior_held_ratification exact pin adoption")
    require(n40_prior_held_ratification["providers"] == m["baseline"]["actual205"], "prior_held_ratification exact pin providers")
    require(n40_prior_held_ratification["current"] == m["baseline"]["current1146"], "prior_held_ratification exact pin current")
    require(n40_prior_held_ratification["findings"] == json.loads("[]"), "Held ratification no findings")
    require(providers40["schema"] == json.loads("\"P196_ACTUAL208_QUALIFIED_PROVIDER_TABLE_V1\""), "providers208.schema")
    require(providers40["status"] == json.loads("\"ACTUAL_COMPLETE_FINITE196_NATIVE39_PARTITION_ADOPTED\""), "providers208.status")
    require(providers40["counts"] == json.loads("{\"prior_qualified\":205,\"original_runtime_qualified\":203,\"new_source_and_type_admissions\":3,\"providers\":208,\"total_object_bytes\":119365528,\"new_object_bytes\":3289096,\"new_public_types\":5,\"new_ordered_audits\":5,\"held_source_consumption_delta\":0,\"held_source_recompilations\":0}"), "providers208.counts")
    require(providers40["retained_actual205"] == m["baseline"]["actual205"], "providers208 exact pin retained_actual205")
    require(providers40["original_runtime_actual203"] == m["baseline"]["actual203"], "providers208 exact pin original_runtime_actual203")
    require(providers40["retained_held_type_adoption"] == m["baseline"]["held_native38_type1_adoption"], "providers208 exact pin retained_held_type_adoption")
    require(providers40["adoption"] == m["baseline"]["native39_adoption"], "providers208 exact pin adoption")
    require(providers40["current1152"] == m["baseline"]["current1152"], "providers208 exact pin current1152")
    require(providers40["providers"][:205] == n40_prior_providers205["providers"] and providers40["providers"][205:] == n40_adoption39["source_and_type_admissions"] and len(providers40["providers"]) == 208, "All205 complete rows plus exactly three actual new admissions")
    require(sum(r["object"]["bytes"] for r in providers40["providers"]) == 119365528 and len({r["module"] for r in providers40["providers"]}) == len({r["source"]["git_blob"] for r in providers40["providers"]}) == 208, "Exact208 unique providers and whole object bytes")
    require(providers40["binary_full_readback"] == json.loads("{\"prior205\":{\"prior203\":{\"prior198\":{\"prior195\":{\"prior192\":{\"prior189\":{\"prior185\":{\"prior180\":{\"prior173\":{\"prior171\":{\"prior168\":{\"prior164\":{\"prior163\":{\"prior162\":{\"prior159\":{\"prior156\":{\"prior155\":{\"prior153\":{\"prior145\":{\"prior143\":{\"prior140\":{\"prior138\":{\"prior135\":{\"prior130\":{\"prior129\":{\"prior127\":{\"prior124\":{\"prior121\":{\"prior118\":{\"prior116\":{\"prior109\":{\"prior106\":{\"prior98\":{\"prior94\":{\"prior91\":{\"prior87\":{\"git_blob\":\"9b11b994ca404d190e9549ba660691e1b64e468d\",\"bytes\":225818,\"sha256\":\"6e2c3ba4c4aa57745fe212ba2ff1cce4f79ec081a742ee3a0e25d11c1f5d6587\"},\"native1\":{\"git_blob\":\"8ddad9b92fd429c1c7d6c553c9f95e74dc8ed16d\",\"bytes\":21102,\"sha256\":\"c8064495d860761825db2e767b93eb59824c865ebd529a98837b15a206ad78b6\"}},\"native2\":{\"git_blob\":\"93693713ab975225faa6ff73a82eff1a15e11345\",\"bytes\":15833,\"sha256\":\"1574beec3499dea9f58ed1f46a0bf6a950378aa4516d31c3ee1fef6f8dee8dbc\"}},\"native3\":{\"git_blob\":\"65208f97b5c3b88232e8f8489084600b159abdc0\",\"bytes\":18093,\"sha256\":\"9cbafd53b20c6cae30758071d37b990b595159c0f202ab9eebb00aa14dc775c6\"}},\"motif\":{\"git_blob\":\"b1b6b465b4babf1a93d0c9585cb5211f19f4c8e2\",\"bytes\":4783,\"sha256\":\"fbab11bfbacf0824498096d6f2dbe8469b9f2134aa62022d4daf8aad5571b63f\"},\"modular\":{\"git_blob\":\"bc908aca1e3f911cb1b8958d25c504c607d32210\",\"bytes\":2140,\"sha256\":\"d4f9aaeaabe49e79bb5bd973bc8f40add028e905e4da87ce521992fee86a0e37\"}},\"native5\":{\"git_blob\":\"5f66ed0c10b56c79bc248d6f9ae8f2971c6691fe\",\"bytes\":26267,\"sha256\":\"062816f881792aff876ca1ae4c6bd17dbbb28c002f53bac136ef1972f011e75a\"}},\"native6\":{\"git_blob\":\"316285c91886ccdf60360853995e8e0f0cc80646\",\"bytes\":48598,\"sha256\":\"bb2ad1bd40bd716cf5e8635765388ae8ceb0bbbf4552c56fc3af55593bb11567\"}},\"native7\":{\"git_blob\":\"c7b126dd006850823e5335c9d177e998d91f5c15\",\"bytes\":25910,\"sha256\":\"b0873bbe14e6879eaae23ab0ffb549e0f487fe322fbd9171e0ec6bb9c67b8116\"}},\"native8\":{\"git_blob\":\"2b0cf1ca2d329cdb0a6ddad6af08028738443ec8\",\"bytes\":26203,\"sha256\":\"cccfb9e338fa448e2c64bf628cbb15eceefd2da42be53a6ebaa9b378562bde60\"}},\"native9\":{\"git_blob\":\"b02cda3fe3fbc629f461e67ddd63c7ba0eed7101\",\"bytes\":26211,\"sha256\":\"c24aa884dab2c035b00823eb2d5b3d61c3e1f565cc049a04e5cf33ba73174ae2\"}},\"native10\":{\"git_blob\":\"698b2dda9ca0732533f488eb73b1c20d553660bc\",\"bytes\":26210,\"sha256\":\"5bf38eb2c70c19eec5823e8a249700a23c05e85d564a6b60b54c3060bf7f3ca7\"}},\"native12\":{\"git_blob\":\"fec34b1648aa96a7e768d762441ae55bebbb4596\",\"bytes\":19855,\"sha256\":\"3cf779df9f2d3dc48884edd59a60c59ddab25ece82f7f6abd18882a0d5832c5c\"}},\"held_original_source\":{\"git_blob\":\"c7b126dd006850823e5335c9d177e998d91f5c15\",\"bytes\":25910,\"sha256\":\"b0873bbe14e6879eaae23ab0ffb549e0f487fe322fbd9171e0ec6bb9c67b8116\"},\"corrected_type\":{\"git_blob\":\"6373ef14a08557fa589222f8ca9e484666c5e4f4\",\"bytes\":8538,\"sha256\":\"fefa99ba6c810bde76a11dfa216d736eb804f558398f6cc2d7e3a3cc8da18490\"}},\"native13\":{\"git_blob\":\"1a277ec814536dbf19465236f4873c0cc22e0f1e\",\"bytes\":24071,\"sha256\":\"4f21352e9c83df74691ed04454287f7b194a2c0305e6f71379dedfbfede2712a\"}},\"native14\":{\"git_blob\":\"b3747f9d1cd587eb66470d7f3ad3cf693a12f10c\",\"bytes\":15918,\"sha256\":\"d6d9565a3a9558c822b2471c8cfc1110f17ff1e31a5a141ce4ffe5c60b3069ef\"}},\"native15\":{\"git_blob\":\"43fc32e6df9077ba62403fe01e15a74e65e35c7d\",\"bytes\":15838,\"sha256\":\"e2dc3912df26de33802981389a9772e8b28c538fee2cbc2e2b98c1c1e091afc7\"}},\"native16\":{\"git_blob\":\"161d3595c131223779351c00578d49cf7d06050c\",\"bytes\":19943,\"sha256\":\"bf8a0733231d9e3241001be25cdd9e89381ce11bf4c9aea2c39aa2eac19b5197\"}},\"native17\":{\"git_blob\":\"60efb073b165db10773e95e1cdfb7b8fec976805\",\"bytes\":18102,\"sha256\":\"7f9a7ccdd6afb2ec8c4e0c911abb7ced780bf8a4cc674051714b7469204de393\"}},\"native18\":{\"git_blob\":\"25df393f773b027c9810ba28511dc1ca16ab8fa9\",\"bytes\":36877,\"sha256\":\"a4a482a241608a08a08f56572ca45c9fd78ea361b2c2b88112dbfb11103b345f\"}},\"native19\":{\"git_blob\":\"9ea94e78189057376eac68f1474740da8f229d2d\",\"bytes\":13781,\"sha256\":\"e4dd28cebc395eab6c440568306e58a1f58778994a5cbfda303ef3c894c60337\"}},\"native20\":{\"git_blob\":\"ab2c1cd7d972ab8417244e25e9c6ee8ec0502309\",\"bytes\":9860,\"sha256\":\"54692d3f8181531cc270285974b7e0b65afb9e8a0fcb4d2b8dd35844c8aad1b0\"}},\"native21\":{\"git_blob\":\"ef2e40db6990fa54569272d27d5d060ef7b95baf\",\"bytes\":18265,\"sha256\":\"0986fb7412f910134d36fff0e1e6dbcc6071a9953710471d55f3cbb1b4217e5a\"}},\"native22\":{\"git_blob\":\"d9d77e970db3804e2c9a0e449431d83c5d0cfe66\",\"bytes\":15909,\"sha256\":\"b549ca20faea2c992a865d81c748403c84e7e2c5b834717a9161d12f490d7f64\"}},\"native23\":{\"git_blob\":\"1c6ecd1d22678bcfaccf63f8d000073337ed5ce3\",\"bytes\":9848,\"sha256\":\"57e7e4adeccb632660fb510a57dcb11870c6efd26ec85c363eb3f02e5b68e4bd\"}},\"native24\":{\"git_blob\":\"91d325704e7afe6124a7069b719b5a82310237b6\",\"bytes\":14026,\"sha256\":\"230a21ae6cffb662a6a2f99cb4e64b5ca59e7ab460bf8fefa6fbe68bd23ef3d4\"}},\"native26\":{\"git_blob\":\"4afc75ff50ead29de04982174db4b6a78035e815\",\"bytes\":23400,\"sha256\":\"029d446e683523dab18f46967a21b3091870e69f039a1bbde505a9028a03ba2e\"}},\"native27\":{\"git_blob\":\"98a83bb8452e031c4c39685765c6bafb520d5280\",\"bytes\":18829,\"sha256\":\"e8342feffdd22709ee41b99d99e80f72ebcccb6e62abe90c5096f8e4834eee74\"}},\"native28\":{\"git_blob\":\"6f99d647e067b3b909c89096cf7dfd0ad4d8b08f\",\"bytes\":18424,\"sha256\":\"b0f3c5b17afb7ac8bc12d5d5388d6c19b7c99ba5ac3ce4a35e36ac4c022e99b2\"}},\"native29\":{\"git_blob\":\"9201b28656d3a3aae686da8077a887e574bf80e1\",\"bytes\":34365,\"sha256\":\"4be2db88284402d0f6497df86cd4625ff4d9a2c472c27597cdd1f789f9c207af\"}},\"native30\":{\"git_blob\":\"e8cacc6cd16d0e26c93dfa8e53274850c84fc575\",\"bytes\":27065,\"sha256\":\"1889905ca2a1931ef4a9e0d0ee1dfc6d5bcbc6541519447a655045585604d30f\"}},\"native31\":{\"git_blob\":\"df9be603799a906be50cc0e52f4b6ee0b19f7ea0\",\"bytes\":37096,\"sha256\":\"35be43b9b4a9da2f8598511e6774d93fd2a7ec9ab09bbec2cdf662e46695801e\"}},\"native32\":{\"git_blob\":\"7fc2af9fc762f7dc414336ac9c0ba70b240fb77d\",\"bytes\":21341,\"sha256\":\"9e921743d1fd103cc48361b39e6786ed715c671ba94c49aa0ae9681962956727\"}},\"native34\":{\"git_blob\":\"4dd3404db841923d4f0a758b630483845da20120\",\"bytes\":19641,\"sha256\":\"de5392da8a3f0b94a2656f63eed440452e498e5926faaaaca90ffc845d99e992\"}},\"native37\":{\"git_blob\":\"aa80013adcc74b2140504e54adb122fa94eff8dd\",\"bytes\":4448,\"sha256\":\"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4\"}},\"native38\":{\"git_blob\":\"965b6266b2c23273325bafe7f9e8125732db68b9\",\"bytes\":7448,\"sha256\":\"dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc\"}},\"held_native38_type1\":{\"git_blob\":\"0ca701fe028e37c583e62cce341eb912cd584458\",\"bytes\":13197,\"sha256\":\"c930d01e6ed613789f634307c97443a787df179e2f8273bb6efff151813272ce\"}},\"native39\":{\"git_blob\":\"a5f4b3b40ecf8b0635e22d54f3264ce3543620d0\",\"bytes\":21077,\"sha256\":\"0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11\"}}"), "Exact outer binary custody prior205/native39")
    require(n40_prior_providers205["binary_full_readback"]["prior203"] == n40_prior_providers203["binary_full_readback"], "Held205 binary custody retains whole prior203")
    require(n40_current1152["schema"] == json.loads("\"P196_CURRENT_ORIGINAL1152_CONSUMPTION_V1\""), "current1152.schema")
    require(n40_current1152["status"] == json.loads("\"ROOT_ADOPTED_CURRENT_EXACT1152\""), "current1152.status")
    require(n40_current1152["prior_count"] == json.loads("1146"), "current1152.prior_count")
    require(n40_current1152["held_source_consumption_delta"] == json.loads("0"), "current1152.held_source_consumption_delta")
    require(n40_current1152["entered_native39_count"] == json.loads("6"), "current1152.entered_native39_count")
    require(n40_current1152["native39_uninvoked"] == json.loads("[]"), "current1152.native39_uninvoked")
    require(n40_current1152["native39_unresolved"] == json.loads("[]"), "current1152.native39_unresolved")
    require(n40_current1152["native39_no_source_entry"] == json.loads("[]"), "current1152.native39_no_source_entry")
    require(n40_current1152["source_or_provider_or_audit_execution_by_author"] == json.loads("0"), "current1152.source_or_provider_or_audit_execution_by_author")
    require(n40_current1152["historical_registry_or_ledger_writes"] == json.loads("0"), "current1152.historical_registry_or_ledger_writes")
    require(n40_current1152["original_endpoint_requests"] == json.loads("0"), "current1152.original_endpoint_requests")
    require(n40_current1152["prior_context"] == m["baseline"]["current1146"], "current1152 exact pin prior_context")
    require(n40_current1152["retained_held_type_qualification"] == m["baseline"]["held_native38_type1_adoption"], "current1152 exact pin retained_held_type_qualification")
    require(n40_current1152["native39_adoption"] == m["baseline"]["native39_adoption"], "current1152 exact pin native39_adoption")
    require(n40_current1152["native39_observation"] == m["baseline"]["native39_observation"], "current1152 exact pin native39_observation")
    require(n40_current1152["native39_inventory"] == m["baseline"]["native39_inventory"], "current1152 exact pin native39_inventory")
    require(n40_current1152["excluded_source_ids"] == sorted(set(n40_prior_current1146["excluded_source_ids"]) | {r["source"]["git_blob"] for r in n40_adoption39["consumed"]}) and len(n40_current1152["excluded_source_ids"]) == len(set(n40_current1152["excluded_source_ids"])) == n40_current1152["count"] == 1152, "Only six actual source consumptions extend1146 to1152")
    require(n40_current1152["entered_native39"] == n40_adoption39["consumed"], "Current ledger retains all consumed rows")
    require(all(r["source"]["git_blob"] not in {p["source"]["git_blob"] for p in providers40["providers"]} for r in n40_adoption39["rejected_sources"]), "All three rejected sources excluded from provider table")
    require(n40_ratification39 == json.loads("{\"schema\":\"P196_ROOT_ACTUAL208_AUTHORITY_RATIFICATION_V1\",\"status\":\"ROOT_RATIFIED_ACTUAL39_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL205\",\"actual_authority\":{\"providers\":{\"git_blob\":\"5c02bc85ea89d156b13a87a9adda8f4354e00a81\",\"bytes\":1022569,\"sha256\":\"3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44\"},\"current\":{\"git_blob\":\"7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e\",\"bytes\":59061,\"sha256\":\"ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103\"},\"adoption\":{\"git_blob\":\"8843d99bc6258ca00f6188f90d9ddbd5f164b9b7\",\"bytes\":168480,\"sha256\":\"9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc\"}},\"prior_actual205\":{\"providers\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"current\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"adoption\":{\"git_blob\":\"37c3df9a24fc0458a585657f88404e9e1859115b\",\"bytes\":166837,\"sha256\":\"3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe\"},\"ratification\":{\"git_blob\":\"321e5ec02bb23b2536c6dfbe8f1d014714c1d727\",\"bytes\":2337,\"sha256\":\"9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b\"}},\"original_runtime203\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"},\"actual_observer_result\":{\"git_blob\":\"f713c86235ea3ad0f1d38f6972f5d5f16be52e1f\",\"bytes\":96648,\"sha256\":\"d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0\"},\"actual_adopter_entry\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"actual_adopter_result\":{\"git_blob\":\"096278af827dc2cface6971f1a218404ddf6199b\",\"bytes\":2788723,\"sha256\":\"9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7\"},\"actual_adopter_receipt\":{\"git_blob\":\"048989df316e58a1756ade2fd81563e79a0920db\",\"bytes\":2568,\"sha256\":\"06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76\"},\"postcheck\":{\"git_blob\":\"08e643da1e9bc377827f431467da48ddf7ca5812\",\"bytes\":2014,\"sha256\":\"624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442\"},\"providers\":208,\"total_object_bytes\":119365528,\"current_source_exclusions\":1152,\"new_admissions\":3,\"new_consumptions\":6,\"first205_complete_rows_literal\":true,\"failed_sources_not_admitted\":true,\"all_original_execution_provenance_retained\":true,\"original196\":\"OPEN\",\"unrestricted_original_all_N_DFA\":\"OPEN\",\"no_original_endpoint_or_compiler_replay\":true}"), "Whole current Root208 ratification")
    require(n40_ratification39["schema"] == json.loads("\"P196_ROOT_ACTUAL208_AUTHORITY_RATIFICATION_V1\""), "ratification39.schema")
    require(n40_ratification39["status"] == json.loads("\"ROOT_RATIFIED_ACTUAL39_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL205\""), "ratification39.status")
    require(n40_ratification39["providers"] == json.loads("208"), "ratification39.providers")
    require(n40_ratification39["total_object_bytes"] == json.loads("119365528"), "ratification39.total_object_bytes")
    require(n40_ratification39["current_source_exclusions"] == json.loads("1152"), "ratification39.current_source_exclusions")
    require(n40_ratification39["new_admissions"] == json.loads("3"), "ratification39.new_admissions")
    require(n40_ratification39["new_consumptions"] == json.loads("6"), "ratification39.new_consumptions")
    require(n40_ratification39["first205_complete_rows_literal"] == json.loads("true"), "ratification39.first205_complete_rows_literal")
    require(n40_ratification39["failed_sources_not_admitted"] == json.loads("true"), "ratification39.failed_sources_not_admitted")
    require(n40_ratification39["all_original_execution_provenance_retained"] == json.loads("true"), "ratification39.all_original_execution_provenance_retained")
    require(n40_ratification39["original196"] == json.loads("\"OPEN\""), "ratification39.original196")
    require(n40_ratification39["unrestricted_original_all_N_DFA"] == json.loads("\"OPEN\""), "ratification39.unrestricted_original_all_N_DFA")
    require(n40_ratification39["no_original_endpoint_or_compiler_replay"] == json.loads("true"), "ratification39.no_original_endpoint_or_compiler_replay")
    require(n40_ratification39["actual_authority"]["providers"] == m["baseline"]["actual208"], "Root current authority providers")
    require(n40_ratification39["actual_authority"]["current"] == m["baseline"]["current1152"], "Root current authority current")
    require(n40_ratification39["actual_authority"]["adoption"] == m["baseline"]["native39_adoption"], "Root current authority adoption")
    require(n40_ratification39["prior_actual205"]["providers"] == m["baseline"]["actual205"], "Root retained205 authority providers")
    require(n40_ratification39["prior_actual205"]["current"] == m["baseline"]["current1146"], "Root retained205 authority current")
    require(n40_ratification39["prior_actual205"]["adoption"] == m["baseline"]["held_native38_type1_adoption"], "Root retained205 authority adoption")
    require(n40_ratification39["prior_actual205"]["ratification"] == m["baseline"]["held_native38_type1_ratification"], "Root retained205 authority ratification")
    require(n40_ratification39["original_runtime203"] == m["baseline"]["actual203"], "ratification39 exact pin original_runtime203")
    require(n40_ratification39["actual_observer_result"] == m["baseline"]["native39_observation"], "ratification39 exact pin actual_observer_result")
    require(n40_ratification39["actual_adopter_entry"] == m["baseline"]["native39_adopter_entry"], "ratification39 exact pin actual_adopter_entry")
    require(n40_ratification39["actual_adopter_result"] == m["baseline"]["native39_adopter_result"], "ratification39 exact pin actual_adopter_result")
    require(n40_ratification39["actual_adopter_receipt"] == m["baseline"]["native39_adopter_actual_receipt"], "ratification39 exact pin actual_adopter_receipt")
    require(n40_ratification39["postcheck"] == m["baseline"]["native39_root_postcheck"], "ratification39 exact pin postcheck")
    require(n40_observation["schema"] == json.loads("\"P196_FINITE196_NATIVE39_OBSERVATION_V1\""), "observation.schema")
    require(n40_observation["status"] == json.loads("\"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES\""), "observation.status")
    require(n40_observation["comparisons"] == json.loads("916"), "observation.comparisons")
    require(n40_observation["findings"] == json.loads("[]"), "observation.findings")
    require(n40_observation["complete_batch"] == json.loads("true"), "observation.complete_batch")
    require(n40_observation["restored_providers"] == json.loads("203"), "observation.restored_providers")
    require(n40_observation["selected_sources"] == json.loads("6"), "observation.selected_sources")
    require(n40_observation["admitted_source_count"] == json.loads("3"), "observation.admitted_source_count")
    require(n40_observation["admitted_full_types"] == json.loads("5"), "observation.admitted_full_types")
    require(n40_observation["admitted_ordered_audits"] == json.loads("5"), "observation.admitted_ordered_audits")
    require(n40_observation["all_current_members_read"] == json.loads("true"), "observation.all_current_members_read")
    require(n40_observation["current_member_count"] == json.loads("71"), "observation.current_member_count")
    require(n40_observation["actual_native_or_provider_execution_by_observer"] == json.loads("0"), "observation.actual_native_or_provider_execution_by_observer")
    require(n40_observation["old_original_endpoint_requests"] == json.loads("0"), "observation.old_original_endpoint_requests")
    require(len(n40_observation["checks"]) == 916 and all(r["pass"] is True for r in n40_observation["checks"]), "All916 actual observation checks pass")
    require(n40_observer_entry == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_OBSERVER_ENTRY_V1\",\"status\":\"ENTERING_EXACT_BOUND_OBSERVER_ONCE\",\"source\":{\"git_blob\":\"da5406d8d01667516999b6206360305a39d0705d\",\"bytes\":30536,\"sha256\":\"433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e\"},\"plan\":{\"git_blob\":\"0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6\",\"bytes\":705842,\"sha256\":\"18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef\"},\"input\":{\"git_blob\":\"cb3d2683d7c24d59dd193eea2506b8746b8d4958\",\"bytes\":42462,\"sha256\":\"d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6\"},\"root_peer\":{\"git_blob\":\"c7e5c002e92a328267a1ab187f24b053605f2ae2\",\"bytes\":2783,\"sha256\":\"2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882\"},\"origin\":{\"run\":53275728977,\"job\":164986580658,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\"},\"member_count\":71,\"member_bytes\":4023693,\"member_source\":\"Whole cached bytes of exact original members physically preserved at CP783; no original endpoint access.\",\"invocation_number\":1,\"automatic_retry_allowed\":false,\"native_source_compiler_invocations\":0,\"type_compiler_invocations\":0}"), "Whole compact observer_entry")
    require(n40_observer_receipt == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_OBSERVER_RECEIPT_V1\",\"status\":\"ACTUAL_BOUND_OBSERVER_COMPLETED_ONCE\",\"entry\":{\"git_blob\":\"4783e75d8d7aed43c53402ed29ce18c79a5ef55d\",\"bytes\":1263,\"sha256\":\"cdedad6e93554962e8798154141ae087098ec2470e715517be1c23e08c4513cf\"},\"result\":{\"git_blob\":\"f713c86235ea3ad0f1d38f6972f5d5f16be52e1f\",\"bytes\":96648,\"sha256\":\"d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0\"},\"source\":{\"git_blob\":\"da5406d8d01667516999b6206360305a39d0705d\",\"bytes\":30536,\"sha256\":\"433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e\"},\"plan\":{\"git_blob\":\"0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6\",\"bytes\":705842,\"sha256\":\"18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef\"},\"input\":{\"git_blob\":\"cb3d2683d7c24d59dd193eea2506b8746b8d4958\",\"bytes\":42462,\"sha256\":\"d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6\"},\"root_peer\":{\"git_blob\":\"c7e5c002e92a328267a1ab187f24b053605f2ae2\",\"bytes\":2783,\"sha256\":\"2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882\"},\"origin\":{\"run\":53275728977,\"job\":164986580658,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\"},\"result_status\":\"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES\",\"comparisons\":916,\"findings\":[],\"all_current_members_read\":true,\"current_member_count\":71,\"source_dispositions\":[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"1980aab518f6f74286ed62c28317d2109f8e4f23\",\"bytes\":12979,\"sha256\":\"8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":1,\"module\":\"P196.OriginalMotifScalarAliasLanguage\",\"source\":{\"git_blob\":\"f5475936c1a91b7ed22612a3f5c728dd27379cac\",\"bytes\":18827,\"sha256\":\"9fc06edfdd8a5274730194611dbfafa0adec159d4e6b86df9826cc797602bb8f\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":2,\"module\":\"P196.OriginalMotifScalarAliasPrefix\",\"source\":{\"git_blob\":\"0dc9de78cabaa1d044b4b17d20ffb601058761ac\",\"bytes\":13937,\"sha256\":\"8ef7c5799163f547dc7a438cbb35fb8fd5c768b657fe3333c7d2fcf8b2f9a510\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":3,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"ad3ddb396a5e66321661a19507e3e1f2e76f1d32\",\"bytes\":3934,\"sha256\":\"5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false},{\"index\":4,\"module\":\"P196.OriginalMotifScalarAliasTerminalExit\",\"source\":{\"git_blob\":\"c3f3610e1285a93c44b0d327641fd67f1f64b13c\",\"bytes\":4314,\"sha256\":\"9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0\"},\"status\":\"SOURCE_AND_TYPE_PASS_CANDIDATE\",\"consumed\":true},{\"index\":5,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"eba2bde75aa7c0fb54a0880dfc63a92917bd9aec\",\"bytes\":13069,\"sha256\":\"9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9\"},\"status\":\"SOURCE_REJECTED\",\"consumed\":true,\"admitted\":false}],\"admitted_source_count\":3,\"admitted_full_types\":5,\"admitted_ordered_audits\":5,\"actual_observer_invocations\":1,\"actual_native_or_provider_execution_by_observer\":0,\"old_original_endpoint_requests\":0,\"automatic_retry_allowed\":false,\"qualification\":\"Three actual source/type passes are admission candidates; all six original source identities are consumed. Authority union and current-ledger successor remain separate.\"}"), "Whole compact observer_receipt")
    require(n40_observer_peer == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_BOUND_OBSERVER_PEER_V1\",\"status\":\"CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW\",\"subject\":{\"source\":{\"git_blob\":\"da5406d8d01667516999b6206360305a39d0705d\",\"bytes\":30536,\"sha256\":\"433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e\"},\"plan\":{\"git_blob\":\"0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6\",\"bytes\":705842,\"sha256\":\"18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef\"},\"input\":{\"git_blob\":\"cb3d2683d7c24d59dd193eea2506b8746b8d4958\",\"bytes\":42462,\"sha256\":\"d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6\"}},\"static_checker\":{\"git_blob\":\"10763150a340c216eddee3f653c76450431a2ab4\",\"bytes\":13223,\"sha256\":\"5eb7aaf0636c9952858ee7a97410d29d7ddce342d302f915c862f8136e960ced\"},\"static_input_map\":{\"git_blob\":\"c1982b1dfd69f34e5f7b7cc42b354299e7e54850\",\"bytes\":7089,\"sha256\":\"20de33f62e47c316061a19eee2a644382093005e21b42a634ab1155f787df39f\"},\"exact_reproduced_checks\":{\"git_blob\":\"8c48a8438228aee4abc70e5c047a205e52ca7ebd\",\"bytes\":45210,\"sha256\":\"cc4c90aa78e5d14a505069a43d95a8b46feee90adf5e49eec81183080b56f9d4\"},\"static_comparisons\":473,\"root_checks\":[{\"name\":\"root_whole473_reproduction\",\"ok\":true},{\"name\":\"root_actual_custody_pin\",\"ok\":true},{\"name\":\"root_original_run_identity\",\"ok\":true},{\"name\":\"root_original_result_pin\",\"ok\":true},{\"name\":\"root_all71_physical_members\",\"ok\":true}],\"source_inverse\":{\"git_blob\":\"0bbc5b356d69becbef874f36d44636f1e2584613\",\"bytes\":65918,\"sha256\":\"e0a76e0ec390d3d59ef8658151330e185e642455450f2f303860cbdd2fe67f33\"},\"plan_inverse\":{\"git_blob\":\"b900354a6577cba9272a952298a300942c2efa9f\",\"bytes\":1512705,\"sha256\":\"828d4b0f61e9be24287f6346b7ce6b85fb89b9f36289c86a7d45d34a16b3a2fa\"},\"actual_custody\":{\"git_blob\":\"2e8955e7566e3c52d4103b524b9805469c33951d\",\"bytes\":3328,\"sha256\":\"3f3f5b74a94901e5de1fddd44f13ecff5f330b066a4958b780e8d9386ae854ee\"},\"whole_member_readback\":{\"git_blob\":\"a5f4b3b40ecf8b0635e22d54f3264ce3543620d0\",\"bytes\":21077,\"sha256\":\"0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11\"},\"physical_checkpoint\":\"bc9f769940675fea88691903ad510fb8ad4da4dd\",\"member_count\":71,\"member_bytes\":4023693,\"pre_entry_all_members_rehydrated\":true,\"comparison_count\":478,\"findings\":[],\"execution\":{\"observer\":0,\"source_compiler\":0,\"type_compiler\":0,\"original_endpoint\":0}}"), "Whole compact observer_peer")
    require(n40_observer_peer["subject"]["source"] == n40_observer_entry["source"] == n40_observer_receipt["source"] == m["baseline"]["native39_observer"], "Observer current subject source")
    require(n40_observer_peer["subject"]["plan"] == n40_observer_entry["plan"] == n40_observer_receipt["plan"] == m["baseline"]["native39_observer_plan"], "Observer current subject plan")
    require(n40_observer_peer["subject"]["input"] == n40_observer_entry["input"] == n40_observer_receipt["input"] == m["baseline"]["native39_observer_input"], "Observer current subject input")
    require(n40_observer_entry["root_peer"] == n40_observer_receipt["root_peer"] == m["baseline"]["native39_observer_peer"], "Current observer root_peer field")
    require(n40_observer_receipt["entry"] == m["baseline"]["native39_observer_entry"], "observer_receipt exact pin entry")
    require(n40_observer_receipt["result"] == m["baseline"]["native39_observation"], "observer_receipt exact pin result")
    require(n40_observer_entry["invocation_number"] == json.loads("1"), "observer_entry.invocation_number")
    require(n40_observer_entry["automatic_retry_allowed"] == json.loads("false"), "observer_entry.automatic_retry_allowed")
    require(n40_observer_receipt["actual_observer_invocations"] == json.loads("1"), "observer_receipt.actual_observer_invocations")
    require(n40_observer_receipt["automatic_retry_allowed"] == json.loads("false"), "observer_receipt.automatic_retry_allowed")
    require(n40_observer_peer["findings"] == json.loads("[]"), "Closed observer peer has no findings")
    require(n40_observer_plan["schema"] == json.loads("\"P196_FINITE196_NATIVE39_OBSERVER_PLAN_V1\""), "observer_plan.schema")
    require(n40_observer_input["schema"] == json.loads("\"P196_FINITE196_NATIVE39_OBSERVER_INPUT_V1\""), "observer_input.schema")
    require(set(n40_observer_input["documents"]) == set(n40_observation["documents"]) == {"run","jobs","result","inventory","activation","custody"}, "Exact six whole observer input roles")
    require(n40_observer_input["documents"]["run"]["pin"] == n40_observation["documents"]["run"] == m["baseline"]["native39_original_run_record"], "Observer whole input pin run")
    require(n40_observer_input["documents"]["run"]["raw"] == get_blob(m["baseline"]["native39_original_run_record"]).decode("utf-8"), "Observer whole input raw run")
    require(n40_observer_input["documents"]["jobs"]["pin"] == n40_observation["documents"]["jobs"] == m["baseline"]["native39_original_jobs_record"], "Observer whole input pin jobs")
    require(n40_observer_input["documents"]["jobs"]["raw"] == get_blob(m["baseline"]["native39_original_jobs_record"]).decode("utf-8"), "Observer whole input raw jobs")
    require(n40_observer_input["documents"]["result"]["pin"] == n40_observation["documents"]["result"] == m["baseline"]["native39_original_result"], "Observer whole input pin result")
    require(n40_observer_input["documents"]["result"]["raw"] == get_blob(m["baseline"]["native39_original_result"]).decode("utf-8"), "Observer whole input raw result")
    require(n40_observer_input["documents"]["inventory"]["pin"] == n40_observation["documents"]["inventory"] == m["baseline"]["native39_inventory"], "Observer whole input pin inventory")
    require(n40_observer_input["documents"]["inventory"]["raw"] == get_blob(m["baseline"]["native39_inventory"]).decode("utf-8"), "Observer whole input raw inventory")
    require(n40_observer_input["documents"]["activation"]["pin"] == n40_observation["documents"]["activation"] == m["baseline"]["native39_original_activation"], "Observer whole input pin activation")
    require(n40_observer_input["documents"]["activation"]["raw"] == get_blob(m["baseline"]["native39_original_activation"]).decode("utf-8"), "Observer whole input raw activation")
    require(n40_observer_input["documents"]["custody"]["pin"] == n40_observation["documents"]["custody"] == m["baseline"]["native39_custody"], "Observer whole input pin custody")
    require(n40_observer_input["documents"]["custody"]["raw"] == get_blob(m["baseline"]["native39_custody"]).decode("utf-8"), "Observer whole input raw custody")
    require(n40_custody == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_ORIGINAL_CUSTODY_V1\",\"status\":\"COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING\",\"origin\":{\"run_id\":53275728977,\"job_id\":164986580658,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"stage\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"attempt\":1,\"run_number\":1},\"run\":{\"git_blob\":\"16f5bb076e9ac8276bad5ef1c93fc7bc27d40f76\",\"bytes\":12558,\"sha256\":\"921537d04777616bc7af181c1ee5ae73568ee396e5d4103d28f3c220b0e49e07\"},\"jobs\":{\"git_blob\":\"a3242187d92e7e9c63082cc2e87f129576417e1f\",\"bytes\":1081,\"sha256\":\"ebbf89330f84ef0fc28e8a45cecf28009891b0e13add6a0d1616b898eb755507\"},\"result\":{\"git_blob\":\"d85ef6859996bf94804b56c9f62213580167f121\",\"bytes\":1109,\"sha256\":\"f813d271cba6149537d57c052be60a87b6a28bd54a2428161df04cf3b8b355c9\"},\"inventory\":{\"git_blob\":\"fced16a7efb244c72ae91334ee8efb5ca14b6dd5\",\"bytes\":18444,\"sha256\":\"7560d52a5c706a3fc6c954926915e0d5e30b0b4cbdb1c303eb3d87612b1c0a51\"},\"batch\":{\"git_blob\":\"c134e419cf8b370f7cce396026cf3ff79d1b4c8b\",\"bytes\":23641,\"sha256\":\"b7622c3b0fadafc704f8254f20e4ac6456ffa1dd2de2613fa16d9defb2b14847\"},\"raw_tree\":\"229e4fa7c46297cb188c4407b1bb2661659cbcdb\",\"member_readback\":{\"git_blob\":\"a5f4b3b40ecf8b0635e22d54f3264ce3543620d0\",\"bytes\":21077,\"sha256\":\"0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11\"},\"physical_checkpoint\":\"bc9f769940675fea88691903ad510fb8ad4da4dd\",\"physical_readback\":{\"git_blob\":\"52e3edd8b0428524618742ce85817102a5f6e770\",\"bytes\":27465,\"sha256\":\"8b36455ec2f852383acdaf2b27b24c17d14273c99db00f66422a6c91cb572b1f\"},\"activation_published\":{\"git_blob\":\"1907bf18f6eb847d3addbb17e2f6c15d58638bd6\",\"bytes\":1247,\"sha256\":\"d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535\"},\"activation_saved\":{\"git_blob\":\"c0918a695a39adfaaafa9b42f3fd81d9fe812ee2\",\"bytes\":1247,\"sha256\":\"72e3384508601e0def8254d539057cea305fbda96764b173b2ab4eccadac9743\"},\"activation_values_equal\":true,\"log_entry\":{\"git_blob\":\"40e1d5d53104eb6f9dd1f2c88adff57854677baa\",\"bytes\":296,\"sha256\":\"3f99f1c0f486bc3b76e892b964d0f928fcaddb6c8cb76f7bf3ece01c5726f1cd\"},\"original_log\":{\"git_blob\":\"acb0ce78516de25c3744f304b9f3946f4b6fc058\",\"bytes\":26949,\"sha256\":\"020dd3eb9677d964b246dcd1abd3ca556c3b4143a786050bfa37c0c87dcec992\"},\"original_log_requests\":1,\"source_compiler_invocations\":6,\"type_compiler_invocations\":3,\"prior_provider_compiler_invocations\":0,\"source_and_type_pass\":[1,2,4],\"source_rejected\":[0,3,5],\"uninvoked\":[],\"current_members\":71,\"current_bytes\":4023693,\"full_binary_readback\":6,\"observer_invocations\":0,\"adopter_invocations\":0,\"authority_scope\":\"Original run copied203 qualified providers. Separate held-type adoption205 is later authority and does not alter this original manifest or result. Three native PASS+type PASS outcomes await distinct observation and adoption; all six entered source identities are consumed.\",\"original196\":\"OPEN\",\"unrestricted_all_N_DFA\":\"OPEN\",\"findings\":[]}"), "Whole actual39 direct-field custody retained")
    require(n40_custody["run"] == m["baseline"]["native39_original_run_record"], "custody exact pin run")
    require(n40_custody["jobs"] == m["baseline"]["native39_original_jobs_record"], "custody exact pin jobs")
    require(n40_custody["result"] == m["baseline"]["native39_original_result"], "custody exact pin result")
    require(n40_custody["inventory"] == m["baseline"]["native39_inventory"], "custody exact pin inventory")
    require(n40_custody["batch"] == m["baseline"]["native39_original_batch"], "custody exact pin batch")
    require(n40_custody["member_readback"] == m["baseline"]["native39_member_readback"], "custody exact pin member_readback")
    require(n40_custody["physical_readback"] == m["baseline"]["native39_raw_evidence_checkpoint_readback"], "custody exact pin physical_readback")
    require(n40_custody["activation_published"] == m["baseline"]["native39_original_activation"], "custody exact pin activation_published")
    require(n40_custody["activation_saved"] == m["baseline"]["native39_saved_activation"], "custody exact pin activation_saved")
    require(n40_custody["log_entry"] == m["baseline"]["native39_original_log_entry"], "custody exact pin log_entry")
    require(n40_custody["original_log"] == m["baseline"]["native39_original_job_log"], "custody exact pin original_log")
    require(n40_custody["origin"] == n40_adoption39["origin"], "Custody original origin")
    require(n40_custody["source_and_type_pass"] == json.loads("[1,2,4]"), "custody.source_and_type_pass")
    require(n40_custody["source_rejected"] == json.loads("[0,3,5]"), "custody.source_rejected")
    require(n40_custody["original_log_requests"] == json.loads("1"), "custody.original_log_requests")
    require(n40_custody["source_compiler_invocations"] == json.loads("6"), "custody.source_compiler_invocations")
    require(n40_custody["type_compiler_invocations"] == json.loads("3"), "custody.type_compiler_invocations")
    require(n40_custody["prior_provider_compiler_invocations"] == json.loads("0"), "custody.prior_provider_compiler_invocations")
    require(n40_custody["current_members"] == json.loads("71"), "custody.current_members")
    require(n40_custody["current_bytes"] == json.loads("4023693"), "custody.current_bytes")
    require(n40_custody["full_binary_readback"] == json.loads("6"), "custody.full_binary_readback")
    require(n40_custody["findings"] == json.loads("[]"), "custody.findings")
    require(n40_activation == n40_activation_saved, "Published and saved activation have identical values")
    require(n40_original_result == json.loads("{\"schema\":\"P196_FINITE196_NATIVE39_RESULT_V1\",\"status\":\"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE\",\"run_id\":53275728977,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"attempt\":1,\"run_number\":1,\"native_exit_code\":1,\"manifest\":{\"git_blob\":\"83c9073f215236cd82bf77551be30ace8cae495d\",\"bytes\":205934,\"sha256\":\"2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22\"},\"controller\":{\"git_blob\":\"ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df\",\"bytes\":804086,\"sha256\":\"afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe\"},\"inventory\":{\"git_blob\":\"fced16a7efb244c72ae91334ee8efb5ca14b6dd5\",\"bytes\":18444,\"sha256\":\"7560d52a5c706a3fc6c954926915e0d5e30b0b4cbdb1c303eb3d87612b1c0a51\"},\"raw_tree\":\"229e4fa7c46297cb188c4407b1bb2661659cbcdb\",\"members\":71,\"publication_counts\":{\"blob_creates\":8,\"tree_creates\":1},\"git_ref_changes\":0,\"old_original_endpoint_requests\":0,\"native_qualification\":\"Only actual source PASS plus full-type PASS is eligible for adoption.\"}"), "Whole original terminal failure retained")
    require(n40_original_result["manifest"] == m["baseline"]["native39_original_manifest"], "original_result exact pin manifest")
    require(n40_original_result["controller"] == m["baseline"]["native39_original_controller"], "original_result exact pin controller")
    require(n40_original_result["inventory"] == m["baseline"]["native39_inventory"], "original_result exact pin inventory")
    require(n40_original_result["members"] == json.loads("71"), "Original result includes all71 members")
    require(n40_run["id"] == n40_observation["run_id"] == n40_adoption39["origin"]["run_id"], "Single original run ID")
    require(n40_run["head_sha"] == n40_observation["head"] == n40_adoption39["origin"]["head"], "Single original head")
    require(n40_run["status"] == json.loads("\"completed\""), "run.status")
    require(n40_run["conclusion"] == json.loads("\"failure\""), "run.conclusion")
    require(n40_run["run_attempt"] == json.loads("1"), "run.run_attempt")
    require(len(n40_jobs["jobs"]) == 1, "One original job")
    require(n40_jobs["jobs"][0]["id"] == n40_observation["job_id"] == n40_adoption39["origin"]["job_id"], "Original job ID")
    require(n40_jobs["jobs"][0]["run_id"] == n40_run["id"], "Original job belongs to original run")
    require(n40_inventory["run_id"] == n40_member_readback["run_id"] == n40_run["id"], "Inventory and whole readback run")
    require(n40_inventory["head"] == n40_member_readback["head"] == n40_run["head_sha"], "Inventory and whole readback head")
    require(n40_inventory["file_count"] == n40_member_readback["file_count"], "Inventory/readback exact file_count")
    require(n40_inventory["unique_blob_count"] == n40_member_readback["unique_blob_count"], "Inventory/readback exact unique_blob_count")
    require(n40_inventory["total_bytes"] == n40_member_readback["total_bytes"], "Inventory/readback exact total_bytes")
    require(n40_member_readback["file_count"] == json.loads("71"), "member_readback.file_count")
    require(n40_member_readback["unique_blob_count"] == json.loads("63"), "member_readback.unique_blob_count")
    require(n40_member_readback["total_bytes"] == json.loads("4023693"), "member_readback.total_bytes")
    require(n40_member_readback["text_count"] == json.loads("65"), "member_readback.text_count")
    require(n40_member_readback["binary_count"] == json.loads("6"), "member_readback.binary_count")
    require(n40_member_readback["findings"] == json.loads("[]"), "member_readback.findings")
    require(n40_member_readback["inventory"] == m["baseline"]["native39_inventory"], "member_readback exact pin inventory")
    require(n40_member_readback["physical_readback"] == m["baseline"]["native39_raw_evidence_checkpoint_readback"], "member_readback exact pin physical_readback")
    require({r["path"]:r["pin"] for r in n40_member_readback["members"]} == {r["path"]:r["pin"] for r in n40_inventory["files"]} and len({r["path"] for r in n40_member_readback["members"]}) == len({r["path"] for r in n40_inventory["files"]}) == 71 and all(r["whole_read"] is True for r in n40_member_readback["members"]), "All71 exact member bytes read back")
    require(n40_physical_readback["status"] == json.loads("\"ALL_PATHS_MATCH\""), "physical_readback.status")
    require(n40_physical_readback["mismatches"] == json.loads("0"), "physical_readback.mismatches")
    require(len(n40_physical_readback["checks"]) == n40_physical_readback["paths"] and all(r["matched"] is True for r in n40_physical_readback["checks"]), "Complete physical path readback physical_readback")
    require(n40_companion_readback["status"] == json.loads("\"ALL_PATHS_MATCH\""), "companion_readback.status")
    require(n40_companion_readback["mismatches"] == json.loads("0"), "companion_readback.mismatches")
    require(len(n40_companion_readback["checks"]) == n40_companion_readback["paths"] and all(r["matched"] is True for r in n40_companion_readback["checks"]), "Complete physical path readback companion_readback")
    require(n40_adoption39["physical_readback"] == m["baseline"]["native39_raw_evidence_checkpoint_readback"], "adoption39 exact pin physical_readback")
    require(n40_adoption39["companion_physical_readback"] == m["baseline"]["native39_companion_checkpoint_readback"], "adoption39 exact pin companion_physical_readback")
    require(n40_adoption39["whole_member_readback"] == m["baseline"]["native39_member_readback"], "adoption39 exact pin whole_member_readback")
    require(n40_adoption39["binary_full_readback"] == m["baseline"]["native39_member_readback"], "adoption39 exact pin binary_full_readback")
    require(all(any(p["path"] == "research/checkpoints/494839-finite196-native39/original/"+r["path"] and p["sha"] == r["pin"]["git_blob"] for p in n40_physical_readback["checks"]) for r in n40_inventory["files"]), "All original members match complete physical original paths")
    require(n40_original_batch["schema"] == json.loads("\"P196_FINITE196_NATIVE39_BATCH_RECEIPT_V1\""), "original_batch.schema")
    require(n40_original_batch["source_compiler_invocations"] == json.loads("6"), "original_batch.source_compiler_invocations")
    require(n40_original_batch["imported_type_compiler_invocations"] == json.loads("3"), "original_batch.imported_type_compiler_invocations")
    require(n40_original_batch["prior_provider_compiler_invocations"] == json.loads("0"), "original_batch.prior_provider_compiler_invocations")
    require(n40_original_batch["prior_type_reexecutions"] == json.loads("0"), "original_batch.prior_type_reexecutions")
    require(n40_original_batch["old_original_endpoint_requests"] == json.loads("0"), "original_batch.old_original_endpoint_requests")
    require(n40_original_batch["automatic_retry_allowed"] == json.loads("false"), "original_batch.automatic_retry_allowed")
    require(n40_original_batch["uninvoked"] == json.loads("[]"), "original_batch.uninvoked")
    require(n40_original_batch["manifest"] == m["baseline"]["native39_original_manifest"], "original_batch exact pin manifest")
    require(len(n40_original_batch["results"]) == 6 and len(n40_original_batch["type_results"]) == 3 and [i for i,r in enumerate(n40_original_batch["results"]) if r["status"] == "PASS"] == [1,2,4], "Six original source attempts and only three type invocations")
    require(n40_original_log_entry == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_ORIGINAL_LOG_ENTRY_V1\",\"run_id\":53275728977,\"job_id\":164986580658,\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"attempt\":1,\"run_number\":1,\"endpoint\":\"fetch_workflow_job_logs\",\"requests_authorized\":1,\"automatic_retry\":false}"), "Sole original log entry retained")
    require(n40_original_log_entry["run_id"] == n40_adoption39["origin"]["run_id"], "Original log origin run_id")
    require(n40_original_log_entry["job_id"] == n40_adoption39["origin"]["job_id"], "Original log origin job_id")
    require(n40_original_log_entry["head"] == n40_adoption39["origin"]["head"], "Original log origin head")
    require(n40_original_log_entry["attempt"] == n40_adoption39["origin"]["attempt"], "Original log origin attempt")
    require(n40_original_log_entry["run_number"] == n40_adoption39["origin"]["run_number"], "Original log origin run_number")
    require(n40_original_log_entry["requests_authorized"] == json.loads("1"), "original_log_entry.requests_authorized")
    require(n40_original_log_entry["automatic_retry"] == json.loads("false"), "original_log_entry.automatic_retry")
    require(n40_observer_plan["current_original_evidence"]["original_job_log"] == m["baseline"]["native39_original_job_log"], "Exact saved raw job log, distinct from JSON receipt")
    require(n40_publication_entry == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_ENTRY_V1\",\"publisher\":{\"git_blob\":\"fc22743f1fd773ec684749f8615f36a8f3855f60\",\"bytes\":5163,\"sha256\":\"12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9\"},\"controller\":{\"git_blob\":\"ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df\",\"bytes\":804086,\"sha256\":\"afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe\"},\"manifest\":{\"git_blob\":\"83c9073f215236cd82bf77551be30ace8cae495d\",\"bytes\":205934,\"sha256\":\"2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22\"},\"peer\":{\"git_blob\":\"d09f26b44c4693f7416c8308f7d1dc475b7e0b4a\",\"bytes\":2914,\"sha256\":\"1731e1ee3c006a24346a7fb45a30d7921d28a03db7eff4b8252f8a9a547adca4\"},\"release\":{\"git_blob\":\"47ef970a5ce1ce401e6c479f117b624edac7f716\",\"bytes\":1253,\"sha256\":\"1972a78a54c9f7cfe18b3ef04425ab750e63ec559ad63389743da20c1f189a06\"},\"complete_data_gate\":{\"git_blob\":\"3cdf2bdab136e3a369ff3442efa53cb2b72d0d21\",\"bytes\":4841,\"sha256\":\"e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231\"},\"stage_commit\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"stage_readback\":{\"git_blob\":\"9cbbfadd7d7524210b7f7158679d05c9f98e14fc\",\"bytes\":15007,\"sha256\":\"08b68e35439e8427af429a6a984ac52fa5762515712718127d6f04c23dcff118\"},\"scope\":\"One root-owned nonforce activation publication. No prior source identity or original endpoint is re-entered.\",\"automatic_native_retry\":false}"), "Whole original publication publication_entry")
    require(n40_publication_receipt == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_RECEIPT_V1\",\"status\":\"ACTIVATION_PUBLISHED_AND_ORIGINAL_RUN_OBSERVED\",\"entry\":{\"git_blob\":\"a4e08d2d919bd7d794332299bf36de8de47d540d\",\"bytes\":1573,\"sha256\":\"d5889cb6f4f308443cda84e162aac7dbb2384cfd9b3be178f025c1a352f279ab\"},\"publisher\":{\"git_blob\":\"fc22743f1fd773ec684749f8615f36a8f3855f60\",\"bytes\":5163,\"sha256\":\"12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9\"},\"result\":{\"git_blob\":\"838fa33767d18dd9562d894101f8bbf7601b5710\",\"bytes\":349,\"sha256\":\"d0294d27c2963ead727e666c349bb55599bfe9cb8f1f18437c0c293ebaa91123\"},\"activation\":{\"git_blob\":\"1907bf18f6eb847d3addbb17e2f6c15d58638bd6\",\"bytes\":1247,\"sha256\":\"d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535\"},\"stage\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"head\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"run_id\":53275728977,\"job_id\":164986580658,\"successful_ref_updates\":1,\"native_invocations\":1,\"automatic_retry\":false}"), "Whole original publication publication_receipt")
    require(n40_publication_result == json.loads("{\"parent\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"commit\":\"4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8\",\"activation\":{\"git_blob\":\"1907bf18f6eb847d3addbb17e2f6c15d58638bd6\",\"bytes\":1247,\"sha256\":\"d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535\"},\"checks\":6,\"ref\":{\"success\":true}}"), "Whole original publication publication_result")
    require(n40_activation == json.loads("{\"schema\":\"P196_FINITE196_NATIVE39_ACTIVATION_V1\",\"status\":\"ROOT_ACTIVATED_FIXED_FRESH_SOURCES\",\"controller\":{\"git_blob\":\"ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df\",\"bytes\":804086,\"sha256\":\"afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe\"},\"manifest\":{\"git_blob\":\"83c9073f215236cd82bf77551be30ace8cae495d\",\"bytes\":205934,\"sha256\":\"2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22\"},\"workflow\":{\"git_blob\":\"9080baccddf9855e9680f8fd548ae0f69779bbf4\",\"bytes\":3114,\"sha256\":\"15b8caa135352cb52b64970cc7bb5375ec27e0948bf590699dfb9af44770ff85\"},\"stage_commit\":\"5a0db073201d50167fff39c5c594681846f4e4ac\",\"peer\":{\"git_blob\":\"d09f26b44c4693f7416c8308f7d1dc475b7e0b4a\",\"bytes\":2914,\"sha256\":\"1731e1ee3c006a24346a7fb45a30d7921d28a03db7eff4b8252f8a9a547adca4\"},\"release\":{\"git_blob\":\"47ef970a5ce1ce401e6c479f117b624edac7f716\",\"bytes\":1253,\"sha256\":\"1972a78a54c9f7cfe18b3ef04425ab750e63ec559ad63389743da20c1f189a06\"},\"automatic_retry_allowed\":false,\"source_count\":6,\"full_public_type_count\":11,\"ordered_audit_count\":11,\"prior_provider_compiler_invocations_authorized\":0}"), "Whole original publication activation")
    require(n40_publication_receipt["entry"] == m["baseline"]["native39_publisher_entry"], "publication_receipt exact pin entry")
    require(n40_publication_receipt["result"] == m["baseline"]["native39_publisher_result"], "publication_receipt exact pin result")
    require(n40_publication_receipt["activation"] == m["baseline"]["native39_original_activation"], "publication_receipt exact pin activation")
    require(n40_publication_receipt["head"] == n40_publication_result["commit"] == n40_adoption39["origin"]["head"], "Publication original head")
    require(n40_publication_receipt["stage"] == n40_publication_result["parent"] == n40_adoption39["origin"]["stage"], "Publication original stage")
    require(n40_publication_result["activation"] == m["baseline"]["native39_original_activation"], "publication_result exact pin activation")
    require(n40_publication_entry["controller"] == n40_activation["controller"] == m["baseline"]["native39_original_controller"], "Frozen original controller")
    require(n40_publication_entry["manifest"] == n40_activation["manifest"] == m["baseline"]["native39_original_manifest"], "Frozen original manifest")
    require(n40_publication_receipt["successful_ref_updates"] == json.loads("1"), "publication_receipt.successful_ref_updates")
    require(n40_publication_receipt["native_invocations"] == json.loads("1"), "publication_receipt.native_invocations")
    require(n40_publication_receipt["automatic_retry"] == json.loads("false"), "publication_receipt.automatic_retry")
    require(n40_adoption39["observer_execution"] == json.loads("{\"actual_observer_invocations\":1,\"complete_results\":1,\"valid_results\":1,\"original_job_log_requests\":1,\"source_type_provider_invocations_by_observer\":0}"), "Exactly one data-only observation and original log")
    require(n40_adopter_entry == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_DATA_ADOPTER_ENTRY_V1\",\"status\":\"ENTERING_EXACT_CURRENT_DATA_ADOPTER_ONCE\",\"source\":{\"git_blob\":\"1895784ad6bfb8515c5b91b0442c2087c771a0d8\",\"bytes\":561396,\"sha256\":\"ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e\"},\"bindings\":{\"git_blob\":\"d59fe39ca0d948980ee66b32ef8cb084ef13438e\",\"bytes\":112826,\"sha256\":\"6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18\"},\"input_map\":{\"git_blob\":\"99682579cf3fb5a3741993d14e8fce1b9363ecc3\",\"bytes\":24315,\"sha256\":\"891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f\"},\"interface\":{\"git_blob\":\"01cae16e54c37a25b453df052b1c43e9b73ef7b9\",\"bytes\":10042,\"sha256\":\"244051c6ffd9e39e0cf4c6e22a2a20f4058e05c73cf64153fb4f1c26d598ec81\"},\"root_peer\":{\"git_blob\":\"6d912de0c3bcd7106ea42988da5572f13c6bb104\",\"bytes\":3665,\"sha256\":\"07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41\"},\"actual_observer_result\":{\"git_blob\":\"f713c86235ea3ad0f1d38f6972f5d5f16be52e1f\",\"bytes\":96648,\"sha256\":\"d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0\"},\"actual_union_providers\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"current1146\":{\"git_blob\":\"5e01cfc0a9f8335d6414dcf6a089ade442c024dc\",\"bytes\":61108,\"sha256\":\"4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d\"},\"original_runtime_providers\":{\"git_blob\":\"85805ef99f6c52c04b476dd08aebe3edbec3b36a\",\"bytes\":969994,\"sha256\":\"52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b\"},\"invocation_number\":1,\"automatic_retry_allowed\":false,\"source_or_type_compilation\":0,\"original_endpoint_requests\":0}"), "Whole current compact adopter_entry")
    require(n40_adopter_receipt == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_DATA_ADOPTER_RECEIPT_V1\",\"status\":\"ACTUAL_DATA_ADOPTER_COMPLETED_ONCE_DOCUMENTS_VERIFIED\",\"source\":{\"git_blob\":\"1895784ad6bfb8515c5b91b0442c2087c771a0d8\",\"bytes\":561396,\"sha256\":\"ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e\"},\"input_map\":{\"git_blob\":\"99682579cf3fb5a3741993d14e8fce1b9363ecc3\",\"bytes\":24315,\"sha256\":\"891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f\"},\"entry\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"result\":{\"git_blob\":\"096278af827dc2cface6971f1a218404ddf6199b\",\"bytes\":2788723,\"sha256\":\"9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7\"},\"root_peer\":{\"git_blob\":\"6d912de0c3bcd7106ea42988da5572f13c6bb104\",\"bytes\":3665,\"sha256\":\"07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41\"},\"postcheck\":{\"git_blob\":\"08e643da1e9bc377827f431467da48ddf7ca5812\",\"bytes\":2014,\"sha256\":\"624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442\"},\"documents\":{\"adoption\":{\"git_blob\":\"8843d99bc6258ca00f6188f90d9ddbd5f164b9b7\",\"bytes\":168480,\"sha256\":\"9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc\"},\"current\":{\"git_blob\":\"7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e\",\"bytes\":59061,\"sha256\":\"ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103\"},\"providers\":{\"git_blob\":\"5c02bc85ea89d156b13a87a9adda8f4354e00a81\",\"bytes\":1022569,\"sha256\":\"3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44\"}},\"counts\":{\"original_runtime_providers\":203,\"prior_providers\":205,\"admitted\":3,\"providers\":208,\"entered\":6,\"rejected\":3,\"source_rejected\":3,\"held_source_objects\":0,\"held_source_object_bytes\":0,\"uninvoked\":0,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1152,\"new_public_types\":5,\"new_ordered_audits\":5,\"total_object_bytes\":119365528,\"held_source_consumption_delta\":0},\"validation\":{\"current_comparisons\":1429,\"current_findings\":[],\"retained_native38_complete_validation\":true},\"actual_data_adopter_invocations\":1,\"observer_native_source_type_original_endpoint_replays\":0,\"automatic_retry_allowed\":false}"), "Whole current compact adopter_receipt")
    require(n40_adopter_peer == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_DATA_ADOPTER_PEER_V1\",\"status\":\"CLOSED_DATA_ADOPTER_PREPARATION_REVIEW_PENDING_SINGLE_ENTRY\",\"subject\":{\"source\":{\"git_blob\":\"1895784ad6bfb8515c5b91b0442c2087c771a0d8\",\"bytes\":561396,\"sha256\":\"ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e\"},\"bindings\":{\"git_blob\":\"d59fe39ca0d948980ee66b32ef8cb084ef13438e\",\"bytes\":112826,\"sha256\":\"6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18\"},\"input_map\":{\"git_blob\":\"99682579cf3fb5a3741993d14e8fce1b9363ecc3\",\"bytes\":24315,\"sha256\":\"891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f\"}},\"exact_static_result\":{\"git_blob\":\"74df5681219b1ccd046380e7354e69d0dd4687f8\",\"bytes\":201624,\"sha256\":\"397ad13e1d01be3b29563ac3ad4f2ae9cb46db23535e0c3579306cdc2c1ac78d\"},\"static_comparisons\":1813,\"root_checks\":[{\"name\":\"exact1813_static_result\",\"ok\":true},{\"name\":\"static_findings\",\"ok\":true},{\"name\":\"source_interface\",\"ok\":true},{\"name\":\"bindings_interface\",\"ok\":true},{\"name\":\"inputmap_interface\",\"ok\":true},{\"name\":\"actual_observer_result\",\"ok\":true},{\"name\":\"actual_observer_entry\",\"ok\":true},{\"name\":\"actual_observer_receipt\",\"ok\":true},{\"name\":\"original_source_dispositions\",\"ok\":true},{\"name\":\"actual205_base\",\"ok\":true},{\"name\":\"actual205_ratification\",\"ok\":true},{\"name\":\"original203_runtime_retained\",\"ok\":true},{\"name\":\"prior1146_ledger\",\"ok\":true},{\"name\":\"prospective_only_before_entry\",\"ok\":true},{\"name\":\"static_did_not_build\",\"ok\":true},{\"name\":\"whole105_input_map\",\"ok\":true},{\"name\":\"all_current_source_states_consumed\",\"ok\":true}],\"root_comparisons\":17,\"comparison_count\":1830,\"distinct_205_union_review\":{\"git_blob\":\"27a695e0bb39604d45f1ced68b03659b1f3252d2\",\"bytes\":23702,\"sha256\":\"5bdf5dd4cda9fa068da5c2874573206a81fd601303d3d559e695a986726c288b\"},\"actual_observer_result\":{\"git_blob\":\"f713c86235ea3ad0f1d38f6972f5d5f16be52e1f\",\"bytes\":96648,\"sha256\":\"d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0\"},\"actual_base_authority\":{\"providers\":{\"git_blob\":\"f32a4bcb3fe4a89da63acf9a2549e3c75b73025e\",\"bytes\":1006054,\"sha256\":\"a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1\"},\"adoption\":{\"git_blob\":\"37c3df9a24fc0458a585657f88404e9e1859115b\",\"bytes\":166837,\"sha256\":\"3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe\"},\"ratification\":{\"git_blob\":\"321e5ec02bb23b2536c6dfbe8f1d014714c1d727\",\"bytes\":2337,\"sha256\":\"9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b\"},\"receipt\":{\"git_blob\":\"fb052d169b5765891a0f200b3810a2e3ee8c8b2c\",\"bytes\":1949,\"sha256\":\"01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e\"},\"providers_count\":205,\"current_pin_unchanged\":true,\"total_object_bytes\":116076432},\"findings\":[],\"execution\":{\"adopter\":0,\"observer\":0,\"native\":0,\"source\":0,\"type\":0,\"original_endpoint\":0}}"), "Whole current compact adopter_peer")
    require(n40_postcheck == json.loads("{\"schema\":\"P196_ROOT_NATIVE39_ACTUAL_ADOPTER_POSTCHECK_V1\",\"entry\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"result\":{\"git_blob\":\"096278af827dc2cface6971f1a218404ddf6199b\",\"bytes\":2788723,\"sha256\":\"9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7\"},\"comparisons\":21,\"checks\":[{\"name\":\"result.status\",\"ok\":true},{\"name\":\"result.validation_findings\",\"ok\":true},{\"name\":\"first205_complete_rows\",\"ok\":true},{\"name\":\"provider_count\",\"ok\":true},{\"name\":\"object_bytes\",\"ok\":true},{\"name\":\"appended_exact3_modules\",\"ok\":true},{\"name\":\"appended_exact3_sources\",\"ok\":true},{\"name\":\"appended_exact3_objects\",\"ok\":true},{\"name\":\"current_count\",\"ok\":true},{\"name\":\"current_only_six_consumptions\",\"ok\":true},{\"name\":\"six_original_identities\",\"ok\":true},{\"name\":\"all_old_sources_consumed\",\"ok\":true},{\"name\":\"all_seven_fresh_sources_unentered\",\"ok\":true},{\"name\":\"no_native_source_type_or_original_entry\",\"ok\":true},{\"name\":\"provider_original203_retained\",\"ok\":true},{\"name\":\"provider_actual205_retained\",\"ok\":true},{\"name\":\"provider_adoption_link\",\"ok\":true},{\"name\":\"provider_current1152_link\",\"ok\":true},{\"name\":\"whole_document.adoption\",\"ok\":true},{\"name\":\"whole_document.current\",\"ok\":true},{\"name\":\"whole_document.providers\",\"ok\":true}],\"findings\":[],\"actual_builder_invocations\":1}"), "Whole current compact postcheck")
    require(n40_adopter_peer["subject"]["source"] == n40_adopter_entry["source"] == m["baseline"]["native39_adopter"], "Adopter exact current subject source")
    require(n40_adopter_peer["subject"]["bindings"] == n40_adopter_entry["bindings"] == m["baseline"]["native39_adopter_bindings"], "Adopter exact current subject bindings")
    require(n40_adopter_peer["subject"]["input_map"] == n40_adopter_entry["input_map"] == m["baseline"]["native39_adopter_input_map"], "Adopter exact current subject input_map")
    require(n40_adopter_entry["source"] == n40_adopter_receipt["source"] == m["baseline"]["native39_adopter"], "Adopter compact current selector source")
    require(n40_adopter_entry["input_map"] == n40_adopter_receipt["input_map"] == m["baseline"]["native39_adopter_input_map"], "Adopter compact current selector input_map")
    require(n40_adopter_entry["root_peer"] == n40_adopter_receipt["root_peer"] == m["baseline"]["native39_adopter_peer"], "Adopter compact current selector root_peer")
    require(n40_adopter_receipt["entry"] == m["baseline"]["native39_adopter_entry"], "adopter_receipt exact pin entry")
    require(n40_adopter_receipt["result"] == m["baseline"]["native39_adopter_result"], "adopter_receipt exact pin result")
    require(n40_adopter_receipt["postcheck"] == m["baseline"]["native39_root_postcheck"], "adopter_receipt exact pin postcheck")
    require(n40_adopter_entry["actual_union_providers"] == m["baseline"]["actual205"], "adopter_entry exact pin actual_union_providers")
    require(n40_adopter_entry["original_runtime_providers"] == m["baseline"]["actual203"], "adopter_entry exact pin original_runtime_providers")
    require(n40_adopter_entry["current1146"] == m["baseline"]["current1146"], "adopter_entry exact pin current1146")
    require(n40_adopter_entry["actual_observer_result"] == m["baseline"]["native39_observation"], "adopter_entry exact pin actual_observer_result")
    require(n40_adopter_peer["findings"] == json.loads("[]"), "Adopter peer no findings")
    require(n40_adopter_input_map["documents"]["observation"] == m["baseline"]["native39_observation"], "Adopter complete hydrated input role observation")
    require(n40_adopter_input_map["documents"]["prior_providers"] == m["baseline"]["actual203"], "Adopter complete hydrated input role prior_providers")
    require(n40_adopter_input_map["documents"]["prior_consumption"] == m["baseline"]["current1146"], "Adopter complete hydrated input role prior_consumption")
    require(n40_adopter_input_map["documents"]["union_providers"] == m["baseline"]["actual205"], "Adopter complete hydrated input role union_providers")
    require(n40_adopter_input_map["documents"]["union_adoption"] == m["baseline"]["held_native38_type1_adoption"], "Adopter complete hydrated input role union_adoption")
    require(n40_adopter_input_map["documents"]["union_ratification"] == m["baseline"]["held_native38_type1_ratification"], "Adopter complete hydrated input role union_ratification")
    require(n40_adopter_input_map["documents"]["current_manifest"] == m["baseline"]["native39_original_manifest"], "Adopter complete hydrated input role current_manifest")
    require(n40_adopter_result["schema"] == json.loads("\"P196_FINITE196_NATIVE39_ADOPTION_BUILDER_RESULT_V1\""), "adopter_result.schema")
    require(n40_adopter_result["status"] == json.loads("\"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION\""), "adopter_result.status")
    require(n40_adopter_result["complete_batch"] == json.loads("true"), "adopter_result.complete_batch")
    require(n40_adopter_result["execution"] == json.loads("{\"observer\":0,\"native\":0,\"provider\":0,\"source\":0,\"driver\":0,\"original_endpoints\":0,\"refs\":0,\"writes\":0}"), "adopter_result.execution")
    require(n40_adopter_result["validation"] == json.loads("{\"current_comparisons\":1429,\"current_findings\":[],\"retained_native38_complete_validation\":true}"), "adopter_result.validation")
    require(n40_adopter_result["counts"] == n40_adopter_receipt["counts"], "Actual data-only counts match receipt")
    require(n40_adopter_result["counts"] == json.loads("{\"original_runtime_providers\":203,\"prior_providers\":205,\"admitted\":3,\"providers\":208,\"entered\":6,\"rejected\":3,\"source_rejected\":3,\"held_source_objects\":0,\"held_source_object_bytes\":0,\"uninvoked\":0,\"unresolved\":0,\"no_source_entry\":0,\"exclusions\":1152,\"new_public_types\":5,\"new_ordered_audits\":5,\"total_object_bytes\":119365528,\"held_source_consumption_delta\":0}"), "Exact data-only adoption partition")
    require(n40_adopter_receipt["actual_data_adopter_invocations"] == json.loads("1"), "adopter_receipt.actual_data_adopter_invocations")
    require(n40_adopter_receipt["observer_native_source_type_original_endpoint_replays"] == json.loads("0"), "adopter_receipt.observer_native_source_type_original_endpoint_replays")
    require(n40_adopter_receipt["automatic_retry_allowed"] == json.loads("false"), "adopter_receipt.automatic_retry_allowed")
    require(n40_adopter_result["documents"]["adoption"]["pin"] == n40_adopter_receipt["documents"]["adoption"] == n40_ratification39["actual_authority"]["adoption"] == m["baseline"]["native39_adoption"], "Whole actual output identity adoption")
    require(n40_adopter_result["documents"]["adoption"]["data"] == n40_adoption39, "Whole actual output data adoption")
    require(n40_adopter_result["documents"]["adoption"]["raw"] == get_blob(m["baseline"]["native39_adoption"]).decode("utf-8") and json.loads(n40_adopter_result["documents"]["adoption"]["raw"]) == n40_adoption39, "Whole actual output raw text adoption")
    require(n40_adopter_result["documents"]["current"]["pin"] == n40_adopter_receipt["documents"]["current"] == n40_ratification39["actual_authority"]["current"] == m["baseline"]["current1152"], "Whole actual output identity current")
    require(n40_adopter_result["documents"]["current"]["data"] == n40_current1152, "Whole actual output data current")
    require(n40_adopter_result["documents"]["current"]["raw"] == get_blob(m["baseline"]["current1152"]).decode("utf-8") and json.loads(n40_adopter_result["documents"]["current"]["raw"]) == n40_current1152, "Whole actual output raw text current")
    require(n40_adopter_result["documents"]["providers"]["pin"] == n40_adopter_receipt["documents"]["providers"] == n40_ratification39["actual_authority"]["providers"] == m["baseline"]["actual208"], "Whole actual output identity providers")
    require(n40_adopter_result["documents"]["providers"]["data"] == providers40, "Whole actual output data providers")
    require(n40_adopter_result["documents"]["providers"]["raw"] == get_blob(m["baseline"]["actual208"]).decode("utf-8") and json.loads(n40_adopter_result["documents"]["providers"]["raw"]) == providers40, "Whole actual output raw text providers")
    require(n40_postcheck["entry"] == m["baseline"]["native39_adopter_entry"], "postcheck exact pin entry")
    require(n40_postcheck["result"] == m["baseline"]["native39_adopter_result"], "postcheck exact pin result")
    require(n40_postcheck["comparisons"] == json.loads("21"), "postcheck.comparisons")
    require(n40_postcheck["findings"] == json.loads("[]"), "postcheck.findings")
    require(n40_postcheck["actual_builder_invocations"] == json.loads("1"), "postcheck.actual_builder_invocations")
    require(len(n40_postcheck["checks"]) == 21 and all(r["ok"] is True for r in n40_postcheck["checks"]), "All21 independent Root postchecks passed")
    require(n40_adoption39["global_status"] == json.loads("{\"Decimal196Conjecture\":\"OPEN\",\"unrestricted_original_no_finite_DFA\":\"OPEN\",\"actual_certificate\":\"NONE\"}"), "No original196 or unrestricted-DFA mathematical promotion")
    providers = providers40["providers"]
    # Exact physical publication of actual208/current1152 and the Native39 ratification.
    authority_readback39 = json.loads(get_blob(m["baseline"]["native39_adoption_checkpoint_readback"]))
    require(authority_readback39["status"] == "ALL_PATHS_MATCH" and authority_readback39["mismatches"] == 0 and
        authority_readback39["commit"] == m["baseline"]["native39_adoption_checkpoint"] == "fb3cb6773aceedc891e05fce494fe2872992a7fb" and
        authority_readback39["tree"] == "93497a27d9876f0c5a01ae2aa96ed56cd4e9261a" and authority_readback39["parent"] == "2d275347b68ac5d5ede38dd249cdd21a793d28d3" and
        authority_readback39["paths"] == len(authority_readback39["checks"]) == 23 and all(x["matched"] is True for x in authority_readback39["checks"]),
        "Actual208 provider/current/adoption/ratification physical checkpoint is exact")
    authority_rows39 = {x["path"]:x for x in authority_readback39["checks"]}
    authority_paths39 = json.loads("{\"ACTUAL208_PROVIDERS.json\":{\"git_blob\":\"5c02bc85ea89d156b13a87a9adda8f4354e00a81\",\"bytes\":1022569,\"sha256\":\"3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44\"},\"CURRENT1152.json\":{\"git_blob\":\"7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e\",\"bytes\":59061,\"sha256\":\"ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103\"},\"ADOPTION.json\":{\"git_blob\":\"8843d99bc6258ca00f6188f90d9ddbd5f164b9b7\",\"bytes\":168480,\"sha256\":\"9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc\"},\"ROOT_RATIFICATION.json\":{\"git_blob\":\"145036d268356df02364348933ddbc81fd285c4a\",\"bytes\":3110,\"sha256\":\"05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860\"},\"ENTRY.json\":{\"git_blob\":\"b597c7a31f0448337f86b14f45d2128fecf86619\",\"bytes\":1939,\"sha256\":\"23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad\"},\"RECEIPT.json\":{\"git_blob\":\"048989df316e58a1756ade2fd81563e79a0920db\",\"bytes\":2568,\"sha256\":\"06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76\"},\"POSTCHECK.json\":{\"git_blob\":\"08e643da1e9bc377827f431467da48ddf7ca5812\",\"bytes\":2014,\"sha256\":\"624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442\"}}")
    for authority_path39,authority_pin39 in authority_paths39.items():
        require(authority_rows39["research/checkpoints/494839-finite196-native39/adopter/"+authority_path39]["sha"] == authority_pin39["git_blob"],
            "Exact physically published Native39 authority "+authority_path39)

    # Seven fresh source/type/API/peer tuples under actual208/current1152.
    fresh_targets40 = json.loads("[{\"index\":0,\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"relative_source\":\"P196/OriginalMotifScalarCoreProjection.lean\",\"source\":{\"git_blob\":\"a13683877d76d078765c370739905086a4bf05af\",\"bytes\":13022,\"sha256\":\"d3d7c1439282f6dbfae584455505ccceea9c4c126c8bf193178df9cbc624d9b3\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"P196.OriginalMotifZeroDefectCommutation\"],\"audits\":[\"P196.OriginalMotifScalarCoreProjection.scalarCore\",\"P196.OriginalMotifScalarCoreProjection.scalar_core_edge\",\"P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection\"],\"namespace\":\"P196.OriginalMotifScalarCoreProjection\",\"api\":{\"git_blob\":\"66e2f74305d02d38db09d6602455ebee5534478d\",\"bytes\":75957,\"sha256\":\"96b2017428c89f06cebdbaef6f452fbb9aaf65de420fb204cfd3adc4a3e2ec99\"},\"peer\":{\"git_blob\":\"c2b8c2440a378aa2c566af2e57b1eb7e3a1e10e5\",\"bytes\":5617,\"sha256\":\"ebf1df56a35b43d0da2bdfd2736109efc2384c55af9998f9545b4bd8841e20d4\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarCoreProjection\",\"source\":{\"git_blob\":\"b289cee6ce0db51cd35fabd1a62dc86d3a09aa4f\",\"bytes\":2404,\"sha256\":\"2b250a15cfce8531bb01c457480f87d0c5a1ca522192a00d219aaf2aef8937b0\"},\"relative_source\":\"P196/OriginalMotifScalarCoreProjectionImportedPublicTypes.lean\",\"public_type_count\":3,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarCoreProjection.scalarCore\",\"P196.OriginalMotifScalarCoreProjection.scalar_core_edge\",\"P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":1,\"module\":\"P196.OriginalMotifScalarCoreMiddlePacket\",\"relative_source\":\"P196/OriginalMotifScalarCoreMiddlePacket.lean\",\"source\":{\"git_blob\":\"65f8ad946217be002577d7e350725cadecd9c212\",\"bytes\":15276,\"sha256\":\"eda0cef10d417c16bfe37b2bc5d59aa3cc8c29ddc2a657dcea338deebe878cdf\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarCoreProjection\"],\"audits\":[\"P196.OriginalMotifScalarCoreMiddlePacket.middlePacket\",\"P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit\",\"P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero\"],\"namespace\":\"P196.OriginalMotifScalarCoreMiddlePacket\",\"api\":{\"git_blob\":\"dfd1374d909d7b751c8cec97db11d5ecf14854aa\",\"bytes\":84027,\"sha256\":\"48ac4580efffc678b95b0e8e76e9606e1763aba23fd0cd9a3dc822463cc5132b\"},\"peer\":{\"git_blob\":\"512e715c9885ec3910d00724b9eb06b8750c985f\",\"bytes\":5122,\"sha256\":\"33191d82718de4fdfcb768083ab602c0a9415d61347ee3d1d903cb5de502cd97\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarCoreMiddlePacket\",\"source\":{\"git_blob\":\"73af77b818a68508f459481e2a78a7242c395983\",\"bytes\":1687,\"sha256\":\"ea08ebfa5d4759b445a98946b4174b61a74c78e672c7e0daf30d71fdf6e6df5e\"},\"relative_source\":\"P196/OriginalMotifScalarCoreMiddlePacketImportedPublicTypes.lean\",\"public_type_count\":3,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarCoreMiddlePacket.middlePacket\",\"P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit\",\"P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":2,\"module\":\"P196.OriginalMotifScalarLeftStockPositive\",\"relative_source\":\"P196/OriginalMotifScalarLeftStockPositive.lean\",\"source\":{\"git_blob\":\"f975c2891e3bfb5551d45d1ea899a4db845add7b\",\"bytes\":15697,\"sha256\":\"62b58289eb93c10337028f0085f7fce294d3ebdabbf2b10a6fa351b88afa53e4\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarFlatDebt\",\"P196.OriginalMotifStrictRightResource\"],\"audits\":[\"P196.OriginalMotifScalarLeftStockPositive.leftStock\",\"P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos\",\"P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos\",\"P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last\"],\"namespace\":\"P196.OriginalMotifScalarLeftStockPositive\",\"api\":{\"git_blob\":\"563658943f5ce1c09fb6f4b922284aa2f58fe2cc\",\"bytes\":80069,\"sha256\":\"595ba4ca5ad0fe213baca3571657dcb3275f5232c46a84ccdcb98b6ff4223b60\"},\"peer\":{\"git_blob\":\"32b63a0226be539d951c9c82b6e55375cd11ba1d\",\"bytes\":8912,\"sha256\":\"eb06da275478a0f22fcc74c9ef071cb108dbcf1dcb44eb20640d0dc0ba431c60\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarLeftStockPositive\",\"source\":{\"git_blob\":\"04f934f4d2b03feb9f9404208d2fdce358661a57\",\"bytes\":1723,\"sha256\":\"fb33624b2709f3defc0691b77a36576611d085633069fb3d3b5bbb14e3bf58b2\"},\"relative_source\":\"P196/OriginalMotifScalarLeftStockPositiveImportedPublicTypes.lean\",\"public_type_count\":4,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarLeftStockPositive.leftStock\",\"P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos\",\"P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos\",\"P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":3,\"module\":\"P196.OriginalMotifScalarPrefixStrip\",\"relative_source\":\"P196/OriginalMotifScalarPrefixStrip.lean\",\"source\":{\"git_blob\":\"17453a16a2ebfcb0e686eda6e6474b6b4d99ab68\",\"bytes\":23188,\"sha256\":\"9230d388f31136fa1931f5330f271a4f07694ef707e38ac49a1bbc1341cec511\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarTwoPrefixObstruction\",\"P196.OriginalMotifSquare\"],\"audits\":[\"P196.OriginalMotifScalarPrefixStrip.scalar_flat_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_growth_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_edge_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.returned_scalar_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_growth_single_stock_boundary\"],\"namespace\":\"P196.OriginalMotifScalarPrefixStrip\",\"api\":{\"git_blob\":\"07e53c07d7f4ad043e08f21202abdfd4bc2d703d\",\"bytes\":187850,\"sha256\":\"7bb8d8283d72af9b576a7a2d3532d0dc41558cc8c7cef3f89c052d1caa78fbad\"},\"peer\":{\"git_blob\":\"777847e5b67d22d5b242b08a31218d4fb714c9cb\",\"bytes\":3933,\"sha256\":\"f254ab426f2b8038e723d8c02f0a76263b6dd17ccbf922c56f6c14309f18e65d\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarPrefixStrip\",\"source\":{\"git_blob\":\"f732a14454c5dcd7323f11af415de20d546b3d88\",\"bytes\":3814,\"sha256\":\"31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1\"},\"relative_source\":\"P196/OriginalMotifScalarPrefixStripImportedPublicTypes.lean\",\"public_type_count\":5,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarPrefixStrip.scalar_flat_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_growth_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_edge_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.returned_scalar_prefix_strip\",\"P196.OriginalMotifScalarPrefixStrip.scalar_growth_single_stock_boundary\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":4,\"module\":\"P196.OriginalMotifScalarPrefixMinimal\",\"relative_source\":\"P196/OriginalMotifScalarPrefixMinimal.lean\",\"source\":{\"git_blob\":\"445d52dfd105f995f017da5082bd09c272e3063e\",\"bytes\":13803,\"sha256\":\"17cf9997cdd3acfdc3f4b47fff5c16bed58981654d4302b149836774b6db4396\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarPrefixStrip\",\"P196.OriginalMotifScalarLeftStockPositive\",\"P196.OriginalMotifSixTwelveAliasSeam\"],\"audits\":[\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_length_two\",\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_room\",\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_single_stock_growth_reduction\"],\"namespace\":\"P196.OriginalMotifScalarPrefixMinimal\",\"api\":{\"git_blob\":\"a407bca52c37d6ecb5db0ab248f956b7737c5468\",\"bytes\":88382,\"sha256\":\"1ecabbb993fe3d6358b98dd6327625fad66112a9e0461668358e0f94fe878e23\"},\"peer\":{\"git_blob\":\"62e45539b6b2a6ccb83289006f01e2a32f17ce9f\",\"bytes\":4368,\"sha256\":\"9132cfcb12f3391c27dff59e219c527c38f561c66f47d47f9e6e985fc428cff9\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarPrefixMinimal\",\"source\":{\"git_blob\":\"3e5f92d252bfd699c30d9f0e1fec379d0ce67519\",\"bytes\":2689,\"sha256\":\"6f53d9d393864fc065d9d996820eba527eb7da10edcb40635ac626c586569a08\"},\"relative_source\":\"P196/OriginalMotifScalarPrefixMinimalImportedPublicTypes.lean\",\"public_type_count\":3,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_length_two\",\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_room\",\"P196.OriginalMotifScalarPrefixMinimal.returned_scalar_single_stock_growth_reduction\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":5,\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"relative_source\":\"P196/OriginalMotifScalarProductiveEscape.lean\",\"source\":{\"git_blob\":\"faa2af11110ca92bf2fbab18422545885cd1a4f4\",\"bytes\":3935,\"sha256\":\"02cfa862e6f6799703b684c4d6a91acbd8db0712a45a54321c5c778172f9bfdc\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifScalarReturnedBirthSign\",\"P196.OriginalMotifScalarAliasLanguage\"],\"audits\":[\"P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape\"],\"namespace\":\"P196.OriginalMotifScalarProductiveEscape\",\"api\":{\"git_blob\":\"7dc1a1b182cceb670447f4ea6a6335a3d7cfe87d\",\"bytes\":38723,\"sha256\":\"dd20fa6a913597fa394aa71789f68a4667d12ba44de6b1590d08757be0ce1f76\"},\"peer\":{\"git_blob\":\"91b77d49d7e7b6a7f09fa2d123a378821f35078e\",\"bytes\":5881,\"sha256\":\"087f8dee575ec332951a3fb4c7c8f2adc95e3494c3b4419487657ba1cbbf6a29\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarProductiveEscape\",\"source\":{\"git_blob\":\"0776e546a529e47e3b8332ebbe8b2abfbad2143f\",\"bytes\":1454,\"sha256\":\"872eab222a53df9baea48ea39f42468aa2c5d5ca0572443887dadeedcab2d859\"},\"relative_source\":\"P196/OriginalMotifScalarProductiveEscapeImportedPublicTypes.lean\",\"public_type_count\":1,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"},{\"index\":6,\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"relative_source\":\"P196/OriginalMotifScalarSuffixCycleCountermodel.lean\",\"source\":{\"git_blob\":\"a09f21e9f19c01ad7745c79f590b59305411356f\",\"bytes\":13321,\"sha256\":\"a1f9f78d2e6fd68cbf727bc642f259799bbfd8faddce43142c1a723ad4ca0bfd\"},\"role\":\"new_guard_source\",\"imports\":[\"P196.OriginalMotifGeometricValue\",\"P196.OriginalMotifScalarRightBirthSign\",\"P196.OriginalMotifCarryBudget\"],\"audits\":[\"P196.OriginalMotifScalarSuffixCycleCountermodel.SuffixEdge\",\"P196.OriginalMotifScalarSuffixCycleCountermodel.remaining_empty_contact_suffix_cycle\"],\"namespace\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"api\":{\"git_blob\":\"0e54816276dc6c9d5e2be57f3df0d8286b4fbc1e\",\"bytes\":76530,\"sha256\":\"f2e35eac3487eac569c9f94cb4e3eadf49f6051c29e546e023e1274d5193de3b\"},\"peer\":{\"git_blob\":\"ca70a8074028bab19eabe2ba53d0f44ee86e1995\",\"bytes\":5580,\"sha256\":\"e126703811fd0e292d54358549fc1cdaaf6a660a866973d45a69915c8f1b9d8a\"},\"public_type_audit\":{\"module\":\"P196.OriginalMotifScalarSuffixCycleCountermodel\",\"source\":{\"git_blob\":\"06537045fb3d5e5508241f79ceabdd1f9afb70c9\",\"bytes\":1428,\"sha256\":\"5768a046e0c588ac67385bdf6219e79f5b2df70892d6433699dd72bf28bf88ab\"},\"relative_source\":\"P196/OriginalMotifScalarSuffixCycleCountermodelImportedPublicTypes.lean\",\"public_type_count\":2,\"structure_field_count\":0,\"audits\":[\"P196.OriginalMotifScalarSuffixCycleCountermodel.SuffixEdge\",\"P196.OriginalMotifScalarSuffixCycleCountermodel.remaining_empty_contact_suffix_cycle\"]},\"evidence_kind\":\"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING\",\"api_source_text_path\":[\"subject\",\"full_source_utf8\"],\"api_driver_text_path\":[\"subject\",\"full_driver_utf8\"],\"api_ordered_audits_path\":[\"ordered_axiom_audits\"],\"peer_status\":\"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE\",\"peer_findings_check\":{\"path\":[\"findings\"],\"expected\":[]},\"peer_identity_layout\":\"SUBJECT\"}]")
    current_consumption40 = json.loads(get_blob(m["baseline"]["current1152"]))
    require(m["build_order"] == fresh_targets40 and m["counts"] == EXPECTED_COUNTS == json.loads("{\"copied_providers\":208,\"copied_object_bytes\":119365528,\"new_sources\":7,\"source_bytes\":98242,\"drivers\":7,\"driver_bytes\":15199,\"public_types\":21,\"ordered_audits\":21}"),
        "Exact fixed seven fresh source and complete public-type targets")
    require(CURRENT_CONSUMED_COUNT == 1152 and current_consumption40["count"] == 1152 and
        m["current_consumption"] == {"authority":m["baseline"]["current1152"],"count":1152,"excluded_source_ids":current_consumption40["excluded_source_ids"]} and
        all(t["source"]["git_blob"] not in current_consumption40["excluded_source_ids"] for t in fresh_targets40),
        "Current1152 exclusions remain exact and every selected source is fresh")
    require(len(providers) == 208 and sum(p["object"]["bytes"] for p in providers) == 119365528 and
        m["current_parent_qualification"] == json.loads("{\"git_blob\":\"63e835ee4e3637b335bb1abf269063d40ce939c1\",\"bytes\":170206,\"sha256\":\"9ed4e1d9a1eec0c2896c7ada274c5e900094640e2f676bfd86810f8a1dadd2c5\"}") and
        m["current_source_metadata_adjuncts"] == json.loads("[{\"git_blob\":\"63e835ee4e3637b335bb1abf269063d40ce939c1\",\"bytes\":170206,\"sha256\":\"9ed4e1d9a1eec0c2896c7ada274c5e900094640e2f676bfd86810f8a1dadd2c5\"},{\"git_blob\":\"9a38cc98f0307d5bef832fa0e51034f24480e3bd\",\"bytes\":21940,\"sha256\":\"a35e3804992d2c78cbaa903391bcba26a426b17489ecf37bd0e7ec68cd390064\"},{\"git_blob\":\"5f5ad5f0285756bc700099a30585aae69e2cabe2\",\"bytes\":7224,\"sha256\":\"5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981\"},{\"git_blob\":\"dc37c485cd1c3b58699aafcd338b2b253db1cb69\",\"bytes\":69351,\"sha256\":\"8396b257fbf558ed0729baac7f103b304e6c48cb867571479bbed96b57697b4e\"}]"),
        "Actual208 existing objects and exact current supplier qualification are retained")

    # Exact additive Nat.succ owner locator; the frozen Strip API and SDK remain literal.
    strip_qualification40 = json.loads(get_blob(json.loads("{\"git_blob\":\"5f5ad5f0285756bc700099a30585aae69e2cabe2\",\"bytes\":7224,\"sha256\":\"5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981\"}")))
    strip_sdk40 = json.loads(get_blob(json.loads("{\"git_blob\":\"0e5eff2e2d1843513b6e2b3400d7caf210fc78ae\",\"bytes\":658209,\"sha256\":\"ac2bb1485a7f2165b989623c2fde4f4c18c12e979acc80e383c55f88692c02a0\"}")))
    strip_owner40 = get_blob(json.loads("{\"git_blob\":\"1ec8c437524df1895fb9df8b53964409934d987a\",\"bytes\":206229,\"sha256\":\"8a8aa790a4be65e5c8987b7d87eab3102af62ad812cc341c1b452341f740cd5c\"}"))
    strip_owner_audit40 = json.loads(get_blob(json.loads("{\"git_blob\":\"dc37c485cd1c3b58699aafcd338b2b253db1cb69\",\"bytes\":69351,\"sha256\":\"8396b257fbf558ed0729baac7f103b304e6c48cb867571479bbed96b57697b4e\"}")))
    require(m["current_generated_SDK_qualification"] == json.loads("{\"git_blob\":\"5f5ad5f0285756bc700099a30585aae69e2cabe2\",\"bytes\":7224,\"sha256\":\"5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981\"}") and
        m["current_generated_SDK_owner_audit"] == json.loads("{\"git_blob\":\"dc37c485cd1c3b58699aafcd338b2b253db1cb69\",\"bytes\":69351,\"sha256\":\"8396b257fbf558ed0729baac7f103b304e6c48cb867571479bbed96b57697b4e\"}") and
        strip_qualification40["status"] == "EXACT_ADDITIVE_GENERATED_OWNER_SELECTOR_CORRECTION" and
        strip_qualification40["subject"] == json.loads("{\"module\":\"P196.OriginalMotifScalarPrefixStrip\",\"source\":{\"git_blob\":\"17453a16a2ebfcb0e686eda6e6474b6b4d99ab68\",\"bytes\":23188,\"sha256\":\"9230d388f31136fa1931f5330f271a4f07694ef707e38ac49a1bbc1341cec511\"},\"driver\":{\"git_blob\":\"f732a14454c5dcd7323f11af415de20d546b3d88\",\"bytes\":3814,\"sha256\":\"31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1\"},\"API\":{\"git_blob\":\"07e53c07d7f4ad043e08f21202abdfd4bc2d703d\",\"bytes\":187850,\"sha256\":\"7bb8d8283d72af9b576a7a2d3532d0dc41558cc8c7cef3f89c052d1caa78fbad\"},\"peer\":{\"git_blob\":\"777847e5b67d22d5b242b08a31218d4fb714c9cb\",\"bytes\":3933,\"sha256\":\"f254ab426f2b8038e723d8c02f0a76263b6dd17ccbf922c56f6c14309f18e65d\"}}") and
        strip_qualification40["historical_SDK_document"] == json.loads("{\"git_blob\":\"0e5eff2e2d1843513b6e2b3400d7caf210fc78ae\",\"bytes\":658209,\"sha256\":\"ac2bb1485a7f2165b989623c2fde4f4c18c12e979acc80e383c55f88692c02a0\"}"),
        "Current Strip SDK locator qualification binds the exact unchanged source driver API peer")
    require(strip_sdk40["generated_declaration_bindings"][3] == strip_qualification40["before_binding"] and
        strip_sdk40["generated_declaration_bindings"][3]["name"] == "Nat.succ" and
        strip_sdk40["generated_declaration_bindings"][3]["contract_index"] == 9 and
        strip_sdk40["contracts"][9]["qualified_name"] == "List.length_pos_iff",
        "Historical SDK selector finding is preserved exactly")
    strip_corrected_binding40 = dict(strip_sdk40["generated_declaration_bindings"][3])
    strip_corrected_binding40["contract_index"] = 13
    require(strip_corrected_binding40 == strip_qualification40["corrected_binding"] and
        strip_sdk40["contracts"][13] == strip_qualification40["exact_unchanged_owner_contract"] and
        strip_sdk40["contracts"][13]["name"] == strip_corrected_binding40["owner"] == "Nat" and
        strip_sdk40["contracts"][13]["source"] == strip_corrected_binding40["source"] == json.loads("{\"git_blob\":\"1ec8c437524df1895fb9df8b53964409934d987a\",\"bytes\":206229,\"sha256\":\"8a8aa790a4be65e5c8987b7d87eab3102af62ad812cc341c1b452341f740cd5c\"}"),
        "Only the generated-owner array locator changes to exact Nat contract13")
    strip_owner_contract40 = strip_sdk40["contracts"][13]
    require(strip_owner40[strip_owner_contract40["source_start_byte"]:strip_owner_contract40["source_end_byte"]].decode("utf-8") == strip_owner_contract40["full_declaration"],
        "Complete official Nat owner byte extent remains exact")
    check(strip_owner_contract40["full_declaration"].encode("utf-8"), strip_owner_contract40["declaration_identity"],
        "Complete official Nat declaration identity")
    check(strip_owner_contract40["full_header"].encode("utf-8"), strip_owner_contract40["header_identity"],
        "Complete official Nat header identity")
    require(strip_owner_audit40["status"] == "BOUNDED_SELECTOR_AUDIT_CLOSED_WITH_EXACT_STRIP_ADJUNCT" and
        strip_owner_audit40["comparisons"] == 261 and strip_owner_audit40["total_generated_bindings"] == 82 and
        strip_owner_audit40["selector_findings_after_qualification"] == [] and
        strip_qualification40["findings_after_qualification"] == [],
        "All seven current generated owner selectors use the exact qualified locator")

    available = {p["module"] for p in providers}
    require(len(available) == EXPECTED_COUNTS["copied_providers"], "Unique qualified provider modules")
    targets = m["build_order"]
    require(len(targets) == EXPECTED_COUNTS["new_sources"] and
        len({t["source"]["git_blob"] for t in targets}) == EXPECTED_COUNTS["new_sources"],
        "Complete fresh source identities")
    verified = []
    for index, target in enumerate(targets):
        require(target["index"] == index and target["role"] == "new_guard_source",
            "Only fresh source roles")
        module = target["module"]
        require(re.fullmatch(r"P196\.[A-Za-z0-9_.]+", module) is not None and
            module not in available and
            target["relative_source"] == module.replace(".", "/") + ".lean",
            "Fresh exact source module path")
        require(target["source"]["git_blob"] not in
            m["current_consumption"]["excluded_source_ids"], "No old source entry")
        require(all(i in available or i in OFFICIAL_SDK_MODULES for i in target["imports"]),
            "Topological qualified import closure")
        source = get_blob(target["source"])
        driver = get_blob(target["public_type_audit"]["source"])
        require(imports_of(source) == target["imports"], "Exact source import text")
        require(imports_of(driver) == [module], "Driver imports only its reviewed source")
        require(target["public_type_audit"]["relative_source"] ==
            module.replace(".", "/") + "ImportedPublicTypes.lean", "Exact driver path")
        api = json.loads(get_blob(target["api"]))
        peer = json.loads(get_blob(target["peer"]))
        require(api["subject"]["module"] == module and api["subject"]["source"] == target["source"] and
            api["subject"]["driver"] == target["public_type_audit"]["source"],
            "Whole source and driver API identities")
        require(select_path(api, target["api_source_text_path"]).encode("utf-8") == source and
            select_path(api, target["api_driver_text_path"]).encode("utf-8") == driver,
            "Whole original source and complete driver bytes")
        require(target["peer_identity_layout"] in ("SUBJECT", "TOP_LEVEL"), "Exact peer identity layout")
        peer_identity = peer if target["peer_identity_layout"] == "TOP_LEVEL" else peer["subject"]
        require(peer["status"] == target["peer_status"] and
            select_path(peer, target["peer_findings_check"]["path"]) ==
            target["peer_findings_check"]["expected"] and
            peer_identity["source"] == target["source"] and
            peer_identity["driver"] == target["public_type_audit"]["source"] and
            peer_identity["API"] == target["api"], "Independent exact source/type peer")
        require(len(api["public_types"]) == target["public_type_audit"]["public_type_count"] and
            select_path(api, target["api_ordered_audits_path"]) == target["audits"], "Complete reviewed public types and audits")
        source_names = re.findall(r"(?m)^#print axioms\s+([^\s]+)", source.decode("utf-8"))
        source_names = [s if "." in s else target["namespace"] + "." + s for s in source_names]
        driver_names = re.findall(r"(?m)^#print axioms\s+([^\s]+)", driver.decode("utf-8"))
        require(source_names == driver_names == target["audits"] ==
            target["public_type_audit"]["audits"], "Exact ordered source/type audit text")
        forbidden = r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:axiom|constant)\b)"
        require(re.search(forbidden, source.decode("utf-8")) is None and
            re.search(forbidden, driver.decode("utf-8")) is None,
            "No admitted proof, custom axiom or native_decide in fresh code")
        require(m["public_type_audits_by_module"][module] == target["public_type_audit"],
            "Exact one full-type driver per source")
        verified.append({"module": module, "source": target["source"],
            "driver": target["public_type_audit"]["source"],
            "API": target["api"], "peer": target["peer"]})
        available.add(module)
    require(sum(t["public_type_audit"]["public_type_count"] for t in targets) == EXPECTED_COUNTS["public_types"] and
        sum(len(t["audits"]) for t in targets) == EXPECTED_COUNTS["ordered_audits"] and
        sum(t["source"]["bytes"] for t in targets) == EXPECTED_COUNTS["source_bytes"] and
        sum(t["public_type_audit"]["source"]["bytes"] for t in targets) == EXPECTED_COUNTS["driver_bytes"] and
        len(m["public_type_audits_by_module"]) == EXPECTED_COUNTS["drivers"],
        "Frozen complete type, audit, source and driver counts")
    (OUT / "MANIFEST.json").write_bytes(raw)
    save(OUT / "INPUTS_VERIFIED.json", {"manifest": MANIFEST_PIN,
        "baseline": m["baseline"], "verified": verified, "counts": m["counts"],
        "excluded_source_count": CURRENT_CONSUMED_COUNT, "prior_qualification_scope_unchanged": True,
        "old_source_type_provider_invocations": 0, "old_original_endpoint_requests": 0})
    CURRENT_MANIFEST = m
    return m, providers


def restore_qualified(m, providers, imports):
    ready, restored = {}, []
    modules = {p["module"] for p in providers}
    for p in providers:
        name = p["module"]
        require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name) is not None,
            "Safe qualified module path")
        require(all(i in modules or i in OFFICIAL_SDK_MODULES for i in p["imports"]),
            "Closed baseline imports")
        source = get_blob(p["source"])
        require(imports_of(source) == p["imports"], "Qualified source import identity")
        raw = get_blob(p["object"])
        dest = imports / (name.replace(".", "/") + ".olean")
        require(not dest.exists(), "No prior object replacement")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        dest.chmod(0o444)
        check(dest.read_bytes(), p["object"], "Copied original qualified object")
        ready[name] = {"source": p["source"], "object": p["object"],
            "origin": "COPIED_ACTUAL208_EXISTING_SCOPE_NO_REEXECUTION"}
        restored.append({"module": name, "source": p["source"], "object": p["object"],
            "imports": p["imports"], "qualification":
                {k: p[k] for k in ("status", "kind", "qualification") if k in p},
            "provider_compiler_invocations": 0, "prior_type_reexecutions": 0})
    require(len(ready) == len(restored) == EXPECTED_COUNTS["copied_providers"] and
        sum(r["object"]["bytes"] for r in restored) == EXPECTED_COUNTS["copied_object_bytes"],
        "Exact copied objects with original qualification scopes")
    save(OUT / "RESTORED_QUALIFIED.json", {"authority": m["baseline"],
        "providers": restored, "provider_count": EXPECTED_COUNTS["copied_providers"],
        "object_bytes": EXPECTED_COUNTS["copied_object_bytes"],
        "provider_compiler_invocations": 0, "prior_type_reexecutions": 0,
        "old_original_endpoint_requests": 0, "old_archive_downloads": 0})
    return ready

def main():
    OUT.mkdir(exist_ok=False)
    INPUTS.mkdir(exist_ok=False)
    activation_guard()
    m, providers = validate_inputs()
    preflight = publish_blob(encode_json({"schema": "P196_FINITE196_NATIVE40_WRITE_PREFLIGHT_V1",
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "source_invocations": 0}))
    save(OUT / "EVIDENCE_WRITE_PREFLIGHT.json", preflight)
    imports = OUT.parent / ("finite196-native40-imports-" + os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready = restore_qualified(m, providers, imports)
    lean = install_runtime(m)
    results, uninvoked, type_results = [], [], []
    for index, target in enumerate(m["build_order"]):
        blocked = [i for i in target["imports"] if i not in OFFICIAL_SDK_MODULES and i not in ready]
        if blocked:
            folder = OUT / ("source_" + str(index))
            folder.mkdir(exist_ok=False)
            row = {"index": index, "module": target["module"], "source": target["source"],
                "status": "EXPLICIT_UNINVOKED", "blocked_imports": blocked,
                "compiler_invocations": 0}
            save(folder / "UNINVOKED.json", row)
            uninvoked.append(row)
            continue
        for name in target["imports"]:
            if name in ready:
                check((imports / (name.replace(".", "/") + ".olean")).read_bytes(),
                    ready[name]["object"], "Unchanged exact dependency " + name)
        receipt = invoke_original_guard(target, m["limits"], lean, imports, index)
        final = {"index": index, "module": target["module"], "source": target["source"],
            "original": receipt, "status": receipt["status"], "usable_fresh_object": False,
            "historical_object_reused": False, "historical_registry_or_ledger_writes": 0}
        if receipt["status"] == "PASS":
            dest = install_fresh_object(target, receipt, imports, index)
            audit = import_type_audit(target["public_type_audit"], m["limits"], lean,
                imports, "source_" + str(index) + "_public_types")
            final["imported_type_audit"] = audit
            type_results.append(audit)
            check(dest.read_bytes(), receipt["candidate_object"], "Object unchanged by type audit")
            if audit["status"] == "PASS":
                final["usable_fresh_object"] = True
                ready[target["module"]] = {"source": target["source"],
                    "object": receipt["candidate_object"], "origin": "FRESH_SOURCE_AND_TYPE_PASS"}
            else:
                final["status"] = "IMPORT_TYPE_AUDIT_REJECTED"
                dest.unlink()
        save(OUT / ("source_" + str(index)) / "QUALIFIED_RECEIPT.json", final)
        emit_cloud_files(OUT / ("source_" + str(index)))
        results.append(final)
    require(sum(r["original"]["dependency_cache_compiler_invocations"] for r in results) == 0 and
        sum(r["original"]["new_guard_source_compiler_invocations"] for r in results) == len(results) and
        len(results) + len(uninvoked) == EXPECTED_COUNTS["new_sources"] and
        len(type_results) == sum(r["original"]["status"] == "PASS" for r in results),
        "One original source/type gate per entered identity")
    save(OUT / "BATCH_RECEIPT.json", {"schema": "P196_FINITE196_NATIVE40_BATCH_RECEIPT_V1",
        "manifest": MANIFEST_PIN, "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "head": os.environ["GITHUB_SHA"], "results": results, "uninvoked": uninvoked,
        "type_results": type_results, "source_compiler_invocations": len(results),
        "imported_type_compiler_invocations": len(type_results),
        "prior_provider_compiler_invocations": 0, "prior_type_reexecutions": 0,
        "old_original_endpoint_requests": 0, "automatic_retry_allowed": False})
    return 0 if len(results) == EXPECTED_COUNTS["new_sources"] and all(r["usable_fresh_object"] for r in results) else 1


def preserve_current_evidence(exit_code):
    rows, pending, pending_bytes, raw_tree = [], [], 0, None
    def flush():
        nonlocal pending, pending_bytes, raw_tree
        if not pending:
            return
        payload = {"tree": pending}
        if raw_tree is not None:
            payload["base_tree"] = raw_tree
        raw_tree = write_api("git/trees", payload)["sha"]
        PUBLICATION_COUNTS["tree_creates"] += 1
        pending, pending_bytes = [], 0
    known = {MANIFEST_PIN["git_blob"]}
    if CURRENT_MANIFEST is not None:
        for t in CURRENT_MANIFEST["build_order"]:
            known.add(t["source"]["git_blob"])
            known.add(t["public_type_audit"]["source"]["git_blob"])
    for path in sorted(OUT.rglob("*")):
        if not path.is_file():
            continue
        relative = str(path.relative_to(OUT))
        require(relative and not any(x in ("", ".", "..") for x in relative.split("/")),
            "Safe current evidence path")
        raw = path.read_bytes()
        pin = identity(raw)
        row = {"path": relative, "pin": pin}
        entry = {"path": relative, "mode": "100644", "type": "blob"}
        if pin["git_blob"] in known:
            entry["sha"] = pin["git_blob"]
        else:
            try:
                if b"\0" in raw:
                    raise UnicodeError("binary")
                content = raw.decode("utf-8", errors="strict")
                candidate = dict(entry, content=content)
                if len(json.dumps(candidate, ensure_ascii=False).encode("utf-8")) > 2500000:
                    entry["sha"] = publish_blob(raw)["git_blob"]
                else:
                    entry = candidate
            except UnicodeError:
                entry["sha"] = publish_blob(raw)["git_blob"]
        size = len(json.dumps(entry, ensure_ascii=False).encode("utf-8"))
        if pending and pending_bytes + size > 3000000:
            flush()
        pending.append(entry)
        pending_bytes += size
        rows.append(row)
    flush()
    require(raw_tree is not None, "Evidence tree exists")
    actual = api_json("/repos/" + REPO + "/git/trees/" + raw_tree + "?recursive=1")
    require(actual.get("truncated") is False, "Complete native evidence tree")
    got = {x["path"]: x for x in actual["tree"] if x["type"] == "blob"}
    require(set(got) == {r["path"] for r in rows}, "All current evidence paths preserved")
    for r in rows:
        require(got[r["path"]]["sha"] == r["pin"]["git_blob"] and
            got[r["path"]]["mode"] == "100644" and
            got[r["path"]].get("size") == r["pin"]["bytes"], "Exact evidence tree pins")
    inventory = {"schema": "P196_FINITE196_NATIVE40_ORIGINAL_MEMBER_INVENTORY_V1",
        "status": "ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "head": os.environ["GITHUB_SHA"],
        "native_exit_code": exit_code, "raw_tree": raw_tree, "files": rows,
        "file_count": len(rows), "unique_blob_count": len({r["pin"]["git_blob"] for r in rows}),
        "total_bytes": sum(r["pin"]["bytes"] for r in rows),
        "prior_provider_binaries_in_current_artifact": 0,
        "prior_provider_qualification_unchanged": True}
    inventory_raw = encode_json(inventory)
    (OUT / "INVENTORY.json").write_bytes(inventory_raw)
    inventory_pin = publish_blob(inventory_raw)
    result = {"schema": "P196_FINITE196_NATIVE40_RESULT_V1",
        "status": "PASS" if exit_code == 0 else "NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "head": os.environ["GITHUB_SHA"],
        "attempt": 1, "run_number": 1, "native_exit_code": exit_code,
        "manifest": MANIFEST_PIN, "controller": identity(Path(__file__).read_bytes()),
        "inventory": inventory_pin, "raw_tree": raw_tree, "members": len(rows),
        "publication_counts": dict(PUBLICATION_COUNTS),
        "git_ref_changes": 0, "old_original_endpoint_requests": 0,
        "native_qualification": "Only actual source PASS plus full-type PASS is eligible for adoption."}
    result_raw = encode_json(result)
    (OUT / "RESULT.json").write_bytes(result_raw)
    result_pin = publish_blob(result_raw)
    print("P196_FINITE196_NATIVE40_RESULT " + json.dumps(
        {"pin": result_pin, "result": result}, sort_keys=True), flush=True)

if __name__ == "__main__":
    exit_code = 1
    try:
        exit_code = main()
    except Exception as exc:
        if OUT.exists():
            save(OUT / "CONTROLLER_FAILURE.json", {"error_type": type(exc).__name__,
                "message": str(exc), "traceback": traceback.format_exc(),
                "automatic_retry_allowed": False,
                "consumed_markers": sorted(str(p.relative_to(OUT)) for p in
                    OUT.glob("source_*/SOURCE_CONSUMED.json"))})
            if CURRENT_MANIFEST is not None:
                for i, target in enumerate(CURRENT_MANIFEST["build_order"]):
                    folder = OUT / ("source_" + str(i))
                    if not (folder / "SOURCE_CONSUMED.json").exists() and not (folder / "UNINVOKED.json").exists():
                        folder.mkdir(exist_ok=True)
                        save(folder / "UNINVOKED.json", {"module": target["module"],
                            "source": target["source"], "status": "EXPLICIT_UNINVOKED",
                            "reason": "Controller stopped before this source entry",
                            "compiler_invocations": 0})
        print("P196_FINITE196_CONTROLLER_ERROR " + str(exc), flush=True)
    finally:
        if OUT.exists():
            try:
                preserve_current_evidence(exit_code)
            except Exception as exc:
                print("P196_FINITE196_PRESERVATION_ERROR " + str(exc), flush=True)
                exit_code = 1
    sys.exit(exit_code)
