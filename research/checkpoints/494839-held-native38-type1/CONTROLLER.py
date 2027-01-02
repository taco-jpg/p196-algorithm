#!/usr/bin/env python3
"""Import two immutable held Native38 source objects with their corrected complete type drivers; never compile either source."""
import base64, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
WORKFLOW_PATH=".github/workflows/research-494839-held-native38-type1-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-held-native38-type1"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
MANIFEST_PIN={"git_blob":"42a4b9efd31f659599e01c8f33f90311ac37ba42","bytes":52510,"sha256":"55fe261ba40f988ce490ee04038c19f242f2bdf3da0b8881a64fa5dd49d52e0b"}
EXPECTED_COUNTS={"copied_providers":42,"copied_object_bytes":38886464,"held_subjects":2,"held_object_bytes":2528296,"new_sources":0,"drivers":2,"driver_bytes":2768,"public_types":2,"structure_fields":0,"ordered_audits":2,"source_consumption_delta":0}
CURRENT_CONSUMED_COUNT=1146
EXPECTED_RUNTIME=json.loads(r"""{"hydration_pin":{"git_blob":"d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba","bytes":1367,"sha256":"51ceb93ebbdd9b9362a0b2d47d30c9e21f89e8f44a94de5ae03c87d9869c4f2a"},"original_result_pin":{"git_blob":"770e671f24a4684ec3a45cb271126d7339249a75","bytes":12685,"sha256":"dad2967eeb63c15bde943fe309cc19781e9f6df2b4790840d19d468471688174"},"version":"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)","archive":{"bytes":343842845,"filename":"OFFICIAL_LEAN_4_19_0.tar.zst","sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe","source":"same single official release download"},"official_asset_id":250981932,"official_url":"https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst","executable":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"},"stdlib":"Supplied by the exact official archive; no external package build is required by this selected import cone."}""")
OFFICIAL_SDK_MODULES=("Std","Lean","Lean.Elab.Tactic.Omega")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-held-native38-type1-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("held-native38-type1-inputs-"+os.environ["GITHUB_RUN_ID"])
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
        "User-Agent": "p196-held-native38-type1-evidence"})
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
    require(a["schema"] == "P196_HELD_NATIVE38_TYPE1_ACTIVATION_V1" and
        a["status"] == "ROOT_ACTIVATED_HELD_SOURCE_FULL_TYPE_ONLY", "Exact activation")
    require(a["controller"] == identity(Path(__file__).read_bytes()), "Executed controller pin")
    require(a["manifest"] == MANIFEST_PIN, "Frozen manifest pin")
    require(a["automatic_retry_allowed"] is False, "No automatic compiler retry")
    require(a["source_count"]==0 and a["full_public_type_count"]==2 and
        a["ordered_audit_count"]==2 and a["prior_provider_compiler_invocations_authorized"]==0,
        "Zero source and exact corrected-type activation scope")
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
    require(release["status"] == "ROOT_RELEASED_FIXED_HELD_TYPE_ONLY_BATCH" and
        release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN and
        release["workflow"] == a["workflow"] and release["peer"] == a["peer"],
        "Reviewed frozen Root release")
    peer = json.loads(get_blob(a["peer"]))
    require(peer["status"] == "CLOSED_HELD_NATIVE38_TYPE1_CONTROL" and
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


def validate_held_subject(m, s, adoption, observation, readback, initial, inventory):
    i=s["index"];module=s["module"];target=s["original_target"];d=s["corrected_type_descriptor"]
    e=s["complete_subject_evidence"];held=s["complete_held_record"]
    require(i in (0,1) and s["role"]=="held_source_type_only" and
        adoption["selected_source_evidence"][i]==e and adoption["held_source_objects"][i]==held,
        "Exact adopted original held evidence, separate from current qualification")
    require(e["index"]==i and e["module"]==module and e["source"]==s["source"] and
        e["driver"]==s["original_driver"] and e["driver"]!=d["source"] and
        e["source_API"]==s["original_source_API"] and e["source_peer"]==s["original_source_peer"] and
        e["original_run"]==m["original_authority"]["origin"] and
        e["required_public_types"]==d["public_type_count"]==1 and
        e["ordered_source_audits"]==e["ordered_type_audits"]==d["audits"] and
        e["imports"]==target["imports"],"Exact original source and rejected-type scope")
    require(e["disposition"]==observation["source_dispositions"][i]==held["disposition"] and
        e["disposition"]["status"]=="SOURCE_PASS_TYPE_REJECTED" and
        e["disposition"]["consumed"] is True and e["disposition"]["admitted"] is False and
        e["disposition"]["held_object"]==s["held_object"]==held["object"] and
        e["original_object"]["pin"]==s["held_object"] and e["original_object"]["admitted"] is False and
        held["admitted"] is False and held["source_consumed"] is True and
        held["source_replay_authorized"] is False,"Held object never becomes a provider before fresh type qualification")
    folder="source_"+str(i);tf=folder+"_public_types"
    rows=[r for r in inventory["files"] if r["path"].startswith(folder+"/") or r["path"].startswith(tf+"/")]
    require(rows==e["original_members"],"Complete original held-source and failed-type member set")
    rb={r["path"]:r for r in initial["checks"]};binary={r["path"]:r for r in readback["binary_checks"]}
    original={}
    for r in rows:
        path=r["path"];pin=r["pin"]
        require(path in rb and rb[path]["pin"]==pin and rb[path]["tree_match"] is True,
            "Every held original member agrees with complete tree readback")
        if path.endswith(".olean"):
            require(path in binary and binary[path]["expected"]==binary[path]["actual"]==pin and
                binary[path]["matched"] is True,"Whole original held binary was decoded and verified")
        else:
            require(rb[path]["text_readback"] is True,"Whole original held text member was verified")
        original[path]=get_blob(pin)
    receipt=json.loads(original[folder+"/RECEIPT.json"])
    qualified=json.loads(original[folder+"/QUALIFIED_RECEIPT.json"])
    old_type=json.loads(original[tf+"/RECEIPT.json"])
    consumed=json.loads(original[folder+"/SOURCE_CONSUMED.json"])
    started=json.loads(original[folder+"/PROCESS_STARTED.json"])
    require(receipt["status"]=="PASS" and receipt["exit_code"]==0 and
        receipt["source"]==s["source"] and receipt["module"]==module and
        receipt["candidate_object"]==s["held_object"] and receipt["adoptable_object"] is True and
        receipt["original_invocations"]==receipt["new_guard_source_compiler_invocations"]==1 and
        receipt["dependency_cache_compiler_invocations"]==0 and
        receipt["historical_object_reused"] is False,
        "Exact original single source PASS receipt and object")
    old_stdout=original[folder+"/STDOUT.txt"];old_stderr=original[folder+"/STDERR.txt"]
    require(receipt["stdout"]=={"bytes":len(old_stdout),"sha256":sha(old_stdout)} and
        receipt["stderr"]=={"bytes":len(old_stderr),"sha256":sha(old_stderr)} and
        audits(old_stdout.decode("utf-8"),d["audits"])==receipt["printed_axioms"]==held["printed_source_axioms"],
        "Original ordered source axioms and complete outputs")
    require(qualified["original"]==receipt and qualified["imported_type_audit"]==old_type and
        qualified["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and qualified["usable_fresh_object"] is False and
        old_type["status"]=="REJECTED" and old_type["exit_code"]!=0 and old_type["source"]==e["driver"] and
        old_type["original_subject_proof_recompilations"]==old_type["accepted_provider_source_invocations"]==0,
        "Original failed type remains failed with no source replay")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["target"]==target and started["source"]==s["source"] and started["module"]==module and
        started["new_guard_source_compiler_invocations"]==1 and started["dependency_cache_compiler_invocations"]==0,
        "Held source consumption stays closed")
    require(identity(original[folder+"/RECEIPT.json"])==held["source_receipt"] and
        identity(original[folder+"/QUALIFIED_RECEIPT.json"])==held["qualified_receipt"] and
        identity(original[tf+"/RECEIPT.json"])==held["type_receipt"],
        "Held authority receipt identities")
    source=get_blob(s["source"]);driver=get_blob(s["corrected_driver"])
    require(source==original[folder+"/SOURCE.lean.txt"] and
        imports_of(source)==target["imports"] and imports_of(driver)==[module] and
        d["module"]==module and d["source"]==s["corrected_driver"] and
        d["relative_source"]==module.replace(".","/")+"ImportedPublicTypes.lean",
        "Literal held source and corrected driver imports")
    api=json.loads(get_blob(s["original_source_API"]))
    peer=json.loads(get_blob(s["original_source_peer"]))
    require(api["subject"]["module"]==module and api["subject"]["source"]==s["source"] and
        api["subject"]["driver"]==s["original_driver"] and
        api["subject"]["full_source_utf8"].encode("utf-8")==source and
        api["subject"]["full_driver_utf8"].encode("utf-8")==original[tf+"/AUDIT.lean.txt"],
        "Original whole source API retains its literal failed driver")
    require(peer["status"]=="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE" and peer["findings"]==[] and
        peer["subject"]["source"]==s["source"] and peer["subject"]["driver"]==s["original_driver"] and
        peer["subject"]["API"]==s["original_source_API"],"Original full source/type peer is preserved")
    require(len(api["public_types"])==1 and api["public_types"][0]==s["complete_public_type"] and
        api["ordered_axiom_audits"]==target["audits"]==d["audits"] and
        api["public_types"][0]["qualified_name"]==m["expected_public_type_names"][i],
        "Complete reviewed public type and audit")
    t=api["public_types"][0]
    require(t["source"]==s["source"] and t["complete_source_type"] in source.decode("utf-8") and
        t["complete_imported_example"] in driver.decode("utf-8") and
        t["complete_imported_example"] in api["subject"]["full_driver_utf8"] and
        identity(t["complete_imported_type"].encode("utf-8"))==t["type_identity"] and
        identity(t["complete_imported_example"].encode("utf-8"))==t["example_identity"],
        "Full public declaration, imported type and example remain literal")
    repair=json.loads(get_blob(s["driver_repair_peer"]));inverse=json.loads(get_blob(s["driver_inverse"]))
    require(repair["status"]=="CLOSED_HELD_TYPE_ONLY_DRIVER_REPAIR_PENDING_NATIVE" and
        repair["findings"]==[] and repair["whole_inverse"]==s["driver_inverse"] and
        repair["source_compiler_invocations"]==repair["type_compiler_invocations"]==
        repair["original_endpoint_requests"]==repair["ref_mutations"]==0,
        "Distinct complete driver-only repair review")
    require(repair["subject"]["items"][i]=={"module":module,"source":s["source"],
        "old_driver":s["original_driver"],"driver":s["corrected_driver"],
        "retained_source_object":s["held_object"]},"Exact corrected driver and retained object peer subject")
    full=repair["full_types"][i]
    require(full["module"]==module and full["source"]==s["source"] and
        full["driver"]==s["corrected_driver"] and full["source_header"]==t["complete_source_type"] and
        full["complete_type"]==full["driver_type"]==t["complete_imported_type"] and
        full["declaration"]==t["qualified_name"] and full["ordered_axiom_audits"]==d["audits"] and
        full["retained_object"]==s["held_object"],"Driver peer preserves the complete public type")
    item=inverse["items"][i]
    require(inverse["source_recompilation"] is False and
        item["module"]==module and item["unchanged_source"]==s["source"] and
        item["retained_object"]==s["held_object"] and item["before"]==s["original_driver"] and
        item["after"]==s["corrected_driver"] and
        item["full_before"].encode("utf-8")==original[tf+"/AUDIT.lean.txt"] and
        item["full_after"].encode("utf-8")==driver and
        item["edit"]=={"before":"open Agent107.FoldedTransducer\n",
            "after":"open Agent107.FoldedTransducer\nopen P196.OriginalForwardImage\n"},
        "Complete one-opening driver inverse")
    edit=item["edit"]
    require(item["full_before"].count(edit["before"])==1 and
        item["full_before"].replace(edit["before"],edit["after"],1)==item["full_after"] and
        item["full_after"].replace(edit["after"],edit["before"],1)==item["full_before"],
        "Exact complete corrected driver reconstruction in both directions")
    source_names=re.findall(r"(?m)^#print axioms\s+([^\s]+)",source.decode("utf-8"))
    source_names=[n if "." in n else s["namespace"]+"."+n for n in source_names]
    driver_names=re.findall(r"(?m)^#print axioms\s+([^\s]+)",driver.decode("utf-8"))
    require(source_names==driver_names==target["audits"]==d["audits"],
        "Exact ordered source/type audit text")
    forbidden=r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:axiom|constant)\b)"
    require(re.search(forbidden,source.decode("utf-8")) is None and
        re.search(forbidden,driver.decode("utf-8")) is None,
        "No admitted proof, custom axiom or native_decide")
    require(d["public_type_count"]==1 and d["structure_field_count"]==0 and len(d["audits"])==1 and
        m["public_type_audits_by_module"][module]==d and
        s["source_compiler_invocations_authorized"]==s["source_consumption_delta"]==0,
        "Fixed complete corrected type-only scope")
    return {"index":i,"module":module,"subject":s,"original_source_receipt":receipt,
        "original_qualified_receipt":qualified,"original_failed_type_receipt":old_type,
        "original_consumed":consumed,"original_started":started,
        "original_source_stdout":old_stdout.decode("utf-8"),"original_source_stderr":old_stderr.decode("utf-8"),
        "source_provenance":e["original_run"],"source_recompilations":0,
        "held_status":"SOURCE_PASS_TYPE_REJECTED_NOT_ADMITTED"}


def validate_inputs():
    global CURRENT_MANIFEST
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_HELD_NATIVE38_TYPE1_MANIFEST_V1" and
        m["status"]=="FIXED_CORRECTED_TYPE_ONLY_READY_FOR_DISTINCT_CONTROL_REVIEW" and
        m["repository"]==REPO and m["checkpoint_root"]==CHECKPOINT_ROOT and
        m["workflow_path"]==WORKFLOW_PATH and m["activation_path"]==ACTIVATION_PATH,
        "Frozen isolated two-object type-only manifest")
    require(m["counts"]==EXPECTED_COUNTS and m["runtime"]==EXPECTED_RUNTIME and
        tuple(m["official_sdk_modules"])==OFFICIAL_SDK_MODULES and
        m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
        "Exact type-only counts, runtime and limits")
    require("build_order" not in m and EXPECTED_COUNTS["new_sources"]==0 and
        EXPECTED_COUNTS["drivers"]==EXPECTED_COUNTS["held_subjects"]==2 and
        EXPECTED_COUNTS["source_consumption_delta"]==0,
        "No fresh-source entry in held qualification")
    contract=json.loads(get_blob(m["contract"]));authority=m["current_authority"];oa=m["original_authority"]
    require(m["subjects"]==contract["subjects"] and oa==contract["original_authority"] and
        authority==contract["current_authority"]==m["baseline"] and
        m["dependencies"]==contract["dependencies"] and m["counts"]==contract["counts"] and
        contract["boundaries"]=={"old_source_compiler_invocations":0,"accepted_provider_source_invocations":0,
            "old_type_driver_replays":0,"current_corrected_type_invocation_upper_bound":2,
            "source_consumption_delta":0,"held_objects_are_providers":False,
            "unrelated_fresh_sources_allowed":False,"automatic_retry_allowed":False},
        "Reviewed whole held qualification contract and exact authority")
    table=json.loads(get_blob(authority["providers"]));ledger=json.loads(get_blob(authority["consumption"]))
    adoption=json.loads(get_blob(authority["adoption"]));ratification=json.loads(get_blob(authority["ratification"]))
    prior=json.loads(get_blob(authority["prior_providers"]));prior_ledger=json.loads(get_blob(authority["prior_consumption"]))
    prior_adoption=json.loads(get_blob(authority["prior_adoption"]))
    require(table["schema"]=="P196_ACTUAL203_QUALIFIED_PROVIDER_TABLE_V1" and
        table["status"]=="ACTUAL_COMPLETE_FINITE196_NATIVE38_PARTITION_ADOPTED" and
        table["adoption"]==authority["adoption"] and table["current1146"]==authority["consumption"] and
        table["retained_actual198"]==authority["prior_providers"] and len(table["providers"])==203 and
        table["providers"][:198]==prior["providers"] and
        table["providers"][198:]==adoption["source_and_type_admissions"] and
        table["counts"]=={"prior_qualified":198,"new_source_and_type_admissions":5,"providers":203,
            "total_object_bytes":113548136,"new_object_bytes":3997984,
            "new_public_types":17,"new_ordered_audits":17} and
        sum(p["object"]["bytes"] for p in table["providers"])==113548136 and
        len({p["module"] for p in table["providers"]})==203,
        "Exact actual203 authority with first198 whole rows literal")
    require(adoption["schema"]=="P196_FINITE196_NATIVE38_ROOT_ADOPTION_V1" and
        adoption["status"]=="VERIFIED_COMPLETE_NATIVE38_PARTITION" and adoption["findings"]==[] and
        adoption["complete_batch"] is True and adoption["prior_actual198"]==authority["prior_providers"] and
        adoption["prior_adoption"]==authority["prior_adoption"] and
        adoption["original_provider_count"]==198 and adoption["provider_count_after_admission"]==203 and
        adoption["prior_provider_scopes_unchanged"] is True and adoption["provider_recompilations"]==0 and
        adoption["new_original_object_bytes"]==3997984 and
        adoption["held_source_recompilation_authorized"] is False,
        "Closed Native38 complete partial-success adoption")
    require([r["index"] for r in adoption["source_and_type_admissions"]]==[2,3,5,6,7] and
        [r["index"] for r in adoption["held_source_objects"]]==[0,1] and
        [r["index"] for r in adoption["source_rejected_only"]]==[8,9] and
        [r["index"] for r in adoption["uninvoked"]]==[4,10,11] and
        len(adoption["consumed"])==9 and len(adoption["rejected_sources"])==4 and
        adoption["unresolved_sources"]==adoption["no_source_entry"]==[],
        "Complete original partition keeps held, rejected and uninvoked distinct")
    require(ledger["schema"]=="P196_CURRENT_ORIGINAL1146_CONSUMPTION_V1" and
        ledger["status"]=="ROOT_ADOPTED_CURRENT_EXACT1146" and
        ledger["prior_context"]==authority["prior_consumption"] and ledger["prior_count"]==1137 and
        ledger["native38_adoption"]==authority["adoption"] and ledger["count"]==CURRENT_CONSUMED_COUNT==1146 and
        ledger["entered_native38"]==adoption["consumed"] and ledger["entered_native38_count"]==9 and
        ledger["native38_uninvoked"]==adoption["uninvoked"] and
        ledger["excluded_source_ids"]==sorted(set(prior_ledger["excluded_source_ids"])|
            {r["source"]["git_blob"] for r in adoption["consumed"]}) and
        len(set(ledger["excluded_source_ids"]))==1146,
        "Exact existing source consumption; this route adds no source")
    outputs={"adoption":authority["adoption"],"current":authority["consumption"],"providers":authority["providers"]}
    require(ratification["schema"]=="P196_NATIVE38_ROOT_RATIFICATION_V1" and
        ratification["status"]=="ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and
        ratification["actual_authority"]==outputs and
        ratification["prior_authority"]=={"providers198":authority["prior_providers"],
            "current1137":authority["prior_consumption"],"adoption37":authority["prior_adoption"],
            "ratification37":authority["prior_ratification"],"object_bytes":109550152} and
        ratification["admitted"]==adoption["source_and_type_admissions"] and
        ratification["held_source_objects"]==adoption["held_source_objects"] and
        ratification["uninvoked"]==adoption["uninvoked"] and
        ratification["execution"]=={"publisher":1,"native":1,"source":9,"imported_type":7,
            "original_job_log":1,"observer_invocations":1,"observer_completions":1,
            "valid_observations":1,"data_adopter":1},
        "Exact Root ratification and complete original execution history")
    receipt=json.loads(get_blob(authority["adopter_receipt"]));entry=json.loads(get_blob(authority["adopter_entry"]))
    peer=json.loads(get_blob(authority["adopter_peer"]));post=json.loads(get_blob(authority["postcheck"]))
    require(receipt["status"]=="COMPLETED_ONCE_ALL_OUTPUTS_PUBLISHED_AND_READBACK" and
        receipt["outputs"]==outputs and receipt["entry"]==authority["adopter_entry"] and
        receipt["root_peer"]==authority["adopter_peer"] and receipt["postcheck"]==authority["postcheck"] and
        receipt["actual_invocations"]==receipt["complete_results"]==receipt["valid_results"]==1 and
        receipt["source"]==entry["source"]==peer["source"]==ratification["adopter"]["source"] and
        entry["root_peer"]==authority["adopter_peer"] and peer["findings"]==[] and
        post["status"]=="PASS" and post["findings"]==[] and post["outputs"]==outputs and
        ratification["adopter"]["receipt"]==authority["adopter_receipt"] and
        ratification["adopter"]["result"]==receipt["result"],
        "One completed real data adoption, exact distinct peer and postcheck")
    require(adoption["global_status"]==prior_adoption["global_status"] and
        adoption["closed_original_routes"]==prior_adoption["closed_original_routes"] and
        adoption["additional_prior_closed_routes"]==prior_adoption["additional_prior_closed_routes"],
        "Every inherited global and closed-route scope remains literal")
    observation=json.loads(get_blob(oa["observation"]));readback=json.loads(get_blob(oa["complete_member_readback"]))
    initial=json.loads(get_blob(oa["initial_member_readback"]));inventory=json.loads(get_blob(oa["inventory"]))
    custody=json.loads(get_blob(oa["custody"]))
    observer_receipt=json.loads(get_blob(oa["observer_receipt"]));observer_entry=json.loads(get_blob(oa["observer_entry"]))
    observer_peer=json.loads(get_blob(oa["observer_peer"]))
    require(oa["adoption"]==authority["adoption"] and adoption["observer_result"]==oa["observation"] and
        adoption["observer"]==oa["observer_source"] and adoption["observer_plan"]==oa["observer_plan"] and
        adoption["observer_input"]==oa["observer_input"] and adoption["observer_peer"]==oa["observer_peer"] and
        adoption["binary_full_readback"]==oa["complete_member_readback"] and
        table["binary_full_readback"]=={"prior198":prior["binary_full_readback"],
            "native38":oa["complete_member_readback"]},
        "Correct source/result identities and exact outer prior198/native38 binary custody")
    require(observation["status"]=="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        observation["findings"]==[] and observation["comparisons"]==1528 and
        observation["complete_batch"] is True and observation["all_current_members_read"] is True and
        observation["current_member_count"]==121 and observation["admitted_source_count"]==5 and
        observation["admitted_full_types"]==observation["admitted_ordered_audits"]==17 and
        observation["run_id"]==oa["origin"]["run_id"]==53265041620 and
        observation["job_id"]==oa["origin"]["job_id"]==164952460534 and
        observation["head"]==oa["origin"]["head"] and adoption["origin"]==oa["origin"] and
        observation["source_dispositions"]==adoption["source_dispositions"],
        "Closed original Native38 whole partition")
    require(observer_receipt["status"]=="COMPLETED_ONCE" and observer_receipt["findings"]==[] and
        observer_receipt["observation"]==oa["observation"] and observer_receipt["entry"]==oa["observer_entry"] and
        observer_receipt["observer_invocations"]==1 and
        observer_receipt["source"]==observer_entry["source"]==observer_peer["source"]==oa["observer_source"] and
        observer_receipt["plan"]==observer_entry["plan"]==observer_peer["plan"]==oa["observer_plan"] and
        observer_receipt["input"]==observer_entry["input"]==observer_peer["input"]==oa["observer_input"] and
        observer_receipt["peer"]==observer_entry["peer"]==oa["observer_peer"] and
        observer_receipt["origin"]==observer_entry["origin"]==oa["origin"] and
        observer_peer["findings"]==[],"Exact completed observer entry, source, plan, input and peer")
    require(readback["schema"]=="P196_NATIVE38_COMPLETE_ORIGINAL_MEMBER_READBACK_V1" and
        readback["status"]=="ALL_121_ORIGINAL_MEMBERS_WHOLE_BYTE_VERIFIED" and
        readback["origin"]==initial["origin"]==oa["origin"] and
        readback["inventory"]==initial["inventory"]==oa["inventory"] and
        readback["raw_tree"]==initial["raw_tree"]==inventory["raw_tree"] and
        readback["text_readback"]==oa["initial_member_readback"] and
        readback["whole_text_members"]==109 and readback["whole_binary_members"]==12 and
        readback["total_members"]==inventory["file_count"]==121 and
        readback["total_bytes"]==inventory["total_bytes"]==7427868 and
        readback["commit"]==oa["physical_checkpoint"] and
        readback["checkpoint_readback"]==oa["physical_readback"] and
        initial["binary_members_pending_physical_base64_read"]==0,
        "Complete original whole-byte and physical custody")
    require(len(inventory["files"])==len({r["path"] for r in inventory["files"]})==121 and
        sum(r["pin"]["bytes"] for r in inventory["files"])==7427868 and
        len(initial["checks"])==121 and len(readback["binary_checks"])==12 and
        all(r["expected"]==r["actual"] and r["matched"] is True for r in readback["binary_checks"]),
        "All original member identities and decoded binaries")
    require(set(custody["documents"])=={"run","jobs","result","inventory","activation"} and
        set(observation["documents"])==set(custody["documents"])|{"custody"} and
        {k:observation["documents"][k] for k in custody["documents"]}==custody["documents"] and
        observation["documents"]["custody"]==oa["custody"] and
        custody["complete_member_readback"]==oa["complete_member_readback"] and
        custody["physical_checkpoint"]==oa["physical_checkpoint"] and
        custody["physical_path_readback"]==oa["physical_readback"] and
        custody["original_job_log_requests"]==1 and
        custody["source_compiler_invocations_by_custody"]==custody["type_compiler_invocations_by_custody"]==0,
        "Exact five-key original custody plus separate observation custody pin")
    depdoc=json.loads(get_blob(m["dependencies"]));deps=depdoc["providers"];by_name={}
    require(depdoc["schema"]=="P196_NATIVE38_HELD_TWO_TYPE_ONLY_DEPENDENCIES_V1" and
        depdoc["baseline"]==authority["providers"] and
        depdoc["root_imports"]==[{"module":s["module"],"imports":s["original_target"]["imports"]} for s in m["subjects"]] and
        depdoc["count"]==len(deps)==EXPECTED_COUNTS["copied_providers"],
        "Exact selected qualified dependency document")
    held_names={s["module"] for s in m["subjects"]}
    for row in deps:
        p=table["providers"][row["provider_index"]]
        require(p==row["original_qualification"] and p["module"]==row["module"] and
            p["source"]==row["source"] and p["object"]==row["object"] and p["imports"]==row["imports"] and
            row["module"] not in by_name and row["module"] not in held_names,
            "Literal qualified supplier with original scope")
        by_name[row["module"]]=p
    seen=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in seen: return
        require(name in by_name,"Closed isolated dependency graph")
        seen.add(name)
        for parent in by_name[name]["imports"]: visit(parent)
    for s in m["subjects"]:
        for name in s["original_target"]["imports"]: visit(name)
    require(seen==set(by_name) and sum(p["object"]["bytes"] for p in by_name.values())==
        EXPECTED_COUNTS["copied_object_bytes"],"Exact dependency closure and bytes")
    require(len(m["subjects"])==2 and [s["index"] for s in m["subjects"]]==[0,1] and
        len(held_names)==2 and all(s["source"]["git_blob"] in ledger["excluded_source_ids"] for s in m["subjects"]) and
        not any(p["module"] in held_names for p in table["providers"]) and
        sum(s["held_object"]["bytes"] for s in m["subjects"])==EXPECTED_COUNTS["held_object_bytes"] and
        sum(s["corrected_driver"]["bytes"] for s in m["subjects"])==EXPECTED_COUNTS["driver_bytes"],
        "Both consumed source objects remain held outside the provider pool")
    original_records=[validate_held_subject(m,s,adoption,observation,readback,initial,inventory) for s in m["subjects"]]
    repair=json.loads(get_blob(m["subjects"][0]["driver_repair_peer"]))
    defining=repair["PairPath_defining_contract"];binding=repair["provider_binding"]
    require(table["providers"][100]==binding["record"]==by_name[defining["module"]] and
        defining["source"]==binding["record"]["source"] and
        defining["namespace"]=="P196.OriginalForwardImage" and defining["name"]=="PairPath" and
        defining["full_declaration"] in get_blob(defining["source"]).decode("utf-8"),
        "Corrected namespace opening names the existing qualified defining contract")
    (OUT/"MANIFEST.json").write_bytes(raw)
    save(OUT/"HELD_SOURCE_AUTHORITY.json",{"schema":"P196_HELD_NATIVE38_TYPE1_ORIGINAL_AUTHORITY_V1",
        "contract":m["contract"],"original_authority":oa,"subjects":original_records,
        "source_recompilations":0,"held_status":"SOURCE_PASS_TYPE_REJECTED_NOT_ADMITTED"})
    save(OUT/"INPUTS_VERIFIED.json",{"schema":"P196_HELD_NATIVE38_TYPE1_INPUTS_VERIFIED_V1",
        "manifest":MANIFEST_PIN,"contract":m["contract"],"current_authority":authority,
        "original_authority":oa,"dependencies":m["dependencies"],"subjects":m["subjects"],"counts":EXPECTED_COUNTS,
        "all_full_source_and_driver_bytes_verified":True,"source_compiler_invocations_authorized":0,
        "type_compiler_invocations_upper_bound":2,"automatic_retry_allowed":False})
    CURRENT_MANIFEST=m
    return m,[row["original_qualification"] for row in deps]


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
            "origin": "COPIED_ACTUAL203_EXISTING_SCOPE_NO_REEXECUTION"}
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
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    activation_guard()
    m,providers=validate_inputs()
    preflight=publish_blob(encode_json({"schema":"P196_HELD_NATIVE38_TYPE1_WRITE_PREFLIGHT_V1",
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"source_invocations":0,"type_invocations":0}))
    save(OUT/"EVIDENCE_WRITE_PREFLIGHT.json",preflight)
    imports=OUT.parent/("held-native38-type1-isolated-imports-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready=restore_qualified(m,providers,imports)
    lean=install_runtime(m)
    results=[]
    for i,s in enumerate(m["subjects"]):
        d=s["corrected_type_descriptor"];name=s["module"];folder=OUT/("held_"+str(i))
        folder.mkdir(exist_ok=False)
        held=get_blob(s["held_object"]);source=get_blob(s["source"])
        dest=imports/(name.replace(".","/")+".olean")
        require(name not in ready and not dest.exists(),"Held subject has no qualified entry")
        require(all(not (imports/(other["module"].replace(".","/")+".olean")).exists()
            for other in m["subjects"]),"No unrelated held object mounted")
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(held);dest.chmod(0o444)
        check(dest.read_bytes(),s["held_object"],"Exact immutable held object")
        (folder/"HELD_SOURCE.lean.txt").write_bytes(source)
        save(folder/"MOUNTED_HELD.json",{"schema":"P196_HELD_NATIVE38_TYPE1_MOUNT_V1",
            "index":i,"module":name,"source":s["source"],"object":s["held_object"],
            "isolated_object_path":str(dest),"original_authority":m["original_authority"],
            "corrected_driver":d["source"],"qualified_provider":False,
            "source_compiler_invocations":0,"source_consumption_delta":0,
            "exposed_to_unrelated_fresh_sources":False})
        for module,row in ready.items():
            check((imports/(module.replace(".","/")+".olean")).read_bytes(),row["object"],
                "Unchanged qualified dependency before corrected type gate")
        check(dest.read_bytes(),s["held_object"],"Held object immediately before type gate")
        label="held_"+str(i)+"_public_types"
        audit=import_type_audit(d,m["limits"],lean,imports,label)
        check(dest.read_bytes(),s["held_object"],"Held object unchanged by type gate")
        for module,row in ready.items():
            check((imports/(module.replace(".","/")+".olean")).read_bytes(),row["object"],
                "Qualified dependency unchanged by corrected type gate")
        audit_object=OUT/label/"Audit.olean"
        passed=audit["status"]=="PASS"
        if passed:
            require(audit_object.is_file() and audit_object.stat().st_size>0 and
                audit["exit_code"]==0 and audit["source"]==d["source"] and
                audit["public_type_count"]==d["public_type_count"]==1 and
                audit["structure_field_count"]==d["structure_field_count"]==0 and
                audit["original_subject_proof_recompilations"]==0 and
                audit["accepted_provider_source_invocations"]==0,
                "Complete real corrected type PASS")
        require(not list(OUT.glob("source_*/SOURCE_CONSUMED.json")) and
            not list(OUT.glob("source_*/PROCESS_STARTED.json")),"No new source-entry artifacts")
        final={"schema":"P196_HELD_NATIVE38_TYPE1_QUALIFIED_RECEIPT_V1",
            "status":"HELD_SOURCE_AND_CORRECTED_TYPE_PASS_CANDIDATE" if passed else "HELD_TYPE_AUDIT_REJECTED",
            "index":i,"subject":s,"manifest":MANIFEST_PIN,"original_authority":m["original_authority"],
            "source_provenance":s["complete_subject_evidence"]["original_run"],
            "fresh_type_provenance":{"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
                "stage":CURRENT_ACTIVATION["stage_commit"],"attempt":1,"run_number":1},
            "imported_type_audit":audit,
            "type_object":identity(audit_object.read_bytes()) if passed else None,
            "held_source_object_unchanged":True,"qualified_dependency_objects_unchanged":True,
            "admission_candidate":passed,"admitted_by_runner":False,
            "source_compiler_invocations":0,"source_consumption_delta":0,
            "imported_type_compiler_invocations":1,"provider_compiler_invocations":0,
            "old_original_endpoint_requests":0,"automatic_retry_allowed":False}
        save(folder/"QUALIFIED_TYPE_RECEIPT.json",final)
        results.append(final)
        dest.unlink()
    require(len(results)==EXPECTED_COUNTS["held_subjects"]==2,"Complete two-subject type-only partition")
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_HELD_NATIVE38_TYPE1_BATCH_RECEIPT_V1",
        "manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "results":results,"source_compiler_invocations":0,"source_consumption_delta":0,
        "imported_type_compiler_invocations":len(results),"prior_provider_compiler_invocations":0,
        "prior_type_reexecutions":0,"old_original_endpoint_requests":0,"automatic_retry_allowed":False})
    return 0 if all(r["admission_candidate"] for r in results) else 1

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
        for subject in CURRENT_MANIFEST["subjects"]:
            known.add(subject["source"]["git_blob"])
            known.add(subject["corrected_driver"]["git_blob"])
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
    inventory = {"schema": "P196_HELD_NATIVE38_TYPE1_ORIGINAL_MEMBER_INVENTORY_V1",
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
    result = {"schema": "P196_HELD_NATIVE38_TYPE1_RESULT_V1",
        "status": "PASS" if exit_code == 0 else "NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "head": os.environ["GITHUB_SHA"],
        "attempt": 1, "run_number": 1, "native_exit_code": exit_code,
        "manifest": MANIFEST_PIN, "controller": identity(Path(__file__).read_bytes()),
        "inventory": inventory_pin, "raw_tree": raw_tree, "members": len(rows),
        "publication_counts": dict(PUBLICATION_COUNTS),
        "git_ref_changes": 0, "old_original_endpoint_requests": 0,
        "native_qualification": "Only the authenticated original held source PASS plus this separate actual corrected full-type PASS is a candidate; Root alone adopts and source consumption is unchanged."}
    result_raw = encode_json(result)
    (OUT / "RESULT.json").write_bytes(result_raw)
    result_pin = publish_blob(result_raw)
    print("P196_HELD_NATIVE38_TYPE1_RESULT " + json.dumps(
        {"pin": result_pin, "result": result}, sort_keys=True), flush=True)


if __name__ == "__main__":
    exit_code=1
    try:
        exit_code=main()
    except Exception as exc:
        if OUT.exists():
            save(OUT/"CONTROLLER_FAILURE.json",{"error_type":type(exc).__name__,
                "message":str(exc),"traceback":traceback.format_exc(),
                "automatic_retry_allowed":False,"source_compiler_invocations":0,
                "source_consumption_delta":0})
            if CURRENT_MANIFEST is not None:
                for i,s in enumerate(CURRENT_MANIFEST["subjects"]):
                    folder=OUT/("held_"+str(i)+"_public_types");folder.mkdir(exist_ok=True)
                    if not (folder/"AUDIT_ENTRY.json").exists():
                        save(folder/"UNINVOKED.json",{"status":"TYPE_EXPLICIT_UNINVOKED",
                            "index":i,"source":s["corrected_type_descriptor"]["source"],
                            "reason":"Controller stopped before corrected type entry","compiler_invocations":0})
                    elif not (folder/"RECEIPT.json").exists():
                        save(folder/"UNRESOLVED.json",{"status":"TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT",
                            "index":i,"source":s["corrected_type_descriptor"]["source"],
                            "reason":"Preserve actual partial entry; no retry or admission is authorized"})
        print("P196_HELD_NATIVE38_TYPE1_CONTROLLER_ERROR "+str(exc),flush=True)
    finally:
        if OUT.exists():
            try:
                preserve_current_evidence(exit_code)
            except Exception as exc:
                print("P196_HELD_NATIVE38_TYPE1_PRESERVATION_ERROR "+str(exc),flush=True)
                exit_code=1
    sys.exit(exit_code)
