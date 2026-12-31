#!/usr/bin/env python3
"""Copy37 saved providers and one exact original RunNormalize carrier; compile seven sources and88 types."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard23"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard23-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard23"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"cf16e9e7bdb8afd5aa4c717c4d46fcea8b4fcdde","bytes":65788,"sha256":"f01c40a60fd19f51b3765a7402b57836eaa3368aadf3892641d45e6614fbdcb7"}
AUTHORITY_PIN={"git_blob":"fe3f0b205b9cd4d98cc5a5b482943846aa398b48","bytes":23399,"sha256":"dc01a2e57475868d3aadaced9c1d8dd5eef4853f64bbc99c35d86fd0439b0100"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard23-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard23-inputs-"+os.environ["GITHUB_RUN_ID"])
TOKEN=os.environ.get("GITHUB_TOKEN","")
BLOB_CACHE={}
EMITTED_CLOUD_FILES=set()
PRIOR_CARRIER_ALLOWLIST={}
OMITTED_PRIOR_CLOUD_FILES={}
PRIOR_CARRIER_CATALOG_PIN=None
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
        if name in PRIOR_CARRIER_ALLOWLIST:
            pin=PRIOR_CARRIER_ALLOWLIST[name]
            check(raw,pin,"Exact artifact-retained prior carrier "+name)
            require(name not in EMITTED_CLOUD_FILES,"Prior binary never emitted as cloud payload")
            if name not in OMITTED_PRIOR_CLOUD_FILES:
                print("P196_CLOUD_OMITTED_PRIOR "+json.dumps({
                    "path":name,"pin":pin,"artifact_bytes_retained":True,
                    "catalogue":PRIOR_CARRIER_CATALOG_PIN,
                    "reason":"EXACT_PRIOR_PROVIDER_DUPLICATE"},sort_keys=True),flush=True)
            OMITTED_PRIOR_CLOUD_FILES[name]=pin
            continue
        require(not (name.startswith("prior_object_carriers/") and
                (name.endswith(".olean") or name.endswith(".olean.zlib"))),
                "Prior binary must have an exact omission allowlist entry")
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
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard23-ACTIVATE.json").read_bytes()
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

def select_path(document, path):
    value=document
    for key in path: value=value[key]
    return value

def validate_inputs(a):
    global CURRENT_MANIFEST
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def utf16_slice(text,start,end):
        return text.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD23_NATIVE_MANIFEST_V1" and
        m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
        "Exact current manifest and Root authority")
    shared=("selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog",
        "restoration_helper","copy_only_run_normalize","guard22_snapshot","current_consumption_context",
        "source_bundle","public_types","current_dependency_bindings","source_reviews",
        "workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze")
    require(all(m[k]==a[k] for k in shared),"Literal Root-frozen current inputs")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
        a["dependency_cache_rebuild_authorized"] is False and a["dependency_cache_source_ids"]==[] and
        a["source_invocations_per_identity_in_this_run"]==1 and
        a["prior_qualified_objects_copied"]==38 and a["saved_git_qualified_objects_copied"]==37 and
        a["native_qualified_objects_copied"]==13 and a["root361_qualified_objects_copied"]==25 and
        a["new_external_carrier_objects_copied"]==1 and a["new_external_archive_acquisitions"]==1 and
        all(a[k]==0 for k in ("root361_new_full_public_type_credit","restored_provider_compiler_invocations",
            "prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests",
            "historical_registry_or_ledger_writes")) and
        a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
        "One fresh seven-source batch, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    require(selection["schema"]=="P196_ORIGINAL_GUARD23_EXACT_SELECTION_V1" and
        selection["status"]=="FIXED_SEVEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
        {k:v for k,v in selection.items() if k not in ("schema","status")}==
        {k:v for k,v in m.items() if k not in ("schema","selection")},
        "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":38,"native_qualified_objects":13,
        "external_original_objects":25,"restored_object_bytes":29677440,"native_object_bytes":19784104,
        "external_object_bytes":9893336,"saved_git_objects":37,"saved_git_object_bytes":29188568,
        "saved_git_payload_bytes":19888945,"first_carrier_objects":1,"first_carrier_object_bytes":488872,
        "new_external_archive_acquisitions":1,"external_new_full_public_type_credit":0,
        "dependency_cache_sources":0,"new_guard_sources":7,"source_processes_max":7,"source_bytes":97193,
        "total_source_ordered_axioms":37,"new_public_types":88,"imported_type_audits_max":7,
        "driver_bytes":32596,"bounded_computational_sources":0,"quarantined_objects":0,
        "quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and m["workflow_path"]==WORKFLOW_PATH and
        m["checkpoint_root"]==CHECKPOINT_ROOT and m["activation_path"]==ACTIVATION_PATH and
        m["automatic_retry_allowed"] is False and m["separate_official_object_checker"] is False and
        m["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
        m["runtime"]["executable"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "Exact selected38/seven/88/37 scope and official runtime")
    require(get_blob(m["restoration_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8"),
        "Exact separately reviewed saved37 restoration section")
    component=m["copy_only_run_normalize"]
    copy_descriptor=json.loads(get_blob(component["descriptor"]))
    review=json.loads(get_blob(component["independent_peer"]))
    require(component["helper"]==review["helper"] and component["descriptor"]==review["descriptor"] and
        review["status"]=="CLOSED_COMPONENT_UNINVOKED" and review["findings"]==[] and
        component["artifact_ids"]==copy_descriptor["allowed_artifacts"]==[18327163488] and
        component["evidence_directory"]=="COPY_ONLY_RUN_NORMALIZE" and
        component["result_path"]=="COPY_ONLY_RUN_NORMALIZE/COPY_ONLY_RUN_NORMALIZE_RESULT.json" and
        component["object_count"]==1 and component["object_bytes"]==488872 and
        component["new_external_archive_acquisitions"]==1 and component["new_full_public_type_credit"]==0 and
        component["existing_guard_1_through_22_endpoint_rereads"]==0 and
        component["new_object_and_archive_payloads"]=="EMIT_IN_FULL" and
        component["failed_copy_stops_source_entry"] is True and
        copy_descriptor["prior_descriptor"]==m["prior_descriptor"] and
        copy_descriptor["official_runtime"]==m["runtime"],
        "Exact closed COPY1 component, isolated from saved37 omission")
    get_blob(component["helper"])
    d=json.loads(get_blob(m["prior_descriptor"]))
    catalog=json.loads(get_blob(m["saved_carrier_catalog"]))
    snapshot=m["guard22_snapshot"]
    require(d["authorities"]["guard22_adoption"]==snapshot["adoption"] and
        d["authorities"]["guard22_cache"]==snapshot["cache"] and
        d["authorities"]["guard22_inventory"]==snapshot["inventory"],
        "Exact current original22 supplier authority")
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    previous=json.loads(get_blob(consumed["prior_context"]))
    old_batch=json.loads(get_blob(snapshot["batch"]));adoption=json.loads(get_blob(snapshot["adoption"]))
    inventory=json.loads(get_blob(snapshot["inventory"]))
    require(consumed["schema"]=="P196_GUARD23_EXACT_SOURCE_NONREENTRY_CONTEXT_V1" and
        consumed["status"]=="DATA_ONLY_NO_LEDGER_REWRITE" and
        consumed["prior_count"]==previous["count"]==len(previous["excluded_source_ids"])==
            len(set(previous["excluded_source_ids"]))==925 and
        consumed["count"]==930 and consumed["guard22_batch"]==snapshot["batch"] and
        consumed["guard22_adoption"]==snapshot["adoption"] and consumed["guard22_inventory"]==snapshot["inventory"] and
        adoption["batch"]==snapshot["batch"] and adoption["cache"]==snapshot["cache"] and
        adoption["observation"]==snapshot["observation"] and
        adoption["status"]=="FIVE_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED",
        "Preserve original22 outcome and all earlier nonreentry identities")
    entered=consumed["entered_guard22"]
    require([r["index"] for r in entered]==[r["index"] for r in old_batch["results"]]==list(range(5)) and
        [r["source"] for r in entered]==[pin3(r["source"]) for r in old_batch["results"]] and
        [r["status"] for r in entered]==[r["status"] for r in old_batch["results"]]==["PASS"]*5 and
        consumed["entered_guard22_count"]==len(entered)==5 and
        consumed["excluded_source_ids"]==previous["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in entered] and
        len(set(consumed["excluded_source_ids"]))==930 and
        consumed["guard22_uninvoked"]==old_batch["uninvoked"]==[],
        "Add exactly five original22 process entries; none was uninvoked")
    members={r["path"]:r["pin"] for r in inventory["members"]}
    for row in entered:
        require(members[row["consumed"]["path"]]==row["consumed"]["pin"] and
            members[row["started"]["path"]]==row["started"]["pin"],"Original process-entry member identities")
        marker=json.loads(get_blob(row["consumed"]["pin"]))
        started=json.loads(get_blob(row["started"]["pin"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
            marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["reentry_allowed"] is False and
            started["module"]==row["module"] and started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Actual old entry, never a blocked-source guess")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==7 and
        ids==a["source_ids"]==a["new_guard_source_ids"] and
        not set(ids).intersection(consumed["excluded_source_ids"]) and
        sum(t["source"]["bytes"] for t in targets)==97193 and
        [t["public_type_count"] for t in targets]==[10,8,24,18,9,6,13] and
        [len(t["audits"]) for t in targets]==[6,3,4,4,4,5,11] and
        a["source_owner_conflict_checked"] is True and
        m["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True,
        "Seven exact new identities; explicit Root first-entry ownership check")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    prior_by_name={r["module"]:r for r in d["saved_git_providers"]}
    expected_providers=[{**{k:r[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"SAVED_GIT_PROVIDER"} for r in catalog["rows"]]
    expected_providers.append({**{k:d["additional_original_provider"][k]
        for k in ("module","source","object","imports")},
        "kind":"ROOT361_ORIGINAL_NAMED_AUDITS","transport_kind":"ORIGINAL_RUN_NORMALIZE_COPY1"})
    require(graph["schema"]=="P196_ORIGINAL_GUARD23_EXACT_DEPENDENCIES_V1" and
        graph["prior_descriptor"]==m["prior_descriptor"] and
        graph["saved_carrier_catalog"]==m["saved_carrier_catalog"] and
        graph["copy1_descriptor"]==component["descriptor"] and graph["providers"]==expected_providers and
        graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")} for t in targets] and
        graph["counts"]=={"providers":38,"native":13,"external":25,"saved_git_providers":37,
            "first_carrier_providers":1,"selected":7,"modules":45,"missing":0,"cycles":0,"unnecessary":0},
        "Exact required45-module import cone")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and all(n in seen for n in provider["imports"]),
                "Topological exact prior import")
        if provider["transport_kind"]=="SAVED_GIT_PROVIDER":
            require(all(provider[k]==prior_by_name[provider["module"]][k]
                for k in ("module","source","object","imports")),"Exact saved37 source ownership")
        seen.add(provider["module"])
    bundle=json.loads(get_blob(m["source_bundle"]));types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD23_COMPLETE_SOURCE_BUNDLE_V1" and
        len(bundle["rows"])==7 and bundle["source_bytes"]==97193 and bundle["driver_bytes"]==32596 and
        types["schema"]=="P196_GUARD23_EXACT_88_IMPORTED_PUBLIC_TYPE_BINDINGS_V1" and
        types["status"]=="SOURCE_AND_DRIVER_LITERAL_BINDINGS_NO_EXECUTION" and
        types["counts"]=={"sources":7,"source_bytes":97193,"driver_bytes":32596,
            "public_types":88,"ordered_audits":37} and
        len(types["modules"])==7 and len(types["rows"])==88 and
        m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
        "Whole seven sources and88 exact public-type bindings")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8");row=bundle["rows"][i]
        driver=t["public_type_audit"];driver_raw=get_blob(driver["source"]);driver_text=driver_raw.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==row["index"]==i and
            t["role"]==row["role"]=="new_guard_source" and
            t["relative_source"]==t["module"].replace(".","/")+".lean" and
            row["module"]==t["module"] and row["source"]==t["source"] and
            row["full_source"].encode("utf-8")==source and row["driver"]==driver and
            row["full_driver"].encode("utf-8")==driver_raw,
            "Exact current whole source and driver")
        require(t["module"] not in seen and imports_of(source)==t["imports"] and
            all(n in seen for n in t["imports"]) and
            [x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
            [x.removeprefix("#print axioms ") for x in text.splitlines() if x.startswith("#print axioms ")]==
                t["literal_ordered_audits"] and len(t["literal_ordered_audits"])==len(t["audits"]) and
            all(cmd==name or cmd==name.removeprefix(t["audit_namespace"]+".")
                for cmd,name in zip(t["literal_ordered_audits"],t["audits"])),
            "Literal imports, options and source audit names")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M) and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver_text,re.M),
            "No proof or imported-driver bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
            pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
            peer["status"]==binding["peer_status"],"Exact independently reviewed original source")
        db=t["driver_authority"];type_api=json.loads(get_blob(db["api"]))
        driver_peer=json.loads(get_blob(db["independent_peer"]))
        require(pin3(select_path(driver_peer,db["peer_driver_path"]))==driver["source"] and
            driver_peer["status"]==db["peer_status"] and
            pin3(select_path(type_api,db["api_driver_path"]))==driver["source"] and
            (db["api_driver_text_path"] is None or
                select_path(type_api,db["api_driver_text_path"])==driver_text),
            "Exact full imported-driver authority, including separate new chain drivers")
        require(m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
            "author_api":t["author_api"],"independent_peer":t["independent_peer"],
            "source_authority_binding":binding,"driver_authority":db} and
            t["status"]=="FRESH_NEW_SOURCE_UNCOMPILED" and
            t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
            "Source and driver reviews remain distinct from native acceptance")
        require(driver["relative_source"]==driver["module"].replace(".","/")+".lean" and
            imports_of(driver_raw)==[t["module"]] and driver["public_type_count"]==t["public_type_count"] and
            driver["audits"]==t["audits"] and
            [x.removeprefix("#print axioms ") for x in driver_text.splitlines()
                if x.startswith("#print axioms ")]==driver["literal_ordered_audits"] and
            len(driver["literal_ordered_audits"])==len(driver["audits"]) and
            all(cmd==name or cmd==name.removeprefix(t["audit_namespace"]+".")
                for cmd,name in zip(driver["literal_ordered_audits"],driver["audits"])) and
            len(re.findall(r"^example\b",driver_text,re.M))==driver["public_type_count"],
            "Complete imported examples and ordered names")
        all_declarations=select_path(api,t["type_authority"]["declarations_path"])
        if t["type_authority"]["public_predicate"]=="NOT_PRIVATE":
            declarations=[x for x in all_declarations if not x["private"]]
        else:
            require(t["type_authority"]["public_predicate"]=="VISIBILITY_PUBLIC","Known declaration schema")
            declarations=[x for x in all_declarations if x["visibility"]=="public"]
        contracts=[x for x in types["rows"] if x["source_index"]==i];tm=types["modules"][i]
        require(tm["source_index"]==i and tm["module"]==t["module"] and
            tm["namespace"]==t["audit_namespace"] and tm["source"]==t["source"] and
            tm["driver"]==driver["source"] and tm["api"]==t["author_api"] and tm["type_api"]==db["api"] and
            tm["source_literal_audits"]==t["literal_ordered_audits"] and
            tm["driver_literal_audits"]==driver["literal_ordered_audits"] and
            tm["ordered_qualified_audits"]==t["audits"] and
            len(contracts)==len(declarations)==tm["public_type_count"]==t["public_type_count"],
            "Every public declaration has exactly one complete imported type")
        for j,(contract,declaration) in enumerate(zip(contracts,declarations)):
            typed=select_path(type_api,contract["type_contract_path"])
            header=contract["complete_source_header"];example=contract["complete_imported_example"]
            require(select_path(api,contract["source_declaration_path"])==declaration and
                declaration[contract["source_declaration_text_key"]]==contract["complete_source_declaration"] and
                declaration[contract["source_declaration_name_key"]]==contract["source_declaration_name"] and
                contract["complete_source_declaration"].startswith(header) and
                contract["complete_source_declaration"] in text and
                contract["type_index"]==j and contract["module"]==t["module"] and
                contract["source"]==t["source"] and contract["driver"]==driver["source"] and
                contract["api"]==t["author_api"] and contract["type_api"]==db["api"] and
                typed[contract["type_header_key"]]==header and
                typed["full_type"]==contract["complete_source_type"] and
                (typed.get("qualified_name",typed["name"])==contract["qualified_name"]) and
                utf16_slice(text,contract["source_header_start_utf16"],
                    contract["source_header_end_utf16"])==header and
                utf16_slice(driver_text,contract["driver_example_start_utf16"],
                    contract["driver_example_end_utf16"])==example and
                example.startswith("example") and contract["qualified_name"] in example,
                "Whole exact source declaration, dependent type and driver span")
            check(header.encode("utf-8"),contract["source_header_identity"],"Exact full type header")
            check(example.encode("utf-8"),contract["imported_example_identity"],"Exact imported example")
            if "imported_example" in typed:
                require(example==typed["imported_example"],"Existing exact complete example")
            else:
                require(example=="example :\n  ("+typed["full_type"].replace("\n","\n   ")+") :=\n  @"+
                    contract["qualified_name"],"Exact reviewed chain full-type example")
        seen.add(t["module"])
    all_rows={r["module"]:r for r in graph["providers"]+graph["selected"]}
    reached=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in reached: return
        require(name in all_rows,"No missing original import")
        reached.add(name)
        for dependency in all_rows[name]["imports"]: visit(dependency)
    for t in targets: visit(t["module"])
    require(reached==set(all_rows) and len(reached)==45 and
        graph["module_order"]==[p["module"] for p in graph["providers"]]+[t["module"] for t in targets],
        "Exact necessary import closure, no extra provider or source")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED38_SEVEN_SOURCE_INPUTS_VERIFIED","selection":m["selection"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_descriptor":m["prior_descriptor"],"saved_carrier_catalog":m["saved_carrier_catalog"],
        "current_consumption_context":m["current_consumption_context"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":38,"saved_git_providers_to_copy":37,"first_carrier_provider_to_copy":1,
        "native_providers_to_copy":13,"external_providers_to_copy":25,"provider_object_bytes":29677440,
        "new_external_archive_acquisitions_planned":1,"new_sources":7,"new_source_bytes":97193,
        "new_full_public_types":88,"new_ordered_source_audits":37,
        "excluded_previously_entered_or_qualified_source_ids":930,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    return m

def restore_saved37(m, imports):
    import zlib
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def digest(value):
        raw=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    descriptor_raw=get_blob(m["prior_descriptor"]);d=json.loads(descriptor_raw)
    catalogue_raw=get_blob(m["saved_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    cache_raw=get_blob(d["authorities"]["guard22_cache"]);cache=json.loads(cache_raw)
    adoption_raw=get_blob(d["authorities"]["guard22_adoption"]);adoption=json.loads(adoption_raw)
    inventory_raw=get_blob(d["authorities"]["guard22_inventory"]);inventory=json.loads(inventory_raw)
    batch=json.loads(get_blob(adoption["batch"]))
    require(d["schema"]=="P196_PHYSICAL_CHAIN_FIRST_NATIVE_PRIOR38_DESCRIPTOR_V1" and
        len(d["saved_git_providers"])==37 and d["counts"]["providers"]==38 and
        d["counts"]["total_object_bytes"]==29677440 and
        catalogue["schema"]=="P196_GUARD23_SAVED37_CARRIER_CATALOG_V1" and
        catalogue["prior_descriptor"]==m["prior_descriptor"] and
        catalogue["counts"]=={"providers":37,"native":13,"external":24,"object_bytes":29188568,
            "payload_bytes":19888945,"raw":36,"bounded_zlib":1} and
        adoption["status"]=="FIVE_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED" and
        adoption["cache"]==d["authorities"]["guard22_cache"] and
        adoption["counts"]["observer_findings"]==0 and
        adoption["counts"]["source_passes"]==adoption["counts"]["type_invocations"]==5 and
        adoption["counts"]["new_public_types"]==36 and adoption["counts"]["new_ordered_source_audits"]==22 and
        cache["schema"]=="P196_ORIGINAL_GUARD22_FRESH_CACHE_V1" and
        batch["schema"]=="P196_ORIGINAL_GUARD22_COMPLETE_BATCH_V1" and
        batch["restored_original_cache"]==cache["restored_rows"] and
        len(cache["restored_rows"])==48 and len(adoption["accepted"])==len(batch["results"])==5 and
        batch["uninvoked"]==adoption["uninvoked"]==adoption["rejected"]==[] and
        all(r["status"]=="PASS" and r["usable_fresh_object"] is True for r in batch["results"]),
        "Exact original22 qualification and current saved37 subset")
    members={row["path"]:row["pin"] for row in inventory["members"]}
    docs={"guard22_cache":cache,"guard22_adoption":adoption}
    by_module={r["module"]:r for r in d["saved_git_providers"]}
    require(len(by_module)==37 and set(by_module)=={r["module"] for r in catalogue["rows"]},
        "Exactly the37 necessary saved provider identities")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    (carriers/"CARRIER_CATALOG.json").write_bytes(catalogue_raw)
    PRIOR_CARRIER_CATALOG_PIN=m["saved_carrier_catalog"]
    PRIOR_CARRIER_ALLOWLIST={r["retained_path"]:r["payload"] for r in catalogue["rows"]}
    require(len(PRIOR_CARRIER_ALLOWLIST)==37,"Only37 exact prior binary omissions")
    evidence=OUT/"saved37_evidence";evidence.mkdir(exist_ok=False)
    for name,raw in (("PRIOR_DESCRIPTOR.json",descriptor_raw),("ORIGINAL22_CACHE.json",cache_raw),
                     ("ORIGINAL22_ADOPTION.json",adoption_raw),("ORIGINAL22_INVENTORY.json",inventory_raw)):
        (evidence/name).write_bytes(raw)
    ready={};restored=[]
    for index,route in enumerate(catalogue["rows"]):
        module=route["module"];row=by_module[module];binding=row["qualification"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and
            module not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in row["imports"]) and
            all(route[k]==row[k] for k in ("module","source","object","imports")) and
            route["payload"]==row["carrier"]["payload"],
            "Unique topological saved provider and exact transport")
        qualified=select_path(docs[binding["authority"]],binding["path"])
        require(qualified["module"]==module and pin3(qualified["source"])==row["source"] and
            pin3(qualified["object"])==row["object"],"Literal original qualification locator")
        kind=qualified.get("kind","ORIGINAL_GUARD22_SOURCE_AND_TYPES_PASS")
        require(route["kind"]==kind,"Original qualification category retained")
        if binding["authority"]=="guard22_adoption":
            require(qualified in adoption["accepted"] and
                qualified["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                binding["full_public_types"]==qualified["public_types"] and
                binding["ordered_source_audits"]==qualified["ordered_source_audits"] and
                binding["ordered_type_audits"]==qualified["ordered_type_audits"],
                "The four newly qualified22 parent contracts")
            ev=qualified["evidence"]
            q=json.loads(get_blob(ev["qualified_receipt"]))
            original=json.loads(get_blob(ev["source_receipt"]))
            typed=json.loads(get_blob(ev["type_receipt"]))
            require(q in batch["results"] and q["module"]==module and
                pin3(q["source"])==row["source"] and q["status"]=="PASS" and q["usable_fresh_object"] is True and
                q["original"]==original and original["status"]=="PASS" and original["exit_code"]==0 and
                original["adoptable_object"] is True and original["candidate_object"]==row["object"] and
                q["imported_type_audit"]==typed and typed["status"]=="PASS" and typed["exit_code"]==0 and
                typed["source"]==qualified["driver"] and typed["public_type_count"]==qualified["public_types"] and
                binding["source_receipt"]==ev["source_receipt"] and
                binding["qualified_receipt"]==ev["qualified_receipt"] and binding["type_receipt"]==ev["type_receipt"],
                "Exact original source and imported-type PASS, without replay")
            for prefix,receipt,names in (("source",original,qualified["ordered_source_audits"]),
                                         ("type",typed,qualified["ordered_type_audits"])):
                stdout=get_blob(ev[prefix+"_stdout"]).decode("utf-8")
                stderr=get_blob(ev[prefix+"_stderr"]).decode("utf-8")
                require(audits(stdout+"\n"+stderr,names)==receipt["printed_axioms"],
                        "Original ordered source/type evidence")
            require(row["carrier"]["original_output_member"]["pin"]==row["object"] and
                members[row["carrier"]["original_output_member"]["path"]]==row["object"],
                "Original22 fully emitted new parent object")
        else:
            require(binding["authority"]=="guard22_cache" and qualified in cache["restored_rows"] and
                qualified["status"] in ("RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
                    "EXACT_ORIGINAL_QUALIFIED_OBJECT_COPIED_AFTER_FIRST_CARRIER_VERIFICATION") and
                binding["original_scope_preserved"] is True and binding["new_full_type_credit"]==0 and
                qualified["new_full_public_type_credit"]==0 and
                qualified["provider_compiler_invocations"]==qualified["imported_type_audit_invocations"]==0,
                "Exact previously qualified copied object, original scope preserved")
            if row["carrier"]["kind"]=="RAW_GIT_OBJECT_PUBLISHED_IN_GUARD22":
                item=row["carrier"]["original_output_member"]
                require(item["pin"]==row["object"] and members[item["path"]]==row["object"],
                        "Exact fully emitted first-copy rank object")
            else:
                require(qualified["retained_carrier"]==row["carrier"],"Exact earlier saved carrier route")
        source=get_blob(row["source"])
        require(imports_of(source)==row["imports"],"Whole saved source imports")
        payload=get_blob(route["payload"])
        if route["route"]=="BOUNDED_ZLIB_GIT":
            carrier=json.loads(get_blob(route["carrier_descriptor"]))
            require(module=="P196.Foundations.LychrelDigitSums" and
                carrier["schema"]=="p196-exact-zlib-object-carrier-v1" and carrier["algorithm"]=="zlib" and
                carrier["compressed"]==route["payload"] and carrier["object"]==row["object"] and
                route["retained_path"]=="prior_object_carriers/"+module+".olean.zlib",
                "One exact bounded Foundation compressed carrier")
            decoder=zlib.decompressobj()
            obj=decoder.decompress(payload,row["object"]["bytes"]+1)
            require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                    "Exactly one complete bounded zlib stream")
        else:
            require(route["route"]=="RAW_GIT" and route["payload"]==row["object"] and
                route["retained_path"]=="prior_object_carriers/"+module+".olean",
                "Exact saved raw Git object route")
            obj=payload
        check(obj,row["object"],"Authenticated original object "+module)
        dest=imports/(module.replace(".","/")+".olean")
        require(not dest.exists(),"No provider replacement")
        dest.parent.mkdir(parents=True,exist_ok=True)
        for path,raw,pin in ((dest,obj,row["object"]),(OUT/route["retained_path"],payload,route["payload"])):
            with path.open("xb") as stream:
                stream.write(raw);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),pin,"Exact copied and retained object "+module)
        record={"module":module,"source":row["source"],"object":row["object"],"imports":row["imports"],
            "kind":kind,"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":d["authorities"][binding["authority"]],
                "path":binding["path"]},"original_qualification_digest":digest(qualified),
            "original_qualification_scope_unchanged":True,"retained_carrier":route,
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(index));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],"index":index,
            "origin":"ORIGINAL_GUARD22_QUALIFIED_SUBSET_COPIED"}
    require(len(ready)==len(restored)==37 and sum(r["object"]["bytes"] for r in restored)==29188568 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==24,
        "All37 originals with no historical source or imported-type entry")
    save(OUT/"RESTORED_GUARD22_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD23_EXACT_SUBSET_COPY_RESULT_V1","descriptor":m["prior_descriptor"],
        "catalogue":m["saved_carrier_catalog"],"rows":restored,
        "original_qualification_scope_unchanged":True,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
    emit_cloud_files(carriers);emit_cloud_files(evidence)
    return ready,restored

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

def restore_run_normalize(m, imports, ready):
    component=m["copy_only_run_normalize"]
    helper=get_blob(component["helper"])
    helper_path=OUT/"COPY1_HELPER.py";helper_path.write_bytes(helper)
    descriptor_raw=get_blob(component["descriptor"]);descriptor=json.loads(descriptor_raw)
    scope={"__name__":"p196_guard23_run_normalize_copy1","__file__":str(helper_path)}
    exec(compile(helper,str(helper_path),"exec"),scope)
    row,result,counts=scope["restore_original_normalize"](
        descriptor,imports,OUT/component["evidence_directory"],ready,get_blob,api_json,download)
    p=descriptor["provider"]
    require(row["module"]==p["module"] and row["source"]==p["source"] and row["object"]==p["object"] and
        row["module"] not in ready and result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
        result["copies"]==[row] and result["counts"]==counts and
        counts["new_external_archive_acquisitions"]==counts["providers_installed"]==1 and
        all(counts[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
            "imported_type_audit_invocations","official_checker_invocations",
            "existing_guard_1_through_22_endpoint_rereads","new_full_public_type_credit")),
        "One exact original external copy, zero old source or audit execution")
    check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),row["object"],
        "Exact installed original RunNormalize object")
    ready[row["module"]]={"source":row["source"],"object":row["object"],
        "origin":"ORIGINAL_RUN_NORMALIZE_OBJECT_COPIED_WITHOUT_REPLAY"}
    emit_cloud_files(OUT/component["evidence_directory"])
    return ready,[row],result,counts

def finalize_prior_cloud_inventory():
    expected=[{"path":name,"pin":pin} for name,pin in sorted(PRIOR_CARRIER_ALLOWLIST.items())]
    retained=[]
    for name,pin in sorted(OMITTED_PRIOR_CLOUD_FILES.items()):
        require(name in PRIOR_CARRIER_ALLOWLIST and PRIOR_CARRIER_ALLOWLIST[name]==pin and
            name not in EMITTED_CLOUD_FILES,"Only exact prior binary payloads are omitted")
        path=OUT/name
        require(path.is_file(),"Omitted prior payload remains in the artifact")
        check(path.read_bytes(),pin,"Final retained prior payload")
        retained.append({"path":name,"pin":pin})
    catalogue=None
    if PRIOR_CARRIER_CATALOG_PIN is not None:
        path=OUT/"prior_object_carriers/CARRIER_CATALOG.json"
        check(path.read_bytes(),PRIOR_CARRIER_CATALOG_PIN,"Exact emitted saved37 catalogue")
        require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES,
            "Prior catalogue is emitted in full")
        catalogue={"path":"prior_object_carriers/CARRIER_CATALOG.json","pin":PRIOR_CARRIER_CATALOG_PIN}
    missing=[r["path"] for r in expected if r["path"] not in OMITTED_PRIOR_CLOUD_FILES]
    first_copy={"configured":CURRENT_MANIFEST is not None,"complete":False,
        "expected_new_objects":1,"retained_and_fully_emitted":[],"retained_archives":[],
        "object_count":0,"object_bytes":0,"result":None,
        "scope":"ORIGINAL_RUN_NORMALIZE_OBJECT_AND_ARCHIVES_FULL_CLOUD_BYTES"}
    result_path=OUT/"COPY_ONLY_RUN_NORMALIZE/COPY_ONLY_RUN_NORMALIZE_RESULT.json"
    if result_path.is_file():
        result_raw=result_path.read_bytes();result=json.loads(result_raw)
        require(result["schema"]=="P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1" and
            len(result["copies"])==1,"Exact original COPY1 result schema")
        name=str(result_path.relative_to(OUT))
        first_copy["result"]={"path":name,
            "pin":{"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}}
        require(name in EMITTED_CLOUD_FILES,"COPY1 accounting is fully emitted")
        for row in result["copies"]:
            path=OUT/"COPY_ONLY_RUN_NORMALIZE"/row["retained_object_path"]
            name=str(path.relative_to(OUT))
            require(path.is_relative_to(OUT/"COPY_ONLY_RUN_NORMALIZE/objects") and
                name not in PRIOR_CARRIER_ALLOWLIST and name not in OMITTED_PRIOR_CLOUD_FILES and
                name in EMITTED_CLOUD_FILES,"New copied original object is never omitted")
            check(path.read_bytes(),row["object"],"Final full-emitted original RunNormalize object")
            first_copy["retained_and_fully_emitted"].append(
                {"module":row["module"],"path":name,"pin":row["object"]})
            for field in ("exact_original_outer_archive","exact_original_inner_archive"):
                item=row[field];path=OUT/"COPY_ONLY_RUN_NORMALIZE"/item["path"]
                name=str(path.relative_to(OUT))
                require(path.is_relative_to(OUT/"COPY_ONLY_RUN_NORMALIZE") and
                    name not in PRIOR_CARRIER_ALLOWLIST and name not in OMITTED_PRIOR_CLOUD_FILES and
                    name in EMITTED_CLOUD_FILES,"Both newly acquired original archives are fully emitted")
                check(path.read_bytes(),item["pin"],"Exact retained original archive")
                first_copy["retained_archives"].append({"path":name,"pin":item["pin"]})
        first_copy["object_count"]=len(first_copy["retained_and_fully_emitted"])
        first_copy["object_bytes"]=sum(x["pin"]["bytes"] for x in first_copy["retained_and_fully_emitted"])
        first_copy["archive_acquisitions"]=result["counts"]["new_external_archive_acquisitions"]
        first_copy["complete"]=(result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
            first_copy["object_count"]==1 and first_copy["object_bytes"]==488872 and
            len(first_copy["retained_archives"])==2 and first_copy["archive_acquisitions"]==1)
        if result["status"]=="COMPLETE_EXACT_COPY_ONLY":
            require(first_copy["complete"],"Completed COPY1 object and both archive carriers retained")
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD23_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR37_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(r["pin"]["bytes"] for r in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "new_normalize_object_or_archive_payloads_omitted":0,
        "first_carrier_import":first_copy,"source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard23-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,saved_restored=restore_saved37(m,imports)
    ready,new_carrier_restored,copy_result,copy_counts=restore_run_normalize(m,imports,ready)
    restored=saved_restored+new_carrier_restored
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==38 and len(saved_restored)==37 and len(new_carrier_restored)==1 and
        len(native_restored)==13 and len(external_restored)==25 and
        sum(r["object"]["bytes"] for r in restored)==29677440,
        "Exactly38 already-qualified originals; original audit scopes unchanged")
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
            "historical_object_reused":False,"historical_registry_or_ledger_writes":0,
            "evidence_kind":target["evidence_kind"]}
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
                                         "index":index,"origin":"ORIGINAL_GUARD23_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==7 and new_calls==len(results) and
        len(type_results)==sum(r["original"]["status"]=="PASS" for r in results),
        "One current source/type gate per entered identity; no old source or type replay")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{
        "schema":"P196_ORIGINAL_GUARD23_FRESH_CACHE_V1",
        "guard22_snapshot":m["guard22_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"saved_git_restored_rows":saved_restored,
        "first_carrier_import_rows":new_carrier_restored,"prior_ready_object_count":38,
        "copied_dependency_count":38,"native_objects_copied":13,"root361_objects_copied":25,
        "saved_git_objects_copied":37,"root361_saved_objects_copied":24,"first_carrier_objects_copied":1,
        "copy_only_run_normalize_result":copy_result,"copy_only_run_normalize_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "root361_new_full_public_type_audits":0,"required_prior_object_bytes":29677440,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,"rows":[],
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "global_prior_qualification_scope_unchanged":True,
        "outside_required_cone_qualification":m["global_qualification_policy"],
        "historical_registry_or_ledger_writes":0,"old_original_endpoint_requests":0,
        "old_archive_downloads":0,"quarantined_original_objects_copied":0,
        "quarantined_original_proof_recompilations":0})
    save(OUT/"BATCH_RECEIPT.json",{
        "schema":"P196_ORIGINAL_GUARD23_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "saved_git_restored_original_cache":saved_restored,
        "first_carrier_import_original_cache":new_carrier_restored,
        "saved_git_objects_copied":37,"root361_saved_objects_copied":24,"first_carrier_objects_copied":1,
        "copy_only_run_normalize_result":copy_result,"copy_only_run_normalize_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "guard22_snapshot":m["guard22_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "restored_provider_compiler_invocations":0,"dependency_cache_compiler_invocations":dependency_calls,
        "new_guard_source_compiler_invocations":new_calls,"source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "prior_fresh_objects_copied":len(native_restored),"root361_objects_copied":len(external_restored),
        "root361_restored_original_cache":external_restored,"root361_new_full_public_type_audits":0,
        "prior_passed_type_audit_reexecutions":0,"quarantined_original_objects_copied":0,
        "quarantined_original_proof_recompilations":0,"quarantined_imported_type_audit_compiler_invocations":0,
        "global_prior_qualification_scope_unchanged":True,
        "outside_required_cone_qualification":m["global_qualification_policy"],
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,
        "separate_official_object_checker":False})
    return 0 if len(results)==7 and all(r["usable_fresh_object"] for r in results) else 1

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
            finalize_prior_cloud_inventory()
    sys.exit(exit_code)
