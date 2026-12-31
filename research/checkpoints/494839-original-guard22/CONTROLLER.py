#!/usr/bin/env python3
"""Copy45 saved qualified objects and first-copy3 exact external carriers; compile five sources and36 types."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard22"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard22-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard22"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"6b4f5ee1885bc884a8b31a63c8d3945877709c78","bytes":52016,"sha256":"b0db3bb82e52efed9335e0a7a6368101976171ed9793adb4c4c80cf0562890ba"}
AUTHORITY_PIN={"git_blob":"1979118ea7bf004bd23ce1f3848e52ca9302d3ca","bytes":17832,"sha256":"240ac5fea8117b57633b6b060a3ee71c48caf05f1ff85c82622f0d736bde74c2"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard22-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard22-inputs-"+os.environ["GITHUB_RUN_ID"])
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
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard22-ACTIVATE.json").read_bytes()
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
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD22_NATIVE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
            "Exact current manifest and Root authority")
    for key in ("selection","counts","limits","guard20_snapshot","restoration_helper",
                "current_consumption_context","source_bundle","public_types",
                "current_dependency_bindings","source_reviews","prior_carrier_catalog",
                "current_owner_overlay","workflow_path","activation_path","guard21_snapshot",
                "copy_only_carrier_import","saved_provider_component_peer","global_pool_accounting"):
        require(m[key]==a[key], "Authority field "+key)
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
            a["dependency_cache_rebuild_authorized"] is False and
            a["dependency_cache_source_ids"]==[] and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_qualified_objects_copied"]==48 and
            a["native_qualified_objects_copied"]==24 and
            a["root361_qualified_objects_copied"]==24 and
            a["saved_git_qualified_objects_copied"]==45 and
            a["new_external_carrier_objects_copied"]==3 and
            a["new_external_archive_acquisitions"]==3 and
            a["root361_new_full_public_type_credit"]==0 and
            all(a[key]==0 for key in ("restored_provider_compiler_invocations",
                "prior_imported_type_audit_reexecutions","old_archive_downloads",
                "old_original_endpoint_requests","historical_registry_or_ledger_writes")) and
            a["automatic_retry_allowed"] is False and
            a["separate_official_object_checker"] is False,
            "Fixed fresh-source entry, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD22_EXACT_SELECTION_V1" and
            s["status"]=="FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
            {k:v for k,v in s.items() if k not in ("schema","status")}==
            {k:v for k,v in m.items() if k not in ("schema","selection")},
            "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":48,"native_qualified_objects":24,"external_original_objects":24,"restored_object_bytes":39372480,"native_object_bytes":29968016,"external_object_bytes":9404464,"saved_git_objects":45,"saved_git_object_bytes":38902688,"saved_git_payload_bytes":29603065,"first_carrier_objects":3,"first_carrier_object_bytes":469792,"new_external_archive_acquisitions":3,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":5,"source_processes_max":5,"source_bytes":56700,"total_source_ordered_axioms":22,"new_public_types":36,"imported_type_audits_max":5,"driver_bytes":22323,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and
            m["workflow_path"]==WORKFLOW_PATH and m["checkpoint_root"]==CHECKPOINT_ROOT and
            m["activation_path"]==ACTIVATION_PATH and
            m["automatic_retry_allowed"] is False and
            m["separate_official_object_checker"] is False,
            "Exact fixed48/five/36/22 scope")
    d=json.loads(get_blob(m["guard20_snapshot"]))
    helper=get_blob(m["restoration_helper"]).decode("utf-8")
    require(helper in Path(__file__).read_text(encoding="utf-8"),
            "Exact independently reviewable literal restoration function")
    component=m["copy_only_carrier_import"]
    carrier=json.loads(get_blob(component["descriptor"]))
    interface=json.loads(get_blob(component["interface"]))
    carrier_peer=json.loads(get_blob(component["independent_peer"]))
    saved_peer=json.loads(get_blob(m["saved_provider_component_peer"]))
    require(component["artifact_ids"]==carrier["allowed_artifacts"]==
                [18347819412,18348108675,18355108777] and
            component["modules"]==[p["module"] for p in carrier["providers"]] and
            component["evidence_directory"]=="COPY_ONLY_CARRIER_IMPORT" and
            component["result_path"]=="COPY_ONLY_CARRIER_IMPORT/COPY_ONLY_CARRIER_IMPORT_RESULT.json" and
            component["object_count"]==3 and component["object_bytes"]==469792 and
            component["new_external_archive_acquisitions"]==3 and
            component["existing_guard_1_through_21_endpoint_rereads"]==0 and
            component["new_full_public_type_credit"]==0 and
            component["new_object_payloads"]=="EMIT_IN_FULL" and
            component["failed_copy_stops_source_entry"] is True and
            carrier["official_runtime"]==m["runtime"] and
            interface["helper"]==carrier_peer["current"]["helper"]==component["helper"] and
            interface["descriptor"]==carrier_peer["current"]["descriptor"]==component["descriptor"] and
            carrier_peer["current"]["interface"]==component["interface"] and
            carrier_peer["status"]=="CLOSED_CURRENT_COMPONENT_NO_EXECUTION" and
            saved_peer["current"]["helper"]==m["restoration_helper"] and
            saved_peer["current"]["descriptor"]==m["guard20_snapshot"] and
            saved_peer["current"]["catalogue"]==m["prior_carrier_catalog"] and
            saved_peer["status"]=="CLOSED_UNCHANGED_CURRENT_COMPONENT_NO_EXECUTION" and
            get_blob(component["wrapper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8"),
            "Two exact closed copy components; new archives are separate from saved Git reuse")
    get_blob(component["helper"])
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    previous=json.loads(get_blob(consumed["prior_context"]))
    parent_batch=json.loads(get_blob(consumed["guard21_batch"]))
    parent_adoption=json.loads(get_blob(consumed["guard21_adoption"]))
    inventory=json.loads(get_blob(consumed["guard21_inventory"]))
    snapshot=m["guard21_snapshot"]
    require(consumed["schema"]=="P196_GUARD22_EXACT_SOURCE_NONREENTRY_CONTEXT_V1" and
            consumed["status"]=="DATA_ONLY_NO_LEDGER_REWRITE" and
            previous["count"]==len(previous["excluded_source_ids"])==
                len(set(previous["excluded_source_ids"]))==921 and
            consumed["prior_count"]==921 and consumed["count"]==925 and
            consumed["guard21_batch"]==snapshot["batch"] and
            consumed["guard21_adoption"]==snapshot["adoption"] and
            consumed["guard21_inventory"]==snapshot["inventory"] and
            parent_adoption["batch"]==snapshot["batch"] and
            parent_adoption["cache"]==snapshot["cache"] and
            parent_adoption["observation"]==snapshot["observation"] and
            parent_adoption["status"]==
                "TWO_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED_TWO_WHOLE_SOURCE_REJECTIONS_PRESERVED",
            "Exact executed Guard21 nonreentry authority")
    entered=consumed["entered_guard21"]
    require([r["index"] for r in entered]==[r["index"] for r in parent_batch["results"]]==list(range(4)) and
            [r["source"] for r in entered]==[pin3(r["source"]) for r in parent_batch["results"]] and
            [r["status"] for r in entered]==[r["status"] for r in parent_batch["results"]]==
                ["REJECTED","REJECTED","PASS","PASS"] and
            consumed["entered_guard21_count"]==len(entered)==4 and
            consumed["excluded_source_ids"]==previous["excluded_source_ids"]+
                [r["source"]["git_blob"] for r in entered] and
            len(set(consumed["excluded_source_ids"]))==925 and
            consumed["guard21_uninvoked"]==parent_batch["uninvoked"]==[],
            "Add exactly all four actual Guard21 entries; none was uninvoked")
    members={r["path"]:r["pin"] for r in inventory["members"]}
    for row in entered:
        require(members[row["consumed"]["path"]]==row["consumed"]["pin"] and
                members[row["started"]["path"]]==row["started"]["pin"],
                "Exact original consumption and process-start members")
        marker=json.loads(get_blob(row["consumed"]["pin"]))
        started=json.loads(get_blob(row["started"]["pin"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
                marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                marker["reentry_allowed"] is False and
                started["module"]==row["module"] and
                started["new_guard_source_compiler_invocations"]==1 and
                started["dependency_cache_compiler_invocations"]==0,
                "Actual original process entry, not a blocked source")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==5 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and
            not set(ids).intersection(consumed["excluded_source_ids"]) and
            sum(t["source"]["bytes"] for t in targets)==56700 and
            [t["public_type_count"] for t in targets]==[11,3,9,5,8] and
            [len(t["audits"]) for t in targets]==[6,3,3,4,6],
            "Exact five fresh identities, preserved type and audit counts")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    expected_providers=[{k:row[k] for k in ("module","source","object","imports","kind")}
                        for row in d["rows"]]+[
                        {**{k:row[k] for k in ("module","source","object","imports")},
                         "kind":"ROOT361_ORIGINAL_NAMED_AUDITS"} for row in carrier["providers"]]
    require(graph["schema"]=="P196_ORIGINAL_GUARD22_EXACT_DEPENDENCIES_V1" and
            graph["guard20_snapshot"]==m["guard20_snapshot"] and
            graph["first_carrier_descriptor"]==component["descriptor"] and
            graph["providers"]==expected_providers and
            graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")}
                                for t in targets] and
            graph["counts"]=={"providers":48,"native":24,"external":24,"saved_git_providers":45,"first_carrier_providers":3,"selected":5,"modules":53,"missing":0,"cycles":0,"unnecessary":0},
            "Exact current dependency cone")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and
                all(name in seen for name in provider["imports"]),
                "Topological qualified original provider")
        seen.add(provider["module"])
    require(len(seen)-len(OFFICIAL_SDK_MODULES)==48, "Exactly48 unique providers")
    bundle=json.loads(get_blob(m["source_bundle"]))
    types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD22_COMPLETE_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==5 and bundle["source_bytes"]==56700 and bundle["driver_bytes"]==22323 and
            types["schema"]=="P196_GUARD22_EXACT_36_IMPORTED_PUBLIC_TYPE_BINDINGS_V1" and
            types["status"]=="SOURCE_AND_DRIVER_LITERAL_BINDINGS_NO_EXECUTION" and
            types["counts"]=={"sources":5,"source_bytes":56700,"driver_bytes":22323,"public_types":36,"ordered_audits":22} and
            len(types["modules"])==5 and len(types["rows"])==36 and
            m["new_source_public_type_audits"]==[t["public_type_audit"] for t in targets] and
            m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
            "Complete literal five-source and36 imported-type binding")
    owner=json.loads(get_blob(m["current_owner_overlay"]))
    require(owner["schema"]=="P196_GUARD22_EXACT_CURRENT_OWNER_OVERLAY_V1" and
            owner["guard20_adoption"]==d["root_adoption"] and
            owner["guard21_adoption"]==snapshot["adoption"] and
            owner["first_carrier_descriptor"]==component["descriptor"] and
            m["global_pool_accounting"]=={"available_current_provider_count":50,
                "required_prior_object_count":48,"omitted_available_current":2,
                "historical_qualified_omissions_retained":48,"omitted_qualified_objects":50,
                "unselected_current_native_objects":owner["unselected_guard21_qualifications"]} and
            owner["unselected_guard21_qualifications"]==[
                {k:r[k] for k in ("module","source","object")} for r in parent_adoption["accepted"]] and
            owner["provider_owners"]==graph["providers"] and owner["selected_owners"]==graph["selected"] and
            owner["prior_source_or_driver_replays"]==0 and
            owner["historical_author_api_mutations"]==0,
            "Explicit current source ownership; historical pending APIs remain unchanged")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        row=bundle["rows"][i];driver=t["public_type_audit"]
        driver_raw=get_blob(driver["source"]);driver_text=driver_raw.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==row["index"]==i and
                t["role"]==row["role"]=="new_guard_source" and
                t["relative_source"]==t["module"].replace(".","/")+".lean" and
                row["source"]==t["source"] and row["module"]==t["module"] and
                row["full_source"].encode("utf-8")==source and
                row["driver"]==driver and row["full_driver"].encode("utf-8")==driver_raw,
                "Exact whole current source and driver")
        require(t["module"] not in seen and imports_of(source)==t["imports"] and
                all(name in seen for name in t["imports"]) and
                [x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x.removeprefix("#print axioms ") for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"] and
                all(cmd==name or
                    cmd==name.removeprefix(t["audit_namespace"]+".")
                    for cmd,name in zip(t["literal_ordered_audits"],t["audits"])) and
                len(t["literal_ordered_audits"])==len(t["audits"]),
                "Exact imports, options and ordered source audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M) and
                not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver_text,re.M),
                "No new-source or imported-driver proof bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
                pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
                peer["status"]==binding["peer_status"],
                "Exact independently reviewed current source")
        db=t["driver_authority"];dp=json.loads(get_blob(db["independent_peer"]))
        require(pin3(select_path(dp,db["peer_driver_path"]))==driver["source"] and
                dp["status"]==db["peer_status"] and
                pin3(select_path(api,db["api_driver_path"]))==driver["source"] and
                (db["api_driver_text_path"] is None or
                 select_path(api,db["api_driver_text_path"])==driver_text),
                "Exact unchanged independently reviewed full-type driver")
        require(m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
                "author_api":t["author_api"],"independent_peer":t["independent_peer"],
                "source_authority_binding":binding,"driver_authority":db},
                "Current closed source and driver review bindings")
        expected_status=["FRESH_MEASURED_REPAIR_UNCOMPILED",
            "FRESH_MEASURED_REPAIR_UNCOMPILED","FRESH_NEW_SOURCE_UNCOMPILED",
            "FRESH_NEW_SOURCE_UNCOMPILED","FRESH_NEW_SOURCE_UNCOMPILED"][i]
        require(t["status"]==expected_status and
                t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Five exact proof sources only, no computational probe")
        require(driver==m["new_source_public_type_audits"][i] and
                driver["relative_source"]==driver["module"].replace(".","/")+".lean" and
                imports_of(driver_raw)==[t["module"]] and
                driver["public_type_count"]==t["public_type_count"] and
                driver["audits"]==t["audits"] and
                [x.removeprefix("#print axioms ") for x in driver_text.splitlines() if x.startswith("#print axioms ")]==
                    driver["literal_ordered_audits"] and
                len(driver["literal_ordered_audits"])==len(driver["audits"]) and
                all(cmd==name or
                    cmd==name.removeprefix(t["audit_namespace"]+".")
                    for cmd,name in zip(driver["literal_ordered_audits"],driver["audits"])) and
                len(re.findall(r"^example\b",driver_text,re.M))==driver["public_type_count"],
                "Exact complete imported-type examples and ordered labels")
        tm=types["modules"][i]
        declarations=[x for x in select_path(api,t["type_authority"]["declarations_path"])
                      if x["visibility"]=="public"]
        contracts=[x for x in types["rows"] if x["source_index"]==i]
        require(tm["source_index"]==i and tm["module"]==t["module"] and
                tm["namespace"]==t["audit_namespace"] and pin3(tm["source"])==t["source"] and
                pin3(tm["driver"])==driver["source"] and tm["api"]==t["author_api"] and
                tm["ordered_qualified_audits"]==t["audits"] and
                tm["source_literal_audits"]==t["literal_ordered_audits"] and
                tm["driver_literal_audits"]==driver["literal_ordered_audits"] and
                len(contracts)==len(declarations)==t["public_type_count"]==tm["public_type_count"],
                "All public declarations have complete source and imported-type contracts")
        for j,(contract,declaration) in enumerate(zip(contracts,declarations)):
            parts=re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+",contract["api_declaration_locator"])
            path=[int(p) if p.isdigit() else p for p in parts]
            require(select_path(api,path)==declaration and
                    contract["type_index"]==j and contract["module"]==t["module"] and
                    pin3(contract["source"])==t["source"] and pin3(contract["driver"])==driver["source"] and
                    contract["qualified_name"]==declaration["qualified_name"] and
                    contract["complete_source_header"]==declaration["full_header"] and
                    contract["complete_source_type"]==declaration["full_type"] and
                    contract["complete_source_header"] in text and
                    contract["complete_imported_example"] in driver_text and
                    contract["complete_imported_example"].startswith("example") and
                    contract["qualified_name"] in contract["complete_imported_example"] and
                    contract["imported_example_header"] in contract["complete_imported_example"],
                    "Exact complete public type and unchanged whole driver example")
        seen.add(t["module"])
    all_rows={row["module"]:row for row in graph["providers"]+graph["selected"]}
    reached=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in reached: return
        require(name in all_rows,"No missing import")
        reached.add(name)
        for imported in all_rows[name]["imports"]: visit(imported)
    for t in targets: visit(t["module"])
    require(reached==set(all_rows) and len(reached)==53 and
            graph["module_order"]==[p["module"] for p in graph["providers"]]+
                [t["module"] for t in targets],
            "Exact necessary53-module cone, no extra prior object")
    (OUT/"MANIFEST.json").write_bytes(raw)
    (OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED48_FIVE_SOURCE_INPUTS_VERIFIED",
        "selection":m["selection"],"source_bundle":m["source_bundle"],
        "public_types":m["public_types"],"guard20_snapshot":m["guard20_snapshot"],
        "restoration_helper":m["restoration_helper"],
        "current_consumption_context":m["current_consumption_context"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":48,"native_providers_to_copy":24,"external_providers_to_copy":24,
        "provider_object_bytes":39372480,"saved_git_objects_to_copy":45,
        "first_carrier_objects_to_copy":3,"new_external_archive_acquisitions_planned":3,
        "copy_only_carrier_import":component,"guard21_snapshot":snapshot,
        "new_sources":5,"new_source_bytes":56700,
        "new_full_public_types":36,"new_ordered_source_audits":22,
        "excluded_previously_entered_or_qualified_source_ids":925,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    CURRENT_MANIFEST=m
    return m

def restore_guard20_reuse(m, imports):
    """Copy45 exact saved providers; preserve original native and external scopes."""
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    import zlib
    descriptor_raw=get_blob(m["guard20_snapshot"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_ORIGINAL_GUARD22_EXACT_GUARD20_REUSE_V1" and
        d["status"]=="EXACT_ORIGINAL_GUARD20_REUSE_COPY_ONLY" and
        d["actual_source_compilations_allowed"] is False and d["passed_type_replay_allowed"] is False and
        d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False and
        all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
            "imported_type_audit_invocations","original_endpoint_requests","old_archive_downloads",
            "historical_registry_or_ledger_writes")),"Exact qualified-subset copy only")
    run=d["original_run"]
    require(run=={"run_id":53028590252,"job_id":164199125001,
        "head":"4a8ac11230a3486bb85a5d735cce43455bf9328b",
        "stage":"ac8d0a09f0b4359f85fe0459cd90104714390694","attempt":1},
        "Exact executed Guard20 origin")
    keys=("batch","cache","inventory","root_adoption","root_observation",
          "original_custody","original_carrier_catalog","actual_retention_inventory",
          "parent_provider_descriptor")
    docs={d[k]["git_blob"]:json.loads(get_blob(d[k])) for k in keys}
    b=docs[d["batch"]["git_blob"]];cache=docs[d["cache"]["git_blob"]]
    inventory=docs[d["inventory"]["git_blob"]];adoption=docs[d["root_adoption"]["git_blob"]]
    observation=docs[d["root_observation"]["git_blob"]]
    custody=docs[d["original_custody"]["git_blob"]]
    old_catalog=docs[d["original_carrier_catalog"]["git_blob"]]
    retention=docs[d["actual_retention_inventory"]["git_blob"]]
    parent_descriptor=docs[d["parent_provider_descriptor"]["git_blob"]]
    require(inventory["schema"]=="P196_GUARD20_ROOT_ORIGINAL_LOG_MEMBER_INVENTORY_V1" and
        inventory["status"]=="COMPLETE_ORIGINAL_CLOUD_STREAM_AND_EXPLICIT_PRIOR_OMISSION_INVENTORY" and
        inventory["counts"]=={"emitted_original_files":126,"omitted_prior_payloads":41,
            "metadata_aliases":9,"total_observer_members":176} and
        inventory["artifact_zip_acquired"] is False,"Complete original log custody")
    members={row["path"]:row["pin"] for row in inventory["members"]}
    require(len(members)==len(inventory["members"])==176 and
        members["BATCH_RECEIPT.json"]==d["batch"] and
        members["FRESH_CACHE_MANIFEST.json"]==d["cache"] and
        members["prior_object_carriers/CARRIER_CATALOG.json"]==d["original_carrier_catalog"] and
        members["control_evidence/CLOUD_CARRIER_INVENTORY.json"]==d["actual_retention_inventory"],
        "Complete original inventory and exact carrier metadata")
    require(custody["schema"]=="P196_GUARD20_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        custody["original_inventory"]==d["inventory"] and custody["artifact"]==d["original_artifact"] and
        all(custody["original_run"][k]==run[k] for k in ("run_id","job_id","head","stage","attempt")) and
        custody["original_run"]["status"]=="completed" and custody["original_run"]["conclusion"]=="failure" and
        custody["original_decoded_log"]==inventory["original_log"] and
        custody["artifact"]["id"]==18355718725 and custody["artifact"]["bytes"]==13239261 and
        custody["artifact"]["sha256"]=="8ce5dcfb7be1fdbafc98535c53f76935a3c88d01ba71ac0d18369aeac821a4db" and
        custody["artifact"]["upload_success"] is True and custody["artifact"]["zip_acquired"] is False and
        custody["evidence"]["decoded_files"]==126 and custody["evidence"]["decoded_chunks"]==202 and
        custody["evidence"]["decoded_bytes"]==3251563 and custody["evidence"]["prior_omission_markers"]==41 and
        custody["evidence"]["actual_retention_inventory"]==d["actual_retention_inventory"] and
        custody["evidence"]["complete_original_cloud_output_inventory"] is True and
        custody["evidence"]["all_decoded_unique_blobs_published"] is True and
        all(custody[k]==0 for k in ("original_run_reexecutions","original_endpoint_reacquisitions",
            "old_original_endpoint_requests","source_provider_type_reexecutions")),
        "Preserve actual once-acquired original log and exact artifact retention")
    require(len(inventory["byte_identical_metadata_aliases"])==9 and
        inventory["byte_identical_metadata_aliases"]==custody["byte_identical_metadata_aliases"] and
        all(members[r["path"]]==members[r["original_path"]]==r["pin"]
            for r in inventory["byte_identical_metadata_aliases"]),"Exact original metadata byte aliases")
    expected_retained=[{"path":r["path"],"pin":r["pin"]}
        for r in sorted(old_catalog["rows"],key=lambda r:r["path"])]
    require(old_catalog["schema"]=="P196_GUARD20_EXACT_PRIOR_CARRIER_CATALOG_V1" and
        old_catalog["descriptor"]==d["parent_provider_descriptor"] and len(old_catalog["rows"])==41 and
        retention["schema"]=="P196_GUARD20_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1" and
        retention["task"]=="root494839-original-guard20" and retention["run_id"]==run["run_id"] and
        retention["head"]==run["head"] and retention["scope"]=="PRIOR_PROVIDER_PAYLOADS_ONLY" and
        retention["catalogue"]=={"path":"prior_object_carriers/CARRIER_CATALOG.json",
            "pin":d["original_carrier_catalog"]} and retention["configured"] is True and
        retention["complete"] is True and retention["expected"]==retention["retained_and_omitted"]==expected_retained and
        retention["missing"]==[] and retention["expected_count"]==retention["omitted_count"]==41 and
        retention["omitted_payload_bytes"]==27821393 and retention["artifact_retention"] is True and
        retention["new_source_type_object_payloads_omitted"]==retention["source_or_provider_or_type_execution"]==0 and
        sorted(inventory["explicit_original_prior_omission_markers"],key=lambda r:r["path"])==
            [{"path":r["path"],"pin":r["pin"],"artifact_bytes_retained":True,
              "catalogue":d["original_carrier_catalog"],"reason":"EXACT_PRIOR_PROVIDER_DUPLICATE"}
             for r in expected_retained],"Actual41 retained payloads and original omission markers")
    require(adoption["schema"]=="P196_GUARD20_ROOT_NATIVE_ADOPTION_V1" and
        adoption["status"]=="FOUR_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED_TWO_WHOLE_SOURCE_REJECTIONS_PRESERVED" and
        adoption["original_run"]==run["run_id"] and adoption["original_job"]==run["job_id"] and
        adoption["activation"]==run["head"] and adoption["stage"]==run["stage"] and
        adoption["custody"]==d["original_custody"] and adoption["original_inventory"]==d["inventory"] and
        adoption["batch"]==d["batch"] and adoption["cache"]==d["cache"] and
        adoption["observation"]==d["root_observation"] and adoption["reader_qualification"]==d["reader_qualification"] and
        adoption["observer"]==d["observer"] and adoption["expected_plan"]==d["observer_plan"] and
        adoption["observer_distinct_peer"]==d["observer_peer"] and
        adoption["original_decoded_log_acquired"] is True and
        adoption["original_run_reexecutions"]==adoption["original_endpoint_reacquisitions"]==0 and
        observation["status"]=="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES" and
        observation["expected_plan"]==d["observer_plan"] and
        observation["custody_mode"]=="ORIGINAL_LOG_EXPLICIT_PRIOR_CARRIERS_OMITTED" and
        observation["original_decoded_log_acquired"] is True and
        observation["comparisons"]==len(observation["checks"])==867 and observation["findings"]==[] and
        all(x["pass"] is True for x in observation["checks"]) and
        observation["complete_batch_and_cache_verified"] is True and
        observation["adoptable_new_sources"]==adoption["accepted"] and
        observation["consumed_source_identities"]==adoption["consumed"] and
        len(observation["omission_witnesses"])==41,
        "Closed original source/type adoption; no new proof credit from omission")
    controls={}
    for key,item in d["control_members"].items():
        require(members[item["path"]]==item["pin"],"Original control member "+key)
        controls[key]=json.loads(get_blob(item["pin"]))
    act=controls["activation"];whole=act["whole_activation"]
    require(act["activation_commit"]==run["head"] and act["stage_commit"]==run["stage"] and
        act["run_id"]==run["run_id"] and act["run_attempt"]==1 and
        act["controller"]==whole["controller"]==d["original_controller"] and
        act["authority"]==whole["authority"]==d["original_authority"] and
        act["workflow"]==whole["workflow"]==d["original_workflow"] and
        whole["manifest"]==d["original_manifest"] and whole["selection"]==d["original_selection"] and
        d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
        d["control_members"]["selection"]["pin"]==d["original_selection"] and
        d["control_members"]["authority"]["pin"]==d["original_authority"] and
        controls["manifest"]["runtime"]==m["runtime"] and controls["manifest"]["limits"]==m["limits"],
        "Exact executed controls, runtime and limits")
    require(b["schema"]=="P196_ORIGINAL_GUARD20_COMPLETE_BATCH_V1" and
        b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
        b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
        [r["index"] for r in b["results"]]==list(range(6)) and
        [r["status"] for r in b["results"]]==["PASS","PASS","REJECTED","REJECTED","PASS","PASS"] and
        b["uninvoked"]==[] and b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==6 and
        b["imported_type_audit_compiler_invocations"]==4 and
        b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==
            b["prior_passed_type_audit_reexecutions"]==0 and
        [r["index"] for r in adoption["accepted"]]==[0,1,4,5] and
        [r["index"] for r in adoption["rejected"]]==[2,3] and adoption["uninvoked"]==[] and
        [r["index"] for r in adoption["consumed"]]==list(range(6)),
        "Four whole passes; two consumed whole failures; all6 entered")
    require(cache["schema"]=="P196_ORIGINAL_GUARD20_FRESH_CACHE_V1" and
        cache["copied_dependency_count"]==len(cache["restored_rows"])==41 and
        len(cache["native_restored_rows"])==20 and len(cache["root361_restored_rows"])==21 and
        cache["native_restored_rows"]==
            [r for r in cache["restored_rows"] if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"] and
        cache["root361_restored_rows"]==
            [r for r in cache["restored_rows"] if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"] and
        cache["rows"]==[] and len(cache["verified_new_guard_objects"])==4 and
        cache["root361_new_full_public_type_audits"]==0 and cache["omitted_qualified_objects"]==48 and
        cache["guard19_snapshot"]==d["parent_provider_descriptor"] and
        parent_descriptor["root_adoption"]==adoption["prior_scope"]["previous_original_adoption"] and
        len(old_catalog["rows"])==len(parent_descriptor["rows"])==41,
        "Exact45 current available objects; historical scopes preserved")
    def pin3(pin):
        return {key:pin[key] for key in ("git_blob","bytes","sha256")}
    def resolve(locator):
        require(locator["document"] in (d["cache"],d["root_adoption"],d["parent_provider_descriptor"]),"Exact current and inherited authority locators only")
        return select_path(docs[locator["document"]["git_blob"]],locator["path"])
    def row_digest(value):
        raw=json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    rows=d["rows"]
    require(len(rows)==len(d["provider_order"])==45 and
        [r["index"] for r in rows]==list(range(45)) and
        [r["module"] for r in rows]==d["provider_order"] and len(set(d["provider_order"]))==45 and
        sum(r["object"]["bytes"] for r in rows)==38902688 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in rows)==21 and
        d["counts"]=={"available_current":45,"available_native":24,"available_external":21,"restored":45,"native":24,"external_original":21,"object_bytes":38902688,"native_object_bytes":29968016,"external_object_bytes":8934672,"compressed_carriers":1,"raw_carriers":44,"payload_bytes":29603065,"new_full_public_type_credit":0,"omitted_available_current":0,"historical_qualified_omissions_retained":48} and
        imports.is_dir() and not any(imports.iterdir()),"Exact empty-cache45-object reuse")
    catalogue_raw=get_blob(m["prior_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    expected_catalogue_rows=[{"module":r["module"],"source":r["source"],"object":r["object"],
        "kind":r["kind"],"path":r["transport"]["retained_path"],"pin":r["transport"]["payload"],
        "transport_kind":r["transport"]["kind"],"qualification_locator":r["qualification_locator"],
        "qualification_digest":r["qualification_digest"],"original_scope_unchanged":True,
        "new_full_public_type_credit":0} for r in rows]
    require(catalogue["schema"]=="P196_GUARD22_EXACT_PRIOR_CARRIER_CATALOG_V1" and
        catalogue["status"]=="EXPECTED_ALLOWLIST_NOT_RUNTIME_EVIDENCE" and
        catalogue["descriptor"]==m["guard20_snapshot"] and catalogue["rows"]==expected_catalogue_rows and
        catalogue["counts"]=={"providers":45,"compressed":1,"raw":44,
            "object_bytes":38902688,"payload_bytes":29603065} and
        not PRIOR_CARRIER_ALLOWLIST and not OMITTED_PRIOR_CLOUD_FILES and
        PRIOR_CARRIER_CATALOG_PIN is None,"Exact omission catalogue; expected identities are not outcomes")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    catalogue_path=carriers/"CARRIER_CATALOG.json"
    with catalogue_path.open("xb") as stream:
        stream.write(catalogue_raw);stream.flush();os.fsync(stream.fileno())
    catalogue_path.chmod(0o444)
    check(catalogue_path.read_bytes(),m["prior_carrier_catalog"],"Exact retained catalogue")
    PRIOR_CARRIER_ALLOWLIST={r["path"]:r["pin"] for r in expected_catalogue_rows}
    require(len(PRIOR_CARRIER_ALLOWLIST)==45,"Unique exact prior payload paths")
    PRIOR_CARRIER_CATALOG_PIN=m["prior_carrier_catalog"]
    ready={};restored=[]
    for row in rows:
        module=row["module"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and
            module not in ready and row["original_scope_unchanged"] is True and
            row["new_source_or_type_credit"]==0 and
            all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
            "Unique exact provider and complete import order")
        snapshot=resolve(row["snapshot_locator"]);qualification=resolve(row["qualification_locator"])
        require(row_digest(snapshot)==row["snapshot_digest"] and
            row_digest(qualification)==row["qualification_digest"],
            "Complete original qualification retained by immutable locator and canonical digest")
        if row["kind"]=="ORIGINAL_GUARD20_SOURCE_AND_TYPES_PASS":
            target=next(t for t in controls["manifest"]["build_order"] if t["module"]==module)
            q=next(r for r in b["results"] if r["index"]==target["index"])
            require(qualification in adoption["accepted"] and
                qualification["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                qualification["original_run"]=={k:run[k] for k in ("run_id","job_id","head","attempt")} and
                pin3(qualification["source"])==row["source"] and
                qualification["object"]==row["object"] and q["source"]==row["source"] and
                q["status"]=="PASS" and q["usable_fresh_object"] is True and
                q["original"]["status"]=="PASS" and q["original"]["exit_code"]==0 and
                q["original"]["adoptable_object"] is True and
                q["original"]["candidate_object"]==row["object"] and
                q["imported_type_audit"]["status"]=="PASS" and
                q["imported_type_audit"]["exit_code"]==0 and
                q["imported_type_audit"]["source"]==target["public_type_audit"]["source"] and
                q["imported_type_audit"]["public_type_count"]==target["public_type_count"] and
                snapshot=={"module":module,"fresh":{"index":target["index"],
                    "source":target["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD20_SOURCE_BUILD"}},
                "Exact original source and imported-type PASS")
            evidence=qualification["evidence"]
            require(json.loads(get_blob(evidence["qualified_receipt"]))==q and
                json.loads(get_blob(evidence["source_receipt"]))==q["original"] and
                json.loads(get_blob(evidence["type_receipt"]))==q["imported_type_audit"] and
                audits(get_blob(evidence["source_stdout"]).decode("utf-8"),target["audits"])==
                    q["original"]["printed_axioms"] and
                audits(get_blob(evidence["type_stdout"]).decode("utf-8"),target["audits"])==
                    q["imported_type_audit"]["printed_axioms"],
                "Original source and type receipt text only; no compiler replay")
        else:
            parent=resolve(row["parent_row_locator"])
            require(row["parent_row_locator"]["document"]==d["parent_provider_descriptor"] and
                row_digest(parent)==row["parent_row_digest"] and
                snapshot in cache["restored_rows"] and snapshot["module"]==module and
                pin3(snapshot["source"])==row["source"] and snapshot["object"]==row["object"] and
                qualification==snapshot and parent["module"]==module and
                parent["source"]==row["source"] and parent["object"]==row["object"] and
                parent["imports"]==row["imports"] and parent["original_scope"]==row["original_scope"] and
                snapshot["original_snapshot_locator"]==parent["snapshot_locator"] and
                snapshot["original_snapshot_digest"]==parent["snapshot_digest"] and
                snapshot["original_qualification_locator"]==parent["qualification_locator"] and
                snapshot["original_qualification_digest"]==parent["qualification_digest"] and
                snapshot["retained_carrier"]==row["transport"] and
                snapshot["status"]=="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT" and
                snapshot["original_qualification_scope_unchanged"] is True and
                snapshot["new_full_public_type_credit"]==0,
                "Previously qualified provider actually copied by original20; complete inherited scope")
            if row["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS":
                require(snapshot in cache["root361_restored_rows"] and
                    snapshot["kind"]==parent["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" and
                    row["original_scope"]["no_compile"] is True and
                    row["original_scope"]["no_replay"] is True and
                    row["original_scope"]["full_public_type_audits_granted"]==0,
                    "External original named-audit scope; no new full-type credit")
            else:
                require(row["kind"]=="QUALIFIED_NATIVE_COPIED_IN_GUARD20" and
                    snapshot in cache["native_restored_rows"],"Unchanged original native scope")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged exact supplier "+name)
        transport=row["transport"];item=row["guard20_member"]
        require(transport["object"]==row["object"] and
            members[item["path"]]==item["pin"]==transport["payload"],
            "Original19 artifact inventory witnesses the exact prior carrier")
        payload=get_blob(transport["payload"])
        if transport["kind"] == "EXACT_ZLIB_ORIGINAL_OBJECT":
            carrier = json.loads(get_blob(transport["carrier_descriptor"]))
            require(module == "P196.Foundations.LychrelDigitSums" and
                    carrier["schema"] == "p196-exact-zlib-object-carrier-v1" and
                    carrier["algorithm"] == transport["algorithm"] == "zlib" and
                    carrier["compressed"] == transport["payload"] and
                    carrier["object"] == row["object"] and
                    row["object"]["bytes"] == 13922984 and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean.zlib",
                    "Documented exact Foundation compressed carrier, no raw-blob assumption")
            decoder = zlib.decompressobj()
            raw = decoder.decompress(payload, row["object"]["bytes"] + 1)
            require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                    "Exactly one complete bounded zlib stream")
        else:
            require(transport["kind"] == "EXACT_RAW_GIT_OBJECT" and
                    transport["payload"] == row["object"] and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean",
                    "Exact published raw object carrier")
            raw = payload
        check(raw, row["object"], "Authenticated original object "+module)
        dest = imports/(module.replace(".","/")+".olean")
        require(not dest.exists(), "No original object is replaced")
        dest.parent.mkdir(parents=True, exist_ok=True)
        for path,data,pin in ((dest,raw,row["object"]),
                              (OUT/transport["retained_path"],payload,transport["payload"])):
            with path.open("xb") as stream:
                stream.write(data);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444)
            check(path.read_bytes(), pin, "Exact copied and retained bytes "+module)
        record={"module":module,"source":row["source"],"object":row["object"],
            "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","kind":row["kind"],
            "original_guard20_cache":d["cache"],"original_guard20_adoption":d["root_adoption"],
            "original_snapshot_locator":row["snapshot_locator"],"original_snapshot_digest":row["snapshot_digest"],
            "original_qualification_locator":row["qualification_locator"],
            "original_qualification_digest":row["qualification_digest"],"retained_carrier":transport,
            "original_qualification_scope_unchanged":True,"new_full_public_type_credit":0,
            "source_compiler_invocations":0,"provider_compiler_invocations":0,
            "imported_type_audit_invocations":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(row["index"]));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],
            "index":row["index"],"origin":"ORIGINAL_GUARD20_QUALIFIED_SUBSET_COPIED"}
    require(len(ready)==len(restored)==45 and
        sum(r["object"]["bytes"] for r in restored)==38902688 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==21,
        "All45 exact saved providers; no prior source or type entry")
    (OUT/"PRIOR_PROVIDER_DESCRIPTOR.json").write_bytes(descriptor_raw)
    (OUT/"PRIOR_PROVIDER_ADOPTION.json").write_bytes(get_blob(d["root_adoption"]))
    (OUT/"PRIOR_ORIGINAL_CUSTODY.json").write_bytes(get_blob(d["original_custody"]))
    emit_cloud_files(carriers)
    save(OUT/"RESTORED_GUARD20_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD22_EXACT_SUBSET_COPY_RESULT_V1",
        "descriptor":m["guard20_snapshot"],"rows":restored,
        "scope_retention":"Immutable whole-row locators and canonical digests; no original scope changed",
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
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

def finalize_prior_cloud_inventory():
    """Record only physically retained exact prior payloads; all fresh payloads use the original emitter."""
    expected=[{"path":name,"pin":pin} for name,pin in sorted(PRIOR_CARRIER_ALLOWLIST.items())]
    retained=[]
    for name,pin in sorted(OMITTED_PRIOR_CLOUD_FILES.items()):
        require(name in PRIOR_CARRIER_ALLOWLIST and
                PRIOR_CARRIER_ALLOWLIST[name]==pin and name not in EMITTED_CLOUD_FILES,
                "Only exact prior payloads are omitted")
        path=OUT/name
        require(path.is_file(),"Omitted payload remains in the uploaded artifact")
        check(path.read_bytes(),pin,"Final retained prior payload "+name)
        retained.append({"path":name,"pin":pin})
    catalogue=None
    if PRIOR_CARRIER_CATALOG_PIN is not None:
        path=OUT/"prior_object_carriers/CARRIER_CATALOG.json"
        check(path.read_bytes(),PRIOR_CARRIER_CATALOG_PIN,"Exact emitted carrier catalogue")
        require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES,
                "Catalogue metadata is emitted in full")
        catalogue={"path":"prior_object_carriers/CARRIER_CATALOG.json",
                   "pin":PRIOR_CARRIER_CATALOG_PIN}
    missing=[row["path"] for row in expected if row["path"] not in OMITTED_PRIOR_CLOUD_FILES]
    first_copy={"configured":CURRENT_MANIFEST is not None,"complete":False,
        "expected_new_objects":3,"retained_and_fully_emitted":[],"object_count":0,
        "object_bytes":0,"result":None,"scope":"NEW_FIRST_CARRIER_OBJECTS_FULL_CLOUD_BYTES"}
    result_path=OUT/"COPY_ONLY_CARRIER_IMPORT/COPY_ONLY_CARRIER_IMPORT_RESULT.json"
    if result_path.is_file():
        result_raw=result_path.read_bytes();result=json.loads(result_raw)
        require(result["schema"]=="P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RESULT_V1",
                "Exact first-copy result schema")
        first_copy["result"]={"path":str(result_path.relative_to(OUT)),
            "pin":{"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}}
        require(str(result_path.relative_to(OUT)) in EMITTED_CLOUD_FILES,
                "First-copy accounting is fully emitted")
        for row in result["copies"]:
            path=OUT/"COPY_ONLY_CARRIER_IMPORT"/row["retained_object_path"]
            name=str(path.relative_to(OUT))
            require(path.is_relative_to(OUT/"COPY_ONLY_CARRIER_IMPORT/objects") and
                    name not in PRIOR_CARRIER_ALLOWLIST and name not in OMITTED_PRIOR_CLOUD_FILES and
                    name in EMITTED_CLOUD_FILES,"New first-copy object is not a prior cloud omission")
            check(path.read_bytes(),row["object"],"Final full-emitted new external object")
            first_copy["retained_and_fully_emitted"].append(
                {"module":row["module"],"path":name,"pin":row["object"]})
        first_copy["object_count"]=len(first_copy["retained_and_fully_emitted"])
        first_copy["object_bytes"]=sum(r["pin"]["bytes"] for r in first_copy["retained_and_fully_emitted"])
        first_copy["complete"]=(result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
            first_copy["object_count"]==3 and first_copy["object_bytes"]==469792)
        if result["status"]=="COMPLETE_EXACT_COPY_ONLY":
            require(first_copy["complete"],"All three completed first-copy objects retained and emitted")
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD22_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(row["pin"]["bytes"] for row in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "first_carrier_import":first_copy,
        "source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence"
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)

def restore_new_rank_carriers(m, imports, ready):
    """First-copy the exact three reviewed rank carriers; any failure stops source entry."""
    component=m["copy_only_carrier_import"]
    helper=get_blob(component["helper"])
    folder=OUT/"control_components";folder.mkdir(exist_ok=True)
    helper_path=folder/"copy_only_carrier_import.py"
    with helper_path.open("xb") as stream:
        stream.write(helper);stream.flush();os.fsync(stream.fileno())
    check(helper_path.read_bytes(),component["helper"],"Exact reviewed first-copy helper")
    namespace={"__name__":"p196_guard22_copy_only_rank_carriers","__file__":str(helper_path)}
    exec(compile(helper.decode("utf-8"),str(helper_path),"exec"),namespace)
    require(namespace["DESCRIPTOR_PIN"]==component["descriptor"] and
            list(namespace["ARTIFACT_IDS"])==component["artifact_ids"],
            "Exact reviewed first-copy entry and artifact allowlist")
    evidence=OUT/component["evidence_directory"]
    require(evidence.parent==OUT and not evidence.exists(),
            "Fresh first-copy evidence root is directly inside OUT")
    original_ready={name:dict(row) for name,row in ready.items()}
    new_ready,records=namespace["restore_rank_carriers"](
        component["descriptor"],imports,ready,evidence,get_blob,api_json,download,TOKEN,m["runtime"])
    require(new_ready is ready and len(records)==3 and len(ready)==48 and
            all(ready[name]==row for name,row in original_ready.items()) and
            [r["module"] for r in records]==component["modules"] and
            sum(r["object"]["bytes"] for r in records)==469792,
            "Exactly three original objects added; every old qualification remains unchanged")
    result_path=evidence/"COPY_ONLY_CARRIER_IMPORT_RESULT.json"
    result_raw=result_path.read_bytes();result=json.loads(result_raw)
    expected_counts={
        "new_external_archive_acquisition_attempts":3,
        "artifact_metadata_requests":3,"artifact_redirect_requests":3,
        "bounded_public_download_attempts":3,"new_external_archive_acquisitions":3,
        "providers_installed":3,"existing_guard_1_through_21_endpoint_rereads":0,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"official_checker_invocations":0,
        "refs_written":0,"new_full_public_type_credit":0}
    require(result["schema"]=="P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RESULT_V1" and
            result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
            result["descriptor"]==component["descriptor"] and
            result["copies"]==records and result["counts"]==expected_counts and
            result["artifact_ids_started"]==component["artifact_ids"] and
            result["failure_class"] is None,
            "Complete first-copy accounting before any selected source process")
    for row in records:
        path=evidence/row["retained_object_path"]
        require(path.is_relative_to(evidence/"objects") and
                str(path.relative_to(OUT)) not in PRIOR_CARRIER_ALLOWLIST and
                row["new_object_cloud_bytes_must_be_emitted"] is True,
                "The new rank object cannot enter the old-payload omission allowlist")
        check(path.read_bytes(),row["object"],"Retained new rank object")
        check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),
              row["object"],"Installed original rank object")
    emit_cloud_files(evidence)
    for row in records:
        name=str((evidence/row["retained_object_path"]).relative_to(OUT))
        require(name in EMITTED_CLOUD_FILES and name not in OMITTED_PRIOR_CLOUD_FILES,
                "Every newly acquired rank object is fully cloud-emitted before source entry")
    locator={"path":str(result_path.relative_to(OUT)),
             "pin":{"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}}
    return ready,records,locator,result["counts"]

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard22-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,saved_restored=restore_guard20_reuse(m,imports)
    ready,new_carrier_restored,copy_result,copy_counts=restore_new_rank_carriers(m,imports,ready)
    restored=saved_restored+new_carrier_restored
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==48 and len(native_restored)==24 and
            len(external_restored)==24 and len(saved_restored)==45 and len(new_carrier_restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==39372480,
            "Exact required48 originals with their original scopes")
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
                                         "index":index,"origin":"ORIGINAL_GUARD22_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==5 and
            new_calls==len(results) and
            len(type_results)==sum(r["original"]["status"]=="PASS" for r in results),
            "No prior provider or type entry; one current source and driver gate")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{
        "schema":"P196_ORIGINAL_GUARD22_FRESH_CACHE_V1",
        "guard20_snapshot":m["guard20_snapshot"],
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"saved_git_restored_rows":saved_restored,
        "first_carrier_import_rows":new_carrier_restored,"prior_ready_object_count":48,
        "copied_dependency_count":48,"native_objects_copied":24,
        "root361_objects_copied":24,"saved_git_objects_copied":45,
        "root361_saved_objects_copied":21,"first_carrier_objects_copied":3,
        "copy_only_carrier_import_result":copy_result,"copy_only_carrier_import_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "guard21_snapshot":m["guard21_snapshot"],"root361_new_full_public_type_audits":0,
        "required_prior_object_bytes":39372480,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,
        "rows":[],"verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "global_prior_qualification_scope_unchanged":True,
        "omitted_qualified_objects":50,"available_current_provider_count":50,
        "omitted_available_current":2,"historical_qualified_omissions_retained":48,"historical_registry_or_ledger_writes":0,
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0})
    save(OUT/"BATCH_RECEIPT.json",{
        "schema":"P196_ORIGINAL_GUARD22_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "saved_git_restored_original_cache":saved_restored,
        "first_carrier_import_original_cache":new_carrier_restored,
        "saved_git_objects_copied":45,"root361_saved_objects_copied":21,
        "first_carrier_objects_copied":3,
        "copy_only_carrier_import_result":copy_result,"copy_only_carrier_import_counts":copy_counts,
        "new_external_archive_acquisitions":copy_counts["new_external_archive_acquisitions"],
        "guard21_snapshot":m["guard21_snapshot"],
        "global_pool_accounting":m["global_pool_accounting"],
        "guard20_snapshot":m["guard20_snapshot"],"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,
        "new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),
        "imported_type_audit_results":type_results,
        "prior_fresh_objects_copied":len(native_restored),
        "root361_objects_copied":len(external_restored),
        "root361_restored_original_cache":external_restored,
        "root361_new_full_public_type_audits":0,"prior_passed_type_audit_reexecutions":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "quarantined_imported_type_audit_compiler_invocations":0,
        "global_prior_qualification_scope_unchanged":True,
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,
        "separate_official_object_checker":False})
    return 0 if len(results)==5 and all(r["usable_fresh_object"] for r in results) else 1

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
