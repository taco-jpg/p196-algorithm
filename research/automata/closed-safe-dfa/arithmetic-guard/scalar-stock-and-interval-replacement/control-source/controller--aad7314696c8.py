#!/usr/bin/env python3
"""Copy58 exact qualified objects; compile the fixed five fresh proof sources and74 imported public types."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard19"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard19-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard19"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"0f81db26307cb436ddbdbe6e12098df5e38a50a8","bytes":73916,"sha256":"eef7bcc38e9d2acbb3e383fc432f7ffd37bc6b9d77f026edcb9ab1f50702a344"}
AUTHORITY_PIN={"git_blob":"960023f10b9f51790d5968e3bef4c765f6501251","bytes":13998,"sha256":"e1e137e5b9834365611780863cf0b9414b9bddbc43709b96e8446fe4091bdcfd"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard19-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard19-inputs-"+os.environ["GITHUB_RUN_ID"])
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
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard19-ACTIVATE.json").read_bytes()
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
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD19_NATIVE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
            "Exact current manifest and Root authority")
    for key in ("selection","counts","limits","guard18_snapshot","restoration_helper",
                "current_consumption_context","source_bundle","public_types",
                "current_dependency_bindings","source_reviews","workflow_path","activation_path"):
        require(m[key]==a[key], "Authority field "+key)
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
            a["dependency_cache_rebuild_authorized"] is False and
            a["dependency_cache_source_ids"]==[] and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_qualified_objects_copied"]==58 and
            a["native_qualified_objects_copied"]==37 and
            a["root361_qualified_objects_copied"]==21 and
            a["root361_new_full_public_type_credit"]==0 and
            all(a[key]==0 for key in ("restored_provider_compiler_invocations",
                "prior_imported_type_audit_reexecutions","old_archive_downloads",
                "old_original_endpoint_requests","historical_registry_or_ledger_writes")) and
            a["automatic_retry_allowed"] is False and
            a["separate_official_object_checker"] is False,
            "Fixed fresh-source entry, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD19_EXACT_SELECTION_V1" and
            s["status"]=="FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
            {k:v for k,v in s.items() if k not in ("schema","status")}==
            {k:v for k,v in m.items() if k not in ("schema","selection")},
            "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":58,"native_qualified_objects":37,
        "external_original_objects":21,"restored_object_bytes":44989448,
        "native_object_bytes":36054776,"external_object_bytes":8934672,
        "external_new_full_public_type_credit":0,"dependency_cache_sources":0,
        "new_guard_sources":5,"source_processes_max":5,"source_bytes":68704,
        "total_source_ordered_axioms":52,"new_public_types":74,
        "imported_type_audits_max":5,"driver_bytes":32212,
        "bounded_computational_sources":0,"quarantined_objects":0,
        "quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and
            m["workflow_path"]==WORKFLOW_PATH and m["checkpoint_root"]==CHECKPOINT_ROOT and
            m["activation_path"]==ACTIVATION_PATH and
            m["automatic_retry_allowed"] is False and
            m["separate_official_object_checker"] is False,
            "Exact fixed58/five/74/52 scope")
    d=json.loads(get_blob(m["guard18_snapshot"]))
    helper=get_blob(m["restoration_helper"]).decode("utf-8")
    require(helper in Path(__file__).read_text(encoding="utf-8"),
            "Exact independently reviewable literal restoration function")
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    base=json.loads(get_blob(consumed["base_context"]))
    previous_inputs=json.loads(get_blob(consumed["guard18_original_inputs"]))
    require(consumed["schema"]=="P196_GUARD19_EXACT_SOURCE_NONREENTRY_CONTEXT_V1" and
            consumed["status"]=="DATA_ONLY_NO_LEDGER_REWRITE" and
            base["count"]==len(base["consumed_source_ids"])==803 and
            len(set(base["consumed_source_ids"]))==803 and
            consumed["guard18_original_inputs"]==d["control_members"]["verified_inputs"]["pin"] and
            consumed["guard18_cache"]==d["cache"] and
            [x["pin"] for x in consumed["original_batches"][:-1]]==previous_inputs["prior_batches"] and
            consumed["original_batches"][-1]["pin"]==d["batch"] and
            [x["generation"] for x in consumed["original_batches"]]==list(range(1,19)),
            "Exact original consumed history and source-only scope")
    entered={row["source"]["git_blob"] for batch in consumed["original_batches"]
             for row in batch["entered"]}
    require(len(entered)==consumed["original_entered_count"]==87 and
            entered==set(consumed["original_entered_source_ids"]) and
            len(set(consumed["external_source_ids"]))==21 and
            set(consumed["excluded_source_ids"])==
                set(base["consumed_source_ids"])|entered|set(consumed["external_source_ids"]) and
            len(consumed["excluded_source_ids"])==len(set(consumed["excluded_source_ids"]))==911 and
            consumed["count"]==911,
            "All911 previously entered or qualified identities excluded")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==5 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and
            not set(ids).intersection(consumed["excluded_source_ids"]) and
            sum(t["source"]["bytes"] for t in targets)==68704 and
            [t["public_type_count"] for t in targets]==[11,4,15,24,20] and
            [len(t["audits"]) for t in targets]==[7,3,13,18,11],
            "Exact five fresh identities, preserved type and audit counts")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    expected_providers=[{k:row[k] for k in ("module","source","object","imports","kind")}
                        for row in d["rows"]]
    require(graph["schema"]=="P196_ORIGINAL_GUARD19_EXACT_DEPENDENCIES_V1" and
            graph["guard18_snapshot"]==m["guard18_snapshot"] and
            graph["providers"]==expected_providers and
            graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")}
                                for t in targets] and
            graph["counts"]=={"providers":58,"native_providers":37,"external_providers":21,
                "selected":5,"modules":63,"missing":0,"cycles":0,"unnecessary_providers":0},
            "Exact current dependency cone")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and
                all(name in seen for name in provider["imports"]),
                "Topological qualified original provider")
        seen.add(provider["module"])
    require(len(seen)-len(OFFICIAL_SDK_MODULES)==58, "Exactly58 unique providers")
    bundle=json.loads(get_blob(m["source_bundle"]))
    types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD19_COMPLETE_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==5 and bundle["source_bytes"]==68704 and
            bundle["driver_bytes"]==32212 and
            types["schema"]=="P196_ORIGINAL_GUARD19_PUBLIC_TYPE_CONTRACTS_V1" and
            types["counts"]=={"modules":5,"full_public_types":74,"ordered_audits":52} and
            len(types["new_modules"])==5 and
            types["drivers"]==m["new_source_public_type_audits"] and
            m["public_type_audits_by_module"]==
                {t["module"]:t["public_type_audit"] for t in targets},
            "Complete literal source, driver and full-type data")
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
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"] and
                all(cmd=="#print axioms "+name or
                    cmd=="#print axioms "+name.removeprefix(t["module"]+".")
                    for cmd,name in zip(t["literal_ordered_audits"],t["audits"])) and
                len(t["literal_ordered_audits"])==len(t["audits"]),
                "Exact imports, options and ordered source audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M) and
                not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver_text,re.M),
                "No new-source or imported-driver proof bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(select_path(api,binding["api_source_path"])==
                select_path(peer,binding["peer_source_path"])==t["source"] and
                peer["status"]==binding["peer_status"],
                "Exact independently reviewed current source")
        db=t["driver_authority"];dp=json.loads(get_blob(db["independent_peer"]))
        require(select_path(dp,db["peer_driver_path"])==driver["source"] and
                dp["status"]==db["peer_status"] and
                select_path(api,db["api_driver_path"])==driver["source"] and
                select_path(api,db["api_driver_text_path"])==driver_text,
                "Exact unchanged independently reviewed full-type driver")
        require(m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
                "author_api":t["author_api"],"independent_peer":t["independent_peer"],
                "source_authority_binding":binding,"driver_authority":db},
                "Current closed source and driver review bindings")
        expected_status="FRESH_NEW_SOURCE_UNCOMPILED" if i<3 else "FRESH_MEASURED_SOURCE_REPAIR_UNCOMPILED"
        require(t["status"]==expected_status and
                t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Five proof sources only, no computational probe")
        require(driver==types["drivers"][i] and
                driver["relative_source"]==driver["module"].replace(".","/")+".lean" and
                imports_of(driver_raw)==[t["module"]] and
                driver["public_type_count"]==t["public_type_count"] and
                driver["audits"]==t["audits"] and
                [x for x in driver_text.splitlines() if x.startswith("#print axioms ")]==
                    driver["literal_ordered_audits"] and
                len(driver["literal_ordered_audits"])==len(driver["audits"]) and
                all(cmd=="#print axioms "+name or
                    cmd=="#print axioms "+name.removeprefix(t["module"]+".")
                    for cmd,name in zip(driver["literal_ordered_audits"],driver["audits"])) and
                len(re.findall(r"^example\b",driver_text,re.M))==driver["public_type_count"],
                "Exact complete imported-type examples and ordered labels")
        tm=types["new_modules"][i];ta=t["type_authority"]
        declarations=select_path(api,ta["api_public_path"])
        if ta["filter_private"]: declarations=[x for x in declarations if not x["private"]]
        require(tm["module"]==t["module"] and tm["source"]==t["source"] and
                len(tm["rows"])==len(declarations)==t["public_type_count"],
                "Every current public declaration has one complete imported-type check")
        for contract,declaration in zip(tm["rows"],declarations):
            require(contract["author_declaration"]==declaration and
                    contract["complete_type_header"]==declaration[ta["header_key"]] and
                    contract["name"]==declaration[ta["name_key"]] and
                    contract["complete_type_header"] in text and contract["example"] in driver_text and
                    contract["example"].startswith("example") and
                    contract["name"] in contract["example"],
                    "Literal complete source type and driver example")
        seen.add(t["module"])
    all_rows={row["module"]:row for row in graph["providers"]+graph["selected"]}
    reached=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in reached: return
        require(name in all_rows,"No missing import")
        reached.add(name)
        for imported in all_rows[name]["imports"]: visit(imported)
    for t in targets: visit(t["module"])
    require(reached==set(all_rows) and len(reached)==63 and
            graph["module_order"]==[p["module"] for p in graph["providers"]]+
                [t["module"] for t in targets],
            "Exact necessary63-module cone, no extra prior object")
    (OUT/"MANIFEST.json").write_bytes(raw)
    (OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED58_FIVE_SOURCE_INPUTS_VERIFIED",
        "selection":m["selection"],"source_bundle":m["source_bundle"],
        "public_types":m["public_types"],"guard18_snapshot":m["guard18_snapshot"],
        "restoration_helper":m["restoration_helper"],
        "current_consumption_context":m["current_consumption_context"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":58,"native_providers_to_copy":37,"external_providers_to_copy":21,
        "provider_object_bytes":44989448,"new_sources":5,"new_source_bytes":68704,
        "new_full_public_types":74,"new_ordered_source_audits":52,
        "excluded_previously_entered_or_qualified_source_ids":911,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    CURRENT_MANIFEST=m
    return m

def restore_guard18_subset(m, imports):
    """Copy the exact58 required original objects; preserve all original scopes."""
    import zlib
    d = json.loads(get_blob(m["guard18_snapshot"]))
    require(d["schema"] == "P196_ORIGINAL_GUARD19_EXACT_GUARD18_SUBSET_V1" and
            d["status"] == "EXACT_ORIGINAL_GUARD18_SUBSET_COPY_ONLY" and
            d["actual_source_compilations_allowed"] is False and
            d["passed_type_replay_allowed"] is False and
            d["automatic_retry_allowed"] is False and
            d["separate_official_object_checker"] is False and
            all(d[key] == 0 for key in ("source_compiler_invocations",
                "provider_compiler_invocations", "imported_type_audit_invocations",
                "original_endpoint_requests", "old_archive_downloads",
                "historical_registry_or_ledger_writes")),
            "Exact qualified-subset copy only")
    run = d["original_run"]
    require(run == {"run_id":53014964391, "job_id":164153765985,
                    "head":"b3771e3eed5b1439923dc3f6cfc81d29bb1f6f9c", "attempt":1},
            "Exact original Guard18 origin")
    docs = {}
    for key in ("batch", "cache", "inventory", "root_adoption", "root_review",
                "observer_qualification"):
        docs[d[key]["git_blob"]] = json.loads(get_blob(d[key]))
    b = docs[d["batch"]["git_blob"]]
    cache = docs[d["cache"]["git_blob"]]
    inventory = docs[d["inventory"]["git_blob"]]
    adoption = docs[d["root_adoption"]["git_blob"]]
    review = docs[d["root_review"]["git_blob"]]
    require(inventory["run_id"] == run["run_id"] and
            inventory["job_id"] == run["job_id"] and inventory["head"] == run["head"] and
            inventory["original_run_reexecutions"] == 0 and inventory["file_count"] == 1054,
            "Complete authenticated original Guard18 custody")
    members = {row["path"]:row["pin"] for row in inventory["files"]}
    require(len(members) == len(inventory["files"]) == 1054 and
            sum(pin["bytes"] for pin in members.values()) == inventory["raw_bytes"],
            "Exact complete original member catalogue")
    def member(item):
        require(members[item["path"]] == item["pin"], "Original member identity")
        return get_blob(item["pin"])
    controls = {key:json.loads(member(item))
                for key,item in d["control_members"].items()}
    require(d["control_members"]["batch"]["pin"] == d["batch"] and
            d["control_members"]["cache"]["pin"] == d["cache"] and
            d["control_members"]["manifest"]["pin"] == d["original_manifest"] and
            d["control_members"]["selection"]["pin"] == d["original_selection"] and
            d["control_members"]["authority"]["pin"] == d["original_authority"] and
            controls["activation"]["controller"] == d["original_controller"] and
            controls["activation"]["authority"] == d["original_authority"] and
            controls["activation"]["manifest"] == d["original_manifest"] and
            controls["activation"]["selection"] == d["original_selection"] and
            controls["manifest"]["runtime"] == m["runtime"] and
            controls["manifest"]["limits"] == m["limits"],
            "Exact executed controls, toolchain and limits")
    require(review["findings"] == [] and review["comparisons"] == len(review["checks"]) == 186 and
            all(row["pass"] is True for row in review["checks"]) and
            adoption["root_review"] == d["root_review"] and
            adoption["observer_qualification"] == d["observer_qualification"] and
            adoption["inventory"] == d["inventory"] and
            adoption["batch"] == d["batch"] and adoption["cache"] == d["cache"] and
            adoption["provider_or_source_replay"] == 0,
            "Exact closed Root original-evidence adoption")
    require(b["schema"] == "P196_ORIGINAL_GUARD18_COMPLETE_BATCH_V1" and
            b["manifest"] == d["original_manifest"] and b["selection"] == d["original_selection"] and
            b["run_id"] == run["run_id"] and b["head"] == run["head"] and b["attempt"] == 1 and
            [r["index"] for r in b["results"]] == list(range(5)) and
            [r["status"] for r in b["results"]] == ["REJECTED","PASS","PASS","REJECTED","PASS"] and
            b["uninvoked"] == [] and b["source_compiler_invocations"] ==
                b["new_guard_source_compiler_invocations"] == 5 and
            b["imported_type_audit_compiler_invocations"] == 3 and
            b["dependency_cache_compiler_invocations"] ==
                b["restored_provider_compiler_invocations"] ==
                b["prior_passed_type_audit_reexecutions"] == 0,
            "Exact original three full passes and two consumed source failures")
    require(cache["copied_dependency_count"] == len(cache["restored_rows"]) == 83 and
            len(cache["native_restored_rows"]) == 62 and
            len(cache["root361_restored_rows"]) == 21 and
            cache["restored_rows"] ==
                cache["native_restored_rows"] + cache["root361_restored_rows"] and
            cache["rows"] == [] and
            cache["root361_new_full_public_type_audits"] == 0 and
            len(cache["verified_new_guard_objects"]) == len(adoption["accepted"]) == 3 and
            adoption["counts"]["native_qualified_pool_objects"] == 65 and
            adoption["counts"]["combined_qualified_objects"] == 86,
            "Complete prior qualification retained; this restoration is only a subset")
    def pin3(pin):
        return {key:pin[key] for key in ("git_blob","bytes","sha256")}
    def resolve(locator):
        require(locator["document"] in (d["cache"], d["root_adoption"]),
                "Only exact current authority documents")
        value = docs[locator["document"]["git_blob"]]
        for key in locator["path"]:
            value = value[key]
        return value
    rows = d["rows"]
    require(len(rows) == len(d["provider_order"]) == 58 and
            len(set(d["provider_order"])) == 58 and
            [r["module"] for r in rows] == d["provider_order"] and
            [r["index"] for r in rows] == list(range(58)) and
            sum(r["object"]["bytes"] for r in rows) == 44989448 and
            d["counts"]["native"] == 37 and d["counts"]["external_original"] == 21 and
            d["counts"]["new_full_public_type_credit"] == 0 and
            imports.is_dir() and not any(imports.iterdir()),
            "Exact empty-cache58-object restoration")
    ready = {}
    restored = []
    carriers = OUT / "prior_object_carriers"
    carriers.mkdir(exist_ok=False)
    for row in rows:
        module = row["module"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None and
                module not in ready and row["retain_complete_original_qualification_row"] is True and
                row["new_source_or_type_credit"] == 0 and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Unique module and complete original import order")
        snapshot = resolve(row["snapshot_locator"])
        qualification = resolve(row["qualification_locator"])
        if row["kind"] == "ORIGINAL_GUARD18_SOURCE_AND_TYPES_PASS":
            target = next(t for t in controls["manifest"]["build_order"] if t["module"] == module)
            q = b["results"][target["index"]]
            require(qualification in adoption["accepted"] and qualification["module"] == module and
                    qualification["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                    qualification["original_run"] == run and
                    q["status"] == "PASS" and q["usable_fresh_object"] is True and
                    q["original"]["status"] == "PASS" and q["original"]["exit_code"] == 0 and
                    q["original"]["adoptable_object"] is True and
                    q["original"]["candidate_object"] == qualification["object"] == row["object"] and
                    q["imported_type_audit"]["status"] == "PASS" and
                    q["imported_type_audit"]["exit_code"] == 0 and
                    q["imported_type_audit"]["source"] == target["public_type_audit"]["source"] and
                    q["imported_type_audit"]["public_type_count"] == target["public_type_count"] and
                    snapshot == {"module":module,"fresh":{
                        "index":target["index"],"source":target["source"],
                        "object":row["object"],"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"}} and
                    pin3(qualification["source"]) == pin3(row["source"]),
                    "Exact required source-and-full-type-qualified parent")
        else:
            require(snapshot == qualification and snapshot["module"] == module and
                    pin3(snapshot["source"]) == pin3(row["source"]) and
                    snapshot["object"] == row["object"],
                    "Exact previously qualified source/object snapshot")
            if row["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS":
                require(snapshot in cache["root361_restored_rows"] and
                        snapshot["imports"] == row["imports"] and
                        snapshot["origin"]["no_compile"] is True and
                        snapshot["origin"]["no_replay"] is True and
                        snapshot["origin"]["full_public_type_audits_granted"] == 0,
                        "Original external named-audit scope; zero full-type credit")
            else:
                require(row["kind"] == "PRIOR_NATIVE_QUALIFICATION_COPIED_IN_GUARD18" and
                        snapshot in cache["native_restored_rows"],
                        "Original native scope preserved without replay")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"], "Unchanged exact supplier "+name)
        transport = row["transport"]
        require(transport["object"] == row["object"], "Carrier retains the original object")
        payload = get_blob(transport["payload"])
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
        if "guard18_member" in transport:
            item = transport["guard18_member"]
            require(members[item["path"]] == item["pin"] == transport["payload"],
                    "Exact retained original Guard18 object member")
        dest = imports/(module.replace(".","/")+".olean")
        require(not dest.exists(), "No original object is replaced")
        dest.parent.mkdir(parents=True, exist_ok=True)
        for path,data,pin in ((dest,raw,row["object"]),
                              (OUT/transport["retained_path"],payload,transport["payload"])):
            with path.open("xb") as stream:
                stream.write(data);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444)
            check(path.read_bytes(), pin, "Exact copied and retained bytes "+module)
        folder = OUT/("restored_"+str(row["index"]))
        folder.mkdir(exist_ok=False)
        record = {
            "module":module,"source":row["source"],"object":row["object"],
            "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "kind":row["kind"],"original_snapshot":snapshot,
            "original_qualification":qualification,"retained_carrier":transport,
            "original_guard18_cache":d["cache"],"original_guard18_adoption":d["root_adoption"],
            "original_qualification_scope_unchanged":True,"new_full_public_type_credit":0,
            "source_compiler_invocations":0,"provider_compiler_invocations":0,
            "imported_type_audit_invocations":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],
                       "index":row["index"],"origin":"ORIGINAL_GUARD18_QUALIFIED_SUBSET_COPIED"}
    require(len(ready) == len(restored) == 58 and
            sum(r["object"]["bytes"] for r in restored) == 44989448 and
            sum(r["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored) == 21,
            "All58 exact copied objects, unchanged original scopes")
    save(carriers/"CARRIER_CATALOG.json",{
        "schema":"P196_GUARD19_RETAINED_ORIGINAL_OBJECT_CARRIERS_V1",
        "descriptor":m["guard18_snapshot"],"rows":[r["transport"] for r in rows]})
    emit_cloud_files(carriers)
    save(OUT/"RESTORED_GUARD18_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD19_EXACT_SUBSET_COPY_RESULT_V1",
        "descriptor":m["guard18_snapshot"],"rows":restored,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
    return ready, restored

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
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard19-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_guard18_subset(m,imports)
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==58 and len(native_restored)==37 and
            len(external_restored)==21 and
            sum(r["object"]["bytes"] for r in restored)==44989448,
            "Exact required58 originals with their original scopes")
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
                                         "index":index,"origin":"ORIGINAL_GUARD19_SOURCE_BUILD"}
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
        "schema":"P196_ORIGINAL_GUARD19_FRESH_CACHE_V1",
        "guard18_snapshot":m["guard18_snapshot"],
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"prior_ready_object_count":58,
        "copied_dependency_count":58,"native_objects_copied":37,
        "root361_objects_copied":21,"root361_new_full_public_type_audits":0,
        "required_prior_object_bytes":44989448,
        "dependency_compiler_invocations":0,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,
        "rows":[],"verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "global_prior_qualification_scope_unchanged":True,
        "omitted_qualified_objects":28,"historical_registry_or_ledger_writes":0,
        "old_original_endpoint_requests":0,"old_archive_downloads":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0})
    save(OUT/"BATCH_RECEIPT.json",{
        "schema":"P196_ORIGINAL_GUARD19_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "guard18_snapshot":m["guard18_snapshot"],"restored_provider_compiler_invocations":0,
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
    sys.exit(exit_code)
