#!/usr/bin/env python3
"""Copy77 saved qualified providers; compile ten sources and20 imported public types."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard38"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard38-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard38"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"e93cdcc6c7427de58c4ed36266df9100a25635bf","bytes":113084,"sha256":"c651f4cd28d49d945e27f298f4fbe22f1be191b1b081d0da71a8b4d901721c57"}
AUTHORITY_PIN={"git_blob":"27affdc12fb29ae8b7aab9d510ea70d21e60b000","bytes":66194,"sha256":"c5eeae06cafa26c8c3a85875ca4dde8eec1dba8384ac8fddc4934a1d8d6a6511"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard38-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard38-inputs-"+os.environ["GITHUB_RUN_ID"])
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
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard38-ACTIVATE.json").read_bytes()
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

def restore_adopted_guard34(m, imports, ready, restored):
    """Append four already-qualified objects after the literal saved54 restoration."""
    descriptor_raw=get_blob(m["adopted_guard34_descriptor"]);d=json.loads(descriptor_raw)
    parent=d["parent_saved54"]["manifest_bindings"]
    require(d["schema"]=="P196_GUARD35_ADOPTED_GUARD34_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        set(parent)=={"restoration_helper","prior_descriptor","saved_carrier_catalog",
            "adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper",
            "adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor",
            "adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor",
            "adopted_guard30_helper","adopted_guard30_descriptor",
            "adopted_guard31_helper","adopted_guard31_descriptor",
            "adopted_guard32_helper","adopted_guard32_descriptor"} and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==54 and
        sum(x["object"]["bytes"] for x in restored)==37465576,
        "Exact unchanged54 provider scope before four additive copies")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_GUARD34_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==2614 and a["findings"]==[] and
        a["original_provider_count"]==54 and a["provider_count_after_admission"]==58 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        a["new_original_object_bytes"]==1188328 and
        len(a["source_and_type_admissions"])==4 and len(a["rejected_sources"])==1 and
        len(a["consumed"])==5 and len(a["uninvoked"])==14 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original34 exact four-admission, one-rejection and fourteen-uninvoked partition")
    require(c["schema"]=="P196_GUARD34_ROOT_ORIGINAL_CUSTODY_V1" and
        c["status"]=="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION" and
        c["inventory"]==d["authorities"]["inventory"] and c["batch"]==d["authorities"]["batch"] and
        c["cache"]==d["authorities"]["cache"] and c["manifest"]==d["original_manifest"] and
        c["run_id"]==a["origin"]["run_id"]==b["run_id"] and
        c["job_id"]==a["origin"]["job_id"] and
        c["activation_commit"]==a["origin"]["activation_commit"]==b["head"] and
        c["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        c["root_authenticated_original_custody"] is True and c["complete_output_inventory"] is True and
        c["execution_facts"]["original_endpoint_reacquisitions"]==
        c["execution_facts"]["original_run_reexecutions"]==
        c["execution_facts"]["artifact_archive_downloads"]==
        c["execution_facts"]["restored_provider_compiler_invocations"]==0 and
        i["counts"]=={"files":375,"chunks":824,"raw_bytes":18966501,"binary_files":24} and
        len(i["published_unique_blobs"])==328 and len(i["files"])==375,
        "Exact saved original32 custody; historical pre-observer flag is not final admission")
    require(b["schema"]=="P196_ORIGINAL_GUARD34_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD34_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1,2,15,16] and
        [x["status"] for x in b["results"]]==["PASS","PASS","REJECTED","PASS","PASS"] and
        [x["index"] for x in b["uninvoked"]]==[3,4,5,6,7,8,9,10,11,12,13,14,17,18] and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==5 and
        b["imported_type_audit_compiler_invocations"]==4 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==4 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original34 sources0,1,15,16 only; all54 prior qualification rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==375 and len(d["providers"])==len(d["original_targets"])==4 and
        [p["module"] for p in d["providers"]]==
            ["P196.CarrySwitchPositiveStockCycle","P196.CarrySwitchOriginalNondepletingTail",
             "P196.CarrySwitchOriginalActualProfileControls","P196.CarrySwitchOriginalFiniteRenewal"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact four original source/object/type member lists")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard34_consumption_snapshot"]==d["authorities"] and
        all(b[name]==k[name]==m[name] for name in
            ("guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
             "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
             "guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot",
             "guard32_consumption_snapshot","guard33_consumption_snapshot",
             "saved_affine_snapshot")) and
        m["adopted_guard34_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":p["original_index"],"origin":"ORIGINAL_GUARD34_SOURCE_BUILD"}}
            for j,p in enumerate(d["providers"])],
        "Original34 authority and exact four accepted objects; earlier scopes remain literal")
    evidence_root=OUT/"adopted_guard34_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        oi=p["original_index"]
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==54+j and oi==[0,1,15,16][j] and q["index"]==oi and
            len(ready)==len(restored)==54+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==[2,6,3,1][j] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            len(p["ordered_audits"])==[2,6,2,1][j] and p["kind"]=="ORIGINAL_GUARD34_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==next(row for row in b["results"] if row["index"]==oi) and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard34/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard34_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":54+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard34_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(54+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(oi));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":54+j,
            "origin":"ORIGINAL_GUARD34_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==58 and
        sum(x["object"]["bytes"] for x in restored)==38653904 and
        d["counts"]["added_original_objects"]==4 and d["counts"]["added_object_bytes"]==1188328 and
        d["counts"]["total_qualified_objects"]==58 and d["counts"]["total_object_bytes"]==38653904 and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly58 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard34_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard34_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD34.json",result)
    return result


def restore_adopted_guard36(m, imports, ready, restored):
    """Copy one Root-adopted original36 object after the literal saved58 restoration."""
    descriptor_raw=get_blob(m["adopted_guard36_descriptor"]);d=json.loads(descriptor_raw)
    parent=d["parent_saved58"]["manifest_bindings"]
    require(d["schema"]=="P196_GUARD37_ADOPTED_GUARD36_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and d["adoption_bound"] is True and
        set(parent)=={"restoration_helper","prior_descriptor","saved_carrier_catalog",
            "adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper",
            "adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor",
            "adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor",
            "adopted_guard30_helper","adopted_guard30_descriptor",
            "adopted_guard31_helper","adopted_guard31_descriptor",
            "adopted_guard32_helper","adopted_guard32_descriptor",
            "adopted_guard34_helper","adopted_guard34_descriptor"} and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==58 and
        sum(x["object"]["bytes"] for x in restored)==38653904,
        "Exact unchanged58 provider scope before one additive copy")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_GUARD36_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==2957 and a["findings"]==[] and
        a["original_provider_count"]==58 and a["provider_count_after_admission"]==59 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        a["new_original_object_bytes"]==278872 and
        len(a["source_and_type_admissions"])==1 and len(a["rejected_sources"])==1 and
        len(a["consumed"])==2 and len(a["uninvoked"])==17 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original36 exact one-admission, one-rejection and seventeen-uninvoked partition")
    require(c["schema"]=="P196_ROOT_ORIGINAL36_CUSTODY_V1" and
        c["status"]=="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION" and
        c["inventory"]==d["authorities"]["inventory"] and c["batch"]==d["authorities"]["batch"] and
        c["cache"]==d["authorities"]["cache"] and c["manifest"]==d["original_manifest"] and
        c["run_id"]==a["origin"]["run_id"]==b["run_id"] and
        c["job_id"]==a["origin"]["job_id"] and
        c["activation_commit"]==a["origin"]["activation_commit"]==b["head"] and
        c["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        c["root_authenticated_original_custody"] is True and c["complete_output_inventory"] is True and
        c["execution_facts"]["original_endpoint_reacquisitions"]==
        c["execution_facts"]["original_run_reexecutions"]==
        c["execution_facts"]["artifact_archive_downloads"]==
        c["execution_facts"]["restored_provider_compiler_invocations"]==0 and
        i["counts"]=={"files":402,"chunks":889,"raw_bytes":21052695,"binary_files":22} and
        len(i["published_unique_blobs"])==352 and len(i["files"])==402,
        "Exact saved original36 custody; only Root complete observation permits admission")
    require(b["schema"]=="P196_ORIGINAL_GUARD36_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD36_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,19)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original36 source0 only; all58 prior qualification rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==402 and
        len(d["providers"])==len(d["original_targets"])==1 and
        [p["module"] for p in d["providers"]]==
            ["P196.CarrySwitchOriginalFirstReserveLoss"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact one original source/object/type member list")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard36_consumption_snapshot"]==d["authorities"] and
        m["guard35_pre_entry_snapshot"]==d["historical35_pre_entry_snapshot"] and
        all(b[name]==k[name]==m[name] for name in
            ("guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
             "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
             "guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot",
             "guard32_consumption_snapshot","guard33_consumption_snapshot","guard34_consumption_snapshot",
             "saved_affine_snapshot")) and
        m["adopted_guard36_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":p["original_index"],"origin":"ORIGINAL_GUARD36_SOURCE_BUILD"}}
            for j,p in enumerate(d["providers"])],
        "Original36 authority and exact one accepted object; earlier scopes remain literal")
    evidence_root=OUT/"adopted_guard36_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        oi=p["original_index"]
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==58+j and oi==[0][j] and q["index"]==oi and
            len(ready)==len(restored)==58+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==[5][j] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            len(p["ordered_audits"])==[4][j] and p["kind"]=="ORIGINAL_GUARD36_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==next(row for row in b["results"] if row["index"]==oi) and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard36/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard36_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":58+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard36_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(58+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(oi));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":58+j,
            "origin":"ORIGINAL_GUARD36_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==59 and
        sum(x["object"]["bytes"] for x in restored)==38932776 and
        d["counts"]["added_original_objects"]==1 and d["counts"]["added_object_bytes"]==278872 and
        d["counts"]["total_qualified_objects"]==59 and d["counts"]["total_object_bytes"]==38932776 and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly59 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard36_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard36_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD36.json",result)
    return result

def restore_adopted_guard37(m, imports, ready, restored):
    """Copy the eighteen Root-adopted original37 objects after the literal saved59 restoration."""
    descriptor_raw=get_blob(m["adopted_guard37_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD38_ADOPTED_GUARD37_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and d["adoption_bound"] is True,
        "Original37 complete Root adoption must be bound before any added copy")
    parent=d["parent_saved59"]["manifest_bindings"]
    require(set(parent)==set(["restoration_helper","prior_descriptor","saved_carrier_catalog","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper","adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard36_helper","adopted_guard36_descriptor"]) and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==59 and sum(x["object"]["bytes"] for x in restored)==38932776,
        "Exact unchanged59 provider scope before eighteen additive copies")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a==d["expected_original_adoption"] and c==d["expected_root_custody"] and
        a["schema"]=="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and a["findings"]==[] and
        a["comparisons"]==d["observation_comparisons"] and a["comparisons"]>0 and
        a["original_provider_count"]==59 and a["provider_count_after_admission"]==77 and
        a["new_original_object_bytes"]==d["counts"]["added_object_bytes"] and
        len(a["source_and_type_admissions"])==len(a["consumed"])==18 and
        a["rejected_sources"]==a["uninvoked"]==[] and
        [x["index"] for x in a["source_and_type_admissions"]]==list(range(18)) and
        a["consumed"]==d["original_partition"]["consumed"],
        "Exact complete original37 eighteen-admission Root authority")
    require(c["schema"]=="P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1" and
        c["status"]=="AUTHENTICATED_COMPLETE_ORIGINAL_BYTES" and
        c["inventory"]==d["authorities"]["inventory"] and
        c["origin"]["run_id"]==a["origin"]["run_id"]==b["run_id"]==53109759010 and
        c["origin"]["job_id"]==a["origin"]["job_id"]==164460838351 and
        c["origin"]["activation_commit"]==a["origin"]["activation_commit"]==b["head"]==
            "cb37a5aeea25109135c4d9b6c822d32f6242cfde" and
        c["origin"]["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        a["origin"]["root_authenticated_original_custody"] is True and
        a["origin"]["complete_output_inventory"] is True and
        c["original_log_acquired"] is False and c["artifact_download_requests"]==1 and
        c["original_endpoint_reacquisitions"]==c["original_run_reexecutions"]==
            c["source_provider_type_reexecutions"]==0 and
        a["original_native_archive_acquisitions"]==0 and a["evidence_recovery_archive_acquisitions"]==1 and
        a["provider_recompilations"]==0 and
        c["archive"]==d["physical_evidence"]["archive"] and
        i["schema"]=="P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1" and
        i["status"]=="COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED" and
        {"files":i["file_count"],"raw_bytes":i["total_uncompressed_bytes"]}==
            d["original_inventory_counts"]=={"files":699,"raw_bytes":55270189} and
        i["unique_blob_count"]==d["original_inventory_unique_blobs"]==572 and
        len(i["files"])==699 and i["omissions"]==[] and i["original_decoded_log_acquired"] is False,
        "Exact Root archive custody: one historical evidence recovery, zero current acquisition")
    require(b["schema"]=="P196_ORIGINAL_GUARD37_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD37_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==list(range(18)) and
        all(x["status"]==x["original"]["status"]=="PASS" and x["usable_fresh_object"] is True
            for x in b["results"]) and b["uninvoked"]==[] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==18 and
        b["imported_type_audit_compiler_invocations"]==len(b["imported_type_audit_results"])==18 and
        all(x["status"]=="PASS" for x in b["imported_type_audit_results"]) and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==18 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Eighteen original source/type passes; all59 original restoration rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==len(i["files"]) and
        len(d["providers"])==len(d["original_targets"])==18 and
        d["original_targets"]==json.loads(get_blob(d["original_manifest"]))["build_order"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact original source/object/type member lists")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard37_consumption_snapshot"]==d["authorities"] and
        m["historical_original37_manifest"]==d["original_manifest"] and
        all(b[name]==k[name]==m[name] for name in d["inherited_snapshot_fields"]) and
        m["guard35_pre_entry_snapshot"]==d["historical35_pre_entry_snapshot"] and
        m["adopted_guard37_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":p["original_index"],
            "origin":"ORIGINAL_GUARD37_SOURCE_BUILD"}} for p in d["providers"]],
        "Original37 authority and exact eighteen objects; inherited scopes stay literal")
    evidence_root=OUT/"adopted_guard37_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        oi=p["original_index"]
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==59+j and oi==j and q["index"]==oi and
            len(ready)==len(restored)==59+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==d["original_targets"][j]["public_type_count"] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            p["ordered_audits"]==d["original_targets"][j]["audits"] and p["kind"]=="ORIGINAL_GUARD37_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==next(row for row in b["results"] if row["index"]==oi) and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard37/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard37_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":59+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard37_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(59+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(oi));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":59+j,
            "origin":"ORIGINAL_GUARD37_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==77 and
        sum(x["object"]["bytes"] for x in restored)==d["counts"]["total_object_bytes"] and
        d["counts"]["added_original_objects"]==18 and d["counts"]["added_object_bytes"]==sum(p["object"]["bytes"] for p in d["providers"]) and
        d["counts"]["total_qualified_objects"]==77 and d["counts"]["total_object_bytes"]==38932776+d["counts"]["added_object_bytes"] and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly77 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard37_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard37_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD37.json",result)
    return result


def validate_inputs(a):
    global CURRENT_MANIFEST
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def utf16_slice(text,start,end):
        return text.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
    def lean_code(text):
        out=[];i=0;depth=0;quoted=False;escaped=False
        while i<len(text):
            c=text[i];pair=text[i:i+2]
            if depth:
                if pair=="/-": depth+=1;out.extend("  ");i+=2
                elif pair=="-/": depth-=1;out.extend("  ");i+=2
                else: out.append("\n" if c=="\n" else " ");i+=1
            elif quoted:
                out.append(c);i+=1
                if escaped: escaped=False
                elif c=="\\": escaped=True
                elif c=='"': quoted=False
            elif pair=="--":
                while i<len(text) and text[i]!="\n": out.append(" ");i+=1
            elif pair=="/-": depth=1;out.extend("  ");i+=2
            else:
                out.append(c);i+=1
                if c=='"': quoted=True
        require(depth==0,"Complete nested Lean comments")
        return "".join(out)
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD38_NATIVE_MANIFEST_V1" and
        m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
        "Exact current manifest and Root authority")
    shared=["counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","separate_official_object_checker","automatic_retry_allowed","global_qualification_policy","owner_freeze","guard23_snapshot","guard24_consumption_snapshot","adopted_guard25_descriptor","adopted_guard25_helper","adopted_guard25_retention","guard25_consumption_snapshot","adopted_guard26_descriptor","adopted_guard26_helper","adopted_guard26_retention","guard26_consumption_snapshot","current_owner_qualification","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard27_retention","guard27_consumption_snapshot","adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention","guard28_consumption_snapshot","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot","guard29_consumption_snapshot","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard30_retention","guard30_consumption_snapshot","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard31_retention","guard31_consumption_snapshot","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard32_retention","guard32_consumption_snapshot","guard33_consumption_snapshot","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard34_retention","guard34_consumption_snapshot","guard35_pre_entry_snapshot","adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention","guard36_consumption_snapshot","historical_original36_manifest","adopted_guard37_helper","adopted_guard37_descriptor","adopted_guard37_retention","guard37_consumption_snapshot","historical_original37_manifest","selection"]
    require(all(m[k]==a[k] for k in shared),"Literal Root-frozen current inputs")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
        a["dependency_cache_rebuild_authorized"] is False and a["dependency_cache_source_ids"]==[] and
        a["source_invocations_per_identity_in_this_run"]==1 and
        a["prior_qualified_objects_copied"]==a["saved_git_qualified_objects_copied"]==77 and
        a["native_qualified_objects_copied"]==52 and a["root361_qualified_objects_copied"]==25 and
        a["new_external_carrier_objects_copied"]==a["new_external_archive_acquisitions"]==0 and
        all(a[k]==0 for k in ("root361_new_full_public_type_credit","restored_provider_compiler_invocations",
            "prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests",
            "historical_registry_or_ledger_writes")) and
        a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
        "One fresh ten-source batch; no admitted provider or type replay")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    require(selection["schema"]=="P196_ORIGINAL_GUARD38_EXACT_SELECTION_V1" and
        selection["status"]=="FIXED_TEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
        {k:v for k,v in selection.items() if k not in ("schema","status")}==
        {k:v for k,v in m.items() if k not in ("schema","selection")},
        "Literal immutable selection and manifest")
    require(m["counts"]=={"restored_qualified_objects":77,"native_qualified_objects":52,"external_original_objects":25,"restored_object_bytes":47937200,"native_object_bytes":38043864,"external_object_bytes":9893336,"saved_git_objects":77,"saved_git_object_bytes":47937200,"saved_git_payload_bytes":38637577,"first_carrier_objects":0,"first_carrier_object_bytes":0,"new_external_archive_acquisitions":0,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":10,"source_processes_max":10,"source_bytes":86723,"total_source_ordered_axioms":17,"new_public_types":20,"imported_type_audits_max":10,"driver_bytes":36123,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0} and
        m["workflow_path"]==WORKFLOW_PATH and m["checkpoint_root"]==CHECKPOINT_ROOT and
        m["activation_path"]==ACTIVATION_PATH and m["automatic_retry_allowed"] is False and
        m["separate_official_object_checker"] is False and
        m["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
        m["runtime"]["executable"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "Exact77/ten/20/17 scope and identical official runtime")
    require(m["historical_original37_manifest"]=={"git_blob":"b5c410aef1d329fda8f672f4f4cb211bcf3a91c8","bytes":294348,"sha256":"5a334faab0edff7d8f45552d9db60d70dceb85088d076a516bf0274d3098d451"},
        "Exact executed original37 manifest is the inheritance authority")
    historical37=json.loads(get_blob(m["historical_original37_manifest"]))
    inherited=["limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","adopted_guard25_descriptor","adopted_guard25_helper","adopted_guard25_retention","guard25_consumption_snapshot","adopted_guard26_descriptor","adopted_guard26_helper","adopted_guard26_retention","guard26_consumption_snapshot","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard27_retention","guard27_consumption_snapshot","adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention","guard28_consumption_snapshot","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot","guard29_consumption_snapshot","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard30_retention","guard30_consumption_snapshot","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard31_retention","guard31_consumption_snapshot","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard32_retention","guard32_consumption_snapshot","guard33_consumption_snapshot","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard34_retention","guard34_consumption_snapshot","guard35_pre_entry_snapshot","adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention","guard36_consumption_snapshot","historical_original36_manifest"]
    require(historical37["schema"]=="P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1" and
        all(m[k]==historical37[k] for k in inherited),
        "All prior59 descriptors, helpers, retentions and historical snapshots remain literal")
    require(get_blob(m["restoration_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8"),
        "Exact separately reviewed saved38 restoration section")
    d=json.loads(get_blob(m["prior_descriptor"]))
    catalog=json.loads(get_blob(m["saved_carrier_catalog"]))
    adopted=json.loads(get_blob(m["adopted_guard25_descriptor"]))
    ap=adopted["provider"]
    require(get_blob(m["adopted_guard25_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted["parent_saved38"]["descriptor"]==m["prior_descriptor"] and
        adopted["parent_saved38"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted["parent_saved38"]["helper"]==m["restoration_helper"] and
        adopted["authorities"]==m["guard25_consumption_snapshot"] and
        ap["index"]==38 and ap["module"]=="P196.CarrySwitchRunPairing" and
        m["adopted_guard25_retention"]=={"path":ap["retained_path"],"pin":ap["object"]},
        "Exact additive previously-admitted source0 restoration")
    adopted26=json.loads(get_blob(m["adopted_guard26_descriptor"]))
    ap26=adopted26["provider"]
    require(get_blob(m["adopted_guard26_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted26["parent_saved39"]["descriptor"]==m["prior_descriptor"] and
        adopted26["parent_saved39"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted26["parent_saved39"]["helper"]==m["restoration_helper"] and
        adopted26["parent_saved39"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        adopted26["parent_saved39"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        adopted26["authorities"]==m["guard26_consumption_snapshot"] and
        ap26["index"]==39 and ap26["module"]=="P196.CarrySwitchRunControl" and
        m["adopted_guard26_retention"]=={"path":ap26["retained_path"],"pin":ap26["object"]},
        "Exact second admitted provider restoration and original26 authority")
    adopted27=json.loads(get_blob(m["adopted_guard27_descriptor"]))
    ap27=adopted27["provider"]
    require(get_blob(m["adopted_guard27_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted27["parent_saved40"]["descriptor"]==m["prior_descriptor"] and
        adopted27["parent_saved40"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted27["parent_saved40"]["helper"]==m["restoration_helper"] and
        adopted27["parent_saved40"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        adopted27["parent_saved40"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        adopted27["parent_saved40"]["added_guard26_helper"]==m["adopted_guard26_helper"] and
        adopted27["parent_saved40"]["added_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        adopted27["authorities"]==m["guard27_consumption_snapshot"] and
        ap27["index"]==40 and ap27["module"]=="P196.CarrySwitchProfileFragments" and
        m["adopted_guard27_retention"]=={"path":ap27["retained_path"],"pin":ap27["object"]},
        "Exact third admitted provider restoration and original27 authority")
    adopted28=json.loads(get_blob(m["adopted_guard28_descriptor"]))
    ap28=adopted28["provider"]
    parent=adopted28["parent_saved41"]
    require(get_blob(m["adopted_guard28_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        parent["descriptor"]==m["prior_descriptor"] and parent["catalogue"]==m["saved_carrier_catalog"] and
        parent["helper"]==m["restoration_helper"] and
        all(parent["added_guard"+str(n)+"_"+k]==m["adopted_guard"+str(n)+"_"+k]
            for n in (25,26,27) for k in ("helper","descriptor")) and
        adopted28["authorities"]==m["guard28_consumption_snapshot"] and
        ap28["index"]==41 and ap28["module"]=="P196.CarrySwitchPhysicalProfileSuccessor" and
        m["adopted_guard28_retention"]=={"path":ap28["retained_path"],"pin":ap28["object"]},
        "Exact fourth admitted provider restoration and original28 authority")
    affine=json.loads(get_blob(m["saved_affine_descriptor"]))
    require(get_blob(m["saved_affine_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        affine["authorities"]==m["saved_affine_snapshot"] and
        m["saved_affine_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in affine["providers"]] and
        len(affine["providers"])==5 and sum(p["object"]["bytes"] for p in affine["providers"])==2079136 and
        affine["counts"]["new_source_provider_type_invocations"]==0 and
        affine["counts"]["new_archive_acquisitions"]==0,
        "Five separately restored affine artifacts copied without new proof or type credit")
    adopted30=json.loads(get_blob(m["adopted_guard30_descriptor"]))
    ap30=adopted30["providers"]
    require(get_blob(m["adopted_guard30_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted30["parent_saved47"]["manifest_bindings"].items()) and
        adopted30["authorities"]==m["guard30_consumption_snapshot"] and
        [p["index"] for p in ap30]==[47,48] and
        [p["module"] for p in ap30]==["P196.CarrySwitchOriginalProfileSuccessor",
            "P196.CarrySwitchOriginalPhysicalPeriodicity"] and
        m["adopted_guard30_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap30] and
        sum(p["object"]["bytes"] for p in ap30)==536560 and
        adopted30["counts"]["new_full_public_type_credit"]==0,
        "Exact two original30 admissions appended after unchanged47 providers")
    adopted31=json.loads(get_blob(m["adopted_guard31_descriptor"]))
    ap31=adopted31["providers"]
    require(get_blob(m["adopted_guard31_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted31["parent_saved49"]["manifest_bindings"].items()) and
        adopted31["authorities"]==m["guard31_consumption_snapshot"] and
        [p["index"] for p in ap31]==[49] and
        [p["module"] for p in ap31]==["P196.CarrySwitchOriginalProfileGrowth"] and
        m["adopted_guard31_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap31] and
        sum(p["object"]["bytes"] for p in ap31)==544112 and
        adopted31["counts"]["new_full_public_type_credit"]==0,
        "Exact original31 Growth admission appended after unchanged49 providers")
    adopted32=json.loads(get_blob(m["adopted_guard32_descriptor"]))
    ap32=adopted32["providers"]
    require(get_blob(m["adopted_guard32_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted32["parent_saved50"]["manifest_bindings"].items()) and
        adopted32["authorities"]==m["guard32_consumption_snapshot"] and
        [p["index"] for p in ap32]==[50,51,52,53] and
        [p["original_index"] for p in ap32]==[0,1,2,15] and
        [p["module"] for p in ap32]==["P196.CarrySwitchStockLineage",
            "P196.CarrySwitchOriginalStockMass","P196.CarrySwitchStockCycleReturns",
            "P196.CarrySwitchOriginalActualProfilePositiveRank"] and
        m["adopted_guard32_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap32] and
        sum(p["object"]["bytes"] for p in ap32)==2132680 and
        adopted32["counts"]["new_full_public_type_credit"]==0,
        "Exact four original32 admissions appended after unchanged50 providers")
    adopted34=json.loads(get_blob(m["adopted_guard34_descriptor"]))
    ap34=adopted34["providers"]
    require(get_blob(m["adopted_guard34_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted34["parent_saved54"]["manifest_bindings"].items()) and
        adopted34["authorities"]==m["guard34_consumption_snapshot"] and
        [p["index"] for p in ap34]==[54,55,56,57] and
        [p["original_index"] for p in ap34]==[0,1,15,16] and
        [p["module"] for p in ap34]==["P196.CarrySwitchPositiveStockCycle",
            "P196.CarrySwitchOriginalNondepletingTail","P196.CarrySwitchOriginalActualProfileControls",
            "P196.CarrySwitchOriginalFiniteRenewal"] and
        m["adopted_guard34_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap34] and
        sum(p["object"]["bytes"] for p in ap34)==1188328 and
        adopted34["counts"]["new_full_public_type_credit"]==0,
        "Exact four original34 admissions appended after unchanged54 providers")
    adopted36=json.loads(get_blob(m["adopted_guard36_descriptor"]))
    ap36=adopted36["providers"]
    require(get_blob(m["adopted_guard36_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted36["parent_saved58"]["manifest_bindings"].items()) and
        adopted36["authorities"]==m["guard36_consumption_snapshot"] and
        [p["index"] for p in ap36]==[58] and
        [p["original_index"] for p in ap36]==[0] and
        [p["module"] for p in ap36]==["P196.CarrySwitchOriginalFirstReserveLoss"] and
        m["adopted_guard36_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap36] and
        sum(p["object"]["bytes"] for p in ap36)==278872 and
        adopted36["counts"]["new_full_public_type_credit"]==0,
        "Exact original36 FirstReserveLoss admission appended after unchanged58 providers")
    snapshot=m["guard23_snapshot"]
    require(all(d["authorities"]["guard23_"+k]==snapshot[k] for k in
        ("adoption","cache","batch","inventory","custody","observation","cloud_inventory","copy1_result")),
        "Exact original23 saved authority and retained Normalize evidence")
    adopted37_raw=get_blob(m["adopted_guard37_descriptor"]);adopted37=json.loads(adopted37_raw)
    require(adopted37["schema"]=="P196_GUARD38_ADOPTED_GUARD37_OBJECT_DESCRIPTOR_V1" and
        adopted37["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        adopted37["adoption_bound"] is True and
        get_blob(m["adopted_guard37_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==v for k,v in adopted37["parent_saved59"]["manifest_bindings"].items()) and
        adopted37["original_manifest"]==m["historical_original37_manifest"] and
        adopted37["original_targets"]==historical37["build_order"] and
        adopted37["authorities"]==m["guard37_consumption_snapshot"] and
        adopted37["current_consumption_context"]==m["current_consumption_context"] and
        [p["index"] for p in adopted37["providers"]]==list(range(59,77)) and
        [p["original_index"] for p in adopted37["providers"]]==list(range(18)) and
        m["adopted_guard37_retention"]==[{"path":p["retained_path"],"pin":p["object"]}
            for p in adopted37["providers"]] and
        sum(p["object"]["bytes"] for p in adopted37["providers"])==9004424 and
        adopted37["counts"]["new_full_public_type_credit"]==0,
        "Eighteen actual37 admitted objects copied after the literal saved59 scope")
    snapshot=m["guard37_consumption_snapshot"]
    adoption_raw=get_blob(snapshot["adoption"]);adoption=json.loads(adoption_raw)
    custody_raw=get_blob(snapshot["custody"]);custody=json.loads(custody_raw)
    current_raw=get_blob(m["current_consumption_context"]);consumed=json.loads(current_raw)
    prior=json.loads(get_blob(historical37["current_consumption_context"]))
    require(adoption==adopted37["expected_original_adoption"] and
        custody==adopted37["expected_root_custody"] and
        adoption["schema"]=="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        adoption["status"]=="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS" and
        adoption["observer_result"]==snapshot["observation"] and adoption["observer_peer"]==snapshot["observer_peer"] and
        adoption["custody"]==snapshot["custody"] and adoption["inventory"]==snapshot["inventory"] and
        adoption["comparisons"]==4294 and adoption["findings"]==[] and
        adoption["original_provider_count"]==59 and adoption["provider_count_after_admission"]==77 and
        adoption["new_original_object_bytes"]==9004424 and
        len(adoption["source_and_type_admissions"])==len(adoption["consumed"])==18 and
        adoption["rejected_sources"]==adoption["uninvoked"]==[] and
        consumed["schema"]=="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD37_V1" and
        consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL37_PARTITION" and
        consumed["prior_context"]==historical37["current_consumption_context"] and
        consumed["prior_count"]==prior["count"]==len(prior["excluded_source_ids"])==962 and
        consumed["count"]==len(consumed["excluded_source_ids"])==len(set(consumed["excluded_source_ids"]))==980 and
        consumed["entered_guard37"]==adoption["consumed"] and consumed["entered_guard37_count"]==18 and
        consumed["guard37_adoption"]==snapshot["adoption"] and
        consumed["guard37_observation"]==snapshot["observation"] and
        consumed["guard37_inventory"]==snapshot["inventory"] and consumed["guard37_uninvoked"]==[] and
        consumed["excluded_source_ids"]==sorted(prior["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in adoption["consumed"]]),
        "Exact complete original37 admission and authenticated sorted980 consumption context")
    require([r["index"] for r in adoption["consumed"]]==list(range(18)) and
        all(r["source"]==t["source"] and r["module"]==t["module"] and r["reentry_allowed"] is False
            for r,t in zip(adoption["consumed"],historical37["build_order"])),
        "Only the eighteen actually entered original37 identities extend prior962")
    preentry35_raw=get_blob(m["guard35_pre_entry_snapshot"]["closure"])
    failure35_raw=get_blob(m["guard35_pre_entry_snapshot"]["controller_failure"])
    preentry35=json.loads(preentry35_raw)
    require(preentry35["schema"]=="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1" and
        preentry35["status"]=="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY" and
        preentry35["source_result_partition_complete"] is False and
        preentry35["execution_facts"]=={"failed_in_validate_inputs_before_restoration":True,
            "official_sdk_install_started":False,"source_processes":0,"provider_processes":0,
            "imported_type_processes":0,"consumed_source_ids":[],"new_object_admissions":0,
            "new_full_type_admissions":0,"actual_result_observer_invocations":0},
        "Historical35 remains zero-entry evidence, not a source partition or admission")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==10 and
        ids==a["source_ids"]==a["new_guard_source_ids"] and
        not set(ids).intersection(consumed["excluded_source_ids"]) and
        sum(t["source"]["bytes"] for t in targets)==86723 and
        [t["public_type_count"] for t in targets]==[4,2,2,2,1,2,3,2,1,1] and
        [len(t["audits"]) for t in targets]==[2,2,1,2,1,2,3,2,1,1] and
        a["source_owner_conflict_checked"] is True and
        m["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True,
        "Ten exact unconsumed source identities under Root's fresh-entry authority")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    prior_by_name={r["module"]:r for r in d["saved_git_providers"]}
    expected_providers=[{**{k:r[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"SAVED_GIT_PROVIDER"} for r in catalog["rows"]]+[
        {**{k:ap[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD25_RAW_GIT_PROVIDER"},
        {**{k:ap26[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD26_RAW_GIT_PROVIDER"},
        {**{k:ap27[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD27_RAW_GIT_PROVIDER"},
        {**{k:ap28[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD28_RAW_GIT_PROVIDER"}]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"SEPARATELY_ADMITTED_AFFINE_RAW_GIT_PROVIDER"} for p in affine["providers"]]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD30_RAW_GIT_PROVIDER"} for p in ap30]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD31_RAW_GIT_PROVIDER"} for p in ap31]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD32_RAW_GIT_PROVIDER"} for p in ap32]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD34_RAW_GIT_PROVIDER"} for p in ap34]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD36_RAW_GIT_PROVIDER"} for p in ap36]
    expected_providers += [{**{k:p[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"ADOPTED_GUARD37_RAW_GIT_PROVIDER"} for p in adopted37["providers"]]
    require(graph["schema"]=="P196_ORIGINAL_GUARD38_EXACT_DEPENDENCIES_V1" and
        graph["historical_original37_manifest"]==m["historical_original37_manifest"] and
        graph["historical_original37_graph"]==historical37["current_dependency_bindings"] and
        graph["original37_adoption"]==snapshot["adoption"] and
        graph["current_actual77"]==adopted37["current_actual77"] and
        graph["current_consumption_context"]==m["current_consumption_context"] and
        graph["adopted_guard37_descriptor"]==m["adopted_guard37_descriptor"] and
        graph["providers"]==expected_providers and
        graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")} for t in targets] and
        graph["counts"]=={"providers":77,"native":52,"external":25,"saved_git_providers":77,
            "first_carrier_providers":0,"selected":10,"modules":87,"missing":0,"cycles":0,"unnecessary":0},
        "Exact current87-module required import cone")
    actual77=json.loads(get_blob(graph["current_actual77"]))
    require(actual77["adoption"]==snapshot["adoption"] and actual77["current980"]==m["current_consumption_context"] and
        len(actual77["providers"])==77 and actual77["counts"]["object_bytes"]==47937200 and
        [{k:p[k] for k in ("module","source","object","imports")} for p in actual77["providers"]]==
            [{k:p[k] for k in ("module","source","object","imports")} for p in expected_providers],
        "Every provider source and exact object is in Root's current actual77 pool")
    owner=json.loads(get_blob(m["current_owner_qualification"]))
    require(owner["schema"]=="P196_GUARD38_CURRENT_SOURCE_OWNER_QUALIFICATION_V1" and
        owner["status"]=="CURRENT_77_QUALIFIED_PLUS_10_UNCOMPILED" and
        owner["adoption"]==snapshot["adoption"] and owner["current_pool"]==graph["current_actual77"] and
        owner["current_context"]==m["current_consumption_context"] and
        owner["historical_documents_unchanged"] is True and owner["new_compiler_or_type_credit"]==0 and
        owner["counts"]=={"prior_qualified":77,"selected_uncompiled":10,"whole_modules":87,
            "additional_providers":0,"missing_carriers":0} and len(owner["current_owners"])==87 and
        [{k:p[k] for k in ("module","source","object","imports","kind","transport_kind")}
            for p in owner["current_owners"][:77]]==expected_providers and
        all(p["status"]=="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY" and p["new_full_type_credit"]==0 and
            p["current_pool_locator"]=={"document":graph["current_actual77"],"path":["providers",j]}
            for j,p in enumerate(owner["current_owners"][:77])) and
        all(p["module"]==t["module"] and p["source"]==t["source"] and p["imports"]==t["imports"] and
            p["object"] is None and p["status"]=="SELECTED_SOURCE_ONLY_UNCOMPILED" and
            p["new_native_credit"]==0 and p["author_api"]==t["author_api"] and
            p["independent_peer"]==t["independent_peer"]
            for p,t in zip(owner["current_owners"][77:],targets)),
        "Additive current-owner qualification preserves every historical API")
    seen=set(OFFICIAL_SDK_MODULES)
    for p in graph["providers"]:
        require(p["module"] not in seen and all(n in seen for n in p["imports"]),
            "Topological exact prior import")
        seen.add(p["module"])
    bundle=json.loads(get_blob(m["source_bundle"]));types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD38_COMPLETE_SOURCE_BUNDLE_V1" and
        len(bundle["rows"])==10 and bundle["source_bytes"]==86723 and bundle["driver_bytes"]==36123 and
        types["schema"]=="P196_ORIGINAL_GUARD38_20_COMPLETE_PUBLIC_TYPES_V1" and
        types["status"]=="TEN_FRESH_IDENTITIES_20_COMPLETE_TYPES" and
        types["counts"]=={"sources":10,"source_bytes":86723,"driver_bytes":36123,"public_types":20,"ordered_audits":17} and
        len(types["modules"])==10 and len(types["rows"])==20 and
        m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
        "Whole ten sources and20 exact public-type bindings")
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
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",lean_code(text),re.M) and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",lean_code(driver_text),re.M),
            "No proof or imported-driver bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
            pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
            peer["status"]==binding["peer_status"],"Exact independently reviewed original source")
        if "prior_whole_peer" in binding:
            hp=binding["prior_whole_peer"];historical_peer=json.loads(get_blob(hp["document"]))
            require(historical_peer["status"]==hp["status"] and
                pin3(select_path(historical_peer,hp["source_path"]))==
                    pin3(select_path(peer,binding["delta_prior_source_path"])) and
                pin3(select_path(historical_peer,hp["driver_path"]))==driver["source"],
                "Closed original whole-source review plus exact current proof-only delta")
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
        elif t["type_authority"]["public_predicate"]=="VISIBILITY_PUBLIC_UPPERCASE":
            require(all(x["visibility"] in ("PUBLIC","PRIVATE") for x in all_declarations),
                "Exact uppercase declaration visibility schema")
            declarations=[x for x in all_declarations if x["visibility"]=="PUBLIC"]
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
                typed.get("full_type",typed.get("complete_type",typed.get("complete_source_type")))==contract["complete_source_type"] and
                (typed.get("qualified_name",typed.get("name"))==contract["qualified_name"]) and
                utf16_slice(text,contract["source_header_start_utf16"],
                    contract["source_header_end_utf16"])==header and
                utf16_slice(driver_text,contract["driver_example_start_utf16"],
                    contract["driver_example_end_utf16"])==example and
                example.startswith("example") and
                (contract["qualified_name"] in example or
                 (contract["qualified_name"] == contract["namespace"]+"."+contract["source_declaration_name"] and
                  contract["source_declaration_name"] in example)),
                "Whole exact source declaration, dependent type and driver span")
            check(header.encode("utf-8"),contract["source_header_identity"],"Exact full type header")
            check(example.encode("utf-8"),contract["imported_example_identity"],"Exact imported example")
            if "imported_example" in typed:
                require(example==typed["imported_example"],"Existing exact complete example")
            elif "complete_imported_example" in typed:
                require(example==typed["complete_imported_example"],"Exact current complete imported example")
            elif "full_example" in typed:
                require(example==typed["full_example"],"Exact reviewed complete example")
            elif "full_imported_example" in typed:
                require(example==typed["full_imported_example"],"Exact current complete imported example")
            else:
                require(example=="example :\n  ("+typed.get("full_type",typed.get("complete_type",typed.get("complete_source_type"))).replace("\n","\n   ")+") :=\n  @"+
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
    require(reached==set(all_rows) and len(reached)==87 and
        graph["module_order"]==[p["module"] for p in graph["providers"]]+[t["module"] for t in targets],
        "Exact necessary import closure, no extra provider or source")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    (OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)
    (OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)
    (OUT/"ROOT_ORIGINAL37_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"ROOT_ORIGINAL37_CUSTODY.json").write_bytes(custody_raw)
    (OUT/"ROOT_CURRENT980.json").write_bytes(current_raw)
    fields=[k for k in inherited if k.endswith("_descriptor") or k.endswith("_snapshot")]
    verified={k:m[k] for k in fields}
    verified.update({"status":"EXACT_FIXED77_TEN_SOURCE_INPUTS_VERIFIED","selection":m["selection"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_descriptor":m["prior_descriptor"],"saved_carrier_catalog":m["saved_carrier_catalog"],
        "current_consumption_context":m["current_consumption_context"],
        "current_owner_qualification":m["current_owner_qualification"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "historical_original36_manifest":m["historical_original36_manifest"],
        "historical_original37_manifest":m["historical_original37_manifest"],
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "providers_to_copy":77,"saved_git_providers_to_copy":77,"first_carrier_provider_to_copy":0,
        "native_providers_to_copy":52,"external_providers_to_copy":25,"provider_object_bytes":47937200,
        "new_external_archive_acquisitions_planned":0,"new_sources":10,"new_source_bytes":86723,
        "new_full_public_types":20,"new_ordered_source_audits":17,
        "excluded_previously_entered_or_qualified_source_ids":980,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"INPUTS_VERIFIED.json",verified)
    return m

def restore_saved38(m, imports):
    import zlib
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def digest(value):
        raw=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    descriptor_raw=get_blob(m["prior_descriptor"]);d=json.loads(descriptor_raw)
    catalogue_raw=get_blob(m["saved_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    cache_raw=get_blob(d["authorities"]["guard23_cache"]);cache=json.loads(cache_raw)
    adoption_raw=get_blob(d["authorities"]["guard23_adoption"]);adoption=json.loads(adoption_raw)
    inventory_raw=get_blob(d["authorities"]["guard23_inventory"]);inventory=json.loads(inventory_raw)
    custody_raw=get_blob(d["authorities"]["guard23_custody"]);custody=json.loads(custody_raw)
    batch_raw=get_blob(d["authorities"]["guard23_batch"]);batch=json.loads(batch_raw)
    cloud_raw=get_blob(d["authorities"]["guard23_cloud_inventory"]);cloud=json.loads(cloud_raw)
    copy_raw=get_blob(d["authorities"]["guard23_copy1_result"]);copy=json.loads(copy_raw)
    require(d["schema"]=="P196_GUARD24_SAVED38_PRIOR_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_COPY_ONLY_SAVED_OBJECTS" and
        len(d["saved_git_providers"])==38 and d["counts"]==
            {"providers":38,"native":13,"external":25,"object_bytes":29677440,"payload_bytes":20377817,
             "raw":37,"bounded_zlib":1,"new_external_archive_acquisitions":0,
             "source_compiler_invocations":0,"provider_compiler_invocations":0,"imported_type_audit_invocations":0} and
        catalogue["schema"]=="P196_GUARD24_SAVED38_CARRIER_CATALOG_V1" and
        catalogue["prior_descriptor"]==m["prior_descriptor"] and
        catalogue["counts"]=={"providers":38,"native":13,"external":25,"object_bytes":29677440,
            "payload_bytes":20377817,"raw":37,"bounded_zlib":1},
        "Exact saved38 original object and transport scope")
    require(adoption["schema"]=="P196_ROOT_ORIGINAL_GUARD23_TERMINAL_ADOPTION_V1" and
        adoption["status"]=="COMPLETE_ORIGINAL_PARTITION_ZERO_NEW_THEOREMS" and
        adoption["original_custody"]==d["authorities"]["guard23_custody"] and
        adoption["observation"]==d["authorities"]["guard23_observation"] and
        adoption["comparisons"]==712 and adoption["findings"]==[] and
        adoption["source_and_type_admissions"]==[] and adoption["original_provider_count"]==38 and
        adoption["provider_recompilations"]==0 and
        adoption["rejected_source"]=="0a19622300e57b8ee24aced6de54dbefc47bf090" and
        len(adoption["consumed"])==1 and len(adoption["uninvoked"])==6 and
        cache["schema"]=="P196_ORIGINAL_GUARD23_FRESH_CACHE_V1" and
        batch["schema"]=="P196_ORIGINAL_GUARD23_COMPLETE_BATCH_V1" and
        batch["restored_original_cache"]==cache["restored_rows"] and len(cache["restored_rows"])==38 and
        cache["verified_new_guard_objects"]==cache["rows"]==[] and
        len(batch["results"])==1 and batch["results"][0]["index"]==0 and
        batch["results"][0]["status"]==batch["results"][0]["original"]["status"]=="REJECTED" and
        batch["results"][0]["usable_fresh_object"] is False and
        pin3(batch["results"][0]["source"])==adoption["consumed"][0]["source"] and
        [r["index"] for r in batch["uninvoked"]]==list(range(1,7)) and
        [r["source"] for r in batch["uninvoked"]]==[r["source"] for r in adoption["uninvoked"]] and
        batch["imported_type_audit_results"]==[] and
        batch["source_compiler_invocations"]==batch["new_guard_source_compiler_invocations"]==1 and
        batch["imported_type_audit_compiler_invocations"]==0,
        "Actual23 rejected one original source, six uninvoked, no new admission")
    require(custody["schema"]=="P196_GUARD23_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        custody["original_inventory"]==d["authorities"]["guard23_inventory"] and
        custody["original_run"]["run_id"]==batch["run_id"] and
        custody["original_run"]["head"]==batch["head"] and custody["original_run"]["attempt"]==1 and
        custody["evidence"]["all_decoded_unique_blobs_published"] is True and
        custody["evidence"]["published_unique_blobs"]==81 and
        inventory["counts"]=={"files":90,"chunks":181,"raw_bytes":3206350,"binary_files":4} and
        inventory["published_unique_blobs"]==81 and inventory["omitted_prior_payloads"]==37 and
        len(inventory["omitted_prior_markers"])==37,
        "Saved original23 custody and complete emitted-byte inventory")
    members={r["path"]:r["pin"] for r in inventory["files"]}
    require(len(members)==90 and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["guard23_batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["guard23_cache"] and
        members["control_evidence/CLOUD_CARRIER_INVENTORY.json"]==d["authorities"]["guard23_cloud_inventory"] and
        cloud["schema"]=="P196_GUARD23_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1" and
        cloud["run_id"]==batch["run_id"] and cloud["head"]==batch["head"] and
        cloud["complete"] is True and cloud["artifact_retention"] is True and
        cloud["expected_count"]==cloud["omitted_count"]==37 and
        cloud["omitted_payload_bytes"]==19888945 and cloud["missing"]==[],
        "Original saved37 carrier-retention evidence")
    first=cloud["first_carrier_import"];norm=d["normalize"]
    require(copy["schema"]=="P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1" and
        copy["status"]=="COMPLETE_EXACT_COPY_ONLY" and
        copy==cache["copy_only_run_normalize_result"]==batch["copy_only_run_normalize_result"] and
        copy["copies"]==cache["first_carrier_import_rows"]==[cache["restored_rows"][37]] and
        copy["counts"]==cache["copy_only_run_normalize_counts"]==batch["copy_only_run_normalize_counts"] and
        copy["counts"]["new_external_archive_acquisitions"]==copy["counts"]["providers_installed"]==1 and
        all(copy["counts"][k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
            "imported_type_audit_invocations","official_checker_invocations","new_full_public_type_credit",
            "existing_guard_1_through_22_endpoint_rereads")) and
        first["complete"] is True and first["object_count"]==1 and first["object_bytes"]==488872 and
        first["archive_acquisitions"]==1 and
        first["result"]=={"path":"COPY_ONLY_RUN_NORMALIZE/COPY_ONLY_RUN_NORMALIZE_RESULT.json",
            "pin":d["authorities"]["guard23_copy1_result"]} and
        first["retained_and_fully_emitted"]==[{"module":norm["module"],
            "path":norm["original_output_member"]["path"],"pin":norm["object"]}] and
        members[norm["original_output_member"]["path"]]==norm["object"] and
        adoption["normalize_original_object_now_saved"]["object"]==norm["object"]["git_blob"] and
        adoption["normalize_original_object_now_saved"]["acquisition_result"]==d["authorities"]["guard23_copy1_result"],
        "Original Normalize acquisition is consumed; exact raw object is now saved")
    by_module={r["module"]:r for r in d["saved_git_providers"]}
    require(len(by_module)==38 and [r["module"] for r in d["saved_git_providers"]]==
        [r["module"] for r in catalogue["rows"]]==[r["module"] for r in cache["restored_rows"]],
        "Exactly the38 original providers in preserved topological order")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    (carriers/"CARRIER_CATALOG.json").write_bytes(catalogue_raw)
    PRIOR_CARRIER_CATALOG_PIN=m["saved_carrier_catalog"]
    PRIOR_CARRIER_ALLOWLIST={r["retained_path"]:r["payload"] for r in catalogue["rows"]}
    require(len(PRIOR_CARRIER_ALLOWLIST)==38,"Only38 exact prior binary omissions")
    evidence=OUT/"saved38_evidence";evidence.mkdir(exist_ok=False)
    for name,raw in (("PRIOR_DESCRIPTOR.json",descriptor_raw),("ORIGINAL23_CACHE.json",cache_raw),
                    ("ORIGINAL23_ADOPTION.json",adoption_raw),("ORIGINAL23_INVENTORY.json",inventory_raw),
                    ("ORIGINAL23_CUSTODY.json",custody_raw),("ORIGINAL23_BATCH.json",batch_raw),
                    ("ORIGINAL23_CLOUD_INVENTORY.json",cloud_raw),("ORIGINAL23_COPY1_RESULT.json",copy_raw)):
        (evidence/name).write_bytes(raw)
    ready={};restored=[]
    for index,route in enumerate(catalogue["rows"]):
        module=route["module"];row=by_module[module];binding=row["qualification"]
        qualified=select_path(cache,binding["path"])
        require(row["index"]==index and binding["document"]==d["authorities"]["guard23_cache"] and
            binding["path"]==["restored_rows",index] and digest(qualified)==binding["whole_row_digest"] and
            re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and module not in ready and
            all(n in ready or n in OFFICIAL_SDK_MODULES for n in row["imports"]) and
            all(route[k]==row[k]==qualified[k] for k in ("module","source","object","imports","kind")) and
            row["carrier"]==route and binding["original_scope_preserved"] is True and
            binding["new_full_type_credit"]==qualified["new_full_public_type_credit"]==0 and
            qualified["source_compiler_invocations"]==qualified["provider_compiler_invocations"]==
                qualified["imported_type_audit_invocations"]==0,
            "Exact original23 whole-row qualification and unchanged provider scope")
        kind=qualified["kind"]
        if index<37:
            require(qualified["status"]=="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT" and
                qualified["original_qualification_scope_unchanged"] is True and
                qualified["retained_carrier"]==route and
                members["restored_"+str(index)+"/RESTORE_RECEIPT.json"]==row["original_restore_receipt"] and
                {"path":route["retained_path"],"pin":route["payload"]} in cloud["retained_and_omitted"] and
                {"path":route["retained_path"],"pin":route["payload"],"artifact_bytes_retained":True,
                 "catalogue":cloud["catalogue"]["pin"],"reason":"EXACT_PRIOR_PROVIDER_DUPLICATE"}
                    in inventory["omitted_prior_markers"],
                "Original37 copied scopes and exact original retention markers")
        else:
            require(index==37 and module=="P196.CarrySwitchRunNormalize" and
                qualified==copy["copies"][0] and qualified["status"]=="RESTORED_EXACT_ORIGINAL_THREE_STAGE_PASS" and
                qualified["source"]==norm["source"] and qualified["object"]==norm["object"] and
                qualified["original_receipt"]==norm["original_receipt"] and
                qualified["original_verification_scope"]==norm["original_verification_scope"]=="PUBLIC_THEOREM_AUDITS" and
                qualified["original_ordered_audits"]==norm["original_ordered_audits"] and
                len(norm["original_ordered_audits"])==6 and qualified["original_runtime"]==norm["original_runtime"] and
                norm["original_acquisitions_in_guard23"]==1 and norm["current_acquisitions"]==0 and
                route["route"]=="RAW_GIT" and route["payload"]==norm["object"] and
                row["original_output_member"]==norm["original_output_member"],
                "Same saved Normalize object, six original named audits, zero current acquisition")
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
            "original_qualification_locator":{"document":binding["document"],"path":binding["path"]},
            "original_qualification_digest":binding["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"retained_carrier":route,
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,"old_archive_downloads":0,
            "historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(index));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],"index":index,
            "origin":"ORIGINAL_GUARD23_QUALIFIED_SAVED_OBJECT_COPIED"}
    require(len(ready)==len(restored)==38 and sum(r["object"]["bytes"] for r in restored)==29677440 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==25,
        "All38 saved originals with no historical source or imported-type entry")
    save(OUT/"RESTORED_GUARD23_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1","descriptor":m["prior_descriptor"],
        "catalogue":m["saved_carrier_catalog"],"rows":restored,
        "original_qualification_scope_unchanged":True,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0})
    emit_cloud_files(carriers);emit_cloud_files(evidence)
    return ready,restored

def restore_adopted_guard25(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved38 restoration."""
    descriptor_raw=get_blob(m["adopted_guard25_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD26_ADOPTED_GUARD25_RUNPAIRING_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved38"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved38"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved38"]["helper"]==m["restoration_helper"] and
        len(ready)==len(restored)==38 and
        sum(r["object"]["bytes"] for r in restored)==29677440,
        "Exact original saved38 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ROOT_ORIGINAL_GUARD25_TERMINAL_ADOPTION_V1" and
        a["status"]=="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED" and
        a["original_custody"]==d["authorities"]["custody"] and
        a["observation"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==632 and a["findings"]==[] and
        a["original_provider_count"]==38 and a["provider_count_after_admission"]==39 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==5 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original25 complete mixed partition and exact admission")
    require(c["schema"]=="P196_GUARD25_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard25"]==0 and
        i["counts"]=={"files":84,"chunks":139,"raw_bytes":2858169,"binary_files":2} and
        i["published_unique_blobs"]==82 and len(i["files"])==84,
        "Exact saved original25 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD25_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD25_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,7)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original25 admits source0 only; original38 qualification rows are literal")
    require(p["index"]==38 and p["module"]=="P196.CarrySwitchRunPairing" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==10 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==6 and p["kind"]=="ORIGINAL_GUARD25_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, ten original types and six ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==84 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchRunPairing.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard25_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"],
        "Separate latest25 consumption and literal earlier authority anchors")
    evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
    consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
    original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
    audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
    require(consumed["target"]==d["original_target"] and
        consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["unknown_outcome_requires_preservation"] is True and
        started["module"]==p["module"] and started["source"]==p["source"] and
        started["new_guard_source_compiler_invocations"]==1 and
        started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
        qualified==b["results"][0] and qualified["module"]==p["module"] and
        qualified["source"]==p["source"] and qualified["status"]=="PASS" and
        qualified["usable_fresh_object"] is True and qualified["original"]==original and
        qualified["imported_type_audit"]==audit,
        "Original entered source and qualified PASS")
    require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
        original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
        original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
        original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
        original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
        original["historical_object_reused"] is False and
        audit==b["imported_type_audit_results"][0] and
        audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
        audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
        audit["public_type_count"]==10 and audit["structure_field_count"]==0 and
        audit["limits"]==m["limits"] and
        audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
        entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
        entry["source"]==p["driver"] and entry["command"]==audit["command"] and
        entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
        "Original source and exact imported types; no current replay")
    source=get_blob(p["source"]);driver=get_blob(p["driver"])
    require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
        p["source"]==d["original_target"]["source"] and
        p["driver"]==d["original_target"]["public_type_audit"]["source"] and
        d["original_target"]["public_type_count"]==10,
        "Exact originally compiled source and complete imported driver")
    for label,receipt in (("source",original),("type",audit)):
        out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
        require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
            len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
            "Exact original stream identities")
        if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
        if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
        require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
            receipt["printed_axioms"],"Original exact ordered clean axiom reports")
    require(k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD25_SOURCE_BUILD"}}],
        "Only original25 accepted object is reused")
    require(p["retained_path"]=="saved_guard25/CarrySwitchRunPairing.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard25_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
        p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
        "Added saved object remains artifact-retained and fully emitted")
    obj=get_blob(p["object"])
    dest=imports/(p["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Never replace an installed provider")
    retained=OUT/p["retained_path"]
    for path in (dest,retained):
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(obj);stream.flush();os.fsync(stream.fileno())
        path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
    record={"index":38,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":10,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard25_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_38";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard25_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":38,
        "origin":"ORIGINAL_GUARD25_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==39 and
        sum(x["object"]["bytes"] for x in restored)==30611144,
        "Exactly39 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard25_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard25_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD25.json",result)
    return result



def restore_adopted_guard26(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved39 restoration."""
    descriptor_raw=get_blob(m["adopted_guard26_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD27_ADOPTED_GUARD26_RUNCONTROL_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved39"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved39"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved39"]["helper"]==m["restoration_helper"] and
        d["parent_saved39"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        len(ready)==len(restored)==39 and
        sum(r["object"]["bytes"] for r in restored)==30611144,
        "Exact original saved39 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ROOT_ORIGINAL_GUARD26_TERMINAL_ADOPTION_V1" and
        a["status"]=="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED" and
        a["original_custody"]==d["authorities"]["custody"] and
        a["observation"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==743 and a["findings"]==[] and
        a["original_provider_count"]==39 and a["provider_count_after_admission"]==40 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==4 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original26 complete mixed partition and exact admission")
    require(c["schema"]=="P196_GUARD26_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard26"]==0 and
        i["counts"]=={"files":105,"chunks":188,"raw_bytes":4139868,"binary_files":3} and
        i["published_unique_blobs"]==100 and len(i["files"])==105,
        "Exact saved original26 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD26_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD26_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,6)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original26 admits source0 only; original39 qualification rows are literal")
    require(p["index"]==39 and p["module"]=="P196.CarrySwitchRunControl" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==8 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==3 and p["kind"]=="ORIGINAL_GUARD26_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, eight original types and three ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==105 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchRunControl.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard26_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"] and
        b["guard25_consumption_snapshot"]==m["guard25_consumption_snapshot"] and
        k["guard25_consumption_snapshot"]==b["guard25_consumption_snapshot"],
        "Separate latest25 consumption and literal earlier authority anchors")
    evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
    consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
    original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
    audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
    require(consumed["target"]==d["original_target"] and
        consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["unknown_outcome_requires_preservation"] is True and
        started["module"]==p["module"] and started["source"]==p["source"] and
        started["new_guard_source_compiler_invocations"]==1 and
        started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
        qualified==b["results"][0] and qualified["module"]==p["module"] and
        qualified["source"]==p["source"] and qualified["status"]=="PASS" and
        qualified["usable_fresh_object"] is True and qualified["original"]==original and
        qualified["imported_type_audit"]==audit,
        "Original entered source and qualified PASS")
    require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
        original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
        original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
        original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
        original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
        original["historical_object_reused"] is False and
        audit==b["imported_type_audit_results"][0] and
        audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
        audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
        audit["public_type_count"]==8 and audit["structure_field_count"]==0 and
        audit["limits"]==m["limits"] and
        audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
        entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
        entry["source"]==p["driver"] and entry["command"]==audit["command"] and
        entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
        "Original source and exact imported types; no current replay")
    source=get_blob(p["source"]);driver=get_blob(p["driver"])
    require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
        p["source"]==d["original_target"]["source"] and
        p["driver"]==d["original_target"]["public_type_audit"]["source"] and
        d["original_target"]["public_type_count"]==8,
        "Exact originally compiled source and complete imported driver")
    for label,receipt in (("source",original),("type",audit)):
        out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
        require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
            len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
            "Exact original stream identities")
        if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
        if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
        require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
            receipt["printed_axioms"],"Original exact ordered clean axiom reports")
    require(k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD26_SOURCE_BUILD"}}],
        "Only original26 accepted object is reused")
    require(p["retained_path"]=="saved_guard26/CarrySwitchRunControl.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard26_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
        p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
        "Added saved object remains artifact-retained and fully emitted")
    obj=get_blob(p["object"])
    dest=imports/(p["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Never replace an installed provider")
    retained=OUT/p["retained_path"]
    for path in (dest,retained):
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(obj);stream.flush();os.fsync(stream.fileno())
        path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
    record={"index":39,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":8,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard26_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_39";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard26_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":39,
        "origin":"ORIGINAL_GUARD26_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==40 and
        sum(x["object"]["bytes"] for x in restored)==31143904,
        "Exactly40 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard26_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard26_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD26.json",result)
    return result

def restore_adopted_guard27(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved40 restoration."""
    descriptor_raw=get_blob(m["adopted_guard27_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD28_ADOPTED_GUARD27_PROFILEFRAGMENTS_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved40"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved40"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved40"]["helper"]==m["restoration_helper"] and
        d["parent_saved40"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        d["parent_saved40"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        d["parent_saved40"]["added_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        d["parent_saved40"]["added_guard26_helper"]==m["adopted_guard26_helper"] and
        len(ready)==len(restored)==40 and
        sum(r["object"]["bytes"] for r in restored)==31143904,
        "Exact original saved40 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ORIGINAL_GUARD27_ROOT_ADOPTION_V1" and
        a["status"]=="EXACT_ORIGINAL_PARTITION_ADOPTED" and
        a["original_custody"]==d["authorities"]["custody"] and
        a["observation"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==869 and a["findings"]==[] and
        a["original_provider_count"]==40 and a["provider_count_after_admission"]==41 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==5 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original27 complete mixed partition and exact admission")
    require(c["schema"]=="P196_ORIGINAL_GUARD27_ROOT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard27"]==0 and
        i["counts"]=={"files":128,"chunks":242,"raw_bytes":5579419,"binary_files":4} and
        i["published_unique_blobs"]==120 and len(i["files"])==128,
        "Exact saved original27 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD27_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD27_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,7)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original27 admits source0 only; original40 qualification rows are literal")
    require(p["index"]==40 and p["module"]=="P196.CarrySwitchProfileFragments" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==24 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==4 and p["kind"]=="ORIGINAL_GUARD27_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, 24 original types and four ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==128 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchProfileFragments.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard27_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"] and
        b["guard25_consumption_snapshot"]==m["guard25_consumption_snapshot"] and
        k["guard25_consumption_snapshot"]==b["guard25_consumption_snapshot"] and
        b["guard26_consumption_snapshot"]==m["guard26_consumption_snapshot"] and
        k["guard26_consumption_snapshot"]==b["guard26_consumption_snapshot"],
        "Separate latest26 consumption and literal earlier authority anchors")
    evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
    consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
    original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
    audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
    require(consumed["target"]==d["original_target"] and
        consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["unknown_outcome_requires_preservation"] is True and
        started["module"]==p["module"] and started["source"]==p["source"] and
        started["new_guard_source_compiler_invocations"]==1 and
        started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
        qualified==b["results"][0] and qualified["module"]==p["module"] and
        qualified["source"]==p["source"] and qualified["status"]=="PASS" and
        qualified["usable_fresh_object"] is True and qualified["original"]==original and
        qualified["imported_type_audit"]==audit,
        "Original entered source and qualified PASS")
    require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
        original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
        original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
        original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
        original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
        original["historical_object_reused"] is False and
        audit==b["imported_type_audit_results"][0] and
        audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
        audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
        audit["public_type_count"]==24 and audit["structure_field_count"]==0 and
        audit["limits"]==m["limits"] and
        audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
        entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
        entry["source"]==p["driver"] and entry["command"]==audit["command"] and
        entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
        "Original source and exact imported types; no current replay")
    source=get_blob(p["source"]);driver=get_blob(p["driver"])
    require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
        p["source"]==d["original_target"]["source"] and
        p["driver"]==d["original_target"]["public_type_audit"]["source"] and
        d["original_target"]["public_type_count"]==24,
        "Exact originally compiled source and complete imported driver")
    for label,receipt in (("source",original),("type",audit)):
        out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
        require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
            len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
            "Exact original stream identities")
        if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
        if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
        require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
            receipt["printed_axioms"],"Original exact ordered clean axiom reports")
    require(k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD27_SOURCE_BUILD"}}],
        "Only original27 accepted object is reused")
    require(p["retained_path"]=="saved_guard27/CarrySwitchProfileFragments.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard27_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
        p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
        "Added saved object remains artifact-retained and fully emitted")
    obj=get_blob(p["object"])
    dest=imports/(p["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Never replace an installed provider")
    retained=OUT/p["retained_path"]
    for path in (dest,retained):
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(obj);stream.flush();os.fsync(stream.fileno())
        path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
    record={"index":40,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":24,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard27_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_40";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard27_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":40,
        "origin":"ORIGINAL_GUARD27_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==41 and
        sum(x["object"]["bytes"] for x in restored)==31745776,
        "Exactly41 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD28_ADOPTED_GUARD27_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard27_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard27_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD27.json",result)
    return result


def restore_adopted_guard28(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved41 restoration."""
    descriptor_raw=get_blob(m["adopted_guard28_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD29_ADOPTED_GUARD28_PHYSICALPROFILESUCCESSOR_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved41"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved41"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved41"]["helper"]==m["restoration_helper"] and
        d["parent_saved41"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        d["parent_saved41"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        d["parent_saved41"]["added_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        d["parent_saved41"]["added_guard26_helper"]==m["adopted_guard26_helper"] and
        d["parent_saved41"]["added_guard27_descriptor"]==m["adopted_guard27_descriptor"] and
        d["parent_saved41"]["added_guard27_helper"]==m["adopted_guard27_helper"] and
        len(ready)==len(restored)==41 and
        sum(r["object"]["bytes"] for r in restored)==31745776,
        "Exact original saved41 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ORIGINAL_GUARD28_ROOT_ADOPTION_V1" and
        a["status"]=="EXACT_ORIGINAL_PARTITION_ADOPTED" and
        a["custody"]==d["authorities"]["custody"] and
        a["observer_result"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==980 and a["findings"]==[] and
        a["original_provider_count"]==41 and a["provider_count_after_admission"]==42 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==4 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original28 complete mixed partition and exact admission")
    require(c["schema"]=="P196_ORIGINAL_GUARD28_ROOT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard28"]==0 and
        i["counts"]=={"files":149,"chunks":290,"raw_bytes":6848306,"binary_files":5} and
        i["published_unique_blobs"]==138 and len(i["files"])==149,
        "Exact saved original28 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD28_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD28_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,6)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original28 admits source0 only; original41 qualification rows are literal")
    require(p["index"]==41 and p["module"]=="P196.CarrySwitchPhysicalProfileSuccessor" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==18 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==4 and p["kind"]=="ORIGINAL_GUARD28_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, 18 original types and four ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==149 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchPhysicalProfileSuccessor.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard28_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"] and
        b["guard25_consumption_snapshot"]==m["guard25_consumption_snapshot"] and
        k["guard25_consumption_snapshot"]==b["guard25_consumption_snapshot"] and
        b["guard26_consumption_snapshot"]==m["guard26_consumption_snapshot"] and
        k["guard26_consumption_snapshot"]==b["guard26_consumption_snapshot"] and
        b["guard27_consumption_snapshot"]==m["guard27_consumption_snapshot"] and
        k["guard27_consumption_snapshot"]==b["guard27_consumption_snapshot"],
        "Separate latest27 consumption and literal earlier authority anchors")
    evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
    consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
    original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
    audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
    require(consumed["target"]==d["original_target"] and
        consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["unknown_outcome_requires_preservation"] is True and
        started["module"]==p["module"] and started["source"]==p["source"] and
        started["new_guard_source_compiler_invocations"]==1 and
        started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
        qualified==b["results"][0] and qualified["module"]==p["module"] and
        qualified["source"]==p["source"] and qualified["status"]=="PASS" and
        qualified["usable_fresh_object"] is True and qualified["original"]==original and
        qualified["imported_type_audit"]==audit,
        "Original entered source and qualified PASS")
    require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
        original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
        original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
        original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
        original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
        original["historical_object_reused"] is False and
        audit==b["imported_type_audit_results"][0] and
        audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
        audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
        audit["public_type_count"]==18 and audit["structure_field_count"]==0 and
        audit["limits"]==m["limits"] and
        audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
        entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
        entry["source"]==p["driver"] and entry["command"]==audit["command"] and
        entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
        "Original source and exact imported types; no current replay")
    source=get_blob(p["source"]);driver=get_blob(p["driver"])
    require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
        p["source"]==d["original_target"]["source"] and
        p["driver"]==d["original_target"]["public_type_audit"]["source"] and
        d["original_target"]["public_type_count"]==18,
        "Exact originally compiled source and complete imported driver")
    for label,receipt in (("source",original),("type",audit)):
        out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
        require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
            len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
            "Exact original stream identities")
        if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
        if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
        require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
            receipt["printed_axioms"],"Original exact ordered clean axiom reports")
    require(k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD28_SOURCE_BUILD"}}],
        "Only original28 accepted object is reused")
    require(p["retained_path"]=="saved_guard28/CarrySwitchPhysicalProfileSuccessor.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard28_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
        p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
        "Added saved object remains artifact-retained and fully emitted")
    obj=get_blob(p["object"])
    dest=imports/(p["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Never replace an installed provider")
    retained=OUT/p["retained_path"]
    for path in (dest,retained):
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(obj);stream.flush();os.fsync(stream.fileno())
        path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
    record={"index":41,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":18,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard28_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_41";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard28_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":41,
        "origin":"ORIGINAL_GUARD28_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==42 and
        sum(x["object"]["bytes"] for x in restored)==32173088,
        "Exactly42 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard28_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard28_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD28.json",result)
    return result


def restore_saved_affine(m, imports, ready, restored):
    """Copy five already-qualified affine artifacts; no build or archive action."""
    descriptor_raw=get_blob(m["saved_affine_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD29_SAVED_AFFINE_FIVE_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_GIT_COPY_ONLY" and len(ready)==len(restored)==42 and
        sum(r["object"]["bytes"] for r in restored)==32173088,"Exact saved42 precondition")
    raw={name:get_blob(pin) for name,pin in d["authorities"].items()}
    a,c,i,v,r,rt=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","verification","original_result","runtime"))
    require(a["schema"]=="P196_AFFINE_RESTORATION_ROOT_ARTIFACT_ADOPTION_V1" and
        a["status"]=="FOUR_EXACT_ORIGINAL_COPIES_AND_ONE_FRESH_DEPENDENCY_ARTIFACT_READY" and
        a["comparisons"]==v["comparisons"]==203 and a["findings"]==v["findings"]==[] and
        a["custody"]==d["authorities"]["custody"] and a["verification"]==d["authorities"]["verification"] and
        a["provider_count"]==len(a["providers"])==5 and a["object_bytes"]==2079136 and
        a["new_mathematical_credit"]==a["new_full_type_credit"]==0 and
        m["saved_affine_snapshot"]==d["authorities"],"Exact original artifact adoption")
    require(c["run_id"]==53064314278 and c["job_id"]==164316522205 and c["attempt"]==1 and
        c["status"]=="completed" and c["conclusion"]=="success" and
        c["inventory"]==d["authorities"]["inventory"] and c["actual_result"]==d["authorities"]["original_result"] and
        c["original_run_reexecutions"]==c["output_zip_downloads"]==c["original_history_metadata_requeries"]==0 and
        c["original_history_zip_acquisitions"]==1 and
        r["status"]=="FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY" and
        r["original_archive_acquisitions"]==r["unchanged_guards_source_invocations"]==r["fresh_guards_import_audit_attempts"]==1 and
        r["copied_provider_source_type_invocations"]==r["new_mathematical_credit"]==r["new_full_public_type_credit"]==0,
        "Historical restoration counts retained; no current acquisition or build")
    require(rt["archive"]==m["runtime"]["archive"] and rt["executable"]==m["runtime"]["executable"] and
        rt["hydration_receipt"]==m["runtime"]["hydration_pin"] and rt["version_probe_invocations"]==0,
        "Same official Lean4.19 runtime")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(i["counts"]=={"files":52,"chunks":304,"raw_bytes":9096047,"binary_files":6} and
        i["published_unique_blobs"]==50 and len(members)==52 and i["all_selected_and_fresh_object_bytes_saved"] is True,
        "Original complete artifact inventory")
    evidence=OUT/"saved_affine_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    guard_raw={}
    for member in d["original_guard_evidence"]:
        require(members[member["path"]]==member["pin"],"Original Guards evidence identity")
        data=get_blob(member["pin"]);guard_raw[member["path"]]=data
        path=evidence/"original_guards"/member["path"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    source_receipt=json.loads(guard_raw["source_0/RECEIPT.json"])
    audit=json.loads(guard_raw["fresh_guards_audit/RECEIPT.json"]);g=a["providers"][4]
    require(source_receipt==r["fresh_guards"]["source_build_receipt"] and
        audit==r["fresh_guards"]["named_artifact_audit"] and
        source_receipt["status"]==audit["status"]=="PASS" and source_receipt["exit_code"]==audit["exit_code"]==0 and
        source_receipt["role"]=="dependency_cache_rebuild" and source_receipt["candidate_object"]==g["object"] and
        source_receipt["source"]==g["source"] and audit["public_type_count"]==0 and
        g["original_object_identity"] is None and g["fresh_object_original_key_equality_claimed"] is False,
        "Already-built Guards artifact; no original missing-object equality or full-type credit")
    for prefix,receipt in (("source_0",source_receipt),("fresh_guards_audit",audit)):
        for stream in ("stdout","stderr"):
            data=guard_raw[prefix+"/"+stream.upper()+".txt"]
            require(len(data)==receipt[stream]["bytes"] and sha(data)==receipt[stream]["sha256"],"Original artifact streams")
    require(audits((guard_raw["fresh_guards_audit/STDOUT.txt"]+guard_raw["fresh_guards_audit/STDERR.txt"]).decode("utf-8"),
        g["named_audits"])==audit["printed_axioms"],"Original five named audit reports")
    copies=[]
    for j,p in enumerate(d["providers"]):
        q=a["providers"][j]
        canonical=(json.dumps(q,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        require(p["index"]==42+j and p["module"] not in ready and
            all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and p["original_row"]==q and
            all(p[n]==q[n] for n in ("module","source","object","imports","kind")) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and p["qualification"]["path"]==["providers",j] and
            p["qualification"]["whole_row_digest"]=={"git_blob":blobsha(canonical),"bytes":len(canonical),"sha256":sha(canonical)} and
            q["original_scope_unchanged"] is True and q["new_mathematical_credit"]==q["new_full_type_credit"]==0,
            "Exact affine provider row and original scope")
        for member in (p["original_source_member"],p["original_object_member"]):
            require(members[member["path"]]==member["pin"],"Original source and object membership")
        if j<4:
            old=r["original_copies"][j]
            require(old["module"]==q["module"] and old["source"]==q["source"] and old["object"]==q["object"] and
                old["status"]=="EXACT_ORIGINAL_OBJECT_COPIED" and old["source_or_type_invocations"]==0 and
                old["recomputed_key"]==q["original_accepted_key"]==q["recomputed_original_key"],
                "Four original accepted byte and key identities")
        source=get_blob(p["source"]);obj=get_blob(p["object"])
        require(imports_of(source)==p["imports"] and
            p["retained_path"]=="saved_affine/"+p["module"].replace(".","/")+".olean" and
            p["source_retained_path"]=="saved_affine/"+p["module"].replace(".","/")+".lean.txt" and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,"Full affine bytes outside old38 omissions")
        dest=imports/(p["module"].replace(".","/")+".olean");retained=OUT/p["retained_path"]
        require(not dest.exists() and not retained.exists(),"Never replace installed providers")
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Copied affine object")
        (OUT/p["source_retained_path"]).write_bytes(source)
        record={"index":42+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],"path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"retained_and_fully_emitted":{"path":p["retained_path"],"pin":p["object"]},
            "new_full_public_type_credit":0,"new_mathematical_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"new_external_archive_acquisitions":0,
            "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(42+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":42+j,
            "origin":"SEPARATELY_ADMITTED_AFFINE_ARTIFACT_COPIED"}
        restored.append(record);copies.append(record)
    emit_cloud_files(evidence);emit_cloud_files(OUT/"saved_affine")
    require(all(p["retained_path"] in EMITTED_CLOUD_FILES and p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES
        for p in d["providers"]) and len(ready)==len(restored)==47 and
        sum(p["object"]["bytes"] for p in restored)==34252224,"Exactly47 providers; all five affine objects fully emitted")
    result={"schema":"P196_GUARD29_SAVED_AFFINE_COPY_RESULT_V1","status":"COMPLETE_EXACT_COPY_ONLY",
        "descriptor":m["saved_affine_descriptor"],"original_adoption":d["authorities"]["adoption"],
        "copies":copies,"counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_SAVED_AFFINE.json",result)
    return result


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
        check(path.read_bytes(),PRIOR_CARRIER_CATALOG_PIN,"Exact emitted saved38 catalogue")
        require("prior_object_carriers/CARRIER_CATALOG.json" in EMITTED_CLOUD_FILES,
            "Prior catalogue is emitted in full")
        catalogue={"path":"prior_object_carriers/CARRIER_CATALOG.json","pin":PRIOR_CARRIER_CATALOG_PIN}
    adopted=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard25_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted RunPairing object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD25.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard25_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted26=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard26_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted RunControl object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The second additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD26.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard26_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted26={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted27=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard27_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted ProfileFragments object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The third additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD27.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD28_ADOPTED_GUARD27_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard27_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted27={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    adopted28=None
    if CURRENT_MANIFEST is not None:
        spec=CURRENT_MANIFEST["adopted_guard28_retention"]
        path=OUT/spec["path"];retained_new=path.is_file()
        if retained_new: check(path.read_bytes(),spec["pin"],"Final retained admitted PhysicalProfileSuccessor object")
        emitted_new=spec["path"] in EMITTED_CLOUD_FILES
        require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
            spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "The fourth additional saved object never enters the original38 omission allowlist")
        result_path=OUT/"RESTORED_ADOPTED_GUARD28.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard28_descriptor"] and
                result["retained_and_fully_emitted"]==[spec] and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact additive saved-object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted28={**spec,"retained":retained_new,"fully_emitted":emitted_new,
            "copy_result":result_pin,"complete":retained_new and emitted_new and result_pin is not None}
    affine=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["saved_affine_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained affine object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "Five affine objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_SAVED_AFFINE.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD29_SAVED_AFFINE_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["saved_affine_descriptor"] and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact separately admitted affine copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        affine={"objects":rows,"copy_result":result_pin,"complete":len(rows)==5 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted30=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard30_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original30 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "Two original30 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD30.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD31_ADOPTED_GUARD30_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard30_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact two admitted original30 object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted30={"objects":rows,"copy_result":result_pin,"complete":len(rows)==2 and
            sum(r["pin"]["bytes"] for r in rows)==536560 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted31=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard31_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original31 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The original31 object remains outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD31.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard31_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact one admitted original31 object copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted31={"objects":rows,"copy_result":result_pin,"complete":len(rows)==1 and
            sum(r["pin"]["bytes"] for r in rows)==544112 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted32=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard32_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original32 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The four original32 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD32.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard32_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact four admitted original32 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted32={"objects":rows,"copy_result":result_pin,"complete":len(rows)==4 and
            sum(r["pin"]["bytes"] for r in rows)==2132680 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted34=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard34_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original34 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The four original34 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD34.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard34_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact four admitted original34 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted34={"objects":rows,"copy_result":result_pin,"complete":len(rows)==4 and
            sum(r["pin"]["bytes"] for r in rows)==1188328 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted36=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard36_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original36 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The one original36 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD36.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD37_ADOPTED_GUARD36_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard36_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact one admitted original36 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted36={"objects":rows,"copy_result":result_pin,"complete":len(rows)==1 and
            sum(r["pin"]["bytes"] for r in rows)==278872 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    adopted37=None
    if CURRENT_MANIFEST is not None:
        specs=CURRENT_MANIFEST["adopted_guard37_retention"];rows=[]
        for spec in specs:
            path=OUT/spec["path"];kept=path.is_file()
            if kept: check(path.read_bytes(),spec["pin"],"Final retained original37 admitted object")
            emitted=spec["path"] in EMITTED_CLOUD_FILES
            require(spec["path"] not in PRIOR_CARRIER_ALLOWLIST and
                spec["path"] not in OMITTED_PRIOR_CLOUD_FILES,
                "The eighteen original37 objects remain outside the original38 omission allowlist")
            rows.append({**spec,"retained":kept,"fully_emitted":emitted})
        result_path=OUT/"RESTORED_ADOPTED_GUARD37.json";result_pin=None
        if result_path.is_file():
            result_raw=result_path.read_bytes();result=json.loads(result_raw)
            require(result["schema"]=="P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1" and
                result["status"]=="COMPLETE_EXACT_COPY_ONLY" and
                result["descriptor"]==CURRENT_MANIFEST["adopted_guard37_descriptor"] and
                result["retained_and_fully_emitted"]==specs and
                [r["retained_and_fully_emitted"] for r in result["copies"]]==specs and
                result["original_qualification_scope_unchanged"] is True and
                result["new_source_provider_or_type_invocations"]==0 and
                result["new_external_archive_acquisitions"]==0,
                "Exact eighteen admitted original37 objects copy result")
            result_pin={"git_blob":blobsha(result_raw),"bytes":len(result_raw),"sha256":sha(result_raw)}
        adopted37={"objects":rows,"copy_result":result_pin,"complete":len(rows)==18 and
            sum(r["pin"]["bytes"] for r in rows)==9004424 and
            all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None}
    missing=[r["path"] for r in expected if r["path"] not in OMITTED_PRIOR_CLOUD_FILES]
    save(OUT/"CLOUD_CARRIER_INVENTORY.json",{
        "schema":"P196_GUARD38_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
        "task":TASK,"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],
        "scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY","catalogue":catalogue,
        "configured":PRIOR_CARRIER_CATALOG_PIN is not None,
        "complete":PRIOR_CARRIER_CATALOG_PIN is not None and not missing and adopted is not None and adopted["complete"] and
            adopted26 is not None and adopted26["complete"] and adopted27 is not None and adopted27["complete"] and
            adopted28 is not None and adopted28["complete"] and affine is not None and affine["complete"] and
            adopted30 is not None and adopted30["complete"] and adopted31 is not None and adopted31["complete"] and
            adopted32 is not None and adopted32["complete"] and
            adopted34 is not None and adopted34["complete"] and
            adopted36 is not None and adopted36["complete"] and
            adopted37 is not None and adopted37["complete"],
        "adopted_guard25_saved_object":adopted,
        "adopted_guard26_saved_object":adopted26,
        "adopted_guard27_saved_object":adopted27,
        "adopted_guard28_saved_object":adopted28,"separately_restored_affine_objects":affine,
        "adopted_guard30_saved_objects":adopted30,
        "adopted_guard31_saved_objects":adopted31,
        "adopted_guard32_saved_objects":adopted32,
        "adopted_guard34_saved_objects":adopted34,
        "adopted_guard36_saved_objects":adopted36,
        "adopted_guard37_saved_objects":adopted37,
        "expected":expected,"retained_and_omitted":retained,"missing":missing,
        "expected_count":len(expected),"omitted_count":len(retained),
        "omitted_payload_bytes":sum(r["pin"]["bytes"] for r in retained),
        "artifact_retention":True,"new_source_type_object_payloads_omitted":0,
        "new_external_archive_acquisitions":0,"first_carrier_objects":0,
        "source_or_provider_or_type_execution":0})
    evidence=OUT/"control_evidence";evidence.mkdir(exist_ok=True)
    shutil.copyfile(OUT/"CLOUD_CARRIER_INVENTORY.json",evidence/"CLOUD_CARRIER_INVENTORY.json")
    emit_cloud_files(evidence)

def restore_adopted_guard30(m, imports, ready, restored):
    """Append two already-qualified objects after the literal saved47 restoration."""
    descriptor_raw=get_blob(m["adopted_guard30_descriptor"]);d=json.loads(descriptor_raw)
    parent=d["parent_saved47"]["manifest_bindings"]
    require(d["schema"]=="P196_GUARD31_ADOPTED_GUARD30_TWO_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        set(parent)=={"restoration_helper","prior_descriptor","saved_carrier_catalog",
            "adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper",
            "adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor",
            "adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor"} and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==47 and
        sum(x["object"]["bytes"] for x in restored)==34252224,
        "Exact unchanged47 provider scope before two additive copies")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_GUARD30_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_TWO_SOURCE_AND_TYPE_ADMISSIONS" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==1448 and a["findings"]==[] and
        a["original_provider_count"]==47 and a["provider_count_after_admission"]==49 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        a["new_original_object_bytes"]==536560 and
        len(a["source_and_type_admissions"])==len(a["rejected_sources"])==2 and
        len(a["consumed"])==4 and len(a["uninvoked"])==10 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original30 exact two-admission, two-rejection and ten-uninvoked partition")
    require(c["schema"]=="P196_GUARD30_ROOT_ORIGINAL_CUSTODY_V1" and
        c["status"]=="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION" and
        c["inventory"]==d["authorities"]["inventory"] and c["batch"]==d["authorities"]["batch"] and
        c["cache"]==d["authorities"]["cache"] and c["manifest"]==d["original_manifest"] and
        c["run_id"]==a["origin"]["run_id"]==b["run_id"] and
        c["job_id"]==a["origin"]["job_id"] and
        c["activation_commit"]==a["origin"]["activation_commit"]==b["head"] and
        c["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        c["root_authenticated_original_custody"] is True and c["complete_output_inventory"] is True and
        c["execution_facts"]["original_endpoint_reacquisitions"]==
        c["execution_facts"]["original_run_reexecutions"]==
        c["execution_facts"]["artifact_archive_downloads"]==
        c["execution_facts"]["restored_provider_compiler_invocations"]==0 and
        i["counts"]=={"files":228,"chunks":477,"raw_bytes":10918042,"binary_files":13} and
        i["published_unique_blobs"]==207 and len(i["files"])==228,
        "Exact saved original30 custody; historical pre-observer flag is not final admission")
    require(b["schema"]=="P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD30_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1,2,3] and
        [x["status"] for x in b["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(4,14)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==4 and
        b["imported_type_audit_compiler_invocations"]==2 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==2 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original30 source0/source1 only; all47 prior qualification rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==228 and len(d["providers"])==len(d["original_targets"])==2 and
        [p["module"] for p in d["providers"]]==
            ["P196.CarrySwitchOriginalProfileSuccessor","P196.CarrySwitchOriginalPhysicalPeriodicity"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact two original source/object/type member lists")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard30_consumption_snapshot"]==d["authorities"] and
        all(b[name]==k[name]==m[name] for name in
            ("guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
             "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
             "guard29_consumption_snapshot","saved_affine_snapshot")) and
        m["adopted_guard30_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":j,"origin":"ORIGINAL_GUARD30_SOURCE_BUILD"}}
            for j,p in enumerate(d["providers"])],
        "Original30 authority and exact two accepted objects; earlier scopes remain literal")
    evidence_root=OUT/"adopted_guard30_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==47+j and p["original_index"]==j and
            len(ready)==len(restored)==47+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==[9,6][j] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            len(p["ordered_audits"])==[4,5][j] and p["kind"]=="ORIGINAL_GUARD30_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==b["results"][j] and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard30/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard30_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":47+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard30_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(47+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(j));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":47+j,
            "origin":"ORIGINAL_GUARD30_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==49 and
        sum(x["object"]["bytes"] for x in restored)==34788784 and
        d["counts"]["added_original_objects"]==2 and d["counts"]["added_object_bytes"]==536560 and
        d["counts"]["total_qualified_objects"]==49 and d["counts"]["total_object_bytes"]==34788784 and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly49 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD31_ADOPTED_GUARD30_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard30_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard30_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD30.json",result)
    return result

def restore_adopted_guard31(m, imports, ready, restored):
    """Append one already-qualified object after the literal saved49 restoration."""
    descriptor_raw=get_blob(m["adopted_guard31_descriptor"]);d=json.loads(descriptor_raw)
    parent=d["parent_saved49"]["manifest_bindings"]
    require(d["schema"]=="P196_GUARD32_ADOPTED_GUARD31_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        set(parent)=={"restoration_helper","prior_descriptor","saved_carrier_catalog",
            "adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper",
            "adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor",
            "adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor",
            "adopted_guard30_helper","adopted_guard30_descriptor"} and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==49 and
        sum(x["object"]["bytes"] for x in restored)==34788784,
        "Exact unchanged49 provider scope before one additive copy")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_GUARD31_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==1658 and a["findings"]==[] and
        a["original_provider_count"]==49 and a["provider_count_after_admission"]==50 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        a["new_original_object_bytes"]==544112 and
        len(a["source_and_type_admissions"])==len(a["rejected_sources"])==1 and
        len(a["consumed"])==2 and len(a["uninvoked"])==12 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original31 exact one-admission, one-rejection and twelve-uninvoked partition")
    require(c["schema"]=="P196_GUARD31_ROOT_ORIGINAL_CUSTODY_V1" and
        c["status"]=="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION" and
        c["inventory"]==d["authorities"]["inventory"] and c["batch"]==d["authorities"]["batch"] and
        c["cache"]==d["authorities"]["cache"] and c["manifest"]==d["original_manifest"] and
        c["run_id"]==a["origin"]["run_id"]==b["run_id"] and
        c["job_id"]==a["origin"]["job_id"] and
        c["activation_commit"]==a["origin"]["activation_commit"]==b["head"] and
        c["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        c["root_authenticated_original_custody"] is True and c["complete_output_inventory"] is True and
        c["execution_facts"]["original_endpoint_reacquisitions"]==
        c["execution_facts"]["original_run_reexecutions"]==
        c["execution_facts"]["artifact_archive_downloads"]==
        c["execution_facts"]["restored_provider_compiler_invocations"]==0 and
        i["counts"]=={"files":245,"chunks":532,"raw_bytes":12683917,"binary_files":13} and
        len(i["published_unique_blobs"])==222 and len(i["files"])==245,
        "Exact saved original31 custody; historical pre-observer flag is not final admission")
    require(b["schema"]=="P196_ORIGINAL_GUARD31_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD31_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,14)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original31 source0 only; all49 prior qualification rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==245 and len(d["providers"])==len(d["original_targets"])==1 and
        [p["module"] for p in d["providers"]]==
            ["P196.CarrySwitchOriginalProfileGrowth"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact one original source/object/type member list")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard31_consumption_snapshot"]==d["authorities"] and
        all(b[name]==k[name]==m[name] for name in
            ("guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
             "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
             "guard29_consumption_snapshot","guard30_consumption_snapshot","saved_affine_snapshot")) and
        m["adopted_guard31_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":j,"origin":"ORIGINAL_GUARD31_SOURCE_BUILD"}}
            for j,p in enumerate(d["providers"])],
        "Original31 authority and exact one accepted object; earlier scopes remain literal")
    evidence_root=OUT/"adopted_guard31_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==49+j and p["original_index"]==j and
            len(ready)==len(restored)==49+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==13 and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            len(p["ordered_audits"])==11 and p["kind"]=="ORIGINAL_GUARD31_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==b["results"][j] and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard31/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard31_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":49+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard31_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(49+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(j));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":49+j,
            "origin":"ORIGINAL_GUARD31_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==50 and
        sum(x["object"]["bytes"] for x in restored)==35332896 and
        d["counts"]["added_original_objects"]==1 and d["counts"]["added_object_bytes"]==544112 and
        d["counts"]["total_qualified_objects"]==50 and d["counts"]["total_object_bytes"]==35332896 and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly50 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD32_ADOPTED_GUARD31_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard31_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard31_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD31.json",result)
    return result

def restore_adopted_guard32(m, imports, ready, restored):
    """Append four already-qualified objects after the literal saved50 restoration."""
    descriptor_raw=get_blob(m["adopted_guard32_descriptor"]);d=json.loads(descriptor_raw)
    parent=d["parent_saved50"]["manifest_bindings"]
    require(d["schema"]=="P196_GUARD33_ADOPTED_GUARD32_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        set(parent)=={"restoration_helper","prior_descriptor","saved_carrier_catalog",
            "adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper",
            "adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor",
            "adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor",
            "adopted_guard30_helper","adopted_guard30_descriptor",
            "adopted_guard31_helper","adopted_guard31_descriptor"} and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==50 and
        sum(x["object"]["bytes"] for x in restored)==35332896,
        "Exact unchanged50 provider scope before four additive copies")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_GUARD32_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==2106 and a["findings"]==[] and
        a["original_provider_count"]==50 and a["provider_count_after_admission"]==54 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        a["new_original_object_bytes"]==2132680 and
        len(a["source_and_type_admissions"])==4 and len(a["rejected_sources"])==2 and
        len(a["consumed"])==6 and len(a["uninvoked"])==11 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original32 exact four-admission, two-rejection and eleven-uninvoked partition")
    require(c["schema"]=="P196_GUARD32_ROOT_ORIGINAL_CUSTODY_V1" and
        c["status"]=="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION" and
        c["inventory"]==d["authorities"]["inventory"] and c["batch"]==d["authorities"]["batch"] and
        c["cache"]==d["authorities"]["cache"] and c["manifest"]==d["original_manifest"] and
        c["run_id"]==a["origin"]["run_id"]==b["run_id"] and
        c["job_id"]==a["origin"]["job_id"] and
        c["activation_commit"]==a["origin"]["activation_commit"]==b["head"] and
        c["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        c["root_authenticated_original_custody"] is True and c["complete_output_inventory"] is True and
        c["execution_facts"]["original_endpoint_reacquisitions"]==
        c["execution_facts"]["original_run_reexecutions"]==
        c["execution_facts"]["artifact_archive_downloads"]==
        c["execution_facts"]["restored_provider_compiler_invocations"]==0 and
        i["counts"]=={"files":315,"chunks":698,"raw_bytes":16239878,"binary_files":20} and
        len(i["published_unique_blobs"])==279 and len(i["files"])==315,
        "Exact saved original32 custody; historical pre-observer flag is not final admission")
    require(b["schema"]=="P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD32_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1,2,3,4,15] and
        [x["status"] for x in b["results"]]==["PASS","PASS","PASS","REJECTED","REJECTED","PASS"] and
        [x["index"] for x in b["uninvoked"]]==[5,6,7,8,9,10,11,12,13,14,16] and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==6 and
        b["imported_type_audit_compiler_invocations"]==4 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==4 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original32 sources0,1,2,15 only; all50 prior qualification rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==315 and len(d["providers"])==len(d["original_targets"])==4 and
        [p["module"] for p in d["providers"]]==
            ["P196.CarrySwitchStockLineage","P196.CarrySwitchOriginalStockMass",
             "P196.CarrySwitchStockCycleReturns","P196.CarrySwitchOriginalActualProfilePositiveRank"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact four original source/object/type member lists")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard32_consumption_snapshot"]==d["authorities"] and
        all(b[name]==k[name]==m[name] for name in
            ("guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot",
             "guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot",
             "guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot",
             "saved_affine_snapshot")) and
        m["adopted_guard32_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":p["original_index"],"origin":"ORIGINAL_GUARD32_SOURCE_BUILD"}}
            for j,p in enumerate(d["providers"])],
        "Original32 authority and exact four accepted objects; earlier scopes remain literal")
    evidence_root=OUT/"adopted_guard32_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        oi=p["original_index"]
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==50+j and oi==[0,1,2,15][j] and q["index"]==oi and
            len(ready)==len(restored)==50+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==[15,6,7,1][j] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            len(p["ordered_audits"])==[11,5,4,1][j] and p["kind"]=="ORIGINAL_GUARD32_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==next(row for row in b["results"] if row["index"]==oi) and qualified["module"]==p["module"] and
            qualified["source"]==p["source"] and qualified["status"]=="PASS" and
            qualified["usable_fresh_object"] is True and qualified["original"]==original and
            qualified["imported_type_audit"]==audit,
            "Original entered source and qualified PASS")
        require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
            original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
            original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
            original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
            original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
            original["historical_object_reused"] is False and
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
            "Exact originally compiled source and complete imported driver")
        for label,receipt in (("source",original),("type",audit)):
            out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
            require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
                len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
                "Exact original stream identities")
            if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
            if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
            require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
                receipt["printed_axioms"],"Original exact ordered clean axiom reports")
        require(p["retained_path"]=="saved_guard32/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard32_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
            "Added saved object remains artifact-retained and fully emitted")
        obj=get_blob(p["object"])
        dest=imports/(p["module"].replace(".","/")+".olean")
        require(not dest.exists(),"Never replace an installed provider")
        retained=OUT/p["retained_path"]
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
        record={"index":50+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard32_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(50+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(oi));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":50+j,
            "origin":"ORIGINAL_GUARD32_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==54 and
        sum(x["object"]["bytes"] for x in restored)==37465576 and
        d["counts"]["added_original_objects"]==4 and d["counts"]["added_object_bytes"]==2132680 and
        d["counts"]["total_qualified_objects"]==54 and d["counts"]["total_object_bytes"]==37465576 and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly54 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard32_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard32_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD32.json",result)
    return result

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard38-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_saved38(m,imports)
    adopted25=restore_adopted_guard25(m,imports,ready,restored)
    adopted26=restore_adopted_guard26(m,imports,ready,restored)
    adopted27=restore_adopted_guard27(m,imports,ready,restored)
    adopted28=restore_adopted_guard28(m,imports,ready,restored)
    affine=restore_saved_affine(m,imports,ready,restored)
    adopted30=restore_adopted_guard30(m,imports,ready,restored)
    adopted31=restore_adopted_guard31(m,imports,ready,restored)
    adopted32=restore_adopted_guard32(m,imports,ready,restored)
    adopted34=restore_adopted_guard34(m,imports,ready,restored)
    adopted36=restore_adopted_guard36(m,imports,ready,restored)
    adopted37=restore_adopted_guard37(m,imports,ready,restored)
    saved_restored=restored
    native_restored=[r for r in restored if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"]
    external_restored=[r for r in restored if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"]
    require(len(ready)==len(restored)==77 and len(saved_restored)==77 and
        len(native_restored)==52 and len(external_restored)==25 and
        sum(r["object"]["bytes"] for r in restored)==47937200,
        "Exactly77 already-qualified originals; original audit scopes unchanged")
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
                                         "index":index,"origin":"ORIGINAL_GUARD38_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==len(m["build_order"]) and new_calls==len(results) and
        len(type_results)==sum(r["original"]["status"]=="PASS" for r in results),
        "One current source/type gate per entered identity; no old source or type replay")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{
        "schema":"P196_ORIGINAL_GUARD38_FRESH_CACHE_V1",
        "guard23_snapshot":m["guard23_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "adopted_guard25_restore_result":adopted25,
        "guard26_consumption_snapshot":m["guard26_consumption_snapshot"],
        "adopted_guard26_descriptor":m["adopted_guard26_descriptor"],
        "adopted_guard26_restore_result":adopted26,
        "guard27_consumption_snapshot":m["guard27_consumption_snapshot"],
        "adopted_guard27_descriptor":m["adopted_guard27_descriptor"],
        "adopted_guard27_restore_result":adopted27,
        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],
        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],
        "guard30_consumption_snapshot":m["guard30_consumption_snapshot"],
        "adopted_guard30_descriptor":m["adopted_guard30_descriptor"],
        "adopted_guard30_restore_result":adopted30,
        "guard31_consumption_snapshot":m["guard31_consumption_snapshot"],
        "adopted_guard31_descriptor":m["adopted_guard31_descriptor"],
        "adopted_guard31_restore_result":adopted31,
        "guard32_consumption_snapshot":m["guard32_consumption_snapshot"],
        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],
        "guard34_consumption_snapshot":m["guard34_consumption_snapshot"],
        "adopted_guard34_descriptor":m["adopted_guard34_descriptor"],
        "adopted_guard34_restore_result":adopted34,
        "guard36_consumption_snapshot":m["guard36_consumption_snapshot"],
        "adopted_guard36_descriptor":m["adopted_guard36_descriptor"],
        "adopted_guard36_restore_result":adopted36,
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "adopted_guard37_restore_result":adopted37,
        "adopted_guard32_descriptor":m["adopted_guard32_descriptor"],
        "adopted_guard32_restore_result":adopted32,
        "adopted_guard28_descriptor":m["adopted_guard28_descriptor"],
        "adopted_guard28_restore_result":adopted28,
        "saved_affine_snapshot":m["saved_affine_snapshot"],
        "saved_affine_descriptor":m["saved_affine_descriptor"],
        "saved_affine_restore_result":affine,
        "separately_restored_affine_objects":5,"affine_new_mathematical_or_full_type_credit":0,
        "native_restored_rows":native_restored,"root361_restored_rows":external_restored,
        "restored_rows":restored,"saved_git_restored_rows":saved_restored,
        "first_carrier_import_rows":[],"prior_ready_object_count":77,
        "copied_dependency_count":77,"native_objects_copied":52,"root361_objects_copied":25,
        "saved_git_objects_copied":77,"root361_saved_objects_copied":25,"first_carrier_objects_copied":0,
        "new_external_archive_acquisitions":0,
        "root361_new_full_public_type_audits":0,"required_prior_object_bytes":47937200,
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
        "schema":"P196_ORIGINAL_GUARD38_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,
        "run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,
        "results":results,"uninvoked":uninvoked,"restored_original_cache":restored,
        "saved_git_restored_original_cache":saved_restored,
        "first_carrier_import_original_cache":[],
        "saved_git_objects_copied":77,"root361_saved_objects_copied":25,"first_carrier_objects_copied":0,
        "new_external_archive_acquisitions":0,
        "guard23_snapshot":m["guard23_snapshot"],"prior_descriptor":m["prior_descriptor"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "adopted_guard25_restore_result":adopted25,
        "guard26_consumption_snapshot":m["guard26_consumption_snapshot"],
        "adopted_guard26_descriptor":m["adopted_guard26_descriptor"],
        "adopted_guard26_restore_result":adopted26,
        "guard27_consumption_snapshot":m["guard27_consumption_snapshot"],
        "adopted_guard27_descriptor":m["adopted_guard27_descriptor"],
        "adopted_guard27_restore_result":adopted27,
        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],
        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],
        "guard30_consumption_snapshot":m["guard30_consumption_snapshot"],
        "adopted_guard30_descriptor":m["adopted_guard30_descriptor"],
        "adopted_guard30_restore_result":adopted30,
        "guard31_consumption_snapshot":m["guard31_consumption_snapshot"],
        "adopted_guard31_descriptor":m["adopted_guard31_descriptor"],
        "adopted_guard31_restore_result":adopted31,
        "guard32_consumption_snapshot":m["guard32_consumption_snapshot"],
        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],
        "guard34_consumption_snapshot":m["guard34_consumption_snapshot"],
        "adopted_guard34_descriptor":m["adopted_guard34_descriptor"],
        "adopted_guard34_restore_result":adopted34,
        "guard36_consumption_snapshot":m["guard36_consumption_snapshot"],
        "adopted_guard36_descriptor":m["adopted_guard36_descriptor"],
        "adopted_guard36_restore_result":adopted36,
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "adopted_guard37_restore_result":adopted37,
        "adopted_guard32_descriptor":m["adopted_guard32_descriptor"],
        "adopted_guard32_restore_result":adopted32,
        "adopted_guard28_descriptor":m["adopted_guard28_descriptor"],
        "adopted_guard28_restore_result":adopted28,
        "saved_affine_snapshot":m["saved_affine_snapshot"],
        "saved_affine_descriptor":m["saved_affine_descriptor"],
        "saved_affine_restore_result":affine,
        "separately_restored_affine_objects":5,"affine_new_mathematical_or_full_type_credit":0,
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
    return 0 if len(results)==len(m["build_order"]) and all(r["usable_fresh_object"] for r in results) else 1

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
