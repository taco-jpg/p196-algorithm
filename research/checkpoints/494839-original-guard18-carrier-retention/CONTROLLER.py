#!/usr/bin/env python3
"""Copy62 native and21 Root361 qualified providers; compile five fresh proof sources with imported-type audits."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
TASK="root494839-original-guard18"
WORKFLOW_PATH=".github/workflows/research-494839-original-guard18-once.yml"
CHECKPOINT_ROOT="research/checkpoints/494839-original-guard18"
ACTIVATION_PATH=CHECKPOINT_ROOT+"/ACTIVATE.json"
PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"
MANIFEST_PIN={"git_blob":"13d8e42374ca5168dbe70e820f1549bc61f9aa69","bytes":378393,"sha256":"a9f61305e879c7c92f1376391d9782f9c085daa3b35eaf8980eb6e0b2b7a8fad"}
AUTHORITY_PIN={"git_blob":"4c80143cecf6741f4fca9a27dd3425e086163c52","bytes":87658,"sha256":"267962bb4e794ca57f91bbabf4d0a11f6aa97ac908cf19c4dfb88d27ee2d6d56"}
OFFICIAL_SDK_MODULES=("Std","Lean")
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard18-"+os.environ["GITHUB_RUN_ID"])
INPUTS=OUT.parent/("p196-original-guard18-inputs-"+os.environ["GITHUB_RUN_ID"])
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

def restore_original_guard13_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard13_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD14_EXACT_GUARD13_PASS_RESTORATION_V1" and
            d["status"]=="COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact two-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52983174426,"job_id":164047082152,
                  "head":"f2da6fbf5aeee2bc501b1a6f9be1b5a6bbef0ede","attempt":1},
            "Exact completed Guard13 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_GUARD13_ORIGINAL_RAW_INVENTORY_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["original_endpoint_acquisitions"]==1 and inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==610 and
            inventory["chunk_count"]==682 and
            sum(x["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==4511445,
            "Complete authenticated original610-member custody")
    require(review["schema"]=="P196_ROOT494839_GUARD13_NATIVE_REVIEW_V1" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["original_log"]==inventory["raw_log"] and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==118 and
            all(x["pass"] is True for x in review["checks"]) and
            review["source_invocations"]==3 and review["imported_type_invocations"]==2 and
            review["provider_replay"]==review["prior_type_replay"]==0 and
            review["accepted_modules"]==[r["module"] for r in d["rows"]] and
            review["failed_modules"]==[r["module"] for r in d["original_failed"]] and
            review["uninvoked_modules"]==[r["module"] for r in d["original_uninvoked"]] and
            review["source_only_successors_required"] is True and
            acceptance["schema"]=="P196_ROOT494839_GUARD13_ACCEPTED_TWO_V1" and
            acceptance["status"]=="TWO_ACTUAL_PASS_ONE_REJECTED_TWO_EXPLICIT_UNINVOKED" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"prior_providers":43,"new_providers":2,"total_providers":45,
                "new_object_bytes":1647248,"total_object_bytes":38984712,
                "new_source_audits":26,"total_source_audits":430,
                "new_public_types":35,"total_public_types":394} and
            len(acceptance["accepted"])==2 and acceptance["failed"]==d["original_failed"] and
            acceptance["uninvoked"]==d["original_uninvoked"],
            "Root exact custody and two qualified admissions with failed and uninvoked history")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==610,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard13 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,3,4] and
            [r["status"] for r in b["results"]]==["REJECTED","PASS","PASS"] and
            b["uninvoked"]==d["original_uninvoked"] and
            [r["index"] for r in b["uninvoked"]]==[1,2] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["results"][0]["original"]==json.loads(get_blob(d["original_failed"][0]["receipt"])) and
            d["original_failed"][0]["source"]==original["build_order"][0]["source"] and
            d["original_failed"][0]["adopted"] is False and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==3 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==43 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==2 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==43 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==2,
            "Preserved actual Guard13 two qualified passes, one rejection and two uninvoked subjects")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==43 and len(d["rows"])==2 and
            [x["restored_index"] for x in d["rows"]]==[43,44] and
            [x["index"] for x in d["rows"]]==[3,4] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer",
                "P196.OriginalArithmeticGuard.GrowingCollarNineContinuation"],
            "Exact two suppliers after forty-three prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]=={k:row["source"][k] for k in ("git_blob","bytes","sha256")} and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                {k:row["type_descriptor"]["source"][k] for k in ("git_blob","bytes","sha256")}==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD13_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD13_SOURCE_BUILD"}},
                "Exact original Guard13 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==45 and len(restored)==2 and
            sum(r["object"]["bytes"] for r in restored)==1647248 and
            sum(r["object"]["bytes"] for r in ready.values())==38984712 and
            sum(r["source_audit_count"] for r in d["rows"])==26 and
            sum(r["imported_public_type_count"] for r in d["rows"])==35,
            "Forty-five exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD13_CACHE.json",{"status":"TWO_GUARD13_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard13_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def activation_guard():
    require(PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE","Disabled preparation cannot enter")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_REF")=="refs/heads/main","Activation push on main")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No workflow retry")
    head=os.environ["GITHUB_SHA"]
    raw=(Path(os.environ["RUNNER_TEMP"])/"original-guard18-ACTIVATE.json").read_bytes()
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
    require(m["schema"]=="P196_ORIGINAL_GUARD18_NATIVE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES",
            "Exact five-source followup with62 native and21 Root361 qualified copies")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged per-process native limits")
    for key in ("selection","counts","historical_dependency_authority","current_consumption_context",
                "restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits","guard17_restoration","prior_guard17_public_type_audits","root361_copy"):
        require(m[key]==a[key],"Authority field "+key)
    require(a["dependency_cache_rebuild_authorized"] is False and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_fresh_objects_copied"]==62 and a["root361_qualified_objects_copied"]==21 and
            a["root361_copy_only_authorized"] is True and a["restored_provider_compiler_invocations"]==0 and
            a["historical_objects_copied"]==a["historical_registry_or_ledger_writes"]==0 and
            a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False and
            a["source_reviews"]["all_selected_source_peers_closed"] is True and
            a["source_reviews"]["all_current_driver_peers_closed"] is True,
            "Eighty-three copy-only providers with retained original scopes and five current source identities")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD18_EXACT_SELECTION_V1" and
            all(s[key]==m[key] for key in ("build_order","counts","limits","restoration",
                "guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","guard15_restoration","historical_guard15_same_object_qualification","prior_guard15_public_type_audits","guard16_restoration","prior_guard16_public_type_audits","guard17_restoration","prior_guard17_public_type_audits","root361_copy")),
            "Exact five-source selection with all previously qualified original objects")
    history=json.loads(get_blob(m["historical_dependency_authority"]))
    require(history["status"]=="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE" and
            history["count"]==len(history["records"])==47 and history["provider_native_calls"]==0,
            "Literal historical reference only")
    ledger=json.loads(get_blob(m["current_consumption_context"]))
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==803,"Pinned earlier consumed context")
    restoration=json.loads(get_blob(m["restoration"]))
    prior1=json.loads(get_blob(restoration["original_manifest"]))
    batch1=json.loads(get_blob(restoration["batch"]))
    r2=json.loads(get_blob(m["guard2_restoration"]))
    prior=json.loads(get_blob(r2["original_manifest"]))
    batch=json.loads(get_blob(r2["batch"]))
    require(prior1["runtime"]==prior["runtime"]==m["runtime"] and
            prior1["limits"]==prior["limits"]==m["limits"],"Same original toolchain and limits")
    require(prior["restoration"]==m["restoration"] and
            batch1["run_id"]==52932851288 and batch1["head"]=="56565d7b06b2dcefe605af6047f0139a7272a8fd" and
            batch1["attempt"]==1 and batch1["manifest"]==restoration["original_manifest"] and
            batch1["selection"]==restoration["original_selection"] and
            [r["index"] for r in batch1["results"]]==list(range(8)) and
            [r["status"] for r in batch1["results"]]==["PASS"]*7+["REJECTED"],
            "Exact first original evidence retained")
    require(batch["run_id"]==52936714817 and batch["head"]=="c0bf360d6f944af9b646794a78ab0c9a099430eb" and
            batch["attempt"]==1 and batch["manifest"]==r2["original_manifest"] and
            batch["selection"]==r2["original_selection"] and
            [r["index"] for r in batch["results"]]==[0,1,2,3] and
            [r["status"] for r in batch["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[4,5,6,7] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch["uninvoked"]) and
            batch["source_compiler_invocations"]==4 and batch["dependency_cache_compiler_invocations"]==2 and
            batch["new_guard_source_compiler_invocations"]==2 and batch["prior_fresh_objects_copied"]==7 and
            batch["restored_provider_compiler_invocations"]==0 and
            batch["imported_type_audit_compiler_invocations"]==1 and
            batch["imported_type_audit_results"]==[r2["prior_core_type_audit"]["receipt"]] and
            r2["prior_core_type_audit"]["receipt"]["status"]=="PASS" and
            r2["prior_core_type_audit"]["receipt"]["public_type_count"]==19,
            "Measured Guard2 two pass, two consumed failures, four uninvoked and prior Core19")
    r3=json.loads(get_blob(m["guard3_restoration"]))
    prior3=json.loads(get_blob(r3["original_manifest"]))
    batch3=json.loads(get_blob(r3["batch"]))
    require(prior3["runtime"]==m["runtime"] and prior3["limits"]==m["limits"] and
            prior3["restoration"]==m["restoration"] and prior3["guard2_restoration"]==m["guard2_restoration"],
            "Same Guard3 runtime, limits and preceding restoration identities")
    require(batch3["run_id"]==52939475273 and
            batch3["head"]=="1b8dd7f25b463b8a494349ea2b124aa01b0043f0" and batch3["attempt"]==1 and
            batch3["manifest"]==r3["original_manifest"] and batch3["selection"]==r3["original_selection"] and
            [r["index"] for r in batch3["results"]]==[0,1,2,4,5] and
            [r["status"] for r in batch3["results"]]==["PASS","PASS","REJECTED","PASS","REJECTED"] and
            [r["index"] for r in batch3["uninvoked"]]==[3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch3["uninvoked"]) and
            batch3["source_compiler_invocations"]==batch3["new_guard_source_compiler_invocations"]==5 and
            batch3["dependency_cache_compiler_invocations"]==batch3["restored_provider_compiler_invocations"]==0 and
            batch3["prior_fresh_objects_copied"]==9 and
            batch3["imported_type_audit_compiler_invocations"]==3 and
            batch3["imported_type_audit_results"]==[r["receipt"] for r in r3["prior_public_type_audits"]],
            "Measured Guard3 three pass, two consumed failures, one uninvoked and passed39 types")
    r4=json.loads(get_blob(m["guard4_restoration"]))
    prior4=json.loads(get_blob(r4["original_manifest"]))
    batch4=json.loads(get_blob(r4["batch"]))
    require(prior4["runtime"]==m["runtime"] and prior4["limits"]==m["limits"] and
            all(prior4[key]==m[key] for key in ("restoration","guard2_restoration","guard3_restoration")),
            "Same Guard4 runtime, limits and preceding restoration identities")
    require(batch4["run_id"]==52943525384 and
            batch4["head"]=="90d5ae85278419e111c7b13d47525efda33b7fd3" and batch4["attempt"]==1 and
            batch4["manifest"]==r4["original_manifest"] and batch4["selection"]==r4["original_selection"] and
            [r["index"] for r in batch4["results"]]==[0,1,2,3,4,6] and
            [r["status"] for r in batch4["results"]]==["PASS","PASS","PASS","REJECTED","PASS","PASS"] and
            [r["index"] for r in batch4["uninvoked"]]==[5,7] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch4["uninvoked"]) and
            batch4["source_compiler_invocations"]==batch4["new_guard_source_compiler_invocations"]==6 and
            batch4["dependency_cache_compiler_invocations"]==batch4["restored_provider_compiler_invocations"]==0 and
            batch4["prior_fresh_objects_copied"]==12 and
            batch4["imported_type_audit_compiler_invocations"]==5 and
            batch4["imported_type_audit_results"]==[r["receipt"] for r in r4["prior_public_type_audits"]],
            "Measured Guard4 five pass, one consumed failure, two uninvoked and passed65 types")
    quarantine=json.loads(get_blob(m["guard5_quarantine"]))
    prior5=json.loads(get_blob(quarantine["original_manifest"]))
    batch5=json.loads(get_blob(quarantine["batch"]))
    require(prior5["runtime"]==m["runtime"] and prior5["limits"]==m["limits"] and
            all(prior5[key]==m[key] for key in ("restoration","guard2_restoration","guard3_restoration","guard4_restoration")) and
            batch5["run_id"]==52946897886 and batch5["head"]=="1bb553c81dea605e3dc2f742686402beac5ced6a" and
            batch5["attempt"]==1 and batch5["manifest"]==quarantine["original_manifest"] and
            batch5["selection"]==quarantine["original_selection"] and
            [r["index"] for r in batch5["results"]]==[0,3] and
            [r["status"] for r in batch5["results"]]==["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch5["uninvoked"]]==[1,2] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch5["uninvoked"]),
            "Exact measured Guard5 outcomes without any admission reinterpretation")
    r6=json.loads(get_blob(m["guard6_restoration"]))
    prior6=json.loads(get_blob(r6["original_manifest"]))
    batch6=json.loads(get_blob(r6["batch"]))
    require(r6["historical_guard5_quarantine"]==m["guard5_quarantine"] and
            prior6["runtime"]==m["runtime"] and prior6["limits"]==m["limits"] and
            all(prior6[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine")) and
            batch6["run_id"]==52950585732 and
            batch6["head"]=="23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5" and batch6["attempt"]==1 and
            batch6["manifest"]==r6["original_manifest"] and batch6["selection"]==r6["original_selection"] and
            [r["index"] for r in batch6["results"]]==[0,2,3] and
            [r["status"] for r in batch6["results"]]==["REJECTED","PASS","REJECTED"] and
            [r["index"] for r in batch6["uninvoked"]]==[1] and
            batch6["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch6["uninvoked"][0]["compiler_invocations"]==0 and
            batch6["quarantined_object_qualification"]["status"]=="PASS" and
            batch6["quarantined_object_qualification"]["ready"] is True,
            "Exact actual Guard6 same-object qualification and source dispositions")
    r7=json.loads(get_blob(m["guard7_restoration"]))
    prior7=json.loads(get_blob(r7["original_manifest"]))
    batch7=json.loads(get_blob(r7["batch"]))
    require(prior7["runtime"]==m["runtime"] and prior7["limits"]==m["limits"] and
            all(prior7[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine","guard6_restoration")) and
            batch7["run_id"]==52955102042 and
            batch7["head"]=="5c7e7c6dbe579cddabf97028b6b7646e489b2db2" and batch7["attempt"]==1 and
            batch7["manifest"]==r7["original_manifest"] and batch7["selection"]==r7["original_selection"] and
            [r["index"] for r in batch7["results"]]==[0,2,3,4,6,7] and
            [r["status"] for r in batch7["results"]]==["REJECTED","PASS","PASS","REJECTED","PASS","PASS"] and
            [r["index"] for r in batch7["uninvoked"]]==[1,5] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch7["uninvoked"]) and
            batch7["source_compiler_invocations"]==batch7["new_guard_source_compiler_invocations"]==6 and
            batch7["dependency_cache_compiler_invocations"]==batch7["restored_provider_compiler_invocations"]==0 and
            batch7["prior_fresh_objects_copied"]==19 and
            batch7["imported_type_audit_compiler_invocations"]==4,
            "Exact actual Guard7 four source/type passes, two failures and two no-entry subjects")
    r8=json.loads(get_blob(m["guard8_restoration"]))
    prior8=json.loads(get_blob(r8["original_manifest"]))
    batch8=json.loads(get_blob(r8["batch"]))
    q8=json.loads(get_blob(m["guard8_quarantine"]))
    require(prior8["runtime"]==m["runtime"] and prior8["limits"]==m["limits"] and
            all(prior8[k]==m[k] for k in ("restoration","guard2_restoration","guard3_restoration",
                "guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration")) and
            q8["original_manifest"]==r8["original_manifest"] and q8["batch"]==r8["batch"] and
            q8["original_selection"]==r8["original_selection"] and
            batch8["run_id"]==52959955222 and
            batch8["head"]=="469383b0f992b610a0f76d7190b5e61dc4e46d6b" and batch8["attempt"]==1 and
            batch8["manifest"]==r8["original_manifest"] and batch8["selection"]==r8["original_selection"] and
            [r["index"] for r in batch8["results"]]==list(range(6)) and
            [r["status"] for r in batch8["results"]]==["PASS"]*4+["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch8["uninvoked"]]==[6] and
            batch8["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch8["uninvoked"][0]["compiler_invocations"]==0 and
            batch8["source_compiler_invocations"]==batch8["new_guard_source_compiler_invocations"]==6 and
            batch8["dependency_cache_compiler_invocations"]==batch8["restored_provider_compiler_invocations"]==0 and
            batch8["prior_fresh_objects_copied"]==23 and
            batch8["imported_type_audit_compiler_invocations"]==5,
            "Exact original Guard8 four qualified passes, one quarantine, one failure and one no-entry")
    r9=json.loads(get_blob(m["guard9_restoration"]))
    prior9=json.loads(get_blob(r9["original_manifest"]));batch9=json.loads(get_blob(r9["batch"]))
    require(prior9["runtime"]==m["runtime"] and prior9["limits"]==m["limits"] and
            all(prior9[k]==m[k]==v for k,v in r9["prior_restorations"].items()) and
            prior9["quarantined_public_type_audit"]==m["historical_guard9_quarantined_public_type_audit"] and
            batch9["run_id"]==52964289516 and batch9["head"]=="bff5c1d84ff418e104af099a7d8c7ed05429f2c8" and
            batch9["attempt"]==1 and batch9["manifest"]==r9["original_manifest"] and
            batch9["selection"]==r9["original_selection"] and
            [r["index"] for r in batch9["results"]]==[0,1,2,3] and
            [r["status"] for r in batch9["results"]]==["PASS","PASS","PASS","REJECTED"] and
            [r["index"] for r in batch9["uninvoked"]]==[4] and
            batch9["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            batch9["uninvoked"][0]["compiler_invocations"]==0 and
            batch9["source_compiler_invocations"]==batch9["new_guard_source_compiler_invocations"]==4 and
            batch9["imported_type_audit_compiler_invocations"]==4 and
            batch9["quarantined_imported_type_audit_compiler_invocations"]==1 and
            batch9["quarantined_original_proof_recompilations"]==0 and
            batch9["restored_provider_compiler_invocations"]==0 and
            batch9["quarantined_object_qualification"]["status"]=="PASS" and
            batch9["quarantined_object_qualification"]["ready"] is True,
            "Exact actual Guard9 admissions and consumed/uninvoked outcomes")
    r10=json.loads(get_blob(m["guard10_restoration"]))
    prior10=json.loads(get_blob(r10["original_manifest"]));batch10=json.loads(get_blob(r10["batch"]))
    require(prior10["runtime"]==m["runtime"] and prior10["limits"]==m["limits"] and
            all(prior10[k]==m[k]==v for k,v in r10["prior_restorations"].items()) and
            batch10["run_id"]==52968982137 and batch10["head"]=="7f16d41ada8a8251642552b82b7c5ffc237752c1" and
            batch10["attempt"]==1 and batch10["manifest"]==r10["original_manifest"] and
            batch10["selection"]==r10["original_selection"] and
            [r["index"] for r in batch10["results"]]==[0,1,2,3] and
            [r["status"] for r in batch10["results"]]==["PASS","PASS","REJECTED","PASS"] and
            batch10["uninvoked"]==[] and
            batch10["source_compiler_invocations"]==batch10["new_guard_source_compiler_invocations"]==4 and
            batch10["dependency_cache_compiler_invocations"]==batch10["restored_provider_compiler_invocations"]==0 and
            batch10["prior_fresh_objects_copied"]==31 and
            batch10["imported_type_audit_compiler_invocations"]==3 and
            m["historical_guard10_computational_probe"]==prior10["computational_probe"]==
                r10["historical_computational_probe"],
            "Exact Guard10 three qualified passes, one failure and historical computation")
    r11=json.loads(get_blob(m["guard11_restoration"]))
    prior11=json.loads(get_blob(r11["original_manifest"]));batch11=json.loads(get_blob(r11["batch"]))
    require(prior11["runtime"]==m["runtime"] and prior11["limits"]==m["limits"] and
            all(prior11[k]==m[k]==v for k,v in r11["prior_restorations"].items()) and
            batch11["run_id"]==52973407259 and batch11["head"]=="22b2a71228b5c784eba61789a78d9b4929de6de7" and
            batch11["attempt"]==1 and batch11["manifest"]==r11["original_manifest"] and
            batch11["selection"]==r11["original_selection"] and
            [r["index"] for r in batch11["results"]]==[0,1,2] and
            [r["status"] for r in batch11["results"]]==["PASS","PASS","PASS"] and
            batch11["uninvoked"]==[] and
            batch11["source_compiler_invocations"]==batch11["new_guard_source_compiler_invocations"]==3 and
            batch11["dependency_cache_compiler_invocations"]==batch11["restored_provider_compiler_invocations"]==0 and
            batch11["prior_fresh_objects_copied"]==34 and
            batch11["imported_type_audit_compiler_invocations"]==3 and
            batch11["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard11 three source and complete imported-type passes")
    r12=json.loads(get_blob(m["guard12_restoration"]))
    prior12=json.loads(get_blob(r12["original_manifest"]));batch12=json.loads(get_blob(r12["batch"]))
    require(prior12["runtime"]==m["runtime"] and prior12["limits"]==m["limits"] and
            all(prior12[k]==m[k]==v for k,v in r12["prior_restorations"].items()) and
            batch12["run_id"]==52977167127 and batch12["head"]=="3d82f5974a0e60b930378ba087905debaaff0829" and
            batch12["attempt"]==1 and batch12["manifest"]==r12["original_manifest"] and
            batch12["selection"]==r12["original_selection"] and
            [r["index"] for r in batch12["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in batch12["results"]]==["PASS"]*6 and
            batch12["uninvoked"]==[] and
            batch12["source_compiler_invocations"]==batch12["new_guard_source_compiler_invocations"]==6 and
            batch12["dependency_cache_compiler_invocations"]==batch12["restored_provider_compiler_invocations"]==0 and
            batch12["prior_fresh_objects_copied"]==37 and
            batch12["imported_type_audit_compiler_invocations"]==6 and
            batch12["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard12 six source and complete imported-type passes")
    r13=json.loads(get_blob(m["guard13_restoration"]))
    prior13=json.loads(get_blob(r13["original_manifest"]));batch13=json.loads(get_blob(r13["batch"]))
    require(prior13["runtime"]==m["runtime"] and prior13["limits"]==m["limits"] and
            all(prior13[k]==m[k]==v for k,v in r13["prior_restorations"].items()) and
            batch13["run_id"]==52983174426 and batch13["head"]=="f2da6fbf5aeee2bc501b1a6f9be1b5a6bbef0ede" and
            batch13["attempt"]==1 and batch13["manifest"]==r13["original_manifest"] and
            batch13["selection"]==r13["original_selection"] and
            [r["index"] for r in batch13["results"]]==[0,3,4] and
            [r["status"] for r in batch13["results"]]==["REJECTED","PASS","PASS"] and
            [r["index"] for r in batch13["uninvoked"]]==[1,2] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch13["uninvoked"]) and
            batch13["source_compiler_invocations"]==batch13["new_guard_source_compiler_invocations"]==3 and
            batch13["dependency_cache_compiler_invocations"]==batch13["restored_provider_compiler_invocations"]==0 and
            batch13["prior_fresh_objects_copied"]==43 and
            batch13["imported_type_audit_compiler_invocations"]==2 and
            batch13["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard13 two qualified passes, one rejection and two no-entry sources")
    r14=json.loads(get_blob(m["guard14_restoration"]))
    prior14=json.loads(get_blob(r14["original_manifest"]));batch14=json.loads(get_blob(r14["batch"]))
    q14=json.loads(get_blob(m["guard14_quarantine"]))
    require(prior14["runtime"]==m["runtime"] and prior14["limits"]==m["limits"] and
            all(prior14[k]==m[k]==v for k,v in r14["prior_restorations"].items()) and
            batch14["run_id"]==52989664476 and batch14["head"]=="036ded3ca8fa54f2d9a86531f2096f8174026b45" and
            batch14["attempt"]==1 and batch14["manifest"]==r14["original_manifest"] and
            batch14["selection"]==r14["original_selection"] and
            [r["index"] for r in batch14["results"]]==list(range(9)) and
            [r["status"] for r in batch14["results"]]==["PASS"]*5+["IMPORT_TYPE_AUDIT_REJECTED"]+["PASS"]*3 and
            all(r["original"]["status"]=="PASS" for r in batch14["results"]) and
            batch14["uninvoked"]==[] and
            batch14["source_compiler_invocations"]==batch14["new_guard_source_compiler_invocations"]==9 and
            batch14["dependency_cache_compiler_invocations"]==batch14["restored_provider_compiler_invocations"]==0 and
            batch14["prior_fresh_objects_copied"]==45 and
            batch14["imported_type_audit_compiler_invocations"]==9 and
            batch14["prior_passed_type_audit_reexecutions"]==0,
            "Exact Guard14 eight complete passes and one source-pass type-held original")
    require(q14["original_manifest"]==r14["original_manifest"] and q14["batch"]==r14["batch"] and
            q14["cache"]==r14["cache"] and q14["inventory"]==r14["inventory"] and
            q14["root_acceptance"]==r14["root_acceptance"] and
            q14["root_custody_review"]==r14["root_custody_review"] and
            q14["original_held_record"]==r14["original_held"][0] and
            q14["original_subject"]==prior14["build_order"][5] and
            q14["source"]==prior14["build_order"][5]["source"] and
            q14["currently_usable"] is False and q14["proof_source_reentry_allowed"] is False and
            q14["original_qualification_overwritten"] is False and
            q14["new_driver"]==m["quarantined_public_type_audit"] and
            a["prior_imported_type_audit_reexecutions"]==0 and
            a["quarantined_original_objects_copied"]==0 and
            a["quarantined_proof_source_recompilations"]==0 and
            a["quarantined_imported_type_audit_invocations_max"]==0,
            "Historical held-object inputs retained; no current type audit is authorized")
    r15=json.loads(get_blob(m["guard15_restoration"]))
    prior15=json.loads(get_blob(r15["original_manifest"]));batch15=json.loads(get_blob(r15["batch"]))
    require(prior15["runtime"]==m["runtime"] and prior15["limits"]==m["limits"] and
            all(prior15[k]==m[k]==v for k,v in r15["prior_restorations"].items()) and
            r15["original_quarantine_descriptor"]==m["guard14_quarantine"] and
            r15["historical_driver_descriptor"]==m["quarantined_public_type_audit"] and
            batch15["run_id"]==52995894788 and batch15["head"]=="1d433e8898c34d63b16b6da34c4d6f7bd5d68a92" and
            batch15["attempt"]==1 and batch15["manifest"]==r15["original_manifest"] and
            batch15["selection"]==r15["original_selection"] and
            [r["index"] for r in batch15["results"]]==[0,2] and
            all(r["status"]=="REJECTED" for r in batch15["results"]) and
            [r["index"] for r in batch15["uninvoked"]]==[1,3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch15["uninvoked"]) and
            batch15["source_compiler_invocations"]==batch15["new_guard_source_compiler_invocations"]==2 and
            batch15["dependency_cache_compiler_invocations"]==batch15["restored_provider_compiler_invocations"]==0 and
            batch15["prior_fresh_objects_copied"]==53 and batch15["prior_passed_type_audit_reexecutions"]==0 and
            batch15["imported_type_audit_compiler_invocations"]==batch15["quarantined_imported_type_audit_compiler_invocations"]==1,
            "Exact Guard15 two rejected sources, two no-entry sources and one successful audit-only entry")
    qualified15=json.loads(get_blob(m["historical_guard15_same_object_qualification"]))
    require(m["historical_guard15_same_object_qualification"]==r15["qualification"]["pin"] and
            qualified15==batch15["quarantined_object_qualification"]==r15["accepted"]["current_qualification"]["whole"] and
            qualified15["status"]=="PASS" and qualified15["ready"] is True and
            qualified15["object"]==q14["object"] and qualified15["source"]==q14["source"] and
            qualified15["original_proof_recompilations"]==0 and
            qualified15["corrected_imported_type_audit"]["status"]=="PASS" and
            m["source_reviews"]["guard15_custody"]==r15["root_custody_review"] and
            m["source_reviews"]["guard15_accepted_return"]==r15["root_acceptance"],
            "Actual Guard15 passed audit qualifies the same Guard14 proof object")
    r16=json.loads(get_blob(m["guard16_restoration"]))
    prior16=json.loads(get_blob(r16["original_manifest"]));batch16=json.loads(get_blob(r16["batch"]))
    require(prior16["runtime"]==m["runtime"] and prior16["limits"]==m["limits"] and
            all(prior16[k]==m[k]==value for k,value in r16["prior_restorations"].items()) and
            m["historical_guard16_manifest"]==r16["original_manifest"] and
            m["historical_guard16_parent_selection_overlay"]==prior16["current_parent_selection_overlay"] and
            a["historical_guard16_authority"]==r16["original_authority"] and
            batch16["run_id"]==53001143093 and batch16["head"]=="778911abb987b9c3b064533dc154cd1f4640f802" and
            batch16["attempt"]==1 and batch16["manifest"]==r16["original_manifest"] and
            batch16["selection"]==r16["original_selection"] and
            [row["index"] for row in batch16["results"]]==list(range(7)) and
            [row["status"] for row in batch16["results"]]==["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"] and
            batch16["uninvoked"]==[] and
            batch16["source_compiler_invocations"]==batch16["new_guard_source_compiler_invocations"]==7 and
            batch16["dependency_cache_compiler_invocations"]==batch16["restored_provider_compiler_invocations"]==0 and
            batch16["prior_fresh_objects_copied"]==54 and batch16["prior_passed_type_audit_reexecutions"]==0 and
            batch16["imported_type_audit_compiler_invocations"]==5 and
            all(row["status"]=="PASS" for row in batch16["imported_type_audit_results"]) and
            m["source_reviews"]["guard16_custody"]==r16["root_custody_review"] and
            m["source_reviews"]["guard16_accepted_five"]==r16["root_acceptance"],
            "Exact Guard16 five qualified passes and two consumed source failures")
    r17=json.loads(get_blob(m["guard17_restoration"]))
    prior17=json.loads(get_blob(r17["original_manifest"]));batch17=json.loads(get_blob(r17["batch"]))
    require(prior17["runtime"]==m["runtime"] and prior17["limits"]==m["limits"] and
            all(prior17[k]==m[k]==value for k,value in r17["prior_restorations"].items()) and
            m["historical_guard17_manifest"]==r17["original_manifest"] and
            m["historical_guard17_parent_selection_overlay"]==prior17["current_parent_selection_overlay"] and
            a["historical_guard17_authority"]==r17["original_authority"] and
            batch17["run_id"]==53006821258 and batch17["head"]=="0da61a994bdb8a99d6bad212e0fc06e63223b992" and
            batch17["attempt"]==1 and batch17["manifest"]==r17["original_manifest"] and
            batch17["selection"]==r17["original_selection"] and
            [row["index"] for row in batch17["results"]]==list(range(4)) and
            [row["status"] for row in batch17["results"]]==["PASS","PASS","REJECTED","PASS"] and
            batch17["uninvoked"]==[] and
            batch17["source_compiler_invocations"]==batch17["new_guard_source_compiler_invocations"]==4 and
            batch17["dependency_cache_compiler_invocations"]==batch17["restored_provider_compiler_invocations"]==0 and
            batch17["prior_fresh_objects_copied"]==59 and batch17["prior_passed_type_audit_reexecutions"]==0 and
            batch17["imported_type_audit_compiler_invocations"]==3 and
            all(row["status"]=="PASS" for row in batch17["imported_type_audit_results"]) and
            m["source_reviews"]["guard17_custody"]==r17["root_custody_review"] and
            m["source_reviews"]["guard17_accepted_three"]==r17["root_acceptance"],
            "Exact Guard17 three qualified passes and one consumed source failure")
    external=m["root361_copy"]
    copy_descriptor=json.loads(get_blob(external["descriptor"]))
    copy_plan=json.loads(get_blob(external["plan"]))
    copy_peer=json.loads(get_blob(external["independent_peer"]))
    require(copy_peer["status"]==external["peer_status"] and
            copy_peer["subject"]["helper"]==external["helper"] and
            copy_peer["subject"]["descriptor"]==external["descriptor"] and
            copy_peer["subject"]["interface"]==external["interface"] and
            copy_peer["subject"]["full_api"]==external["author_api"] and
            copy_descriptor["plan"]==external["plan"] and
            copy_descriptor["counts"]==external["counts"] and
            copy_descriptor["transport"]==external["transport"] and
            external["namespace_isolated"] is True and
            external["entry_function"]=="restore_root361_cofinal_copy" and
            all(external[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "checker_invocations","imported_type_audit_invocations","new_full_public_type_credit")) and
            external["counts"]["copy_modules"]==21 and
            external["counts"]["copied_object_bytes"]==8934672 and
            external["counts"]["full_public_type_audits_granted"]==0,
            "Closed isolated exact Root361 copy component with unchanged original scopes")
    get_blob(external["helper"]);get_blob(external["interface"])
    get_blob(external["scope_qualification"]);get_blob(external["original_scope_join"])
    external_by_module={row["module"]:row for row in copy_plan["providers"]}
    copy_rows=[external_by_module[name] for name in copy_descriptor["copy_modules"]]
    require(len(external_by_module)==22 and len(copy_rows)==21 and
            sum(row["object"]["bytes"] for row in copy_rows)==8934672,
            "Exact21 original additional providers; one Foundation reuse")
    entered={r["source"]["git_blob"] for r in batch1["results"]+batch["results"]+
             batch3["results"]+batch4["results"]+batch5["results"]+batch6["results"]+batch7["results"]+batch8["results"]+batch9["results"]+batch10["results"]+batch11["results"]+batch12["results"]+batch13["results"]+batch14["results"]+batch15["results"]+batch16["results"]+batch17["results"]}
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==5 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and a["dependency_cache_source_ids"]==[],
            "Exact five fresh current source identities")
    require(not set(ids).intersection(entered) and not set(ids).intersection(consumed) and
            not set(ids).intersection(x["source"]["git_blob"] for x in r6["rows"]+r7["rows"]+r8["rows"]+r9["rows"]+r10["rows"]+r11["rows"]+r12["rows"]+r13["rows"]+r14["rows"]+[r15["accepted"]]+r16["rows"]+r17["rows"]+copy_rows),
            "No accepted or consumed source reentry")
    require(m["counts"]=={"restored_fresh_objects":62,"restored_object_bytes":46252208,"restored_original_ordered_axioms":565,"prior_core_public_types":19,"prior_guard3_public_types":39,"prior_guard4_public_types":65,"prior_guard6_public_types":33,"prior_guard7_public_types":39,"prior_guard8_public_types":43,"prior_guard9_public_types":37,"prior_guard10_public_types":18,"prior_imported_public_types":557,"quarantined_original_objects":0,"quarantined_object_bytes":0,"quarantined_imported_type_audits_max":0,"quarantined_public_types":0,"quarantined_ordered_audits":0,"quarantined_proof_source_recompilations":0,"dependency_cache_sources":0,"new_guard_sources":5,"source_processes_max":5,"dependency_ordered_axioms":0,"new_guard_ordered_axioms":47,"total_source_ordered_axioms":47,"source_bytes":53684,"imported_type_audits_max":5,"core_public_types":0,"new_public_types":65,"bounded_computational_sources":0,"bounded_computational_eval_commands":0,"prior_guard11_public_types":30,"prior_guard12_public_types":36,"prior_guard13_public_types":35,"prior_guard14_public_types":63,"prior_guard15_public_types":10,"prior_guard16_public_types":53,"prior_guard17_public_types":37,"root361_qualified_objects":21,"root361_object_bytes":8934672,"root361_new_full_public_type_credit":0,"total_restored_qualified_objects":83,"total_restored_object_bytes":55186880},
            "Exact current source, copied-object and imported-type counts")
    require(sum(t["source"]["bytes"] for t in targets)==53684 and
            sum(len(t["audits"]) for t in targets)==47,"Exact source and ordered audit totals")
    bundle=json.loads(get_blob(m["source_bundle"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD18_COMPLETE_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==5 and bundle["source_byte_total"]==53684,"Whole five-source carrier")
    provider_rows=restoration["rows"]+r2["rows"]+r3["rows"]+r4["rows"]+r6["rows"]+r7["rows"]+r8["rows"]+r9["rows"]+r10["rows"]+r11["rows"]+r12["rows"]+r13["rows"]+r14["rows"]+[r15["accepted"]]+r16["rows"]+r17["rows"]+copy_rows
    seen={r["module"] for r in provider_rows}
    require(len(seen)==len(provider_rows)==83 and
            [r["module"] for r in restoration["rows"]]==[r["module"] for r in prior1["build_order"][:7]] and
            [r["module"] for r in r2["rows"]]==[r["module"] for r in prior["build_order"][:2]] and
            [r["module"] for r in r3["rows"]]==[prior3["build_order"][i]["module"] for i in (0,1,4)] and
            [r["module"] for r in r4["rows"]]==[prior4["build_order"][i]["module"] for i in (0,1,2,4,6)] and
            [r["module"] for r in r6["rows"]]==["P196.OriginalForwardImage.FiniteNFA",
                                             "P196.OriginalArithmeticGuard.CollaredNine"] and
            [r["module"] for r in r7["rows"]]==[prior7["build_order"][i]["module"] for i in (2,3,6,7)] and
            [r["module"] for r in r8["rows"]]==[prior8["build_order"][i]["module"] for i in (0,1,2,3)] and
            [r["module"] for r in r9["rows"]]==[prior9["build_order"][i]["module"] for i in (0,1,2)]+[q8["module"]] and
            [r["module"] for r in r10["rows"]]==[prior10["build_order"][i]["module"] for i in (0,1,3)] and
            [r["module"] for r in r11["rows"]]==[prior11["build_order"][i]["module"] for i in (0,1,2)] and
            [r["module"] for r in r12["rows"]]==[prior12["build_order"][i]["module"] for i in (0,1,2,3,4,5)] and
            [r["module"] for r in r13["rows"]]==[prior13["build_order"][i]["module"] for i in (3,4)] and
            [r["module"] for r in r14["rows"]]==[prior14["build_order"][i]["module"] for i in (0,1,2,3,4,6,7,8)] and
            [r["module"] for r in r16["rows"]]==[prior16["build_order"][i]["module"] for i in (0,2,3,4,5)] and
            [r["module"] for r in r17["rows"]]==[prior17["build_order"][i]["module"] for i in (0,1,3)],
            "Exact62 native and21 additional original qualified providers")
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    require(graph["counts"]=={"providers":83,"native_providers":62,"root361_providers":21,"quarantined":0,"selected":5,"modules":88,"selected_import_edges":8,"missing":0,"cycles":0} and
            [(r["module"],r["source"],r["object"]) for r in graph["providers"]]==
            [(r["module"],r["source"],r["object"]) for r in provider_rows] and
            graph["selected"]==[{"index":t["index"],"module":t["module"],"source":t["source"],"imports":t["imports"],
                "role":t["role"],"partition":t["partition"],"evidence_kind":t["evidence_kind"]} for t in targets] and
            graph["quarantined"]==[],
            "Current83 qualified providers and five-source dependency bindings")
    overlay=json.loads(get_blob(m["current_parent_selection_overlay"]))
    acceptance17=json.loads(get_blob(r17["root_acceptance"]))
    require(overlay["status"]=="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE" and
            overlay["original_guard17_manifest"]==r17["original_manifest"] and
            overlay["original_guard17_batch"]==r17["batch"] and overlay["original_guard17_cache"]==r17["cache"] and
            overlay["root_custody_review"]==r17["root_custody_review"] and
            overlay["root_accepted_three"]==r17["root_acceptance"] and
            overlay["physical_evidence_commit"]==r17["physical_evidence_commit"] and
            overlay["selected_subjects"]==[{"module":t["module"],"source":t["source"],
                "author_api":t["author_api"]} for t in targets] and
            overlay["current_qualified_parents"]==graph["providers"][59:62] and
            overlay["root361_copy"]==graph["root361_copy"]==external and
            overlay["original_failed"]==acceptance17["failed"] and
            overlay["original_uninvoked"]==batch17["uninvoked"] and
            overlay["historical_same_object_qualification"]==m["historical_guard15_same_object_qualification"] and
            overlay["current_selected_dependencies"]==[e for e in graph["selected_import_edges"]
                if e["kind"]=="EARLIER_SELECTED_NEW_SOURCE"] and
            overlay["source_changes"]==overlay["source_execution"]==overlay["provider_replay"]==0,
            "Exact current source selection and original outcomes without rewriting historical APIs")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==i and t["role"]=="new_guard_source" and
                t["relative_source"]==t["module"].replace(".","/")+".lean","Exact current subject binding")
        require(imports_of(source)==t["imports"] and
                all(name in seen or name in OFFICIAL_SDK_MODULES for name in t["imports"]),
                "Exact topologically closed subject imports")
        require([x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"],
                "Exact selected options and ordered source commands")
        row=bundle["rows"][i]
        require(row["module"]==t["module"] and row["source"]==t["source"] and row["role"]==t["role"] and
                row["full_source"].encode("utf-8")==source,"Whole selected source bytes")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No new-source proof bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        api_source=api
        for key in binding["api_source_path"]: api_source=api_source[key]
        peer_source=peer
        for key in binding["peer_source_path"]: peer_source=peer_source[key]
        require(api_source==peer_source==t["source"] and peer["status"]==binding["peer_status"] and
                m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
                    "author_api":t["author_api"],"independent_peer":t["independent_peer"],
                    "source_authority_binding":binding},"Exact closed current source and peer binding")
        if "driver_authority" in t:
            db=t["driver_authority"];dp=json.loads(get_blob(db["independent_peer"]));driver_pin=dp
            for key in db["peer_driver_path"]: driver_pin=driver_pin[key]
            require(driver_pin==t["public_type_audit"]["source"] and dp["status"]==db["peer_status"],
                    "Exact independently reviewed corrected or added imported driver")
            if "overlay" in db:
                overlay=json.loads(get_blob(db["overlay"]))
                require(overlay["subject"]==t["source"] and overlay["base_complete_api"]==t["author_api"] and
                        overlay["driver"]["source"]==driver_pin,"Exact unchanged Transfer driver overlay")
        require(t["status"]=="FRESH_NEW_SOURCE_UNCOMPILED" and
                t["partition"]=="new_original_target_source","Exact reviewed new source-only subject")
        require(t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Only the five fixed current proof sources are selected")
        seen.add(t["module"])
    types=json.loads(get_blob(m["public_types"]))
    require(types["schema"]=="P196_ORIGINAL_GUARD18_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["core"]["rows"])==19 and
            [len(x["rows"]) for x in types["prior_guard3_passed_modules"]]==[15,18,6] and
            [len(x["rows"]) for x in types["prior_guard4_passed_modules"]]==[18,9,10,16,12] and
            [len(x["rows"]) for x in types["prior_guard6_passed_modules"]]==[27,6] and
            [len(x["rows"]) for x in types["prior_guard7_passed_modules"]]==[28,3,6,2] and
            [len(x["rows"]) for x in types["prior_guard8_passed_modules"]]==[24,2,6,11] and
            [len(x["rows"]) for x in types["prior_guard9_passed_modules"]]==[14,5,10,8] and
            [len(x["rows"]) for x in types["prior_guard10_passed_modules"]]==[11,3,4] and
            [len(x["rows"]) for x in types["prior_guard11_passed_modules"]]==[11,12,7] and
            [len(x["rows"]) for x in types["prior_guard12_passed_modules"]]==[14,9,4,3,2,4] and
            [len(x["rows"]) for x in types["prior_guard13_passed_modules"]]==[16,19] and
            [len(x["rows"]) for x in types["prior_guard14_passed_modules"]]==[4,8,5,6,6,19,3,12] and
            [len(x["rows"]) for x in types["prior_guard15_passed_modules"]]==[10] and
            [len(x["rows"]) for x in types["prior_guard16_passed_modules"]]==[6,17,6,16,8] and
            [len(x["rows"]) for x in types["prior_guard17_passed_modules"]]==[11,7,19] and
            [len(x["rows"]) for x in types["new_modules"]]==[24,11,7,20,3] and
            types["counts"]["external_root361_full_public_type_credit"]==0 and
            types["prior_guard15_passed_modules"][0]["module"]==q14["module"] and
            types["prior_guard15_passed_modules"][0]["source"]==q14["source"] and
            types["historical_guard15_quarantine_type_contract"]["driver"]==m["quarantined_public_type_audit"]==q14["new_driver"],
            "557 prior passed types and65 fresh public types; Root361 scopes preserved with zero new full-type credit")
    drivers=m["new_source_public_type_audits"]
    require(len(drivers)==5 and drivers==types["drivers"] and
            m["prior_core_public_type_audit"]==r2["prior_core_type_audit"] and
            m["prior_guard3_public_type_audits"]==r3["prior_public_type_audits"] and
            m["prior_guard4_public_type_audits"]==r4["prior_public_type_audits"] and
            [x["receipt"] for x in m["prior_guard6_public_type_audits"]]==batch6["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard7_public_type_audits"]]==batch7["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard8_public_type_audits"]]==batch8["imported_type_audit_results"][:4] and
            [x["receipt"] for x in m["prior_guard9_public_type_audits"]]==batch9["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard10_public_type_audits"]]==batch10["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard11_public_type_audits"]]==batch11["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard12_public_type_audits"]]==batch12["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard13_public_type_audits"]]==batch13["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard14_public_type_audits"]]==
                [batch14["imported_type_audit_results"][i] for i in (0,1,2,3,4,6,7,8)] and
            [x["receipt"] for x in m["prior_guard15_public_type_audits"]]==batch15["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard16_public_type_audits"]]==batch16["imported_type_audit_results"] and
            [x["receipt"] for x in m["prior_guard17_public_type_audits"]]==batch17["imported_type_audit_results"] and
            m["public_type_audits_by_module"]==dict(zip([t["module"] for t in targets],drivers)),
            "Five current drivers and all prior passed type evidence")
    for i,d in enumerate(drivers):
        require(types["new_modules"][i]["module"]==targets[i]["module"] and
                types["new_modules"][i]["source"]==targets[i]["source"] and
                d==targets[i]["public_type_audit"] and d["audits"]==targets[i]["audits"] and
                d["public_type_count"]==len(types["new_modules"][i]["rows"]),
                "Exact current public-type source binding")
        text=get_blob(d["source"]).decode("utf-8")
        require([x for x in text.splitlines() if x.startswith("#print axioms ")]==
                d["literal_ordered_audits"] and
                all(cmd=="#print axioms "+name or
                    cmd=="#print axioms "+name.removeprefix(targets[i]["module"]+".")
                    for cmd,name in zip(d["literal_ordered_audits"],d["audits"])) and
                len(d["literal_ordered_audits"])==len(d["audits"]) and
                len(re.findall(r"^example\b",text,re.M))==d["public_type_count"],
                "Exact complete public-type examples and ordered imported audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No imported-type proof bypass")
    qd=m["quarantined_public_type_audit"];qb=m["source_reviews"]["historical_guard15_quarantined_audit"]
    qapi=json.loads(get_blob(qb["author_api"]));qpeer=json.loads(get_blob(qb["independent_peer"]))
    require(qb["module"]==q14["module"] and qb["original_source"]==q14["source"] and
            qb["original_object"]==q14["object"] and qb["original_held_custody"]==q14["root_held_custody"] and
            qb["author_api"]==q14["repair_api"] and qb["current_driver"]==qd["source"] and
            qpeer["status"]==qb["peer_status"]=="CLOSED_UNCHANGED_DRIVER_ONLY" and
            qpeer["author_api"]==qb["author_api"] and
            qpeer["source"]=={k:q14["source"][k] for k in ("git_blob","bytes","sha256")} and
            qpeer["current_driver"]=={k:qd["source"][k] for k in ("git_blob","bytes","sha256")} and
            qpeer["original_object"]==q14["object"] and
            qpeer["current_guard14_adoption"]==r14["root_acceptance"] and
            qpeer["current_guard14_cache"]==r14["cache"] and
            qapi["subjects"][0]["source"]==q14["source"] and
            qapi["public_type_drivers"][0]["source"]==qd["source"],
            "Exact independently reviewed held-object audit-only successor")
    protocol=qapi["audit_only_protocol"]
    require(protocol["restore_exact_original_object"]==q14["object"] and
            protocol["proof_source"]=={k:q14["source"][k] for k in ("git_blob","bytes","sha256")} and
            protocol["fresh_driver"]==qd["source"] and
            protocol["required_public_types"]==qd["public_type_count"]==10 and
            protocol["required_ordered_audits"]==qd["audits"]==prior14["build_order"][5]["audits"] and
            len(qd["audits"])==8 and protocol["admit_only_after_fresh_type_audit_pass"] is True and
            protocol["currently_usable"] is False and protocol["original_proof_recompilations"]==0 and
            protocol["accepted_provider_recompilations"]==0 and protocol["limits"]==m["limits"] and
            protocol["separate_official_object_checker"] is False and
            qd["source"]!=q14["old_driver"] and
            types["historical_guard14_held_type_contract"]["held_custody"]==q14["root_held_custody"],
            "Held proof is never selected and its original failed type result remains historical")
    qtext=get_blob(qd["source"]).decode("utf-8")
    require(qtext==qapi["public_type_drivers"][0]["source_text"] and
            len(re.findall(r"^example\b",qtext,re.M))==10 and
            [x for x in qtext.splitlines() if x.startswith("#print axioms ")]==qd["literal_ordered_audits"]==
                ["#print axioms "+name for name in qd["audits"]] and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",qtext,re.M),
            "Complete corrected ten-type driver and eight exact ordered audits")
    qtypes=qapi["public_type_drivers"][0]["type_renderings"]
    require(len(qtypes)==10 and
            all(row["name"]==decl["qualified_name"] and
                row["full_type"]==decl["source_full_type"] and
                row["driver_full_type"]==decl["driver_full_type"] and
                row["complete_type_header"]==decl["source_header"] and row["example"] in qtext
                for row,decl in zip(types["prior_guard15_passed_modules"][0]["rows"],qtypes)),
            "Every complete held-source public type is retained in the corrected audit")
    require(m["historical_guard10_computational_probe"]==r10["historical_computational_probe"] and
            m["counts"]["bounded_computational_sources"]==0 and
            m["counts"]["bounded_computational_eval_commands"]==0,
            "Prior probe retained only as original copied computational evidence")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EIGHTY_THREE_QUALIFIED_PROVIDERS_FIVE_FRESH_SOURCES",
        "selection":m["selection"],"restoration":m["restoration"],"guard2_restoration":m["guard2_restoration"],
        "guard3_restoration":m["guard3_restoration"],"guard4_restoration":m["guard4_restoration"],
        "guard6_restoration":m["guard6_restoration"],"guard7_restoration":m["guard7_restoration"],
        "guard8_restoration":m["guard8_restoration"],"guard9_restoration":m["guard9_restoration"],
        "guard10_restoration":m["guard10_restoration"],"guard11_restoration":m["guard11_restoration"],
        "guard12_restoration":m["guard12_restoration"],"guard13_restoration":m["guard13_restoration"],
        "guard14_restoration":m["guard14_restoration"],"guard14_quarantine":m["guard14_quarantine"],
        "historical_guard15_quarantined_public_type_audit":m["quarantined_public_type_audit"],
        "guard15_restoration":m["guard15_restoration"],"guard16_restoration":m["guard16_restoration"],"guard17_restoration":m["guard17_restoration"],
        "root361_copy":m["root361_copy"],
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "current_parent_selection_overlay":m["current_parent_selection_overlay"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_batches":[restoration["batch"],r2["batch"],r3["batch"],r4["batch"],quarantine["batch"],r6["batch"],r7["batch"],r8["batch"],r9["batch"],r10["batch"],r11["batch"],r12["batch"],r13["batch"],r14["batch"],r15["batch"],r16["batch"],r17["batch"]],
        "prior_fresh_objects_to_copy":62,"root361_objects_to_copy":21,"combined_objects_to_copy":83,"restored_provider_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,"historical_registry_or_ledger_writes":0,
        "quarantined_original_objects_to_copy":0,"quarantined_proof_recompilations":0,
        "quarantined_imported_type_audit_invocations_max":0,
        "historical_guard10_computational_probe":m["historical_guard10_computational_probe"],"private_library_transfer_used":False})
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

def restore_original_guard2_passes(m,imports,prior_ready):
    restoration_raw=get_blob(m["guard2_restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD3_EXACT_GUARD2_PASS_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]=="P196_ROOT_GUARD2_ORIGINAL_CLOUD_INVENTORY_V1" and
            inventory["original_run"]==52936714817 and inventory["original_job"]==163892575043 and
            inventory["original_head"]=="c0bf360d6f944af9b646794a78ab0c9a099430eb" and
            inventory["counts"]["files"]==len(inventory["files"])==107 and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True,
            "Full authenticated original Guard2 cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(members)==107,"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18317058081 and art["bytes"]==350648 and
            art["sha256"]=="f66eeebb54e993aff59f57a995261381854151b06bccd8a0abb40810eecb45cd" and
            run=={"run_id":52936714817,"job_id":163892575043,
                  "head":"c0bf360d6f944af9b646794a78ab0c9a099430eb","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard2-pass-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_GUARD2_ARTIFACT_METADATA.json",meta)
    ready=dict(prior_ready);restored=[]
    require(len(ready)==7,"Exact first seven objects already restored")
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
                b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
                [x["status"] for x in b["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
                [x["index"] for x in b["results"]]==[0,1,2,3] and
                [x["index"] for x in b["uninvoked"]]==[4,5,6,7] and
                all(x["status"]=="EXPLICIT_UNINVOKED" and x["compiler_invocations"]==0 for x in b["uninvoked"]) and
                len(cache["rows"])==len(r["rows"])==2 and cache["dependency_compiler_invocations"]==2 and
                b["restored_provider_compiler_invocations"]==0 and b["prior_fresh_objects_copied"]==7 and
                b["dependency_cache_compiler_invocations"]==2 and b["new_guard_source_compiler_invocations"]==2,
                "Original Guard2 exact pass/reject/no-entry partition")
        require(controls["activation"]["controller"]==r["original_controller"] and
                controls["activation"]["manifest"]==r["original_manifest"] and
                controls["activation"]["selection"]==r["original_selection"] and
                controls["activation"]["authority"]==r["archive_control_members"]["authority"]["pin"] and
                controls["authority"]["manifest"]==r["original_manifest"] and
                controls["authority"]["selection"]==r["original_selection"],"Original frozen Guard2 binding")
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
            require(all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                    "Restored supplier dependency order")
            for name in row["imports"]:
                if name in ready:
                    check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                          ready[name]["object"],"Unchanged restored dependency "+name)
            data=check(raw["object"],row["object"],"Exact original fresh .olean")
            dest=imports/(row["module"].replace(".","/")+".olean")
            require(not dest.exists(),"No restored object replacement")
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            check(dest.read_bytes(),row["object"],"Restored fresh object readback")
            require(row["restored_index"]==index+7,"Exact combined restoration index")
            folder=OUT/("restored_"+str(index+7));folder.mkdir()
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
                                  "origin":"ORIGINAL_GUARD2_FRESH_CACHE_COPIED"}
        ca=r["prior_core_type_audit"];audit_raw={}
        for kind,path in ca["archive_members"].items():
            require(members[path]==ca["member_pins"][kind],"Prior Core type-audit inventory join")
            audit_raw[kind]=member(path,ca["member_pins"][kind])
        receipt=json.loads(audit_raw["receipt"]);entry=json.loads(audit_raw["entry"])
        require(receipt==ca["receipt"]==b["results"][1]["imported_type_audit"]==
                b["imported_type_audit_results"][0] and b["imported_type_audit_compiler_invocations"]==1 and
                receipt["status"]=="PASS" and receipt["exit_code"]==0 and
                receipt["public_type_count"]==19 and receipt["source"]==ca["descriptor"]["source"] and
                receipt["limits"]==m["limits"] and receipt["original_subject_proof_recompilations"]==0 and
                receipt["accepted_provider_source_invocations"]==0 and
                receipt["separate_official_object_checker"] is False,"Original Core19 type audit passed")
        require(audit_raw["source"]==get_blob(ca["descriptor"]["source"]) and
                audit_raw["stderr"]==b"" and
                audits(audit_raw["stdout"].decode("utf-8"),ca["descriptor"]["audits"])==receipt["printed_axioms"] and
                {"bytes":len(audit_raw["stdout"]),"sha256":sha(audit_raw["stdout"]),
                 "git_blob":blobsha(audit_raw["stdout"])}==receipt["stdout"] and
                {"bytes":len(audit_raw["stderr"]),"sha256":sha(audit_raw["stderr"]),
                 "git_blob":blobsha(audit_raw["stderr"])}==receipt["stderr"] and
                entry["source"]==ca["descriptor"]["source"] and entry["command"]==receipt["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact prior Core audit source, streams and entry")
        folder=OUT/"prior_core_public_types";folder.mkdir()
        for kind,value in audit_raw.items():
            (folder/("ORIGINAL_"+kind.upper()+(".olean" if kind=="object" else
                ".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
        save(folder/"REUSE_RECEIPT.json",{"status":"PRIOR_CORE19_AUDIT_PRESERVED_NOT_REEXECUTED",
            "original_run":run,"descriptor":ca["descriptor"],"original_receipt":receipt,
            "audit_compiler_invocations":0,"provider_compiler_invocations":0})
        emit_cloud_files(folder)
    require(len(restored)==2 and len(ready)==9 and
            sum(x["object"]["bytes"] for x in restored)==387640,
            "Both exact Guard2 objects added to original seven")
    save(OUT/"RESTORED_GUARD2_CACHE.json",{"status":"TWO_GUARD2_PASS_OBJECTS_RESTORED",
        "restoration":m["guard2_restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard3_passes(m,imports,prior_ready):
    restoration_raw=get_blob(m["guard3_restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD4_EXACT_GUARD3_PASS_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]==r["original_cloud_inventory_schema"] and
            inventory["original_run"]==52939475273 and inventory["original_job"]==163901777368 and
            inventory["original_head"]=="1b8dd7f25b463b8a494349ea2b124aa01b0043f0" and
            inventory["counts"]["files"]==len(inventory["files"])==r["original_inventory_count"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True,
            "Full authenticated original Guard3 cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(members)==r["original_inventory_count"],"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18318921849 and art["bytes"]==1042559 and
            art["sha256"]=="12e62a230637c7c98154b0c36bf90df20df99dfcb7b09cc608939a0ae6dd8a76" and
            run=={"run_id":52939475273,"job_id":163901777368,
                  "head":"1b8dd7f25b463b8a494349ea2b124aa01b0043f0","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard3-pass-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_GUARD3_ARTIFACT_METADATA.json",meta)
    ready=dict(prior_ready);restored=[]
    require(len(ready)==9,"Exact first nine objects already restored")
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
                b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
                [x["status"] for x in b["results"]]==["PASS","PASS","REJECTED","PASS","REJECTED"] and
                [x["index"] for x in b["results"]]==[0,1,2,4,5] and
                [x["index"] for x in b["uninvoked"]]==[3] and
                all(x["status"]=="EXPLICIT_UNINVOKED" and x["compiler_invocations"]==0 for x in b["uninvoked"]) and
                cache["rows"]==[] and len(cache["verified_new_guard_objects"])==len(r["rows"])==3 and
                cache["dependency_compiler_invocations"]==0 and cache["copied_dependency_count"]==9 and
                b["restored_provider_compiler_invocations"]==0 and b["prior_fresh_objects_copied"]==9 and
                b["dependency_cache_compiler_invocations"]==0 and b["new_guard_source_compiler_invocations"]==5 and
                b["source_compiler_invocations"]==5,
                "Original Guard3 exact pass/reject/no-entry partition")
        require(controls["activation"]["controller"]==r["original_controller"] and
                controls["activation"]["manifest"]==r["original_manifest"] and
                controls["activation"]["selection"]==r["original_selection"] and
                controls["activation"]["authority"]==r["archive_control_members"]["authority"]["pin"] and
                controls["authority"]["manifest"]==r["original_manifest"] and
                controls["authority"]["selection"]==r["original_selection"],"Original frozen Guard3 binding")
        results_by_index={x["index"]:x for x in b["results"]}
        require([x["index"] for x in r["rows"]]==[0,1,4],"Exact three successful original subjects")
        for position,row in enumerate(r["rows"]):
            index=row["index"]
            require(row["original_target"]==original["build_order"][index] and
                    row["original_receipt"]==results_by_index[index]["original"] and
                    row["qualified_receipt"]==results_by_index[index] and
                    row["fresh_cache_row"]==cache["verified_new_guard_objects"][position] and
                    row["fresh_cache_row"]["module"]==row["module"] and
                    row["fresh_cache_row"]["fresh"]["index"]==index and
                    row["fresh_cache_row"]["fresh"]["source"]==row["source"] and
                    row["fresh_cache_row"]["fresh"]["object"]==row["object"],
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
                    receipt["limits"]==m["limits"] and receipt["dependency_cache_compiler_invocations"]==0 and
                    receipt["new_guard_source_compiler_invocations"]==1,"Original successful compile receipt")
            require(raw["stderr"]==b"" and
                    {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==receipt["stderr"] and
                    audits(raw["stdout"].decode("utf-8"),row["audits"])==receipt["printed_axioms"],
                    "Original exact ordered audit and stream joins")
            command=consumed["command"]
            require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                    consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                    consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                    len(command)==6 and command[1:4]==["-j","1","-o"] and
                    command[-1]==row["original_target"]["relative_source"] and
                    Path(command[4]).name==row["module"].split(".")[-1]+".olean" and
                    started["module"]==row["module"] and started["source"]==row["source"] and
                    started["role"]=="new_guard_source" and
                    started["dependency_cache_compiler_invocations"]==0 and
                    started["new_guard_source_compiler_invocations"]==1 and
                    isinstance(started["pid"],int) and started["pid"]>0,"Original real entry markers")
            require(all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                    "Restored supplier dependency order")
            for name in row["imports"]:
                if name in ready:
                    check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                          ready[name]["object"],"Unchanged restored dependency "+name)
            data=check(raw["object"],row["object"],"Exact original fresh .olean")
            dest=imports/(row["module"].replace(".","/")+".olean")
            require(not dest.exists(),"No restored object replacement")
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            check(dest.read_bytes(),row["object"],"Restored fresh object readback")
            require(row["restored_index"]==position+9,"Exact combined restoration index")
            folder=OUT/("restored_"+str(position+9));folder.mkdir()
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
                                  "origin":"ORIGINAL_GUARD3_FRESH_OBJECT_COPIED"}
        prior_audits=r["prior_public_type_audits"]
        require([x["original_index"] for x in prior_audits]==[0,1,4] and
                [x["receipt"]["public_type_count"] for x in prior_audits]==[15,18,6] and
                b["imported_type_audit_compiler_invocations"]==3 and
                b["imported_type_audit_results"]==[x["receipt"] for x in prior_audits],
                "Exact39 previously passed imported public types")
        for ca in prior_audits:
            audit_raw={}
            for kind,path in ca["archive_members"].items():
                require(members[path]==ca["member_pins"][kind],"Prior public-type inventory join")
                audit_raw[kind]=member(path,ca["member_pins"][kind])
            receipt=json.loads(audit_raw["receipt"]);entry=json.loads(audit_raw["entry"])
            require(receipt==ca["receipt"]==results_by_index[ca["original_index"]]["imported_type_audit"] and
                    receipt["status"]=="PASS" and receipt["exit_code"]==0 and
                    receipt["public_type_count"]==ca["descriptor"]["public_type_count"] and
                    receipt["source"]==ca["descriptor"]["source"] and receipt["limits"]==m["limits"] and
                    receipt["original_subject_proof_recompilations"]==0 and
                    receipt["accepted_provider_source_invocations"]==0 and
                    receipt["separate_official_object_checker"] is False,"Original public-type audit passed")
            require(audit_raw["source"]==get_blob(ca["descriptor"]["source"]) and audit_raw["stderr"]==b"" and
                    audits(audit_raw["stdout"].decode("utf-8"),ca["descriptor"]["audits"])==receipt["printed_axioms"] and
                    {"bytes":len(audit_raw["stdout"]),"sha256":sha(audit_raw["stdout"]),
                     "git_blob":blobsha(audit_raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(audit_raw["stderr"]),"sha256":sha(audit_raw["stderr"]),
                     "git_blob":blobsha(audit_raw["stderr"])}==receipt["stderr"] and
                    entry["source"]==ca["descriptor"]["source"] and entry["command"]==receipt["command"] and
                    entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                    entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                    "Exact prior audit source, streams and entry")
            folder=OUT/("prior_guard3_public_types_"+str(ca["original_index"]));folder.mkdir()
            for kind,value in audit_raw.items():
                (folder/("ORIGINAL_"+kind.upper()+(".olean" if kind=="object" else
                    ".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
            save(folder/"REUSE_RECEIPT.json",{"status":"PRIOR_PUBLIC_TYPE_AUDIT_PRESERVED_NOT_REEXECUTED",
                "original_run":run,"descriptor":ca["descriptor"],"original_receipt":receipt,
                "audit_compiler_invocations":0,"provider_compiler_invocations":0})
            emit_cloud_files(folder)
    require(len(restored)==3 and len(ready)==12 and
            sum(x["object"]["bytes"] for x in restored)==2246128,
            "Three exact Guard3 objects added to original nine")
    save(OUT/"RESTORED_GUARD3_CACHE.json",{"status":"THREE_GUARD3_PASS_OBJECTS_RESTORED",
        "restoration":m["guard3_restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored


def restore_original_guard4_passes(m,imports,prior_ready):
    restoration_raw=get_blob(m["guard4_restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD5_EXACT_GUARD4_PASS_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]==r["original_cloud_inventory_schema"] and
            inventory["original_run"]==52943525384 and inventory["original_job"]==163915349359 and
            inventory["original_head"]=="90d5ae85278419e111c7b13d47525efda33b7fd3" and
            inventory["counts"]["files"]==len(inventory["files"])==r["original_inventory_count"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True,
            "Full authenticated original Guard4 cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(members)==r["original_inventory_count"],"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18319254833 and art["bytes"]==1285461 and
            art["sha256"]=="d2ca8533f697a3ff464c18b67da1e880e57693b0a2cde3cd3fc3e82d3240991d" and
            run=={"run_id":52943525384,"job_id":163915349359,
                  "head":"90d5ae85278419e111c7b13d47525efda33b7fd3","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard4-pass-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_GUARD4_ARTIFACT_METADATA.json",meta)
    ready=dict(prior_ready);restored=[]
    require(len(ready)==12,"Exact first twelve objects already restored")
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
                b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
                [x["status"] for x in b["results"]]==["PASS","PASS","PASS","REJECTED","PASS","PASS"] and
                [x["index"] for x in b["results"]]==[0,1,2,3,4,6] and
                [x["index"] for x in b["uninvoked"]]==[5,7] and
                all(x["status"]=="EXPLICIT_UNINVOKED" and x["compiler_invocations"]==0 for x in b["uninvoked"]) and
                cache["rows"]==[] and len(cache["verified_new_guard_objects"])==len(r["rows"])==5 and
                cache["dependency_compiler_invocations"]==0 and cache["copied_dependency_count"]==12 and
                b["restored_provider_compiler_invocations"]==0 and b["prior_fresh_objects_copied"]==12 and
                b["dependency_cache_compiler_invocations"]==0 and b["new_guard_source_compiler_invocations"]==6 and
                b["source_compiler_invocations"]==6,
                "Original Guard4 exact pass/reject/no-entry partition")
        require(controls["activation"]["controller"]==r["original_controller"] and
                controls["activation"]["manifest"]==r["original_manifest"] and
                controls["activation"]["selection"]==r["original_selection"] and
                controls["activation"]["authority"]==r["archive_control_members"]["authority"]["pin"] and
                controls["authority"]["manifest"]==r["original_manifest"] and
                controls["authority"]["selection"]==r["original_selection"],"Original frozen Guard4 binding")
        results_by_index={x["index"]:x for x in b["results"]}
        require([x["index"] for x in r["rows"]]==[0,1,2,4,6],"Exact five successful original subjects")
        for position,row in enumerate(r["rows"]):
            index=row["index"]
            require(row["original_target"]==original["build_order"][index] and
                    row["original_receipt"]==results_by_index[index]["original"] and
                    row["qualified_receipt"]==results_by_index[index] and
                    row["fresh_cache_row"]==cache["verified_new_guard_objects"][position] and
                    row["fresh_cache_row"]["module"]==row["module"] and
                    row["fresh_cache_row"]["fresh"]["index"]==index and
                    row["fresh_cache_row"]["fresh"]["source"]==row["source"] and
                    row["fresh_cache_row"]["fresh"]["object"]==row["object"],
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
                    receipt["limits"]==m["limits"] and receipt["dependency_cache_compiler_invocations"]==0 and
                    receipt["new_guard_source_compiler_invocations"]==1,"Original successful compile receipt")
            require(raw["stderr"]==b"" and
                    {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==receipt["stderr"] and
                    audits(raw["stdout"].decode("utf-8"),row["audits"])==receipt["printed_axioms"],
                    "Original exact ordered audit and stream joins")
            command=consumed["command"]
            require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                    consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                    consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                    len(command)==6 and command[1:4]==["-j","1","-o"] and
                    command[-1]==row["original_target"]["relative_source"] and
                    Path(command[4]).name==row["module"].split(".")[-1]+".olean" and
                    started["module"]==row["module"] and started["source"]==row["source"] and
                    started["role"]=="new_guard_source" and
                    started["dependency_cache_compiler_invocations"]==0 and
                    started["new_guard_source_compiler_invocations"]==1 and
                    isinstance(started["pid"],int) and started["pid"]>0,"Original real entry markers")
            require(all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                    "Restored supplier dependency order")
            for name in row["imports"]:
                if name in ready:
                    check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                          ready[name]["object"],"Unchanged restored dependency "+name)
            data=check(raw["object"],row["object"],"Exact original fresh .olean")
            dest=imports/(row["module"].replace(".","/")+".olean")
            require(not dest.exists(),"No restored object replacement")
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            check(dest.read_bytes(),row["object"],"Restored fresh object readback")
            require(row["restored_index"]==position+12,"Exact combined restoration index")
            folder=OUT/("restored_"+str(position+12));folder.mkdir()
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
                                  "origin":"ORIGINAL_GUARD4_FRESH_OBJECT_COPIED"}
        prior_audits=r["prior_public_type_audits"]
        require([x["original_index"] for x in prior_audits]==[0,1,2,4,6] and
                [x["receipt"]["public_type_count"] for x in prior_audits]==[18,9,10,16,12] and
                b["imported_type_audit_compiler_invocations"]==5 and
                b["imported_type_audit_results"]==[x["receipt"] for x in prior_audits],
                "Exact65 previously passed imported public types")
        for ca in prior_audits:
            audit_raw={}
            for kind,path in ca["archive_members"].items():
                require(members[path]==ca["member_pins"][kind],"Prior public-type inventory join")
                audit_raw[kind]=member(path,ca["member_pins"][kind])
            receipt=json.loads(audit_raw["receipt"]);entry=json.loads(audit_raw["entry"])
            require(receipt==ca["receipt"]==results_by_index[ca["original_index"]]["imported_type_audit"] and
                    receipt["status"]=="PASS" and receipt["exit_code"]==0 and
                    receipt["public_type_count"]==ca["descriptor"]["public_type_count"] and
                    receipt["source"]==ca["descriptor"]["source"] and receipt["limits"]==m["limits"] and
                    receipt["original_subject_proof_recompilations"]==0 and
                    receipt["accepted_provider_source_invocations"]==0 and
                    receipt["separate_official_object_checker"] is False,"Original public-type audit passed")
            require(audit_raw["source"]==get_blob(ca["descriptor"]["source"]) and audit_raw["stderr"]==b"" and
                    audits(audit_raw["stdout"].decode("utf-8"),ca["descriptor"]["audits"])==receipt["printed_axioms"] and
                    {"bytes":len(audit_raw["stdout"]),"sha256":sha(audit_raw["stdout"]),
                     "git_blob":blobsha(audit_raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(audit_raw["stderr"]),"sha256":sha(audit_raw["stderr"]),
                     "git_blob":blobsha(audit_raw["stderr"])}==receipt["stderr"] and
                    entry["source"]==ca["descriptor"]["source"] and entry["command"]==receipt["command"] and
                    entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                    entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                    "Exact prior audit source, streams and entry")
            folder=OUT/("prior_guard4_public_types_"+str(ca["original_index"]));folder.mkdir()
            for kind,value in audit_raw.items():
                (folder/("ORIGINAL_"+kind.upper()+(".olean" if kind=="object" else
                    ".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
            save(folder/"REUSE_RECEIPT.json",{"status":"PRIOR_PUBLIC_TYPE_AUDIT_PRESERVED_NOT_REEXECUTED",
                "original_run":run,"descriptor":ca["descriptor"],"original_receipt":receipt,
                "audit_compiler_invocations":0,"provider_compiler_invocations":0})
            emit_cloud_files(folder)
    require(len(restored)==5 and len(ready)==17 and
            sum(x["object"]["bytes"] for x in restored)==2560040,
            "Five exact Guard4 objects added to original twelve")
    save(OUT/"RESTORED_GUARD4_CACHE.json",{"status":"FIVE_GUARD4_PASS_OBJECTS_RESTORED",
        "restoration":m["guard4_restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard5_quarantine(m,imports):
    d=json.loads(get_blob(m["guard5_quarantine"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD6_QUARANTINED_GUARD5_OBJECT_V1" and
            d["status"]=="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT" and
            d["run_id"]==52946897886 and d["job_id"]==163926619118 and
            d["head"]=="1bb553c81dea605e3dc2f742686402beac5ced6a" and d["attempt"]==1,
            "Exact original Guard5 quarantine authority")
    require(d["proof_source_invocations"]==d["provider_compiler_invocations"]==
            d["original_endpoint_requests"]==0 and
            d["module"]=="P196.OriginalForwardImage.FiniteNFA" and
            d["source"]["git_blob"]=="17176b4bdfd78391adb319c1f1188b84f23479ec" and
            d["object"]=={"bytes":293552,"git_blob":"f61e716a7151fae22bf64666023254f5606672d4",
                "sha256":"8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d"},
            "Exact original proof object; no source replay")
    prior=json.loads(get_blob(d["original_manifest"]))
    batch=json.loads(get_blob(d["batch"]));cache=json.loads(get_blob(d["cache"]))
    inventory=json.loads(get_blob(d["inventory"]));review=json.loads(get_blob(d["root_custody_review"]))
    require(batch["run_id"]==d["run_id"] and batch["head"]==d["head"] and batch["attempt"]==1 and
            batch["manifest"]==d["original_manifest"] and batch["selection"]==d["original_selection"] and
            prior["build_order"][0]==d["original_subject"] and
            d["original_subject"]["source"]==d["source"] and
            d["original_subject"]["module"]==d["module"],"Original Guard5 subject and whole batch")
    require([r["index"] for r in batch["results"]]==[0,3] and
            [r["status"] for r in batch["results"]]==["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[1,2] and
            batch["source_compiler_invocations"]==2 and batch["imported_type_audit_compiler_invocations"]==1 and
            batch["dependency_cache_compiler_invocations"]==batch["restored_provider_compiler_invocations"]==0 and
            cache["verified_new_guard_objects"]==[] and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==17,
            "No original Guard5 fully-qualified admission")
    require(inventory["original_run"]==d["run_id"] and inventory["original_job"]==d["job_id"] and
            inventory["original_head"]==d["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["files"]==238 and
            sum(x["bytes"] for x in inventory["files"])==1712355 and
            review["status"]=="ALL_ORIGINAL_EVIDENCE_PRESERVED_NO_NEW_FULLY_QUALIFIED_ADMISSION" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["counts"]["findings"]==0,
            "Root complete original custody with explicit quarantine")
    indexed={x["path"]:x for x in inventory["files"]}
    require(len(indexed)==238 and len(d["evidence_members"])==13,
            "Unique original member paths and thirteen exact quarantine members")
    folder=OUT/"quarantined_guard5_finite_nfa";folder.mkdir(exist_ok=False)
    raw={}
    for row in d["evidence_members"]:
        name=row["path"];pin=row["pin"]
        require(name in indexed and all(indexed[name][k]==pin[k] for k in ("git_blob","bytes","sha256")),
                "Exact quarantine member in original inventory")
        data=get_blob(pin);raw[name]=data
        dest=folder/"original"/name;dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
    q=json.loads(raw["source_0/QUALIFIED_RECEIPT.json"])
    proof=json.loads(raw["source_0/RECEIPT.json"])
    oldaudit=json.loads(raw["source_0_public_types/RECEIPT.json"])
    consumed=json.loads(raw["source_0/SOURCE_CONSUMED.json"])
    started=json.loads(raw["source_0/PROCESS_STARTED.json"])
    require(q==batch["results"][0] and q["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
            q["usable_fresh_object"] is False and q["original"]==proof and
            q["imported_type_audit"]==oldaudit and proof["status"]=="PASS" and
            proof["exit_code"]==0 and proof["original_invocations"]==1 and
            proof["dependency_cache_compiler_invocations"]==0 and
            proof["source"]==d["source"] and proof["candidate_object"]==d["object"] and
            oldaudit["status"]=="REJECTED" and oldaudit["exit_code"]==1 and
            oldaudit["public_type_count"]==27 and oldaudit["source"]==d["old_driver"],
            "Preserve proof PASS and rejected imported audit separately")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
            consumed["target"]==d["original_subject"] and consumed["reentry_allowed"] is False and
            started["source"]==d["source"] and started["module"]==d["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Exact original one proof entry")
    for name,pin in (("source_0/SOURCE.lean.txt",d["source"]),
                     ("source_0/FiniteNFA.olean",d["object"]),
                     ("source_0/STDOUT.txt",proof["stdout"]),("source_0/STDERR.txt",proof["stderr"]),
                     ("source_0_public_types/AUDIT.lean.txt",d["old_driver"]),
                     ("source_0_public_types/STDOUT.txt",oldaudit["stdout"]),
                     ("source_0_public_types/STDERR.txt",oldaudit["stderr"])):
        check(raw[name],pin,"Original quarantine member "+name)
    require(raw["source_0/STDERR.txt"]==raw["source_0_public_types/STDERR.txt"]==b"" and
            audits(raw["source_0/STDOUT.txt"].decode("utf-8"),d["original_subject"]["audits"])==
            proof["printed_axioms"],"Original exact seven proof audits and empty stderr")
    require(d["new_driver"]==m["quarantined_public_type_audit"] and
            d["new_driver"]["public_type_count"]==27 and
            d["new_driver"]["audits"]==d["original_subject"]["audits"] and
            d["new_driver"]["source"]["git_blob"]=="16f7c74f234c0d12e58848006ecef05d0499733d",
            "Exact corrected full imported-type audit; not an admission")
    dest=imports/(d["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Quarantined module was not already a ready provider")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw["source_0/FiniteNFA.olean"]);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444)
    row={"module":d["module"],"source":d["source"],"object":d["object"],
         "status":"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT","ready":False,
         "origin":"ORIGINAL_GUARD5_SAME_OBJECT","original_qualified_receipt":q,
         "descriptor":m["guard5_quarantine"],"proof_source_compiler_invocations":0,
         "provider_source_compiler_invocations":0,"original_endpoint_requests":0}
    save(folder/"COPY_RECEIPT.json",row);emit_cloud_files(folder)
    return row

def restore_original_guard6_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard6_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD7_EXACT_GUARD6_PASS_RESTORATION_V1" and
            d["status"]=="COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact two-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52950585732,"job_id":163938975301,
                  "head":"23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5","attempt":1},
            "Exact completed Guard6 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["original_run"]==run["run_id"] and inventory["original_job"]==run["job_id"] and
            inventory["original_head"]==run["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["raw_files"]==266 and
            sum(x["bytes"] for x in inventory["files"])==3765528,
            "Complete authenticated original266-member custody")
    require(review["status"]=="ORIGINAL_FAILURE_FULLY_PRESERVED_TWO_QUALIFIED_ADMISSIONS" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["accepted_objects_total"]==19 and
            acceptance["schema"]=="P196_ROOT494839_GUARD6_ACCEPTED_TWO_V1" and
            acceptance["status"]=="LEAN419_SOURCE_AND_EXACT_IMPORTED_TYPE_VERIFIED" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and len(acceptance["accepted"])==2,
            "Root exact custody and two qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==266,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard6 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,2,3] and
            [r["status"] for r in b["results"]]==["REJECTED","PASS","REJECTED"] and
            [r["index"] for r in b["uninvoked"]]==[1] and
            b["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            b["uninvoked"][0]["compiler_invocations"]==0 and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==3 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==17 and
            b["quarantined_original_objects_copied"]==1 and b["quarantined_original_proof_recompilations"]==0 and
            b["imported_type_audit_compiler_invocations"]==2 and
            b["quarantined_imported_type_audit_compiler_invocations"]==1 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==17 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==1,
            "Preserved actual Guard6 entry and no-entry outcomes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()) and
            original["guard5_quarantine"]==d["historical_guard5_quarantine"],
            "Same runtime, limits and prior copied-cache descriptors")
    historical=json.loads(get_blob(d["historical_guard5_quarantine"]))
    ready=dict(prior_ready);restored=[]
    require(len(ready)==17 and len(d["rows"])==2 and
            [x["restored_index"] for x in d["rows"]]==[17,18] and
            [x["module"] for x in d["rows"]]==["P196.OriginalForwardImage.FiniteNFA",
                                             "P196.OriginalArithmeticGuard.CollaredNine"],
            "Exact two suppliers after seventeen prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        extra={}
        if position==0:
            require(row["kind"]=="SAME_ORIGINAL_GUARD5_OBJECT_QUALIFIED_IN_GUARD6" and
                    row["original_target"]==historical["original_subject"] and
                    row["source"]==historical["source"] and row["object"]==historical["object"] and
                    row["type_descriptor"]==historical["new_driver"]==original["quarantined_public_type_audit"] and
                    row["evidence"]["qualified_receipt"]["pin"]==row["original_failed_qualified_receipt"] and
                    qualified["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
                    qualified["usable_fresh_object"] is False and qualified["original"]==proof,
                    "Preserved original failed qualification; no rewritten history")
            oldtyped={k:member(item) for k,item in row["old_type_evidence"].items()}
            oldaudit=json.loads(oldtyped["receipt"])
            require(oldaudit==qualified["imported_type_audit"] and oldaudit["status"]=="REJECTED" and
                    oldaudit["exit_code"]==1 and oldaudit["source"]==historical["old_driver"] and
                    check(oldtyped["stdout"],oldaudit["stdout"],"Original rejected type stdout")==oldtyped["stdout"] and
                    check(oldtyped["stderr"],oldaudit["stderr"],"Original rejected type stderr")==b"",
                    "Complete original failed type evidence retained")
            qraw=member(row["qualification_member"]);q=json.loads(qraw)
            require(row["qualification_member"]["pin"]==row["qualified_receipt"] and
                    q==b["quarantined_object_qualification"]==cache["quarantined_object_qualification"] and
                    q["status"]=="PASS" and q["ready"] is True and q["source"]==row["source"] and
                    q["object"]==row["object"] and q["original_qualified_receipt"]==qualified and
                    q["corrected_imported_type_audit"]==audit and
                    q["historical_qualification_overwritten"] is False and
                    q["original_proof_recompilations"]==q["proof_source_compiler_invocations"]==
                    q["provider_source_compiler_invocations"]==q["original_endpoint_requests"]==0,
                    "Same original object actually qualified by Guard6 type audit")
            extra={"old_type_"+k:v for k,v in oldtyped.items()}
            extra["guard6_qualification"]=qraw
        else:
            require(row["kind"]=="ORIGINAL_GUARD6_FRESH_OBJECT" and row["index"]==2 and
                    row["original_target"]==original["build_order"][2] and
                    qualified==b["results"][1] and qualified["status"]=="PASS" and
                    qualified["usable_fresh_object"] is True and qualified["original"]==proof and
                    qualified["imported_type_audit"]==audit and
                    row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                    row["type_descriptor"]==original["new_source_public_type_audits"][2] and
                    cache["verified_new_guard_objects"][0]=={"module":row["module"],"fresh":{
                        "index":2,"source":row["source"],"object":row["object"],
                        "origin":"ORIGINAL_GUARD6_SOURCE_BUILD"}},
                    "Exact new original CollaredNine source and type PASS")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()},**extra}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==19 and len(restored)==2 and
            sum(r["object"]["bytes"] for r in restored)==2135976 and
            sum(r["object"]["bytes"] for r in ready.values())==25480592,
            "Nineteen exact copied provider objects")
    save(OUT/"RESTORED_GUARD6_CACHE.json",{"status":"TWO_GUARD6_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard6_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard7_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard7_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD8_EXACT_GUARD7_PASS_RESTORATION_V1" and
            d["status"]=="COPY_FOUR_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact four-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52955102042,"job_id":163954007275,
                  "head":"5c7e7c6dbe579cddabf97028b6b7646e489b2db2","attempt":1},
            "Exact completed Guard7 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["original_run"]==run["run_id"] and inventory["original_job"]==run["job_id"] and
            inventory["original_head"]==run["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["raw_files"]==321 and
            sum(x["bytes"] for x in inventory["files"])==6664712,
            "Complete authenticated original321-member custody")
    require(review["status"]=="FOUR_ORIGINAL_SOURCES_AND_IMPORTED_TYPES_PASS_TWO_REJECTED_TWO_BLOCKED" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["accepted_objects_total"]==23 and
            acceptance["schema"]=="P196_ORIGINAL_GUARD7_FOUR_ADDITIONAL_QUALIFIED_OBJECTS_V1" and
            acceptance["status"]=="ORIGINAL_SOURCE_AND_IMPORTED_PUBLIC_TYPES_PASS" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and len(acceptance["accepted"])==4,
            "Root exact custody and four qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==321,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard7 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,2,3,4,6,7] and
            [r["status"] for r in b["results"]]==["REJECTED","PASS","PASS","REJECTED","PASS","PASS"] and
            [r["index"] for r in b["uninvoked"]]==[1,5] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==6 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==19 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==4 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==19 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==4,
            "Preserved actual Guard7 entry and no-entry outcomes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==19 and len(d["rows"])==4 and
            [x["restored_index"] for x in d["rows"]]==[19,20,21,22] and
            [x["index"] for x in d["rows"]]==[2,3,6,7] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.OddNearFullEntry",
                "P196.OriginalArithmeticGuard.GrowingOddCollar",
                "P196.OriginalArithmeticGuard.OddCollarPredecessor",
                "P196.OriginalArithmeticGuard.OddCollarPredecessorActual"],
            "Exact four suppliers after nineteen prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD7_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD7_SOURCE_BUILD"}},
                "Exact original Guard7 source, type and object PASS joins")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==23 and len(restored)==4 and
            sum(r["object"]["bytes"] for r in restored)==4755792 and
            sum(r["object"]["bytes"] for r in ready.values())==30236384 and
            sum(r["source_audit_count"] for r in d["rows"])==35 and
            sum(r["imported_public_type_count"] for r in d["rows"])==39,
            "Twenty-three exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD7_CACHE.json",{"status":"FOUR_GUARD7_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard7_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard8_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard8_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD9_EXACT_GUARD8_PASS_RESTORATION_V1" and
            d["status"]=="COPY_FOUR_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact four-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52959955222,"job_id":163970103484,
                  "head":"469383b0f992b610a0f76d7190b5e61dc4e46d6b","attempt":1},
            "Exact completed Guard8 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["original_run"]==run["run_id"] and inventory["original_job"]==run["job_id"] and
            inventory["original_head"]==run["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["files"]==379 and
            sum(x["bytes"] for x in inventory["files"])==3200056,
            "Complete authenticated original379-member custody")
    require(review["status"]=="COMPLETE_FOUR_FULL_PASS_ONE_SOURCE_PASS_TYPE_REJECTED_ONE_SOURCE_REJECTED_ONE_UNINVOKED" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["checks"]["open_findings"]==0 and
            all(x["pass"] is True for x in review["checks"]["results"]) and
            review["counts"]["total_ready_objects"]==27 and
            acceptance["schema"]=="P196_ORIGINAL_GUARD8_ACCEPTED_FOUR_AND_QUARANTINE_V1" and
            acceptance["status"]=="FOUR_ORIGINAL_SOURCE_AND_TYPE_PASS_PLUS_ONE_SOURCE_PASS_ONLY" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and len(acceptance["accepted"])==4,
            "Root exact custody and four qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==379,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard8 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in b["uninvoked"]]==[6] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==6 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==23 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==5 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==23 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==4,
            "Preserved actual Guard8 entry and no-entry outcomes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==23 and len(d["rows"])==4 and
            [x["restored_index"] for x in d["rows"]]==[23,24,25,26] and
            [x["index"] for x in d["rows"]]==[0,1,2,3] and
            [x["module"] for x in d["rows"]]==["P196.OriginalForwardImage.Recognizer",
                "P196.OriginalArithmeticGuard.TwoStepNormalForm",
                "P196.OriginalArithmeticGuard.OddNearFullBranches",
                "P196.OriginalArithmeticGuard.OddNearFullFirstEdge"],
            "Exact four suppliers after twenty-three prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD8_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD8_SOURCE_BUILD"}},
                "Exact original Guard8 source, type and object PASS joins")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==27 and len(restored)==4 and
            sum(r["object"]["bytes"] for r in restored)==853248 and
            sum(r["object"]["bytes"] for r in ready.values())==31089632 and
            sum(r["source_audit_count"] for r in d["rows"])==23 and
            sum(r["imported_public_type_count"] for r in d["rows"])==43,
            "Twenty-seven exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD8_CACHE.json",{"status":"FOUR_GUARD8_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard8_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard8_quarantine(m,imports):
    d=json.loads(get_blob(m["guard8_quarantine"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD9_QUARANTINED_GUARD8_OBJECT_V1" and
            d["status"]=="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT" and
            d["run_id"]==52959955222 and d["job_id"]==163970103484 and
            d["head"]=="469383b0f992b610a0f76d7190b5e61dc4e46d6b" and d["attempt"]==1,
            "Exact original Guard8 quarantine authority")
    require(d["proof_source_invocations"]==d["provider_compiler_invocations"]==
            d["original_endpoint_requests"]==0 and
            d["module"]=="P196.OriginalArithmeticGuard.GrowingOddWitnesses" and
            d["source"]["git_blob"]=="73f5af2991dba808df7ef88795f6bb314deafae5" and
            d["object"]=={"bytes":139400,"git_blob":"75f01f83d113161b6a109ba68f2e3ed6c2f22831",
                "sha256":"5a8f114774d0f84c46fe4e4e344b204b8ed86156e82eaf072229e159e97bb52e"},
            "Exact original proof object; no source replay")
    prior=json.loads(get_blob(d["original_manifest"]))
    batch=json.loads(get_blob(d["batch"]));cache=json.loads(get_blob(d["cache"]))
    inventory=json.loads(get_blob(d["inventory"]));review=json.loads(get_blob(d["root_custody_review"]))
    require(batch["run_id"]==d["run_id"] and batch["head"]==d["head"] and batch["attempt"]==1 and
            batch["manifest"]==d["original_manifest"] and batch["selection"]==d["original_selection"] and
            prior["build_order"][4]==d["original_subject"] and
            d["original_subject"]["source"]==d["source"] and
            d["original_subject"]["module"]==d["module"],"Original Guard8 subject and whole batch")
    require([r["index"] for r in batch["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in batch["results"]]==["PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[6] and
            batch["source_compiler_invocations"]==6 and batch["imported_type_audit_compiler_invocations"]==5 and
            batch["dependency_cache_compiler_invocations"]==batch["restored_provider_compiler_invocations"]==0 and
            [x["fresh"]["index"] for x in cache["verified_new_guard_objects"]]==[0,1,2,3] and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==23,
            "Four original Guard8 qualified admissions; this object remains quarantined")
    require(inventory["original_run"]==d["run_id"] and inventory["original_job"]==d["job_id"] and
            inventory["original_head"]==d["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["files"]==379 and
            sum(x["bytes"] for x in inventory["files"])==3200056 and
            review["status"]=="COMPLETE_FOUR_FULL_PASS_ONE_SOURCE_PASS_TYPE_REJECTED_ONE_SOURCE_REJECTED_ONE_UNINVOKED" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["checks"]["open_findings"]==0 and
            all(x["pass"] is True for x in review["checks"]["results"]),
            "Root complete original custody with explicit quarantine")
    indexed={x["path"]:x for x in inventory["files"]}
    require(len(indexed)==379 and len(d["evidence_members"])==13,
            "Unique original member paths and thirteen exact quarantine members")
    folder=OUT/"quarantined_guard8_finite21";folder.mkdir(exist_ok=False)
    raw={}
    for row in d["evidence_members"]:
        name=row["path"];pin=row["pin"]
        require(name in indexed and all(indexed[name][k]==pin[k] for k in ("git_blob","bytes","sha256")),
                "Exact quarantine member in original inventory")
        data=get_blob(pin);raw[name]=data
        dest=folder/"original"/name;dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
    q=json.loads(raw["source_4/QUALIFIED_RECEIPT.json"])
    proof=json.loads(raw["source_4/RECEIPT.json"])
    oldaudit=json.loads(raw["source_4_public_types/RECEIPT.json"])
    consumed=json.loads(raw["source_4/SOURCE_CONSUMED.json"])
    started=json.loads(raw["source_4/PROCESS_STARTED.json"])
    require(q==batch["results"][4] and q["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
            q["usable_fresh_object"] is False and q["original"]==proof and
            q["imported_type_audit"]==oldaudit and proof["status"]=="PASS" and
            proof["exit_code"]==0 and proof["original_invocations"]==1 and
            proof["dependency_cache_compiler_invocations"]==0 and
            proof["source"]==d["source"] and proof["candidate_object"]==d["object"] and
            oldaudit["status"]=="REJECTED" and oldaudit["exit_code"]==1 and
            oldaudit["public_type_count"]==14 and oldaudit["source"]==d["old_driver"],
            "Preserve proof PASS and rejected imported audit separately")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
            consumed["target"]==d["original_subject"] and consumed["reentry_allowed"] is False and
            started["source"]==d["source"] and started["module"]==d["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Exact original one proof entry")
    for name,pin in (("source_4/SOURCE.lean.txt",d["source"]),
                     ("source_4/GrowingOddWitnesses.olean",d["object"]),
                     ("source_4/STDOUT.txt",proof["stdout"]),("source_4/STDERR.txt",proof["stderr"]),
                     ("source_4_public_types/AUDIT.lean.txt",d["old_driver"]),
                     ("source_4_public_types/STDOUT.txt",oldaudit["stdout"]),
                     ("source_4_public_types/STDERR.txt",oldaudit["stderr"])):
        check(raw[name],pin,"Original quarantine member "+name)
    require(raw["source_4/STDERR.txt"]==raw["source_4_public_types/STDERR.txt"]==b"" and
            audits(raw["source_4/STDOUT.txt"].decode("utf-8"),d["original_subject"]["audits"])==
            proof["printed_axioms"],"Original exact eight proof audits and empty stderr")
    require(d["new_driver"]==m["quarantined_public_type_audit"] and
            d["new_driver"]["public_type_count"]==14 and
            d["new_driver"]["audits"]==d["original_subject"]["audits"] and
            d["new_driver"]["source"]["git_blob"]=="f1e3052285a6ec25b76bd9374e7364283ec1819e",
            "Exact corrected full imported-type audit; not an admission")
    dest=imports/(d["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Quarantined module was not already a ready provider")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw["source_4/GrowingOddWitnesses.olean"]);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444)
    row={"module":d["module"],"source":d["source"],"object":d["object"],
         "status":"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT","ready":False,
         "origin":"ORIGINAL_GUARD8_SAME_OBJECT","original_qualified_receipt":q,
         "descriptor":m["guard8_quarantine"],"proof_source_compiler_invocations":0,
         "provider_source_compiler_invocations":0,"original_endpoint_requests":0}
    save(folder/"COPY_RECEIPT.json",row);emit_cloud_files(folder)
    return row

def restore_original_guard9_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard9_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD10_EXACT_GUARD9_PASS_RESTORATION_V1" and
            d["status"]=="COPY_THREE_FRESH_AND_ONE_SAME_OBJECT_QUALIFIED_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact three fresh plus one qualified same-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52964289516,"job_id":163984453130,
                  "head":"bff5c1d84ff418e104af099a7d8c7ed05429f2c8","attempt":1},
            "Exact completed Guard9 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_GUARD9_ORIGINAL_CUSTODY_INVENTORY_V1" and
            inventory["status"]=="COMPLETE_ALL_ORIGINAL_RAW_BYTES_VERIFIED_REMOTE" and
            inventory["run"]==run["run_id"] and inventory["job"]==run["job_id"] and
            inventory["head"]==run["head"] and
            len(inventory["files"])==inventory["counts"]["files"]==426 and
            sum(x["bytes"] for x in inventory["files"])==inventory["counts"]["bytes"]==4352407,
            "Complete authenticated original426-member custody")
    require(review["status"]=="THREE_FRESH_PASS_AND_SAME_OBJECT_FINITE21_PASS_THIRD_REJECTED_TRANSFER_UNINVOKED" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["open_findings"]==[] and
            review["checks_count"]==len(review["checks"])==71 and
            all(x["pass"] is True for x in review["checks"]) and
            review["qualified_pool"]=={"objects":31,"bytes":33188632,"source_audits":338,"imported_public_types":275} and
            acceptance["schema"]=="P196_ROOT494839_GUARD9_ACCEPTED3_AND_SAME_OBJECT_FINITE21_V1" and
            acceptance["status"]=="ACTUAL_ORIGINAL_NATIVE_PASS" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and
            acceptance["accepted"]==review["accepted"] and len(acceptance["accepted"])==4 and
            acceptance["quarantined"]==[] and acceptance["qualified_pool"]==review["qualified_pool"],
            "Root exact custody and four qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==426,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard9 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2,3] and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS","REJECTED"] and
            [r["index"] for r in b["uninvoked"]]==[4] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==4 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==27 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==4 and
            b["quarantined_imported_type_audit_compiler_invocations"]==1 and
            b["quarantined_original_proof_recompilations"]==0 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==27 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3 and
            cache["prior_ready_object_count"]==28 and
            cache["quarantined_object_qualification"]==b["quarantined_object_qualification"],
            "Preserved actual Guard9 entry and no-entry outcomes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==27 and len(d["rows"])==4 and
            [x["restored_index"] for x in d["rows"]]==[27,28,29,30] and
            [x["index"] for x in d["rows"]]==[0,1,2,4] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.OddTwoStepNormalForm",
                "P196.OriginalArithmeticGuard.GrowingCollarFamily",
                "P196.OriginalArithmeticGuard.GrowingCollarTwoStep",
                "P196.OriginalArithmeticGuard.GrowingOddWitnesses"],
            "Exact four suppliers after twenty-seven prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"];extra={}
        if position<3:
            require(row["kind"]=="ORIGINAL_GUARD9_FRESH_OBJECT" and
                    row["source_origin_run"]==row["imported_type_origin_run"]==run["run_id"] and
                    row["original_target"]==original["build_order"][index] and
                    qualified==next(x for x in b["results"] if x["index"]==index) and
                    qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                    qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                    row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                    row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                    cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                        "index":index,"source":row["source"],"object":row["object"],
                        "origin":"ORIGINAL_GUARD9_SOURCE_BUILD"}},
                    "Exact original Guard9 source, type and object PASS joins")
        else:
            historical_raw=member(row["historical_qualification"])
            historical=json.loads(historical_raw)
            old_typed={k:member(item) for k,item in row["historical_type_evidence"].items()}
            old_audit=json.loads(old_typed["receipt"]);old_entry=json.loads(old_typed["entry"])
            old_descriptor=json.loads(get_blob(row["original_quarantine_descriptor"]))
            require(row["kind"]=="ORIGINAL_GUARD8_OBJECT_QUALIFIED_GUARD9" and
                    row["source_origin_run"]==52959955222 and row["imported_type_origin_run"]==run["run_id"] and
                    row["original_quarantine_descriptor"]==original["guard8_quarantine"] and
                    row["original_target"]==old_descriptor["original_subject"] and
                    row["type_descriptor"]==original["quarantined_public_type_audit"]==old_descriptor["new_driver"] and
                    row["historical_source_qualification"]==row["historical_qualification"]["pin"] and
                    historical["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and historical["usable_fresh_object"] is False and
                    historical["original"]==proof and historical["imported_type_audit"]==old_audit and
                    old_audit["status"]=="REJECTED" and old_audit["exit_code"]==1 and
                    old_audit["source"]==old_descriptor["old_driver"] and
                    old_entry["source"]==old_audit["source"] and old_entry["command"]==old_audit["command"],
                    "Original failed imported audit remains literal and distinct")
            check(old_typed["source"],old_audit["source"],"Historical rejected driver bytes")
            check(old_typed["stdout"],old_audit["stdout"],"Historical rejected audit stdout")
            check(old_typed["stderr"],old_audit["stderr"],"Historical rejected audit stderr")
            require(qualified==b["quarantined_object_qualification"] and
                    qualified["status"]=="PASS" and qualified["ready"] is True and
                    qualified["source"]==row["source"] and qualified["object"]==row["object"] and
                    qualified["descriptor"]==row["original_quarantine_descriptor"] and
                    qualified["original_qualified_receipt"]==historical and
                    qualified["corrected_imported_type_audit"]==audit and
                    qualified["historical_qualification_overwritten"] is False and
                    all(qualified[k]==0 for k in ("original_proof_recompilations",
                        "proof_source_compiler_invocations","provider_source_compiler_invocations","original_endpoint_requests")) and
                    row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                    qualified["origin"]=="ORIGINAL_GUARD8_SAME_OBJECT",
                    "Same original Finite21 object qualified by the actual Guard9 type audit only")
            extra={"historical_qualification":historical_raw,
                   **{"historical_type_"+k:v for k,v in old_typed.items()}}
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()},**extra}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==31 and len(restored)==4 and
            sum(r["object"]["bytes"] for r in restored)==2099000 and
            sum(r["object"]["bytes"] for r in ready.values())==33188632 and
            sum(r["source_audit_count"] for r in d["rows"])==26 and
            sum(r["imported_public_type_count"] for r in d["rows"])==37,
            "Thirty-one exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD9_CACHE.json",{"status":"THREE_GUARD9_FRESH_AND_ONE_SAME_OBJECT_QUALIFIED_RESTORED",
        "descriptor":m["guard9_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored


def restore_original_guard10_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard10_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD11_EXACT_GUARD10_PASS_RESTORATION_V1" and
            d["status"]=="COPY_THREE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact three-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52968982137,"job_id":164000047962,
                  "head":"7f16d41ada8a8251642552b82b7c5ffc237752c1","attempt":1},
            "Exact completed Guard10 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_GUARD10_COMPLETE_ORIGINAL_CUSTODY_INVENTORY_V1" and
            inventory["run"]==run["run_id"] and inventory["job"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["status"]=="ALL_RAW_FILES_DECODED_HASH_VERIFIED_AND_REMOTELY_PUBLISHED" and
            len(inventory["files"])==inventory["counts"]["files"]==463 and
            sum(x["bytes"] for x in inventory["files"])==inventory["counts"]["bytes"]==3313843,
            "Complete authenticated original463-member custody")
    require(review["status"]=="CLOSED_0_OPEN_FINDINGS" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["open_findings"]==0 and
            all(x["pass"] is True for x in review["checks"]) and
            review["qualified_pool"]=={"objects":34,"bytes":34169576,"source_audits":350,
                                      "imported_public_types":293} and
            acceptance["schema"]=="P196_ROOT494839_GUARD10_ACCEPTED3_V1" and
            acceptance["status"]=="ACTUAL_ORIGINAL_SOURCE_AND_IMPORTED_TYPE_PASS" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and
            acceptance["accepted"]==review["accepted"] and
            acceptance["qualified_pool"]==review["qualified_pool"] and len(acceptance["accepted"])==3,
            "Root exact custody and three qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==463,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard10 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2,3] and
            [r["status"] for r in b["results"]]==["PASS","PASS","REJECTED","PASS"] and
            b["uninvoked"]==[] and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==4 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==31 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==3 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==31 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3,
            "Preserved actual Guard10 three qualified passes and one consumed failure")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==31 and len(d["rows"])==3 and
            [x["restored_index"] for x in d["rows"]]==[31,32,33] and
            [x["index"] for x in d["rows"]]==[0,1,3] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.GrowingCollarThirdStep",
                "P196.OriginalArithmeticGuard.GrowingCollarTransferBoundary",
                "P196.OriginalArithmeticGuard.UpperCollarRenewalProbe"],
            "Exact three suppliers after thirty-one prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD10_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD10_SOURCE_BUILD"}},
                "Exact original Guard10 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"],
                "Original theorem or bounded-computation qualification retained")
        if row["evidence_kind"]=="BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM":
            require(index==3 and row["audits"]==[] and row["source_audit_count"]==0 and
                    row["imported_public_type_count"]==4 and
                    d["historical_computational_probe"]==original["computational_probe"] and
                    d["historical_computational_probe"]["theorem_count"]==0 and
                    d["historical_computational_probe"]["stdout_role"]==
                        "BOUNDED_COMPUTATIONAL_EVIDENCE_NOT_KERNEL_THEOREM",
                    "Copied original probe bytes remain computation, not a theorem")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==34 and len(restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==980944 and
            sum(r["object"]["bytes"] for r in ready.values())==34169576 and
            sum(r["source_audit_count"] for r in d["rows"])==12 and
            sum(r["imported_public_type_count"] for r in d["rows"])==18,
            "Thirty-four exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD10_CACHE.json",{"status":"THREE_GUARD10_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard10_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard11_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard11_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD12_EXACT_GUARD11_PASS_RESTORATION_V1" and
            d["status"]=="COPY_THREE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact three-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52973407259,"job_id":164014676142,
                  "head":"22b2a71228b5c784eba61789a78d9b4929de6de7","attempt":1},
            "Exact completed Guard11 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ORIGINAL_GUARD11_RAW_INVENTORY_V1" and
            inventory["run"]==run["run_id"] and inventory["job"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["status"]=="ALL_RAW_FILES_HASH_VERIFIED_AND_STORED" and
            len(inventory["files"])==inventory["counts"]["files"]==496 and
            sum(x["bytes"] for x in inventory["files"])==inventory["counts"]["bytes"]==4220796,
            "Complete authenticated original496-member custody")
    require(review["schema"]=="P196_ROOT_GUARD11_ACTUAL_REVIEW_V1" and
            review["status"]=="PASS" and review["run"]==run["run_id"] and review["head"]==run["head"] and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["comparisons"]==len(review["checks"])==76 and
            all(x["pass"] is True for x in review["checks"]) and
            all(review["counts"][k]==v for k,v in {
                "new_source_audits":25,"new_public_types":30,"new_objects":3,"qualified_objects":37,
                "qualified_object_bytes":35934504,"qualified_source_audits":375,"qualified_public_types":323}.items()) and
            acceptance["schema"]=="P196_ORIGINAL_GUARD11_ACCEPTED_OBJECTS_V1" and
            acceptance["status"]=="THREE_QUALIFIED_ORIGINAL_OBJECTS" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"new_objects":3,"total_qualified_objects":37,
                "total_qualified_bytes":35934504,"total_source_audits":375,"total_public_types":323} and
            len(acceptance["accepted"])==3,
            "Root exact custody and three qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==496,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard11 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2] and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS"] and
            b["uninvoked"]==[] and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==3 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==34 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==3 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==34 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3,
            "Preserved actual Guard11 three qualified source and imported-type passes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==34 and len(d["rows"])==3 and
            [x["restored_index"] for x in d["rows"]]==[34,35,36] and
            [x["index"] for x in d["rows"]]==[0,1,2] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.OddNearFullAllParity",
                "P196.OriginalArithmeticGuard.EvenCollarFamily",
                "P196.OriginalArithmeticGuard.CanonicalGrowingEntry"],
            "Exact three suppliers after thirty-four prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD11_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD11_SOURCE_BUILD"}},
                "Exact original Guard11 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==37 and len(restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==1764928 and
            sum(r["object"]["bytes"] for r in ready.values())==35934504 and
            sum(r["source_audit_count"] for r in d["rows"])==25 and
            sum(r["imported_public_type_count"] for r in d["rows"])==30,
            "Thirty-seven exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD11_CACHE.json",{"status":"THREE_GUARD11_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard11_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard12_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard12_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD13_EXACT_GUARD12_PASS_RESTORATION_V1" and
            d["status"]=="COPY_SIX_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact six-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52977167127,"job_id":164027171460,
                  "head":"3d82f5974a0e60b930378ba087905debaaff0829","attempt":1},
            "Exact completed Guard12 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT_GUARD12_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run"]==run["run_id"] and inventory["job"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["status"]=="ALL_STREAM_FILES_RECOVERED_EXACTLY" and
            len(inventory["files"])==inventory["counts"]["raw_files"]==578 and
            sum(x["bytes"] for x in inventory["files"])==inventory["counts"]["raw_bytes"]==4154617,
            "Complete authenticated original578-member custody")
    require(review["schema"]=="P196_ROOT_GUARD12_ACTUAL_REVIEW_V1" and
            review["status"]=="PASS" and review["run"]==run["run_id"] and review["head"]==run["head"] and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["comparisons"]==len(review["checks"])==133 and
            all(x["pass"] is True for x in review["checks"]) and
            all(review["counts"][k]==v for k,v in {
                "new_source_audits":29,"new_public_types":36,"new_objects":6,"qualified_objects":43,
                "qualified_object_bytes":37337464,"qualified_source_audits":404,"qualified_public_types":359}.items()) and
            acceptance["schema"]=="P196_ROOT_GUARD12_ACCEPTED_SIX_V1" and
            acceptance["status"]=="ALL_SIX_ACTUAL_SOURCE_AND_TYPE_PASS" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"new_objects":6,"total_qualified_objects":43,
                "total_qualified_bytes":37337464,"total_source_audits":404,"total_public_types":359} and
            len(acceptance["accepted"])==6,
            "Root exact custody and six qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==578,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard12 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS","PASS","PASS","PASS"] and
            b["uninvoked"]==[] and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==6 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==37 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==6 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==37 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==6,
            "Preserved actual Guard12 six qualified source and imported-type passes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==37 and len(d["rows"])==6 and
            [x["restored_index"] for x in d["rows"]]==[37,38,39,40,41,42] and
            [x["index"] for x in d["rows"]]==[0,1,2,3,4,5] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.GrowingCollarFiniteBad",
                "P196.OriginalForwardImage.Preimage",
                "P196.OriginalForwardImage.PreimageClosure",
                "P196.OriginalArithmeticGuard.SharedStepObstruction",
                "P196.OriginalArithmeticGuard.CanonicalImageObstruction",
                "P196.OriginalArithmeticGuard.SmallOddEntryExclusion"],
            "Exact six suppliers after thirty-seven prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD12_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD12_SOURCE_BUILD"}},
                "Exact original Guard12 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==43 and len(restored)==6 and
            sum(r["object"]["bytes"] for r in restored)==1402960 and
            sum(r["object"]["bytes"] for r in ready.values())==37337464 and
            sum(r["source_audit_count"] for r in d["rows"])==29 and
            sum(r["imported_public_type_count"] for r in d["rows"])==36,
            "Forty-three exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD12_CACHE.json",{"status":"SIX_GUARD12_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard12_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard14_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard14_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD15_EXACT_GUARD14_PASS_RESTORATION_V1" and
            d["status"]=="COPY_EIGHT_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact eight-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52989664476,"job_id":164068783865,
                  "head":"036ded3ca8fa54f2d9a86531f2096f8174026b45","attempt":1},
            "Exact completed Guard14 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_GUARD14_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_log":1,"artifacts_metadata":1} and
            inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==725 and
            inventory["chunk_count"]==860 and
            sum(x["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==6771878,
            "Complete authenticated original725-member custody")
    require(review["schema"]=="P196_ROOT494839_GUARD14_NATIVE_REVIEW_V1" and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==284 and
            all(x["pass"] is True for x in review["checks"]) and
            review["source_invocations"]==review["imported_type_invocations"]==9 and
            review["provider_replay"]==review["prior_type_replay"]==0 and
            review["accepted_modules"]==[r["module"] for r in d["rows"]] and
            review["held_import_type_modules"]==[r["module"] for r in d["original_held"]] and
            review["uninvoked_modules"]==[] and
            acceptance["schema"]=="P196_ROOT494839_GUARD14_ACCEPTED_EIGHT_V1" and
            acceptance["status"]=="EIGHT_FULL_PASS_ONE_SOURCE_PASS_TYPE_HELD" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"prior_providers":45,"new_providers":8,"total_providers":53,
                "new_object_bytes":3206312,"total_object_bytes":42191024,
                "new_source_audits":54,"total_source_audits":484,
                "new_public_types":63,"total_public_types":457,
                "held_objects":1,"held_object_bytes":147528,"held_source_audits":8,"held_public_types":10} and
            len(acceptance["accepted"])==8 and acceptance["failed"]==d["original_failed"]==[] and
            acceptance["held"]==d["original_held"] and len(d["original_held"])==1 and
            acceptance["uninvoked"]==d["original_uninvoked"]==[],
            "Root exact eight qualified admissions; the ninth object remains held")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==725,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard14 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==list(range(9)) and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS","PASS","PASS",
                "IMPORT_TYPE_AUDIT_REJECTED","PASS","PASS","PASS"] and
            b["uninvoked"]==d["original_uninvoked"]==[] and
            b["results"][5]["original"]["status"]=="PASS" and
            b["results"][5]["usable_fresh_object"] is False and
            b["results"][5]["imported_type_audit"]["status"]=="REJECTED" and
            b["results"][5]["source"]==d["original_held"][0]["source"] and
            b["results"][5]["original"]["candidate_object"]==d["original_held"][0]["object"] and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==9 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==45 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==9 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==45 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==8,
            "Preserved actual Guard14 eight qualified passes and separate held original object")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==45 and len(d["rows"])==8 and
            [x["restored_index"] for x in d["rows"]]==list(range(45,53)) and
            [x["index"] for x in d["rows"]]==[0,1,2,3,4,6,7,8] and
            [x["module"] for x in d["rows"]]==[original["build_order"][i]["module"] for i in [0,1,2,3,4,6,7,8]] and
            d["original_held"][0]["module"] not in ready,
            "Exact eight suppliers after forty-five prior objects; held module excluded")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]=={k:row["source"][k] for k in ("git_blob","bytes","sha256")} and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                {k:row["type_descriptor"]["source"][k] for k in ("git_blob","bytes","sha256")}==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD14_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD14_SOURCE_BUILD"}},
                "Exact original Guard14 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==53 and len(restored)==8 and
            sum(r["object"]["bytes"] for r in restored)==3206312 and
            sum(r["object"]["bytes"] for r in ready.values())==42191024 and
            sum(r["source_audit_count"] for r in d["rows"])==54 and
            sum(r["imported_public_type_count"] for r in d["rows"])==63 and
            d["original_held"][0]["module"] not in ready,
            "Fifty-three exact copied providers; held object remains excluded")
    save(OUT/"RESTORED_GUARD14_CACHE.json",{"status":"EIGHT_GUARD14_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard14_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard14_quarantine(m,imports):
    d=json.loads(get_blob(m["guard14_quarantine"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD15_QUARANTINED_GUARD14_OBJECT_V1" and
            d["status"]=="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT" and
            d["run_id"]==52989664476 and d["job_id"]==164068783865 and
            d["head"]=="036ded3ca8fa54f2d9a86531f2096f8174026b45" and d["attempt"]==1,
            "Exact original Guard14 quarantine authority")
    require(d["proof_source_invocations"]==d["provider_compiler_invocations"]==
            d["original_endpoint_requests"]==0 and
            d["module"]=="P196.OriginalArithmeticGuard.SaturatedCanonicalReturn" and
            d["source"]["git_blob"]=="605f5a0550e698eeb8367b0f5dfa1d92df4f56d4" and
            d["object"]=={"bytes":147528,"git_blob":"9f04b6e177a1449b512df0d4365f5df54f4f53b5",
                "sha256":"ffbe9cc9a25646e33880ce72fc59e513152c0fbb29e40270a46e5e0af6a8aeb3"},
            "Exact original proof object; no source replay")
    prior=json.loads(get_blob(d["original_manifest"]))
    batch=json.loads(get_blob(d["batch"]));cache=json.loads(get_blob(d["cache"]))
    inventory=json.loads(get_blob(d["inventory"]));review=json.loads(get_blob(d["root_custody_review"]))
    held=json.loads(get_blob(d["root_held_custody"]));acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(batch["run_id"]==d["run_id"] and batch["head"]==d["head"] and batch["attempt"]==1 and
            batch["manifest"]==d["original_manifest"] and batch["selection"]==d["original_selection"] and
            prior["build_order"][5]==d["original_subject"] and
            d["original_subject"]["source"]==d["source"] and
            d["original_subject"]["module"]==d["module"],"Original Guard14 subject and whole batch")
    require([r["index"] for r in batch["results"]]==list(range(9)) and
            [r["status"] for r in batch["results"]]==["PASS","PASS","PASS","PASS","PASS",
                "IMPORT_TYPE_AUDIT_REJECTED","PASS","PASS","PASS"] and
            batch["uninvoked"]==[] and
            batch["source_compiler_invocations"]==batch["imported_type_audit_compiler_invocations"]==9 and
            batch["dependency_cache_compiler_invocations"]==batch["restored_provider_compiler_invocations"]==0 and
            [x["fresh"]["index"] for x in cache["verified_new_guard_objects"]]==[0,1,2,3,4,6,7,8] and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==45,
            "Eight original Guard14 qualified admissions; this object remains quarantined")
    require(inventory["schema"]=="P196_ROOT494839_GUARD14_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run_id"]==d["run_id"] and inventory["job_id"]==d["job_id"] and
            inventory["head"]==d["head"] and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_log":1,"artifacts_metadata":1} and
            inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==725 and inventory["chunk_count"]==860 and
            sum(x["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==6771878 and
            review["schema"]=="P196_ROOT494839_GUARD14_NATIVE_REVIEW_V1" and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==284 and
            all(x["pass"] is True for x in review["checks"]) and
            review["held_import_type_modules"]==[d["module"]] and
            held["schema"]=="P196_ROOT494839_GUARD14_HELD_RESTART_CUSTODY_V1" and
            held["status"]=="ORIGINAL_SOURCE_PASS_TYPE_AUDIT_REJECTED_PENDING_AUDIT_ONLY_REPAIR" and
            all(held[k]==d[{"root_review":"root_custody_review"}.get(k,k)]
                for k in ("root_review","inventory","batch","cache")) and
            held["original"]==d["original_held_record"] and
            held["original"]["module"]==d["module"] and held["original"]["source"]==d["source"] and
            held["original"]["object"]==d["object"] and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["held"]==[held["original"]] and
            all(r["module"]!=d["module"] for r in acceptance["accepted"]),
            "Root complete original custody with explicit held-object exclusion")
    indexed={x["path"]:x for x in inventory["files"]}
    require(len(indexed)==725 and len(d["evidence_members"])==13,
            "Unique original member paths and thirteen exact quarantine members")
    folder=OUT/"quarantined_guard14_restart";folder.mkdir(exist_ok=False)
    raw={}
    for row in d["evidence_members"]:
        name=row["path"];pin=row["pin"]
        require(name in indexed and all(indexed[name][k]==pin[k] for k in ("git_blob","bytes","sha256")),
                "Exact quarantine member in original inventory")
        data=get_blob(pin);raw[name]=data
        dest=folder/"original"/name;dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
    q=json.loads(raw["source_5/QUALIFIED_RECEIPT.json"])
    proof=json.loads(raw["source_5/RECEIPT.json"])
    oldaudit=json.loads(raw["source_5_public_types/RECEIPT.json"])
    consumed=json.loads(raw["source_5/SOURCE_CONSUMED.json"])
    started=json.loads(raw["source_5/PROCESS_STARTED.json"])
    require(q==batch["results"][5] and q["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
            q["usable_fresh_object"] is False and q["original"]==proof and
            q["imported_type_audit"]==oldaudit and proof["status"]=="PASS" and
            proof["exit_code"]==0 and proof["original_invocations"]==1 and
            proof["dependency_cache_compiler_invocations"]==0 and
            proof["limits"]==m["limits"] and oldaudit["limits"]==m["limits"] and
            proof["source"]==d["source"] and proof["candidate_object"]==d["object"] and
            oldaudit["status"]=="REJECTED" and oldaudit["exit_code"]==1 and
            oldaudit["public_type_count"]==10 and oldaudit["source"]==d["old_driver"],
            "Preserve proof PASS and rejected imported audit separately")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
            consumed["target"]==d["original_subject"] and consumed["reentry_allowed"] is False and
            started["source"]==d["source"] and started["module"]==d["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Exact original one proof entry")
    for name,pin in (("source_5/SOURCE.lean.txt",d["source"]),
                     ("source_5/SaturatedCanonicalReturn.olean",d["object"]),
                     ("source_5/STDOUT.txt",proof["stdout"]),("source_5/STDERR.txt",proof["stderr"]),
                     ("source_5_public_types/AUDIT.lean.txt",d["old_driver"]),
                     ("source_5_public_types/STDOUT.txt",oldaudit["stdout"]),
                     ("source_5_public_types/STDERR.txt",oldaudit["stderr"])):
        check(raw[name],pin,"Original quarantine member "+name)
    require(raw["source_5/STDERR.txt"]==raw["source_5_public_types/STDERR.txt"]==b"" and
            audits(raw["source_5/STDOUT.txt"].decode("utf-8"),d["original_subject"]["audits"])==
            proof["printed_axioms"],"Original exact eight proof audits and empty stderr")
    require(d["new_driver"]==m["quarantined_public_type_audit"] and
            d["new_driver"]["public_type_count"]==10 and
            d["new_driver"]["audits"]==d["original_subject"]["audits"] and
            d["new_driver"]["source"]["git_blob"]=="f683a1c4c7a2d3027cd73938a3bdb4b3db093c87",
            "Exact corrected full imported-type audit; not an admission")
    dest=imports/(d["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Quarantined module was not already a ready provider")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw["source_5/SaturatedCanonicalReturn.olean"]);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444);check(dest.read_bytes(),d["object"],"Copied exact held original object")
    row={"module":d["module"],"source":d["source"],"object":d["object"],
         "status":"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT","ready":False,
         "origin":"ORIGINAL_GUARD14_SAME_OBJECT","original_qualified_receipt":q,
         "descriptor":m["guard14_quarantine"],"proof_source_compiler_invocations":0,
         "provider_source_compiler_invocations":0,"original_endpoint_requests":0}
    save(folder/"COPY_RECEIPT.json",row);emit_cloud_files(folder)
    return row

def restore_original_guard15_return(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard15_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD16_EXACT_GUARD15_RETURN_RESTORATION_V1" and
            d["status"]=="COPY_ORIGINAL_GUARD14_OBJECT_QUALIFIED_BY_ORIGINAL_GUARD15_TYPES_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact same-object Return restoration without source or type reexecution")
    run=d["original_run"]
    require(run=={"run_id":52995894788,"job_id":164089769244,
                  "head":"1d433e8898c34d63b16b6da34c4d6f7bd5d68a92","attempt":1} and
            d["original_source_run"]=={"run_id":52989664476,"job_id":164068783865,
                  "head":"036ded3ca8fa54f2d9a86531f2096f8174026b45","attempt":1},
            "Separate exact original proof and corrected-type origins")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_GUARD15_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            len(inventory["files"])==inventory["file_count"]==742 and inventory["chunk_count"]==763 and
            sum(x["pin"]["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==3512101 and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_logs":1,"artifacts":1} and
            inventory["original_run_reexecutions"]==0,"Complete exact original Guard15 custody")
    require(review["schema"]=="P196_ROOT_GUARD15_NATIVE_REVIEW_V1" and review["findings"]==[] and
            review["comparisons"]==len(review["checks"])==97 and all(x["pass"] is True for x in review["checks"]) and
            review["new_accepted_objects"]==0 and review["newly_qualified_original_objects"]==1 and
            review["accepted_module"]==d["accepted"]["module"] and
            review["source_invocations"]==2 and review["imported_type_invocations"]==1 and
            review["provider_replay"]==review["original_source_replay"]==0 and
            acceptance["schema"]=="P196_ROOT494839_GUARD15_ACCEPTED_RETURN_V1" and
            acceptance["status"]=="ONE_ORIGINAL_OBJECT_QUALIFIED_BY_CORRECTED_IMPORTED_TYPES" and
            acceptance["accepted"]==[d["accepted"]] and
            acceptance["root_review"]==d["root_custody_review"] and acceptance["inventory"]==d["inventory"] and
            acceptance["batch"]==d["batch"] and acceptance["cache"]==d["cache"] and
            acceptance["counts"]=={"prior_providers":53,"newly_qualified_original_objects":1,
                "total_providers":54,"new_object_bytes":147528,"total_object_bytes":42338552,
                "new_source_audits":8,"total_source_audits":492,"new_public_types":10,
                "total_public_types":467,"current_new_source_objects":0,
                "current_source_invocations":2,"current_imported_type_invocations":1},
            "Root adoption of one already-compiled object only")
    indexed={x["path"]:x["pin"] for x in inventory["files"]}
    require(len(indexed)==742,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original Guard15 member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard15 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,2] and
            all(r["status"]=="REJECTED" and r["usable_fresh_object"] is False for r in b["results"]) and
            [r["index"] for r in b["uninvoked"]]==[1,3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==53 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==b["quarantined_imported_type_audit_compiler_invocations"]==1 and
            b["quarantined_original_proof_recompilations"]==0 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==53 and
            cache["prior_ready_object_count"]==54 and cache["rows"]==cache["verified_new_guard_objects"]==[] and
            cache["quarantined_object_qualification"]==b["quarantined_object_qualification"],
            "Preserved original Guard15 failures, nonentries and one audit-only qualification")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()) and
            d["original_quarantine_descriptor"]==m["guard14_quarantine"] and
            original["quarantined_public_type_audit"]==m["quarantined_public_type_audit"]==
                d["historical_driver_descriptor"],
            "Literal historical restoration and corrected driver authority")
    ready=dict(prior_ready)
    require(len(ready)==53 and sum(x["object"]["bytes"] for x in ready.values())==42191024 and
            d["accepted"]["module"] not in ready,"Fifty-three prior qualified objects precede Return")
    historical=restore_original_guard14_quarantine(m,imports)
    row=d["accepted"];raw={k:member(item) for k,item in d["type_evidence"].items()}
    qualified_raw=member(d["qualification"]);qualified=json.loads(qualified_raw)
    audit=json.loads(raw["receipt"]);entry=json.loads(raw["entry"])
    require(row["module"]==historical["module"] and row["source"]==historical["source"] and
            row["object"]==historical["object"] and
            row["status"]=="ACTUAL_ORIGINAL_SOURCE_AND_CORRECTED_IMPORTED_TYPES_PASS" and
            row["original_source_run"]==d["original_source_run"] and row["corrected_type_run"]==run and
            row["source_compiler_invocations"]==1 and row["provider_compiler_invocations"]==0 and
            historical["status"]=="QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT" and historical["ready"] is False and
            historical["original_qualified_receipt"]["status"]=="IMPORT_TYPE_AUDIT_REJECTED",
            "Historical failed audit remains distinct from the later successful audit")
    require(d["qualification"]["pin"]==row["current_qualification"]["receipt"] and
            qualified==row["current_qualification"]["whole"]==b["quarantined_object_qualification"] and
            qualified["status"]=="PASS" and qualified["ready"] is True and
            qualified["source"]==row["source"] and qualified["object"]==row["object"] and
            qualified["original_qualified_receipt"]==historical["original_qualified_receipt"] and
            qualified["descriptor"]==d["original_quarantine_descriptor"] and
            qualified["historical_qualification_overwritten"] is False and
            all(qualified[k]==0 for k in ("original_proof_recompilations","proof_source_compiler_invocations",
                "provider_source_compiler_invocations","original_endpoint_requests")) and
            qualified["corrected_imported_type_audit"]==audit and b["imported_type_audit_results"]==[audit],
            "Actual Guard15 same-object qualification, without replay or historical overwrite")
    require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
            audit["source"]==d["historical_driver_descriptor"]["source"]==row["public_types"]["source"] and
            audit["public_type_count"]==row["public_types"]["count"]==10 and
            audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
            audit["separate_official_object_checker"] is False and
            row["public_types"]["status"]=="PASS" and row["public_types"]["original_run"]==run and
            audit["printed_axioms"]==row["public_types"]["audits"]==row["source_audits"] and
            len(audit["printed_axioms"])==8,"Actual ten-type/eight-audit PASS receipt")
    check(raw["source"],audit["source"],"Original corrected driver")
    check(raw["stdout"],audit["stdout"],"Original passed imported-type stdout")
    check(raw["stderr"],audit["stderr"],"Original passed imported-type stderr")
    require(raw["stderr"]==b"" and
            audits(raw["stdout"].decode("utf-8"),d["historical_driver_descriptor"]["audits"])==audit["printed_axioms"] and
            entry["source"]==audit["source"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
            entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
            "Exact passed driver bytes, ordered axioms and original entry")
    old_descriptor=json.loads(get_blob(d["original_quarantine_descriptor"]))
    require(imports_of(get_blob(row["source"]))==old_descriptor["original_subject"]["imports"] and
            all(name in ready or name in OFFICIAL_SDK_MODULES for name in old_descriptor["original_subject"]["imports"]),
            "Same exact source dependencies already copied")
    for name in old_descriptor["original_subject"]["imports"]:
        if name in ready:
            check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                  ready[name]["object"],"Unchanged restored Return dependency "+name)
    dest=imports/(row["module"].replace(".","/")+".olean")
    check(dest.read_bytes(),row["object"],"Copied exact original Guard14 object qualified in Guard15")
    folder=OUT/"restored_53";folder.mkdir(exist_ok=False)
    for kind,data in raw.items():
        (folder/("ORIGINAL_TYPE_"+kind.upper()+".txt")).write_bytes(data)
    (folder/"ORIGINAL_QUALIFIED_RECEIPT.json").write_bytes(qualified_raw)
    record={"module":row["module"],"source":row["source"],"object":row["object"],
        "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_source_run":d["original_source_run"],
        "original_type_run":run,"original_receipt":row["member_pins"]["receipt"],
        "historical_rejected_qualification":row["member_pins"]["qualified_receipt"],
        "qualified_receipt":d["qualification"]["pin"],"imported_type_receipt":d["type_evidence"]["receipt"]["pin"],
        "original_inventory":d["inventory"],"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"historical_registry_or_ledger_writes":0}
    save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
    ready[row["module"]]={"source":row["source"],"object":row["object"],"index":53,
        "origin":"ORIGINAL_GUARD14_OBJECT_QUALIFIED_GUARD15_COPIED"}
    require(len(ready)==54 and sum(x["object"]["bytes"] for x in ready.values())==42338552,
            "Fifty-four exact qualified provider objects")
    save(OUT/"RESTORED_GUARD15_CACHE.json",{"status":"ORIGINAL_RETURN_OBJECT_AND_PASSED_TYPE_RECEIPT_COPIED",
        "descriptor":m["guard15_restoration"],"rows":[record],"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    return ready,[record]

def restore_original_guard16_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard16_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD17_EXACT_GUARD16_PASS_RESTORATION_V1" and
            d["status"]=="COPY_FIVE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact five-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":53001143093,"job_id":164107368546,
                  "head":"778911abb987b9c3b064533dc154cd1f4640f802","attempt":1},
            "Exact completed Guard16 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_ORIGINAL_GUARD16_STREAM_INVENTORY_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_log":1,"artifact_metadata":1} and
            inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==811 and
            inventory["chunk_count"]==932 and
            sum(x["pin"]["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==6679597,
            "Complete authenticated original811-member custody")
    require(review["schema"]=="P196_ROOT_GUARD16_NATIVE_REVIEW_V1" and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==158 and
            all(x["pass"] is True for x in review["checks"]) and
            review["source_invocations"]==7 and review["type_invocations"]==5 and
            review["provider_replay"]==review["original_source_replay"]==0 and
            review["accepted"]==[r["module"] for r in d["rows"]] and
            review["source_failed"]==[r["module"] for r in d["original_failed"]] and
            review["type_held"]==[] and review["uninvoked"]==[] and
            review["accepted_public_types"]==53 and review["clean_source_audits"]==44 and
            acceptance["schema"]=="P196_ROOT494839_GUARD16_ACCEPTED_FIVE_V1" and
            acceptance["status"]=="FIVE_ACTUAL_FULL_PASSES_TWO_MEASURED_SOURCE_FAILURES" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"prior_providers":54,"new_providers":5,"total_providers":59,
                "new_object_bytes":2777352,"total_object_bytes":45115904,
                "new_source_audits":44,"total_source_audits":536,
                "new_public_types":53,"total_public_types":520,"held_objects":0} and
            len(acceptance["accepted"])==5 and acceptance["failed"]==d["original_failed"] and
            len(d["original_failed"])==2 and acceptance["held"]==d["original_held"]==[] and
            acceptance["uninvoked"]==d["original_uninvoked"]==[],
            "Root exact five qualified admissions; two failed sources remain excluded")
    indexed={x["path"]:x["pin"] for x in inventory["files"]}
    require(len(indexed)==811,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard16 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==list(range(7)) and
            [r["status"] for r in b["results"]]==["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED"] and
            b["uninvoked"]==d["original_uninvoked"]==[] and
            all(b["results"][i]["original"]["status"]=="REJECTED" and
                b["results"][i]["usable_fresh_object"] is False and
                b["results"][i]["source"]==d["original_failed"][j]["source"]
                for j,i in enumerate([1,6])) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==7 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==54 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==5 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==54 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==5,
            "Preserved actual Guard16 five qualified passes and two rejected source identities")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==54 and len(d["rows"])==5 and
            [x["restored_index"] for x in d["rows"]]==list(range(54,59)) and
            [x["index"] for x in d["rows"]]==[0,2,3,4,5] and
            [x["module"] for x in d["rows"]]==[original["build_order"][i]["module"] for i in [0,2,3,4,5]] and
            all(x["module"] not in ready for x in d["original_failed"]),
            "Exact five suppliers after fifty-four prior objects; failed modules excluded")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]=={k:row["source"][k] for k in ("git_blob","bytes","sha256")} and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                {k:row["type_descriptor"]["source"][k] for k in ("git_blob","bytes","sha256")}==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD16_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD16_SOURCE_BUILD"}},
                "Exact original Guard16 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==59 and len(restored)==5 and
            sum(r["object"]["bytes"] for r in restored)==2777352 and
            sum(r["object"]["bytes"] for r in ready.values())==45115904 and
            sum(r["source_audit_count"] for r in d["rows"])==44 and
            sum(r["imported_public_type_count"] for r in d["rows"])==53 and
            all(x["module"] not in ready for x in d["original_failed"]),
            "Fifty-nine exact copied providers; rejected original sources remain excluded")
    save(OUT/"RESTORED_GUARD16_CACHE.json",{"status":"FIVE_GUARD16_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard16_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_original_guard17_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard17_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD18_EXACT_GUARD17_PASS_RESTORATION_V1" and
            d["status"]=="COPY_THREE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact three-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":53006821258,"job_id":164126485213,
                  "head":"0da61a994bdb8a99d6bad212e0fc06e63223b992","attempt":1},
            "Exact completed Guard17 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT_RECOVERED_ORIGINAL_GUARD17_STREAM_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_logs":1,"artifact_metadata":1} and
            inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==842 and
            inventory["chunk_count"]==906 and
            sum(x["pin"]["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==5210355,
            "Complete authenticated original842-member custody")
    require(review["schema"]=="P196_ROOT_GUARD17_NATIVE_REVIEW_V1" and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==129 and
            all(x["pass"] is True for x in review["checks"]) and
            review["source_invocations"]==4 and review["type_invocations"]==3 and
            review["provider_replay"]==review["original_source_replay"]==0 and
            review["accepted"]==[r["module"] for r in d["rows"]] and
            review["source_failed"]==[r["module"] for r in d["original_failed"]] and
            review["type_held"]==[] and review["uninvoked"]==[] and
            review["accepted_public_types"]==37 and review["clean_source_audits"]==29 and
            acceptance["schema"]=="P196_ROOT_GUARD17_ACCEPTED_FRESH_OBJECTS_V1" and
            acceptance["status"]=="THREE_SOURCE_AND_TYPE_PASSES_ONE_SOURCE_FAILURE" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"prior_qualified_objects":59,"prior_object_bytes":45115904,
                "accepted_fresh_objects":3,"accepted_fresh_bytes":1136304,
                "qualified_pool_objects":62,"qualified_pool_bytes":46252208,
                "accepted_source_audits":29,"accepted_public_types":37,
                "qualified_pool_source_audits":565,"qualified_pool_public_types":557,
                "actual_source_invocations":4,"actual_imported_type_invocations":3} and
            len(acceptance["accepted"])==3 and acceptance["failed"]==d["original_failed"] and
            len(d["original_failed"])==1 and acceptance["held"]==d["original_held"]==[] and
            acceptance["uninvoked"]==d["original_uninvoked"]==[],
            "Root exact three qualified admissions; one failed source remains excluded")
    indexed={x["path"]:x["pin"] for x in inventory["files"]}
    require(len(indexed)==842,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard17 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==list(range(4)) and
            [r["status"] for r in b["results"]]==["PASS","PASS","REJECTED","PASS"] and
            b["uninvoked"]==d["original_uninvoked"]==[] and
            all(b["results"][i]["original"]["status"]=="REJECTED" and
                b["results"][i]["usable_fresh_object"] is False and
                b["results"][i]["source"]==d["original_failed"][j]["source"]
                for j,i in enumerate([2])) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==4 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==59 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==3 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==59 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3,
            "Preserved actual Guard17 three qualified passes and one rejected source identity")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==59 and len(d["rows"])==3 and
            [x["restored_index"] for x in d["rows"]]==list(range(59,62)) and
            [x["index"] for x in d["rows"]]==[0,1,3] and
            [x["module"] for x in d["rows"]]==[original["build_order"][i]["module"] for i in [0,1,3]] and
            all(x["module"] not in ready for x in d["original_failed"]),
            "Exact three suppliers after fifty-nine prior objects; failed module excluded")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]=={k:row["source"][k] for k in ("git_blob","bytes","sha256")} and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                {k:row["type_descriptor"]["source"][k] for k in ("git_blob","bytes","sha256")}==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD17_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD17_SOURCE_BUILD"}},
                "Exact original Guard17 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==62 and len(restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==1136304 and
            sum(r["object"]["bytes"] for r in ready.values())==46252208 and
            sum(r["source_audit_count"] for r in d["rows"])==29 and
            sum(r["imported_public_type_count"] for r in d["rows"])==37 and
            all(x["module"] not in ready for x in d["original_failed"]),
            "Sixty-two exact copied providers; rejected original source remains excluded")
    save(OUT/"RESTORED_GUARD17_CACHE.json",{"status":"THREE_GUARD17_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard17_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored

def restore_root361_qualified_providers(m,imports,prior_ready):
    component=m["root361_copy"]
    require(len(prior_ready)==62 and
            sum(row["object"]["bytes"] for row in prior_ready.values())==46252208,
            "Exact native pool before isolated Root361 restoration")
    helper_raw=get_blob(component["helper"])
    helper_path=OUT/"ROOT361_COPY_HELPER.py"
    with helper_path.open("xb") as stream:
        stream.write(helper_raw)
    namespace={"__name__":"p196_root361_copy_only","__file__":str(helper_path)}
    exec(compile(helper_raw.decode("utf-8"),str(helper_path),"exec"),namespace)
    entry=namespace[component["entry_function"]]
    copy_root=OUT.parent/("original-guard18-root361-copy-"+os.environ["GITHUB_RUN_ID"])
    try:
        updated,rows=entry(component["descriptor"],imports,prior_ready,copy_root,
                           get_blob,api_json,download,TOKEN)
    finally:
        original_evidence=copy_root/"evidence"
        if original_evidence.is_dir():
            retained=OUT/"root361_copy_evidence"
            shutil.copytree(original_evidence,retained)
            emit_cloud_files(retained)
    require(len(rows)==21 and len(updated)==83 and
            sum(row["object"]["bytes"] for row in rows)==8934672 and
            sum(row["object"]["bytes"] for row in updated.values())==55186880 and
            all(updated[name]==row for name,row in prior_ready.items()) and
            all(updated[row["module"]]["new_full_public_type_audits"]==0 for row in rows),
            "Exact21 copied original objects with no widened public-type scope")
    for name,row in prior_ready.items():
        check((imports/(name.replace(".","/")+".olean")).read_bytes(),row["object"],
              "Original native object unchanged after external copy "+name)
    carriers=OUT/"root361_object_carriers"
    carriers.mkdir(exist_ok=False)
    for row in rows:
        raw=check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),
                  row["object"],"Exact Root361 object before carrier retention "+row["module"])
        dest=carriers/(row["module"]+".olean")
        with dest.open("xb") as stream:
            stream.write(raw);stream.flush();os.fsync(stream.fileno())
        dest.chmod(0o444)
        check(dest.read_bytes(),row["object"],"Exact retained Root361 object carrier "+row["module"])
    return updated,rows

def main():
    OUT.mkdir(exist_ok=False);INPUTS.mkdir(exist_ok=False)
    a=activation_guard();m=validate_inputs(a)
    imports=OUT.parent/("original-guard18-restored-cache-"+os.environ["GITHUB_RUN_ID"])
    imports.mkdir(exist_ok=False)
    ready,restored=restore_original_guard1(m,imports)
    ready,additional=restore_original_guard2_passes(m,imports,ready)
    restored.extend(additional)
    ready,third=restore_original_guard3_passes(m,imports,ready)
    restored.extend(third)
    ready,fourth=restore_original_guard4_passes(m,imports,ready)
    restored.extend(fourth)
    ready,sixth=restore_original_guard6_passes(m,imports,ready)
    restored.extend(sixth)
    ready,seventh=restore_original_guard7_passes(m,imports,ready)
    restored.extend(seventh)
    ready,eighth=restore_original_guard8_passes(m,imports,ready)
    restored.extend(eighth)
    ready,ninth=restore_original_guard9_passes(m,imports,ready)
    restored.extend(ninth)
    ready,tenth=restore_original_guard10_passes(m,imports,ready)
    restored.extend(tenth)
    ready,eleventh=restore_original_guard11_passes(m,imports,ready)
    restored.extend(eleventh)
    ready,twelfth=restore_original_guard12_passes(m,imports,ready)
    restored.extend(twelfth)
    ready,thirteenth=restore_original_guard13_passes(m,imports,ready)
    restored.extend(thirteenth)
    ready,fourteenth=restore_original_guard14_passes(m,imports,ready)
    restored.extend(fourteenth)
    ready,fifteenth=restore_original_guard15_return(m,imports,ready)
    restored.extend(fifteenth)
    ready,sixteenth=restore_original_guard16_passes(m,imports,ready)
    restored.extend(sixteenth)
    ready,seventeenth=restore_original_guard17_passes(m,imports,ready)
    restored.extend(seventeenth)
    native_restored=list(restored)
    ready,external_restored=restore_root361_qualified_providers(m,imports,ready)
    restored.extend(external_restored)
    require(len(ready)==len(restored)==83 and len(native_restored)==62 and len(external_restored)==21 and
            sum(r["object"]["bytes"] for r in restored)==55186880,"Exact combined83-object cache with original scopes")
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
                                         "index":index,"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"}
            if target["role"]=="dependency_cache_rebuild":
                old=target["historical_reference"]["object"]
                final["historical_object_reference"]=old
                final["fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)
                final["fresh_receipt_scope"]="NEW_ISOLATED_DEPENDENCY_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"
        save(OUT/("source_"+str(index))/"QUALIFIED_RECEIPT.json",final)
        emit_cloud_files(OUT/("source_"+str(index)));results.append(final)
    dependency_calls=sum(r["original"]["dependency_cache_compiler_invocations"] for r in results)
    new_calls=sum(r["original"]["new_guard_source_compiler_invocations"] for r in results)
    require(dependency_calls==0 and len(results)+len(uninvoked)==m["counts"]["new_guard_sources"],"No dependency source entry")
    save(OUT/"FRESH_CACHE_MANIFEST.json",{"schema":"P196_ORIGINAL_GUARD18_FRESH_CACHE_V1",
        "historical_dependency_authority":m["historical_dependency_authority"],
        "prior_fresh_object_restoration":m["restoration"],
        "guard2_pass_object_restoration":m["guard2_restoration"],
        "guard3_pass_object_restoration":m["guard3_restoration"],
        "guard4_pass_object_restoration":m["guard4_restoration"],
        "guard6_pass_object_restoration":m["guard6_restoration"],
        "guard7_pass_object_restoration":m["guard7_restoration"],
        "guard8_pass_object_restoration":m["guard8_restoration"],
        "guard9_pass_object_restoration":m["guard9_restoration"],
        "guard10_pass_object_restoration":m["guard10_restoration"],
        "guard11_pass_object_restoration":m["guard11_restoration"],
        "guard12_pass_object_restoration":m["guard12_restoration"],
        "guard13_pass_object_restoration":m["guard13_restoration"],
        "guard14_pass_object_restoration":m["guard14_restoration"],
        "guard15_pass_object_restoration":m["guard15_restoration"],
        "guard16_pass_object_restoration":m["guard16_restoration"],
        "guard17_pass_object_restoration":m["guard17_restoration"],
        "root361_copy":m["root361_copy"],"root361_restored_rows":external_restored,
        "root361_objects_copied":21,"root361_new_full_public_type_audits":0,
        "native_restored_rows":native_restored,"restored_rows":restored,
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "prior_same_object_qualification_copied":1,"prior_ready_object_count":83,"dependency_compiler_invocations":0,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "rows":[],"copied_dependency_count":83,
        "verified_new_guard_objects":[{"module":t["module"],"fresh":ready[t["module"]]}
            for t in m["build_order"] if t["module"] in ready],
        "historical_objects_copied":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"BATCH_RECEIPT.json",{"schema":"P196_ORIGINAL_GUARD18_COMPLETE_BATCH_V1","task":TASK,
        "selection":m["selection"],"manifest":MANIFEST_PIN,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "head":os.environ["GITHUB_SHA"],"attempt":1,"results":results,"uninvoked":uninvoked,
        "restored_original_cache":restored,"restored_provider_compiler_invocations":0,
        "dependency_cache_compiler_invocations":dependency_calls,"new_guard_source_compiler_invocations":new_calls,
        "source_compiler_invocations":dependency_calls+new_calls,
        "imported_type_audit_compiler_invocations":len(type_results),"imported_type_audit_results":type_results,
        "historical_objects_copied":0,"prior_fresh_objects_copied":len(native_restored),
        "root361_objects_copied":len(external_restored),"root361_restored_original_cache":external_restored,
        "root361_copy":m["root361_copy"],"root361_new_full_public_type_audits":0,
        "quarantined_original_objects_copied":0,"quarantined_original_proof_recompilations":0,
        "historical_guard9_quarantine_qualification":m["prior_guard9_public_type_audits"][0]["qualified_receipt"],
        "historical_guard15_same_object_qualification":m["historical_guard15_same_object_qualification"],
        "prior_same_object_qualification_copied":1,
        "quarantined_imported_type_audit_compiler_invocations":0,
        "prior_passed_type_audit_reexecutions":0,
        "prior_core_public_type_audit":m["prior_core_public_type_audit"]["receipt"],
        "prior_core_public_type_audit_compiler_invocations":0,
        "prior_guard3_public_type_audits":[x["receipt"] for x in m["prior_guard3_public_type_audits"]],
        "prior_guard3_public_type_audit_compiler_invocations":0,
        "prior_guard4_public_type_audits":[x["receipt"] for x in m["prior_guard4_public_type_audits"]],
        "prior_guard4_public_type_audit_compiler_invocations":0,
        "prior_guard6_public_type_audits":[x["receipt"] for x in m["prior_guard6_public_type_audits"]],
        "prior_guard6_public_type_audit_compiler_invocations":0,
        "prior_guard7_public_type_audits":[x["receipt"] for x in m["prior_guard7_public_type_audits"]],
        "prior_guard7_public_type_audit_compiler_invocations":0,
        "prior_guard8_public_type_audits":[x["receipt"] for x in m["prior_guard8_public_type_audits"]],
        "prior_guard8_public_type_audit_compiler_invocations":0,
        "prior_guard9_public_type_audits":[x["receipt"] for x in m["prior_guard9_public_type_audits"]],
        "prior_guard9_public_type_audit_compiler_invocations":0,
        "prior_guard10_public_type_audits":[x["receipt"] for x in m["prior_guard10_public_type_audits"]],
        "prior_guard10_public_type_audit_compiler_invocations":0,
        "prior_guard11_public_type_audits":[x["receipt"] for x in m["prior_guard11_public_type_audits"]],
        "prior_guard11_public_type_audit_compiler_invocations":0,
        "prior_guard12_public_type_audits":[x["receipt"] for x in m["prior_guard12_public_type_audits"]],
        "prior_guard12_public_type_audit_compiler_invocations":0,
        "prior_guard13_public_type_audits":[x["receipt"] for x in m["prior_guard13_public_type_audits"]],
        "prior_guard13_public_type_audit_compiler_invocations":0,
        "prior_guard14_public_type_audits":[x["receipt"] for x in m["prior_guard14_public_type_audits"]],
        "prior_guard14_public_type_audit_compiler_invocations":0,
        "prior_guard15_public_type_audits":[x["receipt"] for x in m["prior_guard15_public_type_audits"]],
        "prior_guard15_public_type_audit_compiler_invocations":0,
        "prior_guard16_public_type_audits":[x["receipt"] for x in m["prior_guard16_public_type_audits"]],
        "prior_guard16_public_type_audit_compiler_invocations":0,
        "prior_guard17_public_type_audits":[x["receipt"] for x in m["prior_guard17_public_type_audits"]],
        "prior_guard17_public_type_audit_compiler_invocations":0,
        "historical_guard10_computational_probe":m["historical_guard10_computational_probe"],
        "historical_registry_or_ledger_writes":0,"automatic_retry_allowed":False,"separate_official_object_checker":False})
    return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1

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
