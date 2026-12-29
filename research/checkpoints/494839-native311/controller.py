#!/usr/bin/env python3
"""Five uninvoked research sources; 190 accepted providers restored without replay."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
BRANCH="research/494839-cp126-source-progress"
WORKFLOW="research-494839-native311-once.yml"
TARGETS=["b5b89bbc2aac8fb3e63c6f4ae686b7a2ef7b7903","2f93395f1ef77cc0a0549e1444b5d19883f7e0b2","8742b631aa6a03db0aa280326859cb08b8b807a7","ca880478bd32a39c147373211af78f3860a397ac","742d90964131a4c2a9325bd3c6727cc40429b631"]
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-native311-originals"
OUT.mkdir(parents=True,exist_ok=False)
TOKEN=os.environ.get("GITHUB_TOKEN","")
API="https://api.github.com/repos/"+REPO
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        if nxt is not None: nxt.remove_header("Authorization")
        return nxt
OPENER=urllib.request.build_opener(SafeRedirect())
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
def request(url,auth=False):
    require(url.startswith("https://"),"HTTPS required")
    headers={"User-Agent":"p196-native311-reviewed","Accept":"application/vnd.github+json"}
    if auth:
        require(urllib.parse.urlsplit(url).hostname=="api.github.com" and bool(TOKEN),"Token host")
        headers["Authorization"]="Bearer "+TOKEN
    return OPENER.open(urllib.request.Request(url,headers=headers),timeout=60)
def api(url):
    with request(url,True) as f: return json.load(f)
def get_blob(pin):
    p=api(API+"/git/blobs/"+pin["git_blob"])
    require(p.get("sha")==pin["git_blob"] and p.get("encoding")=="base64","API blob identity")
    return check(base64.b64decode("".join(p["content"].split()),validate=True),pin,"Git payload")
def download(url,path,pin,auth=False):
    total=0;h=hashlib.sha256()
    with request(url,auth) as src,path.open("xb") as dst:
        while True:
            b=src.read(1048576)
            if not b: break
            total+=len(b);require(total<=pin["bytes"],"Oversize download");h.update(b);dst.write(b)
        dst.flush();os.fsync(dst.fileno())
    require(total==pin["bytes"] and h.hexdigest()==pin["sha256"],"Download identity")
def git(*args): return subprocess.check_output(["git",*args],cwd=HERE,text=True).strip()
def guard(raw,activation):
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository")
    require(os.environ.get("GITHUB_REF_NAME")==BRANCH,"Branch")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push","Push required")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No reruns")
    require(activation.get("target_git_blobs")==TARGETS,"Activation targets")
    require(activation.get("manifest_sha256")==sha(raw),"Activation manifest")
    require(activation.get("root_authorized_original") is True,"Root activation")
    require(activation.get("status")=="ROOT_ACTIVATE_NATIVE09_PATH_REPAIR","Inactive")
    head=git("rev-parse","HEAD")
    require(head==os.environ["GITHUB_SHA"],"Checkout identity")
    require(git("show","-s","--format=%P",head).split()==[activation["expected_plan_parent"]],"Parent")
    root=Path(git("rev-parse","--show-toplevel"))
    changed=git("diff-tree","--no-commit-id","--name-only","-r",head).splitlines()
    require(changed==[str((HERE/"ACTIVATE.json").relative_to(root))],"Only activation may change")
    runs=api(API+"/actions/workflows/"+WORKFLOW+"/runs?branch="+urllib.parse.quote(BRANCH,safe="")+"&per_page=100")
    previous_id=52455611212
    require(activation.get("previous_original_run")==previous_id,"Frozen native07")
    require(runs.get("total_count")==9,"Unexpected prior/concurrent run")
    require({x["id"] for x in runs["workflow_runs"]}=={52448870767,52449393743,52450382738,52451662678,52453517585,52454353619,52456871301,previous_id,int(os.environ["GITHUB_RUN_ID"])},"Run identities")
    failed_id=52456871301
    require(activation.get("previous_controller_run")==failed_id,"Frozen pre-entry failure")
    failed=api(API+"/actions/runs/"+str(failed_id))
    require(failed["status"]=="completed" and failed["conclusion"]=="failure" and failed["run_attempt"]==1,"Controller failure terminal")
    require(failed["head_sha"]=="8044b9a3625dfa1bbff7cc04a850f64e37efda9f","Failed stage identity")
    with request(API+"/actions/jobs/162276135768/logs",True) as stream: failed_log=stream.read(1000000)
    require(blobsha(failed_log)=="840ba3efe15a06718b6dac6f723eabfbcda31721","Pre-entry original log identity")
    import zlib
    failed_records=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in failed_log.decode("utf-8").splitlines() if "P196_CLOUD_CHUNK " in line]
    require(len(failed_records)==1 and failed_records[0]["path"]=="CONTROLLER_FAILURE.json" and failed_records[0]["index"]==0,"Only original failure record")
    failed_raw=zlib.decompress(base64.b64decode(failed_records[0]["data"],validate=True))
    require(blobsha(failed_raw)=="f4c55e59366d5653d58e32458a4f3c6094f87ae6","Pre-entry original failure identity")
    failed_record=json.loads(failed_raw)
    require(failed_record["consumed_sources"]==[] and failed_record["message"]=="Only the five frozen subjects","No mathematical source consumed")
    (OUT/"PREVIOUS_PREENTRY_FAILURE.json").write_bytes(failed_raw)
    previous=api(API+"/actions/runs/"+str(previous_id))
    require(previous["status"]=="completed" and previous["conclusion"]=="success" and previous["run_attempt"]==1,"Previous terminal outcome")
    require(previous["head_sha"]=="74e3cb5b389a9bda9e747908c3bb361a1f09d6b1","Previous source identity")
    with request(API+"/actions/jobs/162271987746/logs",True) as stream: previous_log=stream.read(8000000)
    require(blobsha(previous_log)=="bf9a6424886beea7a2dedb5fa8fbb407a0e5e5a4","Previous original log identity")
    import zlib
    records=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in previous_log.decode("utf-8").splitlines() if "P196_CLOUD_CHUNK " in line]
    chunks=[r for r in records if r["path"]=="BATCH_RECEIPT.json"]
    require(len(chunks)==1 and chunks[0]["index"]==0,"Native07 original batch record")
    batch_raw=zlib.decompress(base64.b64decode(chunks[0]["data"],validate=True))
    require(blobsha(batch_raw)=="258b9500c58537cff3eb34265c2439399e916fda","Native07 receipt identity")
    batch=json.loads(batch_raw)
    require(batch["uninvoked"]==[],"Complete previous invocation")
    require([x["source"]["git_blob"] for x in batch["results"]]==["3412432e704fb7d8960570de90c00c5dfbbaa258","f0a948930c6a2f166d46c8c3259a6b00701e20cb","36742512c3140648e445731f8b1928743496cb69","f54e8c045f0071640839960e753e2d26bbdbd51a","ecf3222d9d6b9a8a5373f98884961653ccba3303"],"Complete consumed identities")
    require([x["status"] for x in batch["results"]]==["PASS"]*5,"Exact original outcomes")
    require(all(x["source"]["git_blob"] not in TARGETS for x in batch["results"]),"No consumed source repeated")
    (OUT/"PREVIOUS_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    save(OUT/"AUTHORIZATION.json",{"owner":"/root","targets":TARGETS,"head":head,
        "plan_parent":activation["expected_plan_parent"],"run_id":os.environ["GITHUB_RUN_ID"],
        "manifest_sha256":sha(raw),"accepted_provider_invocations":0})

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
    a=m["partial_artifact"]
    meta=api(API+"/actions/runs/"+str(a["run_id"])+"/artifacts?per_page=100")
    found=[x for x in meta["artifacts"] if x["id"]==a["artifact_id"]]
    require(len(found)==1 and not found[0]["expired"],"Original artifact unavailable")
    require(found[0]["size_in_bytes"]==a["zip"]["bytes"],"Artifact metadata size")
    require(found[0]["digest"]=="sha256:"+a["zip"]["sha256"],"Artifact digest")
    outer=OUT.parent/("native311-partial-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download(API+"/actions/artifacts/"+str(a["artifact_id"])+"/zip",outer,a["zip"],True)
    inner=outer.with_suffix(".tar.zst")
    with zipfile.ZipFile(outer) as zf:
        names=[x for x in zf.infolist() if Path(x.filename).name==a["inner_name"]]
        require(len(names)==1,"Unique inner archive")
        with zf.open(names[0]) as src,inner.open("xb") as dst: shutil.copyfileobj(src,dst)
    check(inner.read_bytes(),a["inner"],"Partial inner archive")
    wanted={r["provider"]["member"]:r for r in m["providers"] if r["provider"]["kind"]=="original_partial_archive_member"}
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
def strings(x):
    if isinstance(x,str): yield x
    elif isinstance(x,list):
        for v in x: yield from strings(v)
    elif isinstance(x,dict):
        for v in x.values(): yield from strings(v)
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


def zlib_object(row):
    import zlib
    p=row["provider"]
    encoded=b"".join(get_blob(x).strip() for x in p["parts"])
    compressed=check(base64.b64decode(encoded,validate=True),p["compressed"],"Zlib object")
    return check(zlib.decompress(compressed),row["object"],row["module"])
def imports_of(source):
    return [w for line in source.decode("utf-8").splitlines() if line.startswith("import ") for w in line[7:].split()]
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


def restore(m):
    dest = OUT.parent / ("actual-provider-imports-" + os.environ["GITHUB_RUN_ID"])
    dest.mkdir(exist_ok=False)
    old = legacy_objects(m)
    names = {r["module"] for r in m["providers"]}
    require(len(names) == len(m["providers"]) == m["provider_count"],
            "Exact pinned provider count")
    rows = []
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"])) == row["imports"],
                "Accepted source import graph")
        require(all(n == "Std" or n in names for n in row["imports"]),
                "Complete accepted import cone")
        require(row["destination"] == row["module"].replace(".", "/") + ".olean",
                "Canonical module destination")
        p = row["provider"]
        kind = p["kind"]
        if kind == "original_partial_archive_member":
            data = old[row["module"]]
        elif kind == "retained_gzip_carriers":
            data = gzip_object(row)
        elif kind == "retained_zlib_base64_chunks":
            data = zlib_object(row)
        elif kind == "direct_authenticated_git_blob":
            data = check(get_blob(p["object_blob"]), row["object"], row["module"])
        else:
            raise RuntimeError("Unknown exact object transport")
        if p.get("receipt"):
            receipt_raw = get_blob(p["receipt"])
            accepted_receipt_record(row, json.loads(receipt_raw))
            (OUT / (row["module"].replace(".", "__") + ".original.json")).write_bytes(receipt_raw)
        else:
            require(kind == "original_partial_archive_member",
                    "Non-legacy original receipt required")
            require(p["original143"]["source_sha256"] == row["source"]["sha256"] and
                    p["original143"][".olean"]["sha256"] == row["object"]["sha256"] and
                    p["original143"][".olean"]["bytes"] == row["object"]["bytes"],
                    "Legacy accepted source/object binding")
        path = dest / row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()), "Destination escape")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o444)
        rows.append({"module": row["module"], "source": row["source"],
                     "object": row["object"], "mode": "0444", "provider": kind})
    save(OUT / "RESTORE_RECEIPT.json",
         {"status": "EXACT_ACCEPTED_COPIES", "objects": rows,
          "accepted_compiler_invocations": 0, "accepted_kernel_replays": 0})
    return dest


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

EMITTED_CLOUD_FILES=set()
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

def main():
    raw=(HERE/"RESTORE_MANIFEST.json").read_bytes();m=json.loads(raw)
    require([x["source"]["git_blob"] for x in m["subjects"]]==TARGETS,"Only the five frozen subjects")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},"Unchanged limits")
    require(m["provider_count"]==190,"Frozen accepted cone")
    require(len(TARGETS)==5 and len(set(TARGETS))==5,"Unique source identities")
    planned={r["module"] for r in m["providers"]}
    require(not set(TARGETS)&{r["source"]["git_blob"] for r in m["providers"]},"No accepted source reentry")
    for target in m["subjects"]:
        require(target["module"] not in planned,"New module only")
        require(all(n in planned for n in target["imports"]),"Closed topological import graph")
        planned.add(target["module"])
    guard(raw,json.loads((HERE/"ACTIVATE.json").read_bytes()))
    (OUT/"RESTORE_MANIFEST.json").write_bytes(raw)
    lean=install_runtime(m);imports=restore(m);results=[];blocked=[];installed=[]
    available={r["module"] for r in m["providers"]}
    emit_cloud_files(OUT)
    for index,target in enumerate(m["subjects"]):
        missing=[n for n in target["imports"] if n not in available]
        if missing:
            record={"status":"UNINVOKED_MISSING_ACCEPTED_SUPPLIER","module":target["module"],
                    "source":target["source"],"missing_modules":missing,"original_invocations":0}
            blocked.append(record)
            folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
            save(folder/"UNINVOKED.json",record);emit_cloud_files(folder)
            continue
        result=invoke(target,m["limits"],lean,imports,index);results.append(result)
        if result["status"]=="PASS":
            require(result["adoptable_object"] is True,"New supplier adoption")
            obj=OUT/("source_"+str(index))/(target["module"].split(".")[-1]+".olean")
            data=check(obj.read_bytes(),result["candidate_object"],"New audited supplier")
            destination=imports/(target["module"].replace(".","/")+".olean")
            require(destination.resolve().is_relative_to(imports.resolve()),"New destination escape")
            require(not destination.exists(),"Never replace accepted provider")
            destination.parent.mkdir(parents=True,exist_ok=True)
            with destination.open("xb") as f:
                f.write(data);f.flush();os.fsync(f.fileno())
            destination.chmod(0o444)
            available.add(target["module"])
            record={"module":target["module"],"source":target["source"],
                    "object":result["candidate_object"],"audits":result["printed_axioms"],
                    "mode":"0444","accepted_provider_invocations":0}
            installed.append(record)
            save(OUT/("source_"+str(index))/"INSTALLED_SUPPLIER.json",record)
        emit_cloud_files(OUT/("source_"+str(index)))
    save(OUT/"BATCH_RECEIPT.json",{"results":results,"selected_source_count":5,
        "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
        "installed_new_suppliers":installed,
        "accepted_provider_invocations":0,"automatic_reentry_allowed":False})
    emit_cloud_files(OUT)
    return 0 if len(results)==5 and not blocked and all(x["status"]=="PASS" for x in results) else 1
if __name__=="__main__":
    try: sys.exit(main())
    except Exception as exc:
        save(OUT/"CONTROLLER_FAILURE.json",{"error_type":type(exc).__name__,
            "message":str(exc) if isinstance(exc,RuntimeError) else "Controller stopped; preserve evidence and source-consumption state.",
            "consumed_sources":[str(p.relative_to(OUT)) for p in OUT.glob("source_*/SOURCE_CONSUMED.json")],
            "frames":[{"file":Path(f.filename).name,"line":f.lineno,"function":f.name} for f in traceback.extract_tb(exc.__traceback__)],
            "automatic_retry_allowed":False})
        emit_cloud_files(OUT)
        print("Controller stopped. Preserve evidence; no automatic reentry is permitted.",file=sys.stderr)
        sys.exit(2)
