#!/usr/bin/env python3
"""Two specifically authorized measured repairs; accepted providers are restored only."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
BRANCH="research/494839-cp126-source-progress"
WORKFLOW="research-494839-native311-once.yml"
TARGETS=["5db55feef291c4846fed0ca48b136efb480231c0","502b7246f904ec7735734fb74dfb3fbf8c4ddfcc"]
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
    require(activation.get("status")=="ROOT_ACTIVATE_TWO_MEASURED_REPAIRS","Inactive")
    head=git("rev-parse","HEAD")
    require(head==os.environ["GITHUB_SHA"],"Checkout identity")
    require(git("show","-s","--format=%P",head).split()==[activation["expected_plan_parent"]],"Parent")
    root=Path(git("rev-parse","--show-toplevel"))
    changed=git("diff-tree","--no-commit-id","--name-only","-r",head).splitlines()
    require(changed==[str((HERE/"ACTIVATE.json").relative_to(root))],"Only activation may change")
    runs=api(API+"/actions/workflows/"+WORKFLOW+"/runs?branch="+urllib.parse.quote(BRANCH,safe="")+"&per_page=100")
    previous_id=52450382738
    require(activation.get("previous_original_run")==previous_id,"Frozen previous original")
    require(runs.get("total_count")==4,"Unexpected prior/concurrent run")
    require({x["id"] for x in runs["workflow_runs"]}=={52448870767,52449393743,previous_id,int(os.environ["GITHUB_RUN_ID"])},"Run identities")
    previous=api(API+"/actions/runs/"+str(previous_id))
    require(previous["status"]=="completed" and previous["conclusion"]=="failure" and previous["run_attempt"]==1,"Previous run terminal outcome")
    require(previous["head_sha"]=="b36d0a82d58fc3f3a8e20dd2edff39a6af21ec01","Previous source identity")
    with request(API+"/actions/jobs/162254796792/logs",True) as stream: previous_log=stream.read(8000000)
    require(blobsha(previous_log)=="bea223c64d4eeef5cc9ca02d26eeeaf06dc9d4a4","Previous original log identity")
    import zlib
    records=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in previous_log.decode("utf-8").splitlines() if "P196_CLOUD_CHUNK " in line]
    chunks=[r for r in records if r["path"]=="BATCH_RECEIPT.json"]
    require(len(chunks)==1 and chunks[0]["index"]==0,"Original batch record")
    batch_raw=zlib.decompress(base64.b64decode(chunks[0]["data"],validate=True))
    require(blobsha(batch_raw)=="3fde32405921b687dba86742f3b5f2fe978803ae","Previous original receipt identity")
    batch=json.loads(batch_raw)
    require(batch["uninvoked"]==[],"Previous batch complete")
    require([x["source"]["git_blob"] for x in batch["results"]]==["764db3529a6b1a400e04d1976fa44234df9b57b7","eb33de0b90e8e78af90ee5450f76d1064080c17d","c5b4a5ada44ac338514591646e90fb1f61d10cab","10f7a533f658765ff1433c43c7b752c58783f7bb","bdb615499dc9ccfcc5eb265288f3c3f0f2ebc348","bb1b2bf3e552d82c8452b069baa76f74b007079c"],"Complete consumed source identities")
    require([x["status"] for x in batch["results"]]==["REJECTED","REJECTED","PASS","PASS","PASS","PASS"],"Exact prior outcomes")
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
    p=row["provider"];pieces=[];offset=0
    for item in p["parts"]:
        require(item["index"]==len(pieces) and item["offset"]==offset,"Gzip part order")
        carrier=json.loads(get_blob(item["carrier"]));matches=[]
        for s in strings(carrier):
            if len(s)<item["part"]["bytes"]: continue
            try: b=base64.b64decode("".join(s.split()),validate=True)
            except ValueError: continue
            if len(b)==item["part"]["bytes"] and sha(b)==item["part"]["sha256"]: matches.append(b)
        require(len(matches)==1,"Unique authenticated gzip payload")
        pieces.append(check(matches[0],item["part"],"Gzip part"));offset+=len(matches[0])
    compressed=check(b"".join(pieces),p["compressed"],"Gzip object")
    return check(gzip.decompress(compressed),row["object"],row["module"])
def zlib_object(row):
    import zlib
    p=row["provider"]
    encoded=b"".join(get_blob(x).strip() for x in p["parts"])
    compressed=check(base64.b64decode(encoded,validate=True),p["compressed"],"Zlib object")
    return check(zlib.decompress(compressed),row["object"],row["module"])
def imports_of(source):
    return [w for line in source.decode("utf-8").splitlines() if line.startswith("import ") for w in line[7:].split()]
def restore(m):
    dest=OUT.parent/("native311-imports-"+os.environ["GITHUB_RUN_ID"]);dest.mkdir(exist_ok=False)
    old=legacy_objects(m);rows=[]
    names={r["module"] for r in m["providers"]}
    require(len(names)==len(m["providers"])==12,"Exact twelve-object cone")
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"]))==row["imports"],"Accepted import graph")
        require(all(n=="Std" or n in names for n in row["imports"]),"Incomplete import cone")
        p=row["provider"];kind=p["kind"]
        if kind=="original_partial_archive_member": data=old[row["module"]]
        elif kind=="retained_gzip_carriers": data=gzip_object(row)
        elif kind=="retained_zlib_base64_chunks": data=zlib_object(row)
        else: raise RuntimeError("Unknown transport")
        if p.get("receipt"):
            raw=get_blob(p["receipt"]);receipt=json.loads(raw)
            require(receipt["status"]=="PASS","Provider original rejected")
            require((receipt["source_git_blob"] if "source_git_blob" in receipt else receipt["source"]["git_blob"])==row["source"]["git_blob"],"Provider source")
            require((receipt["object_sha256"] if "object_sha256" in receipt else receipt["object"]["sha256"])==row["object"]["sha256"],"Provider raw object")
            (OUT/(row["module"].split(".")[-1]+".original.json")).write_bytes(raw)
        path=dest/row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()),"Destination escape")
        path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data);path.chmod(0o444)
        rows.append({"module":row["module"],"source":row["source"],"object":row["object"],"mode":"0444","provider":kind})
    save(OUT/"RESTORE_RECEIPT.json",{"status":"EXACT_ACCEPTED_COPIES","objects":rows,
        "accepted_compiler_invocations":0,"accepted_kernel_replays":0})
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
    require([x["source"]["git_blob"] for x in m["subjects"]]==TARGETS,"Only the two frozen subjects")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},"Unchanged limits")
    guard(raw,json.loads((HERE/"ACTIVATE.json").read_bytes()))
    (OUT/"RESTORE_MANIFEST.json").write_bytes(raw)
    lean=install_runtime(m);imports=restore(m);results=[]
    for index,target in enumerate(m["subjects"]):
        require(all(n in {r["module"] for r in m["providers"]} for n in target["imports"]),"Selected sources independent")
        result=invoke(target,m["limits"],lean,imports,index);results.append(result)
        emit_cloud_files(OUT/("source_"+str(index)))
    save(OUT/"BATCH_RECEIPT.json",{"results":results,"selected_source_count":2,
        "uninvoked":[x["source"]["git_blob"] for x in m["subjects"][len(results):]],
        "accepted_provider_invocations":0,"automatic_reentry_allowed":False})
    emit_cloud_files(OUT)
    return 0 if len(results)==2 and all(x["status"]=="PASS" for x in results) else 1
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
