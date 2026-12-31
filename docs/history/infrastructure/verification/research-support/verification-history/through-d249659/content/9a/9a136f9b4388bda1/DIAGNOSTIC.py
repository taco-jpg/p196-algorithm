"""Read-only bounded diagnostics from the successful capture artifact; no original rerun."""
import base64, hashlib, io, json, os, re, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52967724502
JOB=163995842839
HEAD="edd7ba93cfd251efd53c49d37d1a1c9efe09f15e"
ARTIFACT=18329794046
SIZE=3142500
DIGEST="9969e55d1dbf15bdc72cb102bbbc671107843e5445f9cec49c5876d3f0065bf8"
PLAN_PIN={"bytes":4033,"sha256":"bfd466e7e884d316fecf5901ac53da3435dcef2114c54f041cc2daa6538606a8","git_blob":"550c0924eafb0ac5f76e7ba905d3553c38398153"}
CONTROL="research/checkpoints/root972-hosted646137-diagnostic1/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-hosted646137-diagnostic1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-hosted646137-diagnostic1"
CHUNK_BYTES=6144
MAX_LOG_BYTES=196608
LOG_BYTES=0
API="https://api.github.com/repos/"+REPO
TOKEN=os.environ["GITHUB_TOKEN"]
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}

def need(value,message):
    if not value: raise RuntimeError(message)
def serial(value):
    return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
def pin(data):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def request(path,maximum=2097152):
    need(path.startswith("/") and not path.startswith("//"),"Repository-relative API path required")
    headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
             "X-GitHub-Api-Version":"2022-11-28"}
    req=urllib.request.Request(API+path,headers=headers,method="GET")
    with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as response:
        data=response.read(maximum+1)
    need(len(data)<=maximum,"Repository response bound exceeded")
    return data
def api(path,maximum=2097152): return json.loads(request(path,maximum))
def file_at(path,rev):
    value=api("/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+rev)
    need(value["type"]=="file" and value["encoding"]=="base64","Expected exact control file")
    raw=base64.b64decode(value["content"])
    need(pin(raw)["git_blob"]==value["sha"],"Control byte identity differs")
    return raw,value["sha"]
def read_blob(expected):
    value=api("/git/blobs/"+expected["git_blob"],2*expected["bytes"]+4096)
    need(value["sha"]==expected["git_blob"] and value["size"]==expected["bytes"] and value["encoding"]=="base64","Stored blob envelope differs")
    raw=base64.b64decode("".join(value["content"].split()),validate=True)
    need(pin(raw)==expected,"Stored blob bytes differ")
    return raw
def download():
    """One exact original-artifact GET; no original-job log request or automatic retry."""
    DOWNLOAD_CAPTURE["artifact_api_requests"]+=1
    need(DOWNLOAD_CAPTURE["artifact_api_requests"]==1,"Original artifact request budget exceeded")
    req=urllib.request.Request(API+"/actions/artifacts/"+str(ARTIFACT)+"/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
    try:
        with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
            data=response.read(SIZE+1)
    except urllib.error.HTTPError as exc:
        need(exc.code in (301,302,303,307,308),"Artifact download did not return a redirect")
        url=exc.headers.get("Location","")
        parsed=urllib.parse.urlsplit(url)
        need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid artifact redirect")
        DOWNLOAD_CAPTURE["signed_download_requests"]=1
        # The signed-host request deliberately has no GitHub authorization header.
        with urllib.request.urlopen(urllib.request.Request(url),timeout=180) as response:
            data=response.read(SIZE+1)
    need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")
    return data

def log_record(kind,value):
    global LOG_BYTES
    line="P196_RECOVERY02_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
    size=len(line.encode("utf-8"))+1
    need(size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES,"Recovery log bound exceeded")
    LOG_BYTES+=size
    print(line,flush=True)
def save_local(path,raw):
    target=OUT.joinpath(*PurePosixPath(path).parts)
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open("xb") as output: output.write(raw)
    return pin(raw)
def emit(path,raw):
    p=save_local(path,raw)
    count=max(1,(len(raw)+CHUNK_BYTES-1)//CHUNK_BYTES)
    log_record("FILE_BEGIN",{"path":path,**p,"chunks":count,"chunk_bytes":CHUNK_BYTES})
    for seq in range(count):
        piece=raw[seq*CHUNK_BYTES:(seq+1)*CHUNK_BYTES]
        log_record("CHUNK",{"path":path,"file_sha256":p["sha256"],"sequence":seq,"chunks":count,
            "offset":seq*CHUNK_BYTES,"bytes":len(piece),"sha256":hashlib.sha256(piece).hexdigest(),
            "base64":base64.b64encode(piece).decode("ascii")})
    log_record("FILE_END",{"path":path,**p,"chunks":count})
    return p

def member_pin(reader,item,retain):
    sha=hashlib.sha256()
    git=hashlib.sha1(b"blob "+str(item.file_size).encode()+b"\0")
    count=0
    pieces=[] if retain else None
    with reader.open(item) as stream:
        while True:
            piece=stream.read(65536)
            if not piece: break
            count+=len(piece)
            need(count<=item.file_size,"Member exceeds declared length")
            sha.update(piece)
            git.update(piece)
            if retain: pieces.append(piece)
    need(count==item.file_size,"Member size differs")
    result={"git_blob":git.hexdigest(),"bytes":count,"sha256":sha.hexdigest()}
    return result,b"".join(pieces) if retain else None



def compact(value):
    return (json.dumps(value,ensure_ascii=True,separators=(",",":"))+"\n").encode("utf-8")
def pin3(value):
    return {key:value[key] for key in ("git_blob","bytes","sha256")}
def exact_pin(value):
    need(isinstance(value,dict) and set(value)=={"git_blob","bytes","sha256"},"Exact pin triple required")
    need(type(value["bytes"]) is int and 0<=value["bytes"]<=1048576,"Control payload bound exceeded")
    need(isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) and
         isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"]),"Control hash syntax differs")
    return value
def validate_zip(items,maximum,total):
    need(0<len(items)<=maximum and sum(x.file_size for x in items)<=total,"Archive inventory bound exceeded")
    names={}
    for item in items:
        name=item.filename
        need(item.orig_filename==name and name and len(name.encode("utf-8"))<=2048,"Truncated or excessive member path")
        need("\0" not in name and "\\" not in name and ":" not in name and not name.startswith("/"),"Unsafe archive member path")
        parts=(name[:-1] if item.is_dir() and name.endswith("/") else name).split("/")
        need(all(part not in ("",".","..") for part in parts),"Noncanonical archive member path")
        canonical="/".join(parts)
        need(canonical not in names,"Duplicate archive member")
        mode=item.external_attr>>16
        need(stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR) and not stat.S_ISLNK(mode),"Symlink or special archive member")
        need(not(item.flag_bits&1),"Encrypted archive member")
        need(0<=item.file_size<=16777216 and (not item.is_dir() or item.file_size==0),"Member size or directory length differs")
        need(stat.S_IFMT(mode)!=stat.S_IFDIR or item.is_dir(),"Inconsistent directory mode")
        names[canonical]=item
    for name in names:
        parts=name.split("/")
        for index in range(1,len(parts)):
            parent=names.get("/".join(parts[:index]))
            need(parent is None or parent.is_dir(),"Archive file/parent collision")
    return {item.filename:item for item in items}
def framed(path,raw):
    p=pin(raw)
    count=max(1,(len(raw)+CHUNK_BYTES-1)//CHUNK_BYTES)
    records=[("FILE_BEGIN",{"path":path,**p,"chunks":count,"chunk_bytes":CHUNK_BYTES})]
    for seq in range(count):
        piece=raw[seq*CHUNK_BYTES:(seq+1)*CHUNK_BYTES]
        records.append(("CHUNK",{"path":path,"file_sha256":p["sha256"],"sequence":seq,"chunks":count,
            "offset":seq*CHUNK_BYTES,"bytes":len(piece),"sha256":hashlib.sha256(piece).hexdigest(),
            "base64":base64.b64encode(piece).decode("ascii")}))
    records.append(("FILE_END",{"path":path,**p,"chunks":count}))
    return records
def frame_size(records):
    return sum(len(("P196_RECOVERY02_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))+"\n").encode("utf-8"))
               for kind,value in records)
def visible_line(value):
    return "P196_HOSTED_DIAGNOSTIC "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
def utf8_slices(raw,plan):
    raw.decode("utf-8",errors="strict")
    end=min(len(raw),plan["limits"]["large_head_bytes"])
    while end>0:
        try:
            raw[:end].decode("utf-8",errors="strict")
            break
        except UnicodeDecodeError:
            end-=1
    start=max(end,len(raw)-plan["limits"]["large_tail_bytes"])
    while start<len(raw):
        try:
            raw[start:].decode("utf-8",errors="strict")
            break
        except UnicodeDecodeError:
            start+=1
    return [(0,raw[:end],"head"),(start,raw[start:],"tail")]
def is_diagnostic(name,plan):
    base=PurePosixPath(name).name
    return base in plan["diagnostic_basenames"] or (
        plan["source_consumption_path_fragment"] in name and base==plan["source_git_blob"]+".json")
def diagnostic_order(name,plan):
    base=PurePosixPath(name).name
    priority=plan["diagnostic_basenames"]
    return (priority.index(base) if base in priority else len(priority),name)


def guard():
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_REF")=="refs/heads/main",
         "Only the original main push activation is permitted")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_RUN_NUMBER")=="1",
         "Diagnostic rerun or prior workflow run disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script pin differs")
    plan_raw=read_blob(PLAN_PIN)
    plan=json.loads(plan_raw)
    need(plan["schema"]=="P196_ROOT972_HOSTED646137_DIAGNOSTIC_PLAN_V1","Plan schema differs")
    need(plan["carrier"]=={"run":RUN,"job":JOB,"head":HEAD,"artifact":ARTIFACT,"bytes":SIZE,"sha256":DIGEST},
         "Fixed successful capture identity differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual parent pin required")
    workflow_pin=exact_pin(control["workflow"])
    peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_HOSTED646137_DIAGNOSTIC_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_HOSTED646137_READ_ONLY_DIAGNOSTICS","script":source,
        "workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,"expected_parent":parent,
        "carrier":plan["carrier"],"original":plan["original"],"io_policy":plan["io_policy"]}
    need(control==expected,"Exact immutable diagnostic activation differs")
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event["before"]==parent and event["after"]==trigger and event["ref"]=="refs/heads/main",
         "Event parent/head differs")
    head=api("/git/commits/"+trigger)
    need(head["sha"]==trigger and [p["sha"] for p in head["parents"]]==[parent],"Activation parent differs")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and
         diff["files"][0]["sha"]==control_blob and diff["files"][0]["status"]=="added",
         "Activation must add only its control")
    workflow_raw,_=file_at(WORKFLOW,trigger)
    need(pin(workflow_raw)==workflow_pin,"Workflow pin differs")
    for path,want in [(WORKFLOW,workflow_pin),
                      ("research/checkpoints/root972-hosted646137-diagnostic1/DIAGNOSTIC.py",source),
                      ("research/checkpoints/root972-hosted646137-diagnostic1/PLAN.json",PLAN_PIN)]:
        raw,_=file_at(path,parent)
        need(pin(raw)==want,"Immutable diagnostic stage file differs")
    peer_raw=read_blob(peer_pin)
    peer=json.loads(peer_raw)
    need(peer["status"]=="PASS_HOSTED646137_DIAGNOSTIC_REVIEW" and peer["failed"]==0 and
         peer["script"]==source and peer["workflow"]==workflow_pin and peer["plan"]==PLAN_PIN,
         "Distinct diagnostic review does not bind exact controls")
    for name,raw in [("ACTIVATE.json",control_raw),("PLAN.json",plan_raw),
                     ("PEER.json",peer_raw),("DIAGNOSTIC.py",Path(__file__).read_bytes()),
                     ("WORKFLOW.yml",workflow_raw)]:
        save_local("controls/"+name,raw)
    return plan,source,trigger

def carrier_metadata():
    run_raw=request("/actions/runs/"+str(RUN))
    run=json.loads(run_raw)
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="success","Successful capture run differs")
    jobs_raw=request("/actions/runs/"+str(RUN)+"/jobs?per_page=100")
    jobs=json.loads(jobs_raw)
    selected=[j for j in jobs["jobs"] if j["id"]==JOB]
    need(len(selected)==1 and selected[0]["run_id"]==RUN and selected[0]["head_sha"]==HEAD and
         selected[0]["run_attempt"]==1 and selected[0]["status"]=="completed" and
         selected[0]["conclusion"]=="success","Successful capture job differs")
    artifact_raw=request("/actions/artifacts/"+str(ARTIFACT))
    artifact=json.loads(artifact_raw)
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and
         artifact["digest"]=="sha256:"+DIGEST and artifact["workflow_run"]["id"]==RUN and
         artifact["workflow_run"]["head_sha"]==HEAD,"Successful capture artifact metadata differs")
    return {name:save_local("carrier_metadata/"+name,raw) for name,raw in
        [("RUN.json",run_raw),("JOBS.json",jobs_raw),("ARTIFACT.json",artifact_raw)]}


def inspect_capture(data,plan):
    original=plan["original"]
    with zipfile.ZipFile(io.BytesIO(data)) as outer:
        outer_items=outer.infolist()
        outer_names=validate_zip(outer_items,plan["limits"]["archive_entries"],plan["limits"]["archive_uncompressed_bytes"])
        suffix="archive/HOSTED646137_ORIGINAL.zip"
        matches=[name for name in outer_names if name==suffix or name.endswith("/"+suffix)]
        need(len(matches)==1,"Unique embedded original archive suffix required")
        embedded_name=matches[0]
        prefix=embedded_name[:-len(suffix)]
        def read_outer(name):
            item=outer_names.get(name)
            need(item is not None and not item.is_dir(),"Required capture member absent")
            return member_pin(outer,item,True)
        embedded_pin,embedded=read_outer(embedded_name)
        need(embedded_pin["bytes"]==original["archive_bytes"] and
             embedded_pin["sha256"]==original["archive_sha256"],"Embedded original archive identity differs")
        save_local("archive/HOSTED646137_ORIGINAL.zip",embedded)
        manifest_pin,manifest_raw=read_outer(prefix+"MANIFEST.json")
        summary_pin,summary_raw=read_outer(prefix+"CAPTURE_SUMMARY.json")
        manifest=json.loads(manifest_raw)
        summary=json.loads(summary_raw)
        need(manifest["schema"]=="P196_ROOT972_HOSTED646137_CAPTURE_MEMBERS_V1" and
             summary["schema"]=="P196_ROOT972_HOSTED646137_CAPTURE_SUMMARY_V1","Original capture schema differs")
        for document in (manifest,summary):
            need(document["original_run"]==original["run"] and document["original_job"]==original["job"] and
                 document["original_head"]==original["head"] and document["artifact_id"]==original["artifact"] and
                 document["recovery_run"]==RUN and document["recovery_head"]==HEAD and
                 document["archive"]==embedded_pin and document["native_outcome"]=="NOT_INTERPRETED",
                 "Original capture provenance differs")
            need(document["download"]["artifact_api_requests"]==1 and
                 document["download"]["signed_download_requests"] in (0,1) and
                 document["download"]["automatic_retry"] is False,"Original capture transport receipt differs")
        need(summary["manifest"]==manifest_pin and summary["file_count"]==original["file_count"],
             "Original manifest/summary identity differs")
        need(manifest["original_metadata"]==original["metadata"] and
             manifest["script"]==plan["capture_controls"]["script"],"Original capture control identity differs")
        expected_metadata={**original["metadata"],
            "CAPTURE.py":plan["capture_controls"]["script"],
            "CAPTURE_PLAN.json":plan["capture_controls"]["plan"],
            "CAPTURE_WORKFLOW.yml":plan["capture_controls"]["workflow"]}
        verified_metadata={}
        for name,want in manifest["metadata"].items():
            actual,raw=read_outer(prefix+"metadata/"+name)
            need(actual==want,"Capture metadata identity differs")
            if name in expected_metadata:
                need(actual==expected_metadata[name],"Fixed original metadata/control identity differs")
            verified_metadata[name]=actual
            if name=="CAPTURE_PLAN.json":
                capture_plan=json.loads(raw)
                need(capture_plan["original"]==original and capture_plan["io_policy"]==manifest["io_policy"],
                     "Original capture plan contract differs")
        need(set(expected_metadata)<=set(verified_metadata),"Required capture metadata identity missing")
        save_local("capture_receipts/MANIFEST.json",manifest_raw)
        save_local("capture_receipts/CAPTURE_SUMMARY.json",summary_raw)
        rows=[]
        diagnostics=[]
        records=manifest["members"]
        need(isinstance(records,list) and len({r["name"] for r in records})==len(records),
             "Repeated original manifest member")
        declared={r["name"]:r for r in records}
        with zipfile.ZipFile(io.BytesIO(embedded)) as inner:
            items=inner.infolist()
            inner_names=validate_zip(items,256,33554432)
            need(set(inner_names)==set(declared) and len(items)==summary["entry_count"],
                 "Embedded original inventory differs from capture manifest")
            need(sum(not item.is_dir() for item in items)==original["file_count"],"Original 99-file inventory differs")
            expected_copies={prefix+"original/"+item.filename for item in items if not item.is_dir()}
            actual_copies={name for name,item in outer_names.items()
                           if name.startswith(prefix+"original/") and not item.is_dir()}
            need(actual_copies==expected_copies,"Captured original copy inventory differs")
            for item in sorted(items,key=lambda x:x.filename):
                record=declared[item.filename]
                selected=is_diagnostic(item.filename,plan) and not item.is_dir()
                actual,raw=member_pin(inner,item,selected)
                need(actual==pin3(record) and item.is_dir()==record["is_directory"],"Original member identity differs")
                need(item.CRC==record["zip_crc32"] and item.compress_size==record["compressed_bytes"] and
                     item.compress_type==record["compression"] and item.flag_bits==record["flags"] and
                     item.external_attr==record["external_attr"] and item.header_offset==record["header_offset"] and
                     list(item.date_time)==record["date_time"],"Original ZIP member descriptor differs")
                if item.is_dir():
                    continue
                copied,_=member_pin(outer,outer_names[prefix+"original/"+item.filename],False)
                need(copied==actual,"Original member and captured copy differ")
                index=len(rows)
                rows.append([item.filename,actual["bytes"],actual["sha256"],actual["git_blob"],record["classification"]])
                if selected:
                    full_path="diagnostics/full/"+str(index).zfill(3)+".bin"
                    need(save_local(full_path,raw)==actual,"Preserved full diagnostic identity differs")
                    diagnostics.append({"index":index,"name":item.filename,"pin":actual,
                        "full_local_path":full_path,"raw":raw})
            need(sum(item.file_size for item in items)==summary["original_raw_bytes"],"Original total byte count differs")
        verified={"capture_archive_prefix":prefix,"capture_manifest":manifest_pin,"capture_summary":summary_pin,
            "embedded_original_archive":embedded_pin,"original_metadata":verified_metadata,
            "original_file_count":len(rows),"original_entry_count":len(records),
            "all_original_members_verified_against_manifest":True,"all_original_copies_verified":True,
            "no_original_archive_refetch":True,"native_outcome":"NOT_INTERPRETED"}
        return rows,sorted(diagnostics,key=lambda d:diagnostic_order(d["name"],plan)),verified


def prepare_output(rows,diagnostics,verified,archive_pin,metadata,plan,source,trigger):
    candidates=[]
    omitted=[]
    raw_used=0
    for diagnostic in diagnostics:
        raw=diagnostic["raw"]
        index=diagnostic["index"]
        try:
            raw.decode("utf-8",errors="strict")
        except UnicodeDecodeError:
            omitted.append({"row":index,"reason":"NON_UTF8_FULL_BYTES_PRESERVED"})
            continue
        if len(raw)<=plan["limits"]["full_file_emit_limit"]:
            pieces=[(0,raw,"full")]
        else:
            pieces=utf8_slices(raw,plan)
        if raw_used+sum(len(piece) for _,piece,_ in pieces)>plan["limits"]["selected_diagnostic_bytes"]:
            omitted.append({"row":index,"reason":"SELECTED_RAW_BYTE_BUDGET_FULL_BYTES_PRESERVED"})
            continue
        payloads=[]
        fragments=[]
        for offset,piece,kind in pieces:
            path="selected/"+str(index).zfill(3)+"."+kind+".txt"
            payloads.append((path,piece))
            fragments.append({"path":path,"offset":offset,"kind":kind,**pin(piece)})
        group={"row":index,"original":diagnostic["pin"],"full_local_path":diagnostic["full_local_path"],
               "complete":len(pieces)==1 and pieces[0][2]=="full","fragments":fragments}
        visible=None
        if PurePosixPath(diagnostic["name"]).name in ("ENVELOPE_FAILURE.json","PROCESS_RESULT.json") and len(raw)<=2048:
            visible={"row":index,"original_path":diagnostic["name"],**diagnostic["pin"],
                     "scope":"EXACT_COMPLETE_ORIGINAL_UTF8","utf8_text":raw.decode("utf-8")}
        candidates.append((group,payloads,visible))
        raw_used+=sum(len(piece) for _,piece,_ in pieces)
    availability={name:[i for i,row in enumerate(rows) if PurePosixPath(row[0]).name==name]
                  for name in plan["diagnostic_basenames"]}
    marker=[i for i,row in enumerate(rows) if plan["source_consumption_path_fragment"] in row[0] and
            PurePosixPath(row[0]).name==plan["source_git_blob"]+".json"]
    while True:
        selected=[group for group,_,_ in candidates]
        payloads=[payload for _,group_payloads,_ in candidates for payload in group_payloads]
        visible=[value for _,_,value in candidates if value is not None]
        manifest={"schema":"P196_ROOT972_HOSTED646137_BOUNDED_DIAGNOSTIC_MEMBERS_V1",
            "carrier":plan["carrier"],"capture_archive":archive_pin,"original":plan["original"],
            "verified":verified,"carrier_metadata":metadata,
            "row_fields":["original_path","bytes","sha256","git_blob","classification_from_original_capture"],
            "rows":rows,"diagnostic_basename_rows":availability,"source_consumption_rows":marker,
            "selected":selected,"omitted":omitted,
            "absence_scope":"Absent only from the verified original artifact inventory; no source-entry or native outcome inference.",
            "full_original_archive_local_path":"archive/HOSTED646137_ORIGINAL.zip",
            "full_capture_archive_local_path":"archive/CAPTURE1_SUCCESS.zip",
            "script":source,"plan":PLAN_PIN,"diagnostic_run":int(os.environ["GITHUB_RUN_ID"]),
            "diagnostic_head":trigger,"native_outcome":"NOT_INTERPRETED"}
        manifest_raw=compact(manifest)
        manifest_pin=pin(manifest_raw)
        summary={"schema":"P196_ROOT972_HOSTED646137_BOUNDED_DIAGNOSTIC_SUMMARY_V1",
            "status":"EXACT_ORIGINAL_IDENTITIES_AND_BOUNDED_DIAGNOSTICS",
            "carrier":plan["carrier"],"archive":archive_pin,"embedded_original_archive":verified["embedded_original_archive"],
            "manifest":manifest_pin,"original_file_count":len(rows),
            "emitted_diagnostic_files":len(payloads),"emitted_diagnostic_raw_bytes":sum(len(raw) for _,raw in payloads),
            "complete_diagnostic_rows":[g["row"] for g in selected if g["complete"]],
            "fragmented_diagnostic_rows":[g["row"] for g in selected if not g["complete"]],
            "omitted_diagnostic_rows":omitted,"source_consumption_rows":marker,
            "io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED",
            "log_budget_bytes":MAX_LOG_BYTES,
            "qualification":"No original execution, original archive fetch or job-log request. Fragment offsets refer to exact full originals. Inventory absence does not determine source consumption. Tool transport failure cause remains unknown."}
        summary_raw=compact(summary)
        complete={"manifest":manifest_pin,"summary":pin(summary_raw),"archive":archive_pin,
            "embedded_original_archive":verified["embedded_original_archive"],
            "files":len(payloads)+2,"original_files":len(rows),"io_policy":plan["io_policy"],
            "download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED"}
        framed_payloads=payloads+[("MANIFEST.json",manifest_raw),("RECOVERY_SUMMARY.json",summary_raw)]
        records=[record for path,raw in framed_payloads for record in framed(path,raw)]
        records.append(("COMPLETE",complete))
        visible_bytes=sum(len((visible_line(value)+"\n").encode("utf-8")) for value in visible)
        expected=frame_size(records)+visible_bytes
        if expected<=MAX_LOG_BYTES-4096:
            return framed_payloads,visible,complete,expected
        need(candidates,"Mandatory compact inventory exceeds bounded log budget")
        group,_,_=candidates.pop()
        omitted.append({"row":group["row"],"reason":"LOG_BYTE_BUDGET_FULL_BYTES_PRESERVED"})

def main():
    global LOG_BYTES
    OUT.mkdir(parents=True,exist_ok=False)
    plan,source,trigger=guard()
    metadata=carrier_metadata()
    save_local("DIAGNOSTIC_STARTED.json",compact({"carrier":plan["carrier"],"original":plan["original"],
        "script":source,"plan":PLAN_PIN,"diagnostic_run":int(os.environ["GITHUB_RUN_ID"]),
        "diagnostic_head":trigger,"io_policy":plan["io_policy"],"native_outcome":"NOT_INTERPRETED"}))
    data=download()
    archive_pin=save_local("archive/CAPTURE1_SUCCESS.zip",data)
    rows,diagnostics,verified=inspect_capture(data,plan)
    payloads,visible,complete,expected=prepare_output(rows,diagnostics,verified,archive_pin,metadata,plan,source,trigger)
    save_local("DIAGNOSTIC_LOG_BUDGET.json",compact({"exact_planned_bytes":expected,"limit":MAX_LOG_BYTES,
        "failure_reserve":4096,"diagnostic_files":len(payloads)-2,"python_tests":"NOT_RUN",
        "native_outcome":"NOT_INTERPRETED"}))
    for value in visible:
        line=visible_line(value)
        size=len((line+"\n").encode("utf-8"))
        need(LOG_BYTES+size<=MAX_LOG_BYTES,"Visible diagnostic log budget exceeded")
        LOG_BYTES+=size
        print(line,flush=True)
    for path,raw in payloads:
        emit(path,raw)
    log_record("COMPLETE",complete)
if __name__=="__main__":
    try:
        main()
    except BaseException as error:
        record={"status":"FAILED_DIAGNOSTIC_PRESERVED","error_type":type(error).__name__,
            "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
            "owned_message":str(error)[:500] if type(error) is RuntimeError else None,
            "download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED",
            "original_artifact_download_requests":0,"original_job_log_requests":0,"capture_job_log_requests":0,
            "compiler_calls":0,"provider_calls":0,"runtime_calls":0,"test_calls":0,"target_calls":0,
            "git_writes":0,"automatic_retry":False}
        try:save_local("DIAGNOSTIC_FAILURE.json",compact(record))
        except BaseException:pass
        print("P196_RECOVERY02_STOPPED "+json.dumps(record,separators=(",",":")),flush=True)
        raise SystemExit(1)
