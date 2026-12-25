#!/usr/bin/env python3
"""Retain two original failed-run artifacts. No proof or cache operation."""
import base64, collections, hashlib, io, json, os, pathlib, re, shutil, stat
import subprocess, sys, tarfile, urllib.error, urllib.parse, urllib.request, zipfile

ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-priority8-retention-51729066262"
BIND_PATH = pathlib.Path(os.environ["RUNNER_TEMP"]) / "retention-binding.json"
BIND_RAW = BIND_PATH.read_bytes()
B = json.loads(BIND_RAW)
API = "https://api.github.com/repos/" + B["repository"]
TOKEN = os.environ["GH_TOKEN"]
assert hashlib.sha256(BIND_RAW).hexdigest() == os.environ["BINDING_SHA256"]
assert hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest() == os.environ["SCRIPT_SHA256"]
assert os.environ["GITHUB_REPOSITORY"] == B["repository"]
assert os.environ["GITHUB_REF_NAME"] == B["branch"]
assert os.environ["GITHUB_WORKFLOW_REF"].split("@",1)[0].endswith("/" + B["workflow"])
ROOT.mkdir(exist_ok=False)
OUT = ROOT / "retained"
OUT.mkdir()
FILES = {}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe(name):
    need(isinstance(name,str) and name and "\\" not in name and "\x00" not in name,
         "invalid archive path")
    path=pathlib.PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and str(path)==name,
         "unsafe archive path")
    return path

def retain(name,data):
    relative=safe(name)
    need(name not in FILES,"duplicate retention path")
    path=OUT.joinpath(*relative.parts)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    FILES[name]=pin(data)
    return FILES[name]

def api(path,method="GET",value=None):
    need(path.startswith("/") and "://" not in path,"API path escaped repository")
    raw=None if value is None else encoded(value)
    request=urllib.request.Request(API+path,data=raw,method=method,headers={
        "Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
        "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-retention-only",
        "Content-Type":"application/json"})
    try:
        with urllib.request.urlopen(request,timeout=60) as reply:
            return json.load(reply)
    except urllib.error.HTTPError as error:
        raise RuntimeError("GitHub API request failed: "+str(error.code)) from None

def git_blob(expected):
    response=api("/git/blobs/"+expected["git_blob"])
    need(response["encoding"]=="base64" and response["sha"]==expected["git_blob"],
         "Git blob response differs")
    data=base64.b64decode(response["content"])
    need(pin(data)==expected,"immutable Git bytes differ")
    return data

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None

def download(row):
    metadata=api("/actions/artifacts/"+str(row["id"]))
    need(metadata["id"]==row["id"] and metadata["size_in_bytes"]==row["bytes"]
         and metadata["digest"]=="sha256:"+row["sha256"] and not metadata["expired"],
         "original artifact identity differs")
    need(metadata["workflow_run"]["id"]==B["original_run_id"]
         and metadata["workflow_run"]["head_sha"]==B["source_commit"],
         "artifact belongs to a different source/run")
    retain("api/"+row["name"]+"-artifact.json",encoded(metadata))
    request=urllib.request.Request(API+"/actions/artifacts/"+str(row["id"])+"/zip",headers={
        "Authorization":"Bearer "+TOKEN,"User-Agent":"p196-retention-only"})
    try:
        opener=urllib.request.build_opener(NoRedirect)
        try:
            reply=opener.open(request,timeout=60)
        except urllib.error.HTTPError as error:
            need(error.code in (301,302,303,307,308),"artifact redirect unavailable")
            location=error.headers["Location"]
            need(urllib.parse.urlparse(location).scheme=="https","artifact redirect is not HTTPS")
            # Never forward the GitHub bearer token to the signed storage URL.
            reply=urllib.request.urlopen(urllib.request.Request(location,headers={
                "User-Agent":"p196-retention-only"}),timeout=180)
        path=ROOT/(row["name"]+".zip")
        h=hashlib.sha256();count=0
        with reply, path.open("xb") as target:
            for block in iter(lambda:reply.read(1<<20),b""):
                count+=len(block)
                need(count<=row["bytes"],"artifact exceeds exact byte bound")
                h.update(block);target.write(block)
        need(count==row["bytes"] and h.hexdigest()==row["sha256"],"original ZIP hash differs")
        return path
    except Exception as error:
        if isinstance(error,RuntimeError):
            raise
        raise RuntimeError("original artifact download failed") from None

def zip_inventory(path):
    result={};folded=set();total=0
    with zipfile.ZipFile(path) as archive:
        entries=archive.infolist()
        need(len(entries)<=4096,"too many ZIP members")
        for entry in entries:
            name=entry.filename
            if entry.is_dir():
                safe(name.rstrip("/"))
                continue
            safe(name)
            need(name.casefold() not in folded,"duplicate ZIP member")
            folded.add(name.casefold())
            kind=stat.S_IFMT(entry.external_attr>>16)
            need(kind in (0,stat.S_IFREG),"nonregular ZIP member")
            need(not entry.flag_bits&1 and entry.file_size<=128*(1<<20),
                 "encrypted or oversized ZIP member")
            total+=entry.file_size
            need(total<=1<<30,"ZIP expansion exceeds bound")
            with archive.open(entry) as stream:
                h=hashlib.sha256();count=0
                for block in iter(lambda:stream.read(1<<20),b""):
                    h.update(block);count+=len(block)
            need(count==entry.file_size,"ZIP member length differs")
            result[name]={"bytes":count,"sha256":h.hexdigest()}
        need(archive.testzip() is None,"ZIP CRC failed")
    return result,len(entries)

def upload_blob(data,expected):
    need(pin(data)==expected,"local bytes changed before upload")
    saved=api("/git/blobs","POST",{"content":base64.b64encode(data).decode(),"encoding":"base64"})
    need(saved["sha"]==expected["git_blob"],"created Git blob differs")
    need(git_blob(expected)==data,"created Git blob readback differs")

def parts(path,row,members):
    rows=[];whole=hashlib.sha256();size=0
    with path.open("rb") as stream:
        index=0
        for data in iter(lambda:stream.read(B["part_bytes"]),b""):
            name="parts/"+row["name"]+"/"+format(index,"03d")+".bin"
            record=dict(retain(name,data),index=index,path=name)
            rows.append(record);whole.update(data);size+=len(data);index+=1
    need(size==row["bytes"] and whole.hexdigest()==row["sha256"],"part roundtrip hash differs")
    return {"name":row["name"],"original_artifact_id":row["id"],"original_role":row["name"],
            "zip_bytes":size,"zip_sha256":whole.hexdigest(),"zip_members":members,"parts":rows}

def inspect_partial(path,inventory,cfg):
    with zipfile.ZipFile(path) as archive:
        read=archive.read
        identity=json.loads(read("artifact-source.json"))
        need(identity["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and identity["source_commit"]==B["source_commit"]
             and identity["inputs_sha256"]==B["inputs"]["sha256"],
             "original partial identity differs")
        env=identity["environment"]
        need(env["GITHUB_RUN_ID"]==str(B["original_run_id"])
             and env["GITHUB_RUN_ATTEMPT"]==str(B["original_run_attempt"])
             and identity["acceptance_inferred"] is False
             and identity["ledger_modified"] is False,"original environment/label differs")
        need(identity["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"],
             "original151 source closure differs")
        need(len(cfg["preservation_import_closure_sha256"])==B["original_preservation_source_count"]==151,
             "original source count differs")
        needed=set(identity["preserved_files"])|{"artifact-source.json","lake.tar.zst"}
        need(set(inventory)==needed,"partial ZIP member set differs from its original manifest")
        for name,p in identity["preserved_files"].items():
            need(inventory[name]==p,"preserved ZIP member hash differs: "+name)
        need(inventory["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
             "sha256":identity["archive_sha256"]},"inner archive pin differs")
        for module,fingerprint in cfg["preservation_import_closure_sha256"].items():
            name="sources/lean/"+module.replace(".","/")+".lean"
            need(inventory[name]["sha256"]==fingerprint,"original source bytes differ")
        need(pin(read("evidence/INPUTS.json"))=={k:B["inputs"][k] for k in ("bytes","sha256","git_blob")},
             "original configuration bytes differ")
        retain("raw/artifact-source.json",read("artifact-source.json"))
        retain("raw/cache-files.json",read("cache-files.json"))
        for name in sorted(identity["preserved_files"]):
            if name.startswith("evidence/") and not name.endswith(".lean"):
                retain("raw/"+name,read(name))
        cache=json.loads(read("cache-files.json"))
        need(cache["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and cache["ledger"]==".lake/kernel-replay-ok.json","original ledger/partial label differs")
        compressed=ROOT/"original-lake.tar.zst"
        with compressed.open("xb") as target,archive.open("lake.tar.zst") as stream:
            shutil.copyfileobj(stream,target,1<<20)
    expected=cache["files"];seen={};ledger_raw=None
    need(len(expected)<=5000 and sum(p["bytes"] for p in expected.values())<=1<<30,
         "inner archive exceeds bounded retained scope")
    process=subprocess.Popen(["zstd","-q","-d","-c",str(compressed)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in expected and member.name not in seen,
                     "unexpected inner archive member")
                need(member.size==expected[member.name]["bytes"],"inner member length differs")
                stream=tar.extractfile(member)
                need(stream is not None,"inner member unreadable")
                h=hashlib.sha256();count=0;pieces=[]
                with stream:
                    for block in iter(lambda:stream.read(1<<20),b""):
                        h.update(block);count+=len(block)
                        if member.name==cache["ledger"]:
                            pieces.append(block)
                found={"bytes":count,"sha256":h.hexdigest()}
                need(found=={k:expected[member.name][k] for k in ("bytes","sha256")},
                     "inner member byte hash differs")
                need(member.mode==expected[member.name]["source_mode"],"inner member mode differs")
                seen[member.name]=found
                if member.name==cache["ledger"]:
                    ledger_raw=b"".join(pieces)
        need(not process.stdout.read().strip(b"\0"),"nonzero trailing tar bytes")
        need(process.wait()==0 and set(seen)==set(expected),"inner member set differs")
    except BaseException:
        process.kill();process.wait();raise
    need(ledger_raw is not None,"actual serialized ledger absent")
    retain("raw/actual-ledger.json",ledger_raw)
    before=git_blob(B["original_accepted_ledger"])
    ledger_unchanged=ledger_raw==before
    bound=json.loads((OUT/"raw/evidence/w20-downstream-cache-binding.json").read_bytes())
    prebuild=json.loads((OUT/"raw/evidence/w20-prebuild-verification.json").read_bytes())
    resource=json.loads((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes())
    need(prebuild["source_commit"]==resource["source_commit"]==bound["source_commit"]==B["source_commit"],
         "raw receipt source binding differs")
    need(prebuild["inputs_sha256"]==bound["inputs_sha256"]==B["inputs"]["sha256"],
         "raw receipt input binding differs")
    baseline=json.loads(git_blob(B["original_foundation_objects"]))
    need(set(baseline)==set(cfg["expected_existing143_sha256"]),"foundation scope differs")
    foundation_changes={}
    for module,old in baseline.items():
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        for suffix in (".olean",".ilean",".trace"):
            name=stem+suffix
            if seen.get(name)!=old[suffix]:
                foundation_changes[name]={"expected":old[suffix],"actual":seen.get(name)}
    all_output_changes={name:{"expected":{k:p[k] for k in ("bytes","sha256")},"actual":seen.get(name)}
        for name,p in bound["foundation_output_files"].items()
        if seen.get(name)!={k:p[k] for k in ("bytes","sha256")}}
    need(len(bound["foundation_output_files"])==1001,"original foundation output count differs")
    prior=cfg["partial_retry"]
    prior_selected=set(prior["reuse_modules"])
    need(len(prior_selected)==B["original_preserved_selected_objects"]==5
         and len(prior["output_files"])==B["original_preserved_selected_outputs"]==35,
         "original unreplayed selection differs")
    need(bound["unreplayed_reused_objects"]==prior["objects"]
         and bound["prior_unreplayed_object_resources"]==prior["prior_object_resources"]
         and resource["prior_unreplayed_object_resources"]==prior["prior_object_resources"],
         "original five-object cost lineage differs")
    prior_selected_output_changes={name:{"expected":{k:p[k] for k in ("bytes","sha256")},"actual":seen.get(name)}
        for name,p in prior["output_files"].items()
        if seen.get(name)!={k:p[k] for k in ("bytes","sha256")}}
    selected={p[5:-5].replace("/",".") for p in cfg["source_files"]}
    actual_modules={}
    for module,names in cache["modules"].items():
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        if stem+".olean" in seen:
            actual_modules[module]={p:seen[p] for p in names}
    rows=prebuild.get("rows",[])
    outcomes={row["module"]:row["status"] for row in rows}
    need(len(outcomes)==len(rows) and set(outcomes)<=selected,"actual target outcomes malformed")
    active=prebuild.get("active_target")
    summary={"schema":"p196-priority8-original-artifact-intake-v1",
        "status":"ORIGINAL_FAILURE_EVIDENCE_AUTHENTICATED_NOT_ACCEPTANCE",
        "original_run_id":B["original_run_id"],"source_commit":B["source_commit"],
        "original_run_conclusion":"failure","raw_prebuild_status":prebuild["status"],
        "canonical_started":prebuild["canonical_started"],
        "actual_canonical_returncode":resource.get("actual_canonical_returncode"),
        "driver_returncode":resource.get("driver_returncode"),
        "observed_completed_target_statuses":outcomes,
        "observed_status_counts":dict(collections.Counter(outcomes.values())),
        "active_target":active,"selected_without_completed_row":sorted(selected-set(outcomes)),
        "objects_present":len(actual_modules),"new_objects_present":sorted(set(actual_modules)&selected),
        "foundation_three_output_changes":foundation_changes,
        "foundation_all_output_changes":all_output_changes,
        "prior_unreplayed_modules":sorted(prior_selected),
        "prior_unreplayed_output_changes":prior_selected_output_changes,
        "prior_unreplayed_object_resources":resource["prior_unreplayed_object_resources"],
        "same_foundation_costs_as_prebuild":resource["prior_foundation_object_resources"]==bound["prior_object_resources"],
        "actual_ledger_unchanged":ledger_unchanged,"actual_ledger_entries":len(json.loads(ledger_raw)),
        "selected_keys_present_in_actual_ledger":sorted(selected&set(json.loads(ledger_raw))),
        "original_ledger_pin":pin(ledger_raw),"resource_violations":resource.get("violations"),
        "actual_module_totals_seconds":resource.get("module_totals_seconds"),
        "original_resource_receipt_pin":pin((OUT/"raw/evidence/w20-resource-monitor.json").read_bytes()),
        "inner_member_count":len(seen),"source_count":len(cfg["preservation_import_closure_sha256"]),
        "compiler_invoked_by_retention":False,"kernel_replay_invoked_by_retention":False,
        "cache_installed":False,"ledger_modified_by_retention":False,"acceptance_inferred":False}
    retain("INNER_MEMBERS.json",encoded(seen))
    retain("OBJECT_OUTPUTS.json",encoded(actual_modules))
    retain("DIAGNOSTIC_SUMMARY.json",encoded(summary))
    return summary

def subtree(tree,path):
    for segment in pathlib.PurePosixPath(path).parts:
        rows=api("/git/trees/"+tree)["tree"]
        match=[row for row in rows if row["path"]==segment]
        if not match:
            return None
        need(len(match)==1 and match[0]["type"]=="tree","retention directory is not a tree")
        tree=match[0]["sha"]
    return tree

def publish():
    need(subtree(B["source_tree"],B["retention_root"]) is None,
         "retention destination already exists in original source")
    root_record={"schema":"p196-original-failure-artifact-retention-v1",
        "status":"ORIGINAL_FAILURE_BYTES_RETAINED_NOT_ACCEPTANCE",
        "original_source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
        "original_job_id":B["original_job_id"],"retention_job_source":os.environ["GITHUB_SHA"],
        "retention_job_run_id":os.environ["GITHUB_RUN_ID"],
        "original_conclusion":"failure","files":dict(sorted(FILES.items())),
        "retention_root":B["retention_root"],"compiler_invoked":False,"replay_invoked":False,
        "cache_installed":False,"ledger_modified":False,"ref_mutated":False,
        "acceptance_inferred":False}
    retain("RETENTION.json",encoded(root_record))
    elements=[]
    for index,(name,p) in enumerate(sorted(FILES.items()),1):
        raw=OUT.joinpath(*safe(name).parts).read_bytes()
        upload_blob(raw,p)
        elements.append({"path":B["retention_root"]+"/"+name,"mode":"100644",
                         "type":"blob","sha":p["git_blob"]})
        if index%20==0:
            print("Authenticated Git blob readbacks:",index,flush=True)
    tree=api("/git/trees","POST",{"base_tree":B["source_tree"],"tree":elements})["sha"]
    retained_tree=subtree(tree,B["retention_root"])
    need(retained_tree is not None,"created retention tree absent")
    response=api("/git/trees/"+retained_tree+"?recursive=1")
    need(response.get("truncated") is False,"retention tree readback truncated")
    actual={row["path"]:row for row in response["tree"] if row["type"]=="blob"}
    need(set(actual)==set(FILES),"retention file set differs")
    for name,p in FILES.items():
        need(actual[name]["sha"]==p["git_blob"] and actual[name]["size"]==p["bytes"]
             and actual[name]["mode"]=="100644","retention tree blob differs")
    commit=api("/git/commits","POST",{"message":"[skip ci] Retain original failed priority8 artifacts 51729066262",
        "tree":tree,"parents":[B["source_commit"]]})["sha"]
    readback=api("/git/commits/"+commit)
    need(readback["tree"]["sha"]==tree and [p["sha"] for p in readback["parents"]]==[B["source_commit"]],
         "unreferenced retention commit readback differs")
    result={"status":"UNREFERENCED_ORIGINAL_RETENTION_COMMIT_CREATED",
        "commit":commit,"tree":tree,"parent":B["source_commit"],"root":B["retention_root"],
        "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
        "key_receipts":{name:p for name,p in FILES.items()
            if name in ("DIAGNOSTIC_SUMMARY.json","RESTORE_CHECK.json","ARCHIVES.json",
                        "raw/actual-ledger.json","OBJECT_OUTPUTS.json","INNER_MEMBERS.json")
            or name.startswith("raw/evidence/w20-prebuild-logs/")
            or name in ("raw/evidence/w20-resource-monitor.json",
                        "raw/evidence/w20-prebuild-verification.json")},
        "ref_mutated":False,"compiler_invoked":False,"replay_invoked":False,
        "cache_installed":False,"ledger_modified":False,"acceptance_inferred":False}
    (ROOT/"RETENTION_RESULT.json").write_bytes(encoded(result))
    print(json.dumps(result,sort_keys=True),flush=True)
    return result

def main():
    retain("BINDING.json",BIND_RAW)
    retain("retention_only.py",pathlib.Path(__file__).read_bytes())
    original=api("/git/commits/"+B["source_commit"])
    need(original["tree"]["sha"]==B["source_tree"],"original source tree differs")
    run=api("/actions/runs/"+str(B["original_run_id"]))
    need(run["id"]==B["original_run_id"] and run["run_attempt"]==1
         and run["head_sha"]==B["source_commit"] and run["path"]==B["original_workflow"]
         and run["status"]=="completed" and run["conclusion"]=="failure",
         "original completed failed workflow differs")
    job=api("/actions/jobs/"+str(B["original_job_id"]))
    need(job["run_id"]==B["original_run_id"] and job["status"]=="completed"
         and job["conclusion"]=="failure","original failed job differs")
    steps={row["number"]:row for row in job["steps"]}
    need(all(steps[n]["conclusion"]=="success" for n in range(1,19))
         and steps[19]["conclusion"]=="failure"
         and steps[20]["conclusion"]==steps[21]["conclusion"]==steps[29]["conclusion"]=="success",
         "original stage outcomes differ")
    retain("api/original-run.json",encoded(run))
    retain("api/original-job.json",encoded(job))
    cfg_raw=git_blob({k:B["inputs"][k] for k in ("bytes","sha256","git_blob")})
    cfg=json.loads(cfg_raw)
    retain("raw/original-job.log",git_blob(B["original_job_log"]))
    paths={};inventories={};archive_rows=[]
    for row in B["artifacts"]:
        path=download(row)
        inventory,members=zip_inventory(path)
        paths[row["name"]]=path;inventories[row["name"]]=inventory
        retain("ZIP_MEMBERS_"+row["name"]+".json",encoded(inventory))
        archive_rows.append(parts(path,row,members))
        print("Original ZIP authenticated:",row["name"],row["bytes"],row["sha256"],
              "members",members,flush=True)
    retain("ARCHIVES.json",encoded({"schema":"p196-original-actions-zip-parts-v1",
        "original_source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
        "original_status":"failure","archives":archive_rows}))
    retain("reassemble.py",git_blob(B["reassembler"]))
    command=[sys.executable,"-B",str(OUT/"reassemble.py"),"--output",str(ROOT/"reassembled")]
    check=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
    need(check.returncode==0,"original ZIP part reassembly failed")
    retain("RESTORE_CHECK.json",encoded({"schema":"p196-original-zip-restore-check-v1",
        "command":command,"returncode":check.returncode,
        "stdout":check.stdout.decode("utf-8"),"stderr":check.stderr.decode("utf-8"),
        "reassembler":B["reassembler"],"compiler_invoked":False,
        "cache_installed":False,"ledger_modified":False,"acceptance_inferred":False}))
    inspection_error=None
    try:
        summary=inspect_partial(paths["partial"],inventories["partial"],cfg)
        # Duplicate receipt bytes are compared, never substituted for the original partial.
        duplicate_matches={}
        with zipfile.ZipFile(paths["evidence"]) as evidence:
            for name in inventories["evidence"]:
                candidates=[name,"evidence/"+name]
                for partial_name in candidates:
                    if partial_name in inventories["partial"]:
                        need(inventories["evidence"][name]==inventories["partial"][partial_name],
                             "duplicate original evidence differs")
                        duplicate_matches[name]=partial_name
                        break
        retain("DUPLICATE_EVIDENCE.json",encoded(duplicate_matches))
        print(json.dumps(summary,sort_keys=True),flush=True)
    except Exception as error:
        inspection_error=type(error).__name__+": "+str(error)
        retain("INSPECTION_ERROR.json",encoded({"status":"ORIGINAL_ZIPS_AUTHENTICATED_DETAIL_INSPECTION_FAILED",
            "error":inspection_error,"original_bytes_preserved":True,"acceptance_inferred":False}))
    publish()
    if inspection_error:
        raise RuntimeError("Original bytes are retained; detailed inspection needs review: "+inspection_error)

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        (ROOT/"RETENTION_FAILURE.json").write_bytes(encoded({
            "status":"RETENTION_STEP_FAILED","error":type(error).__name__+": "+str(error),
            "compiler_invoked":False,"cache_installed":False,"ledger_modified":False,
            "acceptance_inferred":False}))
        raise
