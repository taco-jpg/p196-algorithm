#!/usr/bin/env python3
"""Retain only the original failed Fresh4 evidence ZIP; no inner archive or native work."""
import base64, hashlib, json, math, os, pathlib, stat
import subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile
import signal, shutil, tarfile
import email.utils, time

ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-terminal16-leaf4-evidence-51818093897-retention"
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
START = time.monotonic()
RATE = {"last_mutation": 0.0, "not_before": 0.0, "remaining": None, "reset": None, "waited": 0.0}
ALLOWED_HEADERS = ("Retry-After", "X-RateLimit-Limit", "X-RateLimit-Remaining",
                   "X-RateLimit-Used", "X-RateLimit-Reset", "X-RateLimit-Resource",
                   "X-GitHub-Request-Id", "X-Accepted-GitHub-Permissions", "Date")

OUT = ROOT / "retained"
OUT.mkdir()
FILES = {}
INNER_PASS = {"started":False,"completed":False,"member_headers_read":0,
    "new_output_files_read":0,"actual_ledger_bytes_read":False,
    "new_object_keys_computed":0,"prior_output_files_rehashed":0}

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

def save(name, value):
    (ROOT / name).write_bytes(encoded(value))

def selected_headers(headers):
    return {key: headers[key] for key in ALLOWED_HEADERS if headers.get(key) is not None}

def observe_headers(headers):
    selected = selected_headers(headers)
    if "X-RateLimit-Remaining" in selected:
        RATE["remaining"] = int(selected["X-RateLimit-Remaining"])
    if "X-RateLimit-Reset" in selected:
        RATE["reset"] = float(selected["X-RateLimit-Reset"])
    if "Retry-After" in selected:
        value = selected["Retry-After"]
        try:
            end = time.time() + float(value)
        except ValueError:
            end = email.utils.parsedate_to_datetime(value).timestamp()
        RATE["not_before"] = max(RATE["not_before"], end)
    if RATE["remaining"] == 0 and RATE["reset"] is not None:
        RATE["not_before"] = max(RATE["not_before"], RATE["reset"] + 1)
    save("LAST_RATE_HEADERS.json", selected)
    return selected

def bounded_wait(until, reason):
    delay = max(0.0, until - time.time())
    need(RATE["waited"] + delay <= B["maximum_rate_wait_seconds"],
         "observed API backoff exceeds the fixed recovery wait allowance")
    need(time.monotonic() - START + delay + 60 < B["command_wall_limit_seconds"],
         "observed API backoff exceeds the fixed recovery wall allowance")
    if delay:
        record = {"reason": reason, "resume_after_epoch": until, "wait_seconds": delay,
                  "previous_wait_seconds": RATE["waited"]}
        save("RATE_WAIT.json", record)
        print("RECOVERY_RATE_WAIT " + json.dumps(record, sort_keys=True), flush=True)
        RATE["waited"] += delay
        while time.time() < until:
            time.sleep(min(30, max(0.0, until - time.time())))

def before_request(method):
    need(time.monotonic() - START < B["command_wall_limit_seconds"] - 30,
         "recovery command wall allowance exhausted")
    bounded_wait(RATE["not_before"], "observed Retry-After or exhausted-core reset")
    if method == "POST":
        delay = B["minimum_mutation_interval_seconds"] - (time.monotonic() - RATE["last_mutation"])
        if delay > 0:
            time.sleep(delay)
        RATE["last_mutation"] = time.monotonic()

def http_failure(error, method, path):
    body = error.read(131073)
    record = {"method": method, "repository_path": path, "http_status": error.code,
              "response_body": body[:131072].decode("utf-8", errors="replace"),
              "response_body_truncated": len(body) > 131072,
              "response_headers": selected_headers(error.headers),
              "automatic_retry": False, "further_api_requests_allowed": False,
              "original_403_cause": B["original_failure"]["cause"]}
    save("HTTP_ERROR.json", record)
    print("RECOVERY_HTTP_ERROR " + json.dumps(record, sort_keys=True), flush=True)
    raise RuntimeError("GitHub HTTP " + str(error.code) + "; recovery stopped with response evidence") from None

def api(path, method="GET", value=None, global_endpoint=False):
    need(method in ("GET", "POST"), "unapproved API method")
    need(path.startswith("/") and "://" not in path, "API path escaped repository")
    need(all(("/actions/artifacts/" + str(value)) not in path
             for value in B["original_artifact_ids_never_requested"]), "original artifact API request forbidden")
    if global_endpoint:
        need(path == "/rate_limit" and method == "GET", "unapproved global API endpoint")
        url = "https://api.github.com/rate_limit"
    else:
        allowed_get = (path.startswith("/git/blobs/") or path.startswith("/git/trees/")
                       or path.startswith("/git/commits/") or path.startswith("/actions/"))
        need((method == "GET" and allowed_get) or
             (method == "POST" and path in ("/git/blobs", "/git/trees", "/git/commits")),
             "unapproved repository API endpoint")
        need("/git/refs" not in path, "ref mutation is forbidden")
        url = API + path
    before_request(method)
    request = urllib.request.Request(url, data=None if value is None else encoded(value),
        method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-publication-recovery-only"})
    try:
        with urllib.request.urlopen(request, timeout=60) as reply:
            observe_headers(reply.headers)
            return json.load(reply)
    except urllib.error.HTTPError as error:
        http_failure(error, method, path)

def ensure_budget(required):
    need(isinstance(required, int) and required > 0, "invalid API request reserve")
    for attempt in range(2):
        response = api("/rate_limit", global_endpoint=True)
        core = response["resources"]["core"]
        need(required <= core["limit"], "remaining publication exceeds the actual core limit")
        remaining = int(core["remaining"])
        if RATE["remaining"] is not None:
            remaining = min(remaining, RATE["remaining"])
        receipt = {"required": required, "available": remaining, "core": core,
                   "attempt": attempt, "automatic_http_error_retry": False}
        save("RATE_PREFLIGHT.json", receipt)
        print("RECOVERY_RATE_PREFLIGHT " + json.dumps(receipt, sort_keys=True), flush=True)
        if remaining >= required:
            return
        need(attempt == 0, "core allowance remains insufficient after its observed reset")
        bounded_wait(float(core["reset"]) + 1, "insufficient publication allowance at actual core reset")
    raise RuntimeError("API allowance unavailable")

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
    need(metadata["id"]==row["id"] and metadata["name"]==row["artifact_name"]
         and metadata["size_in_bytes"]==row["bytes"]
         and metadata["digest"]=="sha256:"+row["sha256"] and not metadata["expired"],
         "original artifact identity differs")
    need(metadata["workflow_run"]["id"]==B["original_run_id"]
         and metadata["workflow_run"]["head_sha"]==B["source_commit"],
         "artifact belongs to a different source/run")
    retain("api/"+row["name"]+"-artifact.json",encoded(metadata))
    before_request("GET")
    request=urllib.request.Request(API+"/actions/artifacts/"+str(row["id"])+"/zip",headers={
        "Authorization":"Bearer "+TOKEN,"User-Agent":"p196-retention-only"})
    try:
        opener=urllib.request.build_opener(NoRedirect)
        try:
            reply=opener.open(request,timeout=60)
            observe_headers(reply.headers)
        except urllib.error.HTTPError as error:
            if error.code not in (301,302,303,307,308):
                http_failure(error,"GET","/actions/artifacts/"+str(row["id"])+"/zip")
            observe_headers(error.headers)
            location=error.headers["Location"]
            need(urllib.parse.urlparse(location).scheme=="https","artifact redirect is not HTTPS")
            # Never forward the GitHub bearer token to the signed storage URL.
            before_request("GET")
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
    except urllib.error.HTTPError as error:
        http_failure(error,"GET","/original-artifact-storage/"+row["name"])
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
        "acceptance_inferred":False,"inner_archive_opened":INNER_PASS["member_headers_read"]>0,
        "inner_pass":dict(INNER_PASS),"prior_foundation_output_files_rehashed":0,
        "current_object_keys_recomputed":INNER_PASS["new_object_keys_computed"],
        "inspection_scope":B["retention_scope"]}
    retain("RETENTION.json",encoded(root_record))
    for name,p in FILES.items():
        path=OUT.joinpath(*safe(name).parts)
        need(path.is_file() and not path.is_symlink() and path.stat().st_size==p["bytes"],
             "Complete retained file coverage is unavailable before publication: "+name)
    early={"status":"COMPLETE_RETAINED_FILE_MAP_READY_BEFORE_PUBLICATION",
        "retention_root":B["retention_root"],"retention_pin":FILES["RETENTION.json"],
        "base_tree":B["source_tree"],"parent":B["source_commit"],"file_count":len(FILES),
        "all_retained_files_in_confined_backup":True}
    (ROOT/"RETENTION_MANIFEST_READY.json").write_bytes(encoded(early))
    print("RETENTION_MANIFEST_READY "+json.dumps(early,sort_keys=True),flush=True)
    ensure_budget(2*len(FILES)+math.ceil(len(FILES)/100)+80)
    elements=[]
    for index,(name,p) in enumerate(sorted(FILES.items()),1):
        raw=OUT.joinpath(*safe(name).parts).read_bytes()
        upload_blob(raw,p)
        elements.append({"path":B["retention_root"]+"/"+name,"mode":"100644",
                         "type":"blob","sha":p["git_blob"]})
        if index%20==0:
            print("Authenticated Git blob readbacks:",index,flush=True)
    recovery={"status":"ALL_RETENTION_BLOBS_READ_BACK_TREE_PENDING",
        "retention_root":B["retention_root"],"retention_pin":FILES["RETENTION.json"],
        "base_tree":B["source_tree"],"parent":B["source_commit"],"file_count":len(FILES)}
    print("RETENTION_BLOBS_COMPLETE "+json.dumps(recovery,sort_keys=True),flush=True)
    need(B["publication_tree_batch_size"]==100,"fixed tree batch size differs")
    tree=B["source_tree"]
    for start in range(0,len(elements),100):
        tree=api("/git/trees","POST",{"base_tree":tree,"tree":elements[start:start+100]})["sha"]
        progress={"status":"RETENTION_TREE_BATCH_CREATED","tree":tree,
            "completed_elements":min(start+100,len(elements)),"total_elements":len(elements),
            "original_base_tree":B["source_tree"],"retention_pin":FILES["RETENTION.json"]}
        (ROOT/"TREE_BATCH_PROGRESS.json").write_bytes(encoded(progress))
        print("RETENTION_TREE_BATCH "+json.dumps(progress,sort_keys=True),flush=True)
    retained_tree=subtree(tree,B["retention_root"])
    need(retained_tree is not None,"created retention tree absent")
    response=api("/git/trees/"+retained_tree+"?recursive=1")
    need(response.get("truncated") is False,"retention tree readback truncated")
    actual={row["path"]:row for row in response["tree"] if row["type"]=="blob"}
    need(set(actual)==set(FILES),"retention file set differs")
    for name,p in FILES.items():
        need(actual[name]["sha"]==p["git_blob"] and actual[name]["size"]==p["bytes"]
             and actual[name]["mode"]=="100644","retention tree blob differs")
    commit=api("/git/commits","POST",{"message":"[skip ci] Retain original Fresh4 failure evidence only 51818093897",
        "tree":tree,"parents":[B["source_commit"]]})["sha"]
    readback=api("/git/commits/"+commit)
    need(readback["tree"]["sha"]==tree and [p["sha"] for p in readback["parents"]]==[B["source_commit"]],
         "unreferenced retention commit readback differs")
    result={"status":"UNREFERENCED_ORIGINAL_RETENTION_COMMIT_CREATED",
        "commit":commit,"tree":tree,"parent":B["source_commit"],"root":B["retention_root"],
        "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
        "key_receipts":{name:p for name,p in FILES.items()
            if name in ("DIAGNOSTIC_SUMMARY.json","RESTORE_CHECK.json","ARCHIVES.json",
                        "OUTER_ARCHIVE_INDEX.json","PRESERVED_OUTPUT_METADATA.json",
                        "AUTHENTICATION.json","INNER_PASS.json","INNER_MEMBER_HEADERS.json",
                        "NEW_OBJECTS.json","NEW_OBJECT_RESOURCES.json","NEW_OUTPUT_FILES.json",
                        "OBJECT_INVENTORY.json","OBJECT_RESOURCES.json","FAILED_SOURCE_HISTORY.json",
                        "UNREPLAYED_OBJECTS.json","UNREPLAYED_OBJECT_RESOURCES.json",
                        "UNREPLAYED_OUTPUT_FILES.json","CURRENT_FAILED_SOURCE_HISTORY.json",
                        "actual-ledger.json")
            or name.startswith("raw/partial/evidence/w20-prebuild-logs/")
            or name in ("raw/partial/evidence/w20-resource-monitor.json.bin",
                        "raw/partial/evidence/w20-prebuild-verification.json.bin")},
        "ref_mutated":False,"compiler_invoked":False,"replay_invoked":False,
        "cache_installed":False,"ledger_modified":False,"acceptance_inferred":False,
        "inner_archive_opened":INNER_PASS["member_headers_read"]>0,
        "inner_pass":dict(INNER_PASS),"prior_foundation_output_files_rehashed":0,
        "current_object_keys_recomputed":INNER_PASS["new_object_keys_computed"]}
    (ROOT/"RETENTION_RESULT.json").write_bytes(encoded(result))
    print(json.dumps(result,sort_keys=True),flush=True)
    return result


def inspect_evidence(inventory, cfg):
    def exact_member(basename):
        matches=[name for name in inventory if pathlib.PurePosixPath(name).name==basename]
        need(len(matches)==1,"original evidence basename absent or ambiguous: "+basename)
        name=matches[0]
        data=(OUT/"raw"/"evidence"/(name+".bin")).read_bytes()
        need({k:pin(data)[k] for k in ("bytes","sha256")}==inventory[name],
             "retained original receipt differs")
        return json.loads(data),dict(pin(data),original_path=name,
                                     retained_path="raw/evidence/"+name+".bin")
    pre,pre_pin=exact_member("w20-prebuild-verification.json")
    resource,resource_pin=exact_member("w20-resource-monitor.json")
    need(pre["schema"]==B["expected_prebuild_schema"] and pre["source_commit"]==B["source_commit"]
         and pre["inputs_sha256"]==B["inputs"]["sha256"]
         and pre["driver_sha256"]==B["driver"]["sha256"],"original prebuild identity differs")
    need(pre["status"]==B["expected_prebuild_status"] and pre["errors"]==B["expected_prebuild_errors"]
         and pre["canonical_started"] is False and pre["canonical_returncode"] is None,
         "original interrupted status or canonical boundary differs")
    need(pre["prebuild_target_count"]==4 and pre["preserved_foundation_count"]==191
         and pre["preserved_unreplayed_count"]==0 and pre["all_selected_modules_fresh"] is True
         and pre["prebuild_ledger_modified"] is False
         and pre["ledger_before_sha256"]==B["actual_saved_ledger"]["sha256"]
         and pre["mathematical_acceptance_inferred"] is False
         and pre["replay_keys_written_by_driver"] is False,
         "original scope or ledger snapshot differs")
    need(pre["rows"]==[],"unexpected completed native row requires a separately reviewed intake")
    active=pre["active_target"]
    selected={path[len("lean/"):-len(".lean")].replace("/",".")
              for path in B["selected_source_files"]}
    need(isinstance(active,dict) and active["module"] in selected,
         "actual interrupted target is outside the fixed4 source scope")
    need(resource["scope_schema"]==B["expected_resource_scope_schema"]
         and resource["source_commit"]==B["source_commit"]
         and resource["scope_driver_sha256"]==B["driver"]["sha256"]
         and resource["scope_adapter_sha256"]==B["adapter"]["sha256"]
         and resource["monitor_sha256"]==B["original_resource_monitor"]["sha256"]
         and resource["original_monitor_sha256"]==B["original_resource_monitor"]["sha256"]
         and resource["driver_receipt_sha256"]==pre_pin["sha256"],
         "original resource identity differs")
    need(resource["canonical_was_started"] is False
         and resource["actual_canonical_returncode"] is None
         and resource["replay_ledger_modified_by_monitor"] is False
         and resource["invocation_limit_seconds"]==resource["module_limit_seconds"]==1200
         and resource["memory_limit_bytes"]==6442450944,
         "resource canonical boundary or original limits differ")
    module=active["module"]
    invocations=resource["invocations"]
    need(len(invocations)==1 and invocations[0]["kind"]=="compile"
         and invocations[0]["module"]==module,"actual native invocation scope differs")
    totals=resource["module_totals_seconds"]
    need(set(totals)=={module} and isinstance(totals[module],(int,float))
         and math.isfinite(totals[module]) and totals[module]>=0,
         "actual interrupted cost record is incomplete")
    source_path="lean/"+module.replace(".","/")+".lean"
    need(source_path in cfg["source_files"] and cfg["source_files"][source_path]
         ==B["selected_source_files"][source_path],"actual target source pin differs")
    summary={"schema":"p196-leaf4-authenticated-original-evidence-observation-v1",
        "status":"ORIGINAL_OUTER_RECEIPTS_AUTHENTICATED_NOT_OBJECT_ACCEPTANCE",
        "original_source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
        "original_job_id":B["original_job_id"],"prebuild_receipt":pre_pin,
        "resource_receipt":resource_pin,"actual_interrupted_module":module,
        "actual_interrupted_source":B["selected_source_files"][source_path],
        "actual_module_compile_seconds":totals[module],"raw_active_target":active,
        "raw_module_totals_seconds":totals,
        "raw_known_prior_plus_current_module_seconds":resource.get("known_prior_plus_current_module_seconds"),
        "raw_invocations":invocations,"raw_resource_violations":resource["violations"],
        "raw_resource_status":resource["status"],"raw_driver_returncode":resource.get("driver_returncode"),
        "original_prebuild_errors":pre["errors"],"completed_new_build_rows":0,
        "canonical_started":False,"partial_zip_acquired":False,"inner_archive_opened":False,
        "new_object_keys_computed":0,"accepted_payloads_read":0,
        "ledger_bytes_read_or_modified":False,"new_budget_granted":False,"acceptance_inferred":False}
    retain("DIAGNOSTIC_SUMMARY.json",encoded(summary))
    print("ORIGINAL_FRESH4_RAW_DIAGNOSTIC "+json.dumps(summary,sort_keys=True),flush=True)
    return summary

def main():
    ensure_budget(20)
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
    need(set(steps)=={int(n) for n in B["original_step_outcomes"]}
         and all(steps[int(n)]["conclusion"]==status for n,status in B["original_step_outcomes"].items()),
         "original stage outcomes differ")
    retain("api/original-run.json",encoded(run))
    retain("api/original-job.json",encoded(job))
    cfg_raw=git_blob({k:B["inputs"][k] for k in ("bytes","sha256","git_blob")})
    cfg=json.loads(cfg_raw)
    need(cfg["ready"] is True and cfg["counts"]["selected"]=={"modules":4,"projects":4,"endpoints":4}
         and cfg["source_files"]==B["selected_source_files"],"original active source scope differs")
    retain("raw/original-INPUTS.json",cfg_raw)
    retain("raw/original-job.log",git_blob(B["original_job_log"]))
    row=B["artifact"]
    need(row["name"]=="evidence" and row["id"]==17862700694
         and B["original_run_id"]==51818093897,"unexpected original artifact authorization")
    path=download(row)
    inventory,members=zip_inventory(path)
    need(not any(name.endswith((".tar",".tar.zst",".tgz",".tar.gz"))
                 for name in inventory),"unexpected inner archive in evidence ZIP")
    retain("ZIP_MEMBERS_evidence.json",encoded(inventory))
    archive_row=parts(path,row,members)
    retain("ARCHIVES.json",encoded({"schema":"p196-original-actions-zip-parts-v1",
        "original_source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
        "original_status":"failure","archives":[archive_row]}))
    retain("reassemble.py",git_blob(B["reassembler"]))
    records={}
    with zipfile.ZipFile(path) as archive:
        for name,expected in sorted(inventory.items()):
            raw=archive.read(name)
            need({k:pin(raw)[k] for k in ("bytes","sha256")}==expected,
                 "original outer receipt differs after inventory")
            destination="raw/evidence/"+name+".bin"
            records[name]=dict(retain(destination,raw),retention_path=destination)
    retain("OUTER_ARCHIVE_INDEX.json",encoded({"evidence":records}))
    inspection_error=None
    try:
        inspect_evidence(inventory,cfg)
    except Exception as error:
        inspection_error=type(error).__name__+": "+str(error)
        retain("INSPECTION_ERROR.json",encoded({"status":"ORIGINAL_ZIP_AUTHENTICATED_DETAIL_INSPECTION_FAILED",
            "error":inspection_error,"original_bytes_preserved":True,"acceptance_inferred":False}))
    retain("INNER_PASS.json",encoded(dict(INNER_PASS)))
    publish()
    if inspection_error:
        raise RuntimeError("Original evidence retained; detailed interpretation needs review: "+inspection_error)

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        (ROOT/"RETENTION_FAILURE.json").write_bytes(encoded({
            "status":"RETENTION_STEP_FAILED","error":type(error).__name__+": "+str(error),
            "compiler_invoked":False,"cache_installed":False,"ledger_modified":False,
            "inner_pass":dict(INNER_PASS),"acceptance_inferred":False}))
        raise
