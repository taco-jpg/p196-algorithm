#!/usr/bin/env python3
"""Retain original successful34 ZIPs; inspect only compact selected bytes once."""
import base64, hashlib, json, math, os, pathlib, shutil, stat, tarfile
import subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile
import signal, email.utils, time

BIND_PATH = pathlib.Path(os.environ["RUNNER_TEMP"]) / "retention-binding.json"
BIND_RAW = BIND_PATH.read_bytes()
B = json.loads(BIND_RAW)
assert B["scratch_directory"].startswith("w20-") and "/" not in B["scratch_directory"] and "\\" not in B["scratch_directory"]
ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / B["scratch_directory"]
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
    "selected_output_files_read":0,"actual_ledger_bytes_read":False,
    "new_object_keys_computed":0,"reused_object_keys_validated":0,
    "foundation_output_files_rehashed":0,"full_closure_inner_opened":False}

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

def git_read(record):
    return git_blob({key:record[key] for key in ("bytes","sha256","git_blob")})

def byte_pin(value):
    return {key:value[key] for key in ("bytes","sha256")}

def original_json(record, destination):
    raw=git_read(record)
    retain(destination,raw)
    return json.loads(raw)

def bind_prior_evidence(cfg):
    """Read pinned metadata only; retain the exact composed6605 baseline bytes."""
    files=B["original157_files"]
    need(cfg["foundation157"]["union_files"]==files,
         "original foundation157 union pins differ")
    original={}
    for name,record in files.items():
        original[name]=original_json(record,"prior/foundation157/"+name)
    objects=original["OBJECT_INVENTORY.json"]
    costs=original["OBJECT_RESOURCES.json"]
    outputs=original["OUTPUT_FILES.json"]
    ledger=original["COMPOSED_LEDGER.json"]
    need(len(objects)==len(costs)==157 and len(outputs)==1099 and len(ledger)==6605
         and set(objects)==set(costs)==set(cfg["expected_existing157_sha256"]),
         "original157 metadata scope differs")
    raw_ledger=(OUT/"prior/foundation157/COMPOSED_LEDGER.json").read_bytes()
    actual={}
    for name,record in B["original_actual_ledgers"].items():
        actual[name]=original_json(record,"prior/original-ledgers/"+name+".json")
    base=actual["original143"]
    light=actual["light6"];priority=actual["priority8"]
    need(len(base)==6591 and len(light)==6597 and len(priority)==6599
         and all(light.get(m)==k and priority.get(m)==k for m,k in base.items()),
         "three original actual ledgers differ")
    six={m:k for m,k in light.items() if m not in base}
    eight={m:k for m,k in priority.items() if m not in base}
    need(len(six)==6 and len(eight)==8 and not set(six)&set(eight)
         and ledger=={**base,**six,**eight},
         "retained6605 composition is not the exact disjoint original-entry union")
    prior=B["prior_unreplayed"]
    manifest=original_json(prior["retention_manifest"],"prior/unreplayed/RETENTION.json.bin")
    original_json(prior["root_custody_review"],"prior/unreplayed/ROOT_CUSTODY_REVIEW.json")
    records={}
    for name,record in prior["files"].items():
        need(manifest["files"][name]==record,
             "original33 custody manifest file identity differs: "+name)
        records[name]=original_json(record,"prior/unreplayed/"+name)
    full_objects=records["UNREPLAYED_OBJECTS.json"]
    prior_costs=records["UNREPLAYED_OBJECT_RESOURCES.json"]
    prior_outputs=records["UNREPLAYED_OUTPUT_FILES.json"]
    need(len(full_objects)==len(prior_costs)==33 and len(prior_outputs)==231
         and set(full_objects)==set(prior_costs)
         and not set(full_objects)&set(objects)
         and set(full_objects)|set(objects)==set(records["OBJECT_INVENTORY.json"])
         and set(records["OBJECT_RESOURCES.json"])==set(records["OBJECT_INVENTORY.json"]),
         "original33/190 custody metadata scope differs")
    for module in objects:
        need(records["OBJECT_INVENTORY.json"][module]==objects[module]
             and records["OBJECT_RESOURCES.json"][module]==costs[module],
             "original157 record changed in prior190 custody")
    for module,record in full_objects.items():
        need(records["OBJECT_INVENTORY.json"][module]==record
             and records["OBJECT_RESOURCES.json"][module]==prior_costs[module]
             and record["source_sha256"]==cfg["preservation_import_closure_sha256"][module],
             "same original33 source/object/resource record differs")
    origins={}
    for module,row in prior_costs.items():
        origin=row["original_run_id"]
        origins[origin]=origins.get(origin,0)+1
        need(row["actual_object_key"]==full_objects[module]["actual_object_key"]
             and row["official_replay_performed"] is False
             and row["accepted"] is False and row["failed_source_costs_applied"] is False,
             "prior unreplayed record was relabelled")
    need(origins=={51757534685:6,51769738906:13,51777016586:12,51787931614:2},
         "original6+13+12+2 cost origins differ")
    need(all(module not in ledger for module in B["selected_keys"]),
         "selected key existed in original6605 baseline")
    result={"full_objects":full_objects,
        "objects":{module:{key:row[key] for key in
            ("actual_object_key","source_sha256","olean_sha256","trace_sha256")}
            for module,row in full_objects.items()},
        "prior_object_resources":prior_costs,"output_files":prior_outputs,
        "failed_source_history":records["FAILED_SOURCE_HISTORY.json"],
        "reuse_modules":sorted(full_objects),"cost_origins":origins}
    return objects,costs,outputs,raw_ledger,result

def published_receipts():
    tree=subtree(B["receipt_tree"],B["report_root"])
    need(tree is not None,"published receipt directory missing")
    entries={entry["path"]:entry for entry in api("/git/trees/"+tree)["tree"]}
    raws={}
    for name,record in B["raw_receipts"].items():
        entry=entries.get(name,{})
        need(entry.get("type")=="blob" and entry.get("sha")==record["git_blob"]
             and entry.get("size")==record["bytes"] and entry.get("mode")=="100644",
             "published raw receipt path differs: "+name)
        raw=git_read(record)
        retain("raw/published/"+name+".bin",raw)
        raws[name]=raw
    return raws

def authenticate_receipts(raws,cfg,prior_objects,prior_costs,foundation_outputs,prior,cumulative):
    selected=set(B["selected_keys"]); foundation=set(prior_objects); counts=B["expected_counts"]
    need(len(selected)==counts["selected_modules"] and len(foundation)==counts["preserved_foundations"] and not selected&foundation,
         "selected/foundation scope differs")
    need(cfg["source_files"]==B["selected_source_files"]
         and cfg["projects"]==B["selected_projects"]
         and set(cfg["expected_existing157_sha256"])==foundation
         and len(cfg["required_import_closure_sha256"])==counts["selected_import_modules"]
         and set(cfg["preservation_import_closure_sha256"])==foundation|selected,
         "original configuration scope differs")
    bound=json.loads(raws["cache-binding.json"])
    prebuild=json.loads(raws["prebuild-verification.json"])
    resource=json.loads(raws["resource-monitor.json"])
    verify=json.loads(raws["verification.json"])
    source=json.loads(raws["source_manifest.json"])
    need(source=={"base_commit":B["comparison_base_commit"],"source_commit":B["source_commit"],
                  "source_files":B["selected_source_files"]},"published source packet differs")
    need(bound["source_commit"]==prebuild["source_commit"]==resource["source_commit"]==
             verify["source_commit"]==B["source_commit"]
         and bound["inputs_sha256"]==prebuild["inputs_sha256"]==B["inputs"]["sha256"],
         "receipt source/input identity differs")
    need(set(bound["modules"])==selected and bound["source_files"]==B["selected_source_files"]
         and bound["projects"]==B["selected_projects"] and bound["main_base"]==B["comparison_base_commit"]
         and bound["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"]
         and bound["selected_import_closure_sha256"]==cfg["required_import_closure_sha256"],
         "receipt scope/closure differs")
    need(verify["status"]=="passed" and verify["errors"]==[]
         and verify["mode"]=="changed" and verify["base"]==B["comparison_base_commit"]
         and verify["toolchain"]==B["accepted_schema"]["toolchain"]
         and set(verify["requested_build_modules"])==selected
         and set(verify["requested_audit_projects"])==set(B["selected_projects"])
         and set(verify["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"},
         "canonical verification scope/status differs")
    need(set(cfg["preservation_import_closure_sha256"]).issubset(verify["source_modules_sha256"])
         and {m: verify["source_modules_sha256"][m] for m in cfg["preservation_import_closure_sha256"]}
             ==cfg["preservation_import_closure_sha256"],
         "canonical exact191 source map differs")
    for relative,record in B["selected_source_files"].items():
        module=relative[5:-5].replace("/",".")
        need(verify["source_modules_sha256"][module]==record["sha256"],
             "canonical selected source hash differs: "+module)
    need(verify["verification_script_sha256"]==prebuild["canonical_verifier_sha256"]==
             resource["canonical_verifier_sha256"]==bound["preserved_files_sha256"]["tools/verify.py"]
         and verify["verification_support_sha256"]["lean_source.py"]==
             bound["preserved_files_sha256"]["tools/lean_source.py"],
         "original canonical verifier/support bytes differ")
    phases=verify["phases"]; replay=phases["kernel_replay"]
    need(all(phases[name]["status"]=="passed" for name in ("rules","build","kernel_replay","axioms"))
         and phases["build"]["returncode"]==0 and phases["build"]["selected_module_count"]==counts["selected_modules"]
         and replay["accepted_module_keys"]==B["selected_keys"]
         and replay["module_count"]==replay["requested_replay_count"]==counts["selected_modules"]
         and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
         and replay["batch_size"]==1 and replay["errors"]==[]
         and phases["axioms"]["endpoint_entries_checked"]==counts["selected_endpoints"]
         and phases["axioms"]["errors"]==[],"original canonical counts differ")
    audits=verify["endpoint_audits"]
    need(set(audits)==set(B["selected_projects"]),"endpoint project set differs")
    for project,record in B["selected_projects"].items():
        audit=audits[project]
        need(audit["requested"]==record["endpoints"]
             and set(audit["observed_axioms"])==set(record["endpoints"])
             and all(set(axioms)<=set(verify["allowed_axioms"])
                     for axioms in audit["observed_axioms"].values()),
             "original exact endpoint audit differs: "+project)
    reused=set(prior["reuse_modules"]); fresh=selected-reused
    need(fresh==set(B["object_key_validation"]["recompute_only"]),
         "only the exact new Upstream object may be recomputed")
    need(len(reused)==counts["reused_selected_modules"] and len(fresh)==counts["prebuild_modules"]
         and bound["unreplayed_reused_objects"]==prior["objects"]
         and bound["prior_unreplayed_object_resources"]==prior["prior_object_resources"]
         and prebuild["prior_unreplayed_object_resources"]==prior["prior_object_resources"]
         and resource["prior_unreplayed_object_resources"]==prior["prior_object_resources"],
         "reused same-object origins differ")
    need(prebuild["status"]=="CANONICAL_RETURNED_ZERO" and prebuild["phase"]=="complete"
         and prebuild["active_target"] is None and prebuild["errors"]==[]
         and prebuild["canonical_started"] is True and prebuild["canonical_returncode"]==0
         and prebuild["prebuild_target_count"]==counts["prebuild_modules"] and prebuild["preserved_foundation_count"]==counts["preserved_foundations"]
         and prebuild["preserved_unreplayed_count"]==counts["reused_selected_modules"]
         and set(prebuild["preserved_unreplayed_modules"])==reused
         and set(prebuild["canonical_added_ledger_modules"])==selected
         and prebuild["prebuild_ledger_modified"] is False
         and prebuild["replay_keys_written_by_driver"] is False
         and prebuild["all_preserved_outputs_unchanged"] is True
         and prebuild["canonical_selected_outputs_unchanged"] is True,
         "prebuild/canonical order or preservation differs")
    states={module:("preserved-unreplayed" if module in reused else "built-unreplayed")
            for module in selected}
    need(prebuild["module_states"]==states and len(prebuild["rows"])==len(fresh)
         and {row["module"] for row in prebuild["rows"]}==fresh
         and all(row["status"]=="built-unreplayed" and row["capture"]["returncode"]==0
                 and row["capture"]["full_capture"] is True for row in prebuild["rows"])
         and prebuild["canonical_capture"]["returncode"]==0
         and prebuild["canonical_capture"]["full_capture"] is True,
         "actual single build or full captures differ")
    need(resource["status"]=="passed" and resource["violations"]==[]
         and resource["termination"] is None and resource["driver_returncode"]==0
         and resource["actual_canonical_returncode"]==0
         and resource["canonical_was_started"] is True
         and resource["driver_status"]==prebuild["status"]
         and resource["driver_receipt_sha256"]==B["raw_receipts"]["prebuild-verification.json"]["sha256"]
         and resource["scope_driver_sha256"]==prebuild["driver_sha256"]==
             cfg["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and resource["scope_adapter_sha256"]==cfg["support_files"]["gate/prebuild_monitor.py"]["sha256"]
         and resource["monitor_sha256"]==cfg["support_files"]["gate/resource_monitor.py"]["sha256"]
         and resource["original_monitor_file_unchanged"] is True
         and resource["original_resource_observation_and_termination_core_unchanged"] is True
         and resource["replay_ledger_modified_by_monitor"] is False
         and resource["module_limit_seconds"]==resource["invocation_limit_seconds"]==1200
         and resource["memory_limit_bytes"]==6*(1<<30),
         "original continuous resource contract differs")
    need(prebuild["canonical_command"]==resource["canonical_command"]
         and prebuild["canonical_command"][:5]==
             ["python3","tools/verify.py","--changed",B["comparison_base_commit"],"--report-json"]
         and len(prebuild["canonical_command"])==6
         and prebuild["canonical_command"][5].endswith("/w20-downstream-verification.json"),
         "actual unchanged canonical command differs")
    need(bound["prebuild_ledger_sha256"]==prebuild["ledger_before_sha256"]==
             prebuild["precanonical_ledger_sha256"]==B["prior_foundation"]["ledger"]["sha256"]
         and prebuild["ledger_after_sha256"]==B["accepted_schema"]["ledger_file"]["sha256"]
         and bound["prebuild_ledger_entries"]==counts["old_ledger_entries"]
         and bound["no_ledger_keys_synthesized"] is True
         and bound["ledger_modified_by_guard"] is False
         and bound["foundation_output_files"]==foundation_outputs
         and len(foundation_outputs)==counts["old_foundation_outputs"]
         and len(bound["receipt_authenticated_unselected_keys"])==7,
         "raw actual ledger lineage differs")
    need(set(bound["authenticated_foundation_objects"])==set(prior_costs)==foundation
         and set(bound["prior_object_resources"])==foundation
         and set(bound["unchanged_foundation_object_resources"])==foundation
         and prebuild["prior_foundation_object_resources"]==resource["prior_foundation_object_resources"]==
             bound["prior_object_resources"],"prior157 identity/resource set differs")
    for module,record in prior_objects.items():
        need(bound["authenticated_foundation_objects"][module]==record
             and bound["prior_object_resources"][module]==prior_costs[module],
             "original157 source/object/cost record differs: "+module)
        unchanged=dict(prior_costs[module],recognized_current_compile_replay_seconds=0,
                       current_gate_selected=False,no_historical_cost_reset=True)
        need(bound["unchanged_foundation_object_resources"][module]==unchanged
             and resource["known_prior_plus_current_module_seconds"][module]==
                 prior_costs[module]["known_same_object_compile_replay_seconds"],
             "original157 cumulative resource record changed: "+module)
    invocations=resource["invocations"]
    need(not any(row.get("module") in foundation for row in invocations),
         "preserved foundation invocation found")
    need({row["module"] for row in invocations if row["kind"]=="compile"}==fresh
         and sum(row["kind"]=="compile" for row in invocations)==counts["prebuild_modules"],
         "original new compilation scope differs")
    replays=[row["module"] for row in invocations if row["kind"]=="replay"]
    need(set(replays)==selected|{"Init.Prelude"}
         and all(replays.count(module)==1 for module in selected|{"Init.Prelude"}),
         "original selected replay plus standard probe scope differs")
    current_costs=bound["current_object_resource_costs"]
    need(set(current_costs)==selected and current_costs==cumulative,
         "current selected resource records differ from pinned raw projection")
    for module in selected:
        rows=[row for row in invocations if row.get("module")==module
              and row["kind"] in ("compile","replay")]
        observed=sum(row["elapsed_seconds"] for row in rows)
        before=prior["prior_object_resources"].get(module)
        prior_seconds=before["compile_replay_seconds"] if before else 0
        current=current_costs[module]
        need(all(math.isfinite(row["elapsed_seconds"]) and row["elapsed_seconds"]>=0 for row in rows)
             and math.isclose(observed,resource["module_totals_seconds"][module],rel_tol=1e-12,abs_tol=1e-9)
             and current["actual_object_key"]==current["actual_accepted_key"]==B["selected_keys"][module]
             and current.get("original_unreplayed_object_cost_record")==before
             and current["recognized_prior_compile_seconds"]==prior_seconds
             and current["recognized_current_compile_replay_seconds"]==resource["module_totals_seconds"][module]
             and math.isclose(resource["known_prior_plus_current_module_seconds"][module],
                              prior_seconds+observed,rel_tol=1e-12,abs_tol=1e-9)
             and math.isclose(current["known_same_object_compile_replay_seconds"],
                              prior_seconds+observed,rel_tol=1e-12,abs_tol=1e-9)
             and current["known_same_object_compile_replay_seconds"]<=1200
             and current["no_historical_cost_reset"] is True,
             "same-object compilation/replay resource lineage differs: "+module)
    failures={}
    for output_field,input_field in (
        ("prior_failed_source_cost_history","failed_source_cost_history"),
        ("earlier_failed_source_cost_history","prior_failed_source_cost_history"),
        ("oldest_failed_source_cost_history","earlier_failed_source_cost_history"),
        ("earliest_failed_source_cost_history","earliest_failed_source_cost_history")):
        need(bound[output_field]==cfg["partial_retry"][input_field],
             "original failed-source lineage differs: "+output_field)
        failures[output_field]=bound[output_field]
    need(bound["prior_failed_source_cost_history"]==prior["failed_source_history"]
         and len(bound["accepted_prior_module_keys"])==120
         and bound["ledger_composed_from_exact_authenticated_original_entries"] is True
         and bound["actual_original_ledgers"]==cfg["foundation157"]["original_actual_ledgers"],
         "original acceptance/composed-ledger lineage differs")
    retain("RESOURCE_LINEAGE.json",encoded({
        "schema":"p196-success-original-resource-lineage-v1",
        "prior157_records_preserved_exactly":True,
        "prior157_pin":B["prior_foundation"]["object_resources"],
        "prior33_records_preserved_exactly":True,
        "prior33_cost_origins":prior["cost_origins"],
        "current_selected_records":current_costs,
        "failed_source_cost_histories":failures,
        "failed_source_costs_applied_to_new_objects":False,
        "original_monitor_pin":cfg["support_files"]["gate/resource_monitor.py"],
        "current_raw_resource_pin":B["raw_receipts"]["resource-monitor.json"],
        "compiler_invoked_by_retention":False,"replay_invoked_by_retention":False}))
    return bound,prebuild,resource


def preserve_outer_members(paths,inventories):
    known={(record["bytes"],record["sha256"]):name for name,record in FILES.items()}
    index={}
    for role,path in paths.items():
        records={}
        with zipfile.ZipFile(path) as archive:
            for name,expected in sorted(inventories[role].items()):
                if name=="lake.tar.zst":
                    continue
                raw=archive.read(name)
                need(byte_pin(pin(raw))==expected,"outer member changed while retaining")
                key=(expected["bytes"],expected["sha256"])
                destination=known.get(key)
                if destination is None:
                    destination="raw/outer/"+role+"/"+name+".bin"
                    retain(destination,raw)
                    known[key]=destination
                records[name]={"original_member":name,"retained_path":destination,
                               "bytes":expected["bytes"],"sha256":expected["sha256"]}
        index[role]=records
    retain("OUTER_ARCHIVE_INDEX.json",encoded({
        "schema":"p196-original-outer-member-retention-v1",
        "note":"Archived raw bytes use .bin suffixes; original member names and exact pins remain explicit.",
        "inner_archives_in_this_index":False,"archives":index}))
    return index

def outer_read(index,role,name):
    record=index[role][name]
    raw=OUT.joinpath(*safe(record["retained_path"]).parts).read_bytes()
    need(byte_pin(pin(raw))==byte_pin(record),"retained outer member changed")
    return raw

def expected_outputs(module):
    relative=module.replace(".","/")
    lib=".lake/build/lib/lean/"+relative
    ir=".lake/build/ir/"+relative
    return {lib+suffix for suffix in (".olean",".olean.hash",".ilean",".ilean.hash",".trace")}|{
        ir+".c",ir+".c.hash"}

def inspect_hosted_checks(index,inventory,cfg,source_binding):
    receipt=lambda name:json.loads(outer_read(index,"closure","evidence/"+name))
    receipt_pin=lambda name:pin(outer_read(index,"closure","evidence/"+name))
    parser=receipt("w20-post14-34-parser.json")
    need(parser["schema"]=="p196-post14-34-actual-lexical-source-check-v1"
         and parser["status"]=="passed" and parser["source_commit"]==B["source_commit"]
         and parser["inputs_sha256"]==B["inputs"]["sha256"]
         and parser["selected_sources_parsed"]==34 and parser["prior_foundation_sources_reparsed"]==0
         and parser["endpoint_count"]==44 and parser["required_closure_count"]==91
         and parser["preservation_source_hashes_checked"]==191
         and parser["compiler_or_checker_executed"] is False
         and source_binding["new_source_parser_receipt_sha256"]==
             inventory["evidence/w20-post14-34-parser.json"]["sha256"],
         "actual selected34 lexical parser record differs")
    fixtures={}
    for name,count,helper,test in (
        ("w20-foundation43-fixtures",31,"gate/foundation31.py","gate/test_foundation43.py"),
        ("w20-foundation157-fixtures",16,"gate/foundation157.py","gate/test_foundation157.py")):
        value=receipt(name+".json")
        helper_field="foundation_sha256" if count==31 else "helper_sha256"
        need(value["status"]=="passed" and value["tests_run"]==count
             and value["failures"]==value["errors"]==value["returncode"]==0
             and value["source_commit"]==B["source_commit"]
             and value["inputs_sha256"]==B["inputs"]["sha256"]
             and value[helper_field]==cfg["support_files"][helper]["sha256"]
             and value["test_source_sha256"]==cfg["support_files"][test]["sha256"]
             and value["log_sha256"]==inventory["evidence/"+name+".log"]["sha256"]
             and value["process_virtual_memory_limit_bytes"]==2147483648
             and value["command_wall_limit_seconds"]==120
             and value["compiler_or_checker_executed"] is False
             and value["live_cache_or_ledger_modified"] is False,
             "original bounded foundation fixture differs")
        fixtures[name]=dict(receipt_pin(name+".json"),tests_run=count)
    value=receipt("w20-partial-retry-fixtures.json")
    execution=receipt("w20-partial-retry-fixture-execution.json")
    need(value["schema"]=="p196-post14-34-thirtythree-unreplayed-python-fixtures-v1"
         and value["status"]=="passed" and value["passed"] is True
         and value["tests_run"]==16 and value["failures"]==value["errors"]==value["skipped"]==0
         and value["returncode"]==0 and value["source_commit"]==B["source_commit"]
         and value["inputs_sha256"]==B["inputs"]["sha256"]
         and value["helper_sha256"]==cfg["support_files"]["gate/partial_retry.py"]["sha256"]
         and value["test_source_sha256"]==cfg["support_files"]["gate/test_partial_retry.py"]["sha256"]
         and value["log_sha256"]==inventory["evidence/w20-partial-retry-fixtures.log"]["sha256"]
         and value["process_virtual_memory_limit_bytes"]==value["memory_limit_bytes"]==2147483648
         and value["command_wall_limit_seconds"]==value["timeout_seconds"]==120
         and value["original_retained_bytes_authenticated"] is True
         and value["original_zip_read"] is False and value["original_inner_archive_read"] is False
         and value["compiler_or_checker_executed"] is False
         and value["live_cache_or_ledger_modified"] is False
         and value["cache_installation_performed"] is False,
         "actual selective16 fixture differs")
    need(execution["schema"]=="p196-post14-34-partial-fixture-execution-v1"
         and execution["status"]=="passed" and execution["returncode"]==0
         and execution["timed_out"] is False and execution["source_commit"]==B["source_commit"]
         and execution["inputs_sha256"]==B["inputs"]["sha256"]
         and execution["test_source_sha256"]==cfg["support_files"]["gate/test_partial_retry.py"]["sha256"]
         and execution["receipt_sha256"]==inventory["evidence/w20-partial-retry-fixtures.json"]["sha256"]
         and execution["log_sha256"]==inventory["evidence/w20-partial-retry-fixtures.log"]["sha256"]
         and execution["process_virtual_memory_limit_bytes"]==2147483648
         and execution["command_wall_limit_seconds"]==120,"actual selective16 execution differs")
    fixtures["w20-partial-retry-fixtures"]=dict(receipt_pin("w20-partial-retry-fixtures.json"),tests_run=16)
    value=receipt("w20-prebuild-fixtures.json")
    execution=receipt("w20-prebuild-fixtures-execution.json")
    need(value["schema"]=="p196-post14-34-prebuild-python-fixtures-v1"
         and value["status"]=="passed" and value["tests_run"]==18
         and value["failures"]==value["errors"]==0
         and value["memory_limit_bytes"]==2147483648
         and value["lean_or_checker_invoked"] is False
         and value["real_cache_installed_or_mutated"] is False
         and value["canonical_subprocesses_mocked"] is True,"original18 fixture differs")
    for name in ("prebuild_verify.py","prebuild_monitor.py","test_prebuild_verify.py"):
        expected=cfg["support_files"]["gate/"+name]
        need(all(value["source_files"][name][k]==expected[k] for k in ("bytes","sha256")),
             "actual18 fixture source differs")
    need(execution["schema"]=="p196-post14-34-prebuild-fixture-execution-v1"
         and execution["status"]=="passed" and execution["returncode"]==0
         and execution["timed_out"] is False and execution["source_commit"]==B["source_commit"]
         and execution["inputs_sha256"]==B["inputs"]["sha256"]
         and execution["test_source_sha256"]==
             cfg["support_files"]["gate/test_prebuild_verify.py"]["sha256"]
         and execution["receipt_sha256"]==inventory["evidence/w20-prebuild-fixtures.json"]["sha256"]
         and execution["log_sha256"]==inventory["evidence/w20-prebuild-fixtures.log"]["sha256"]
         and execution["process_virtual_memory_limit_bytes"]==2147483648
         and execution["command_wall_limit_seconds"]==120,"original18 execution differs")
    fixtures["w20-prebuild-fixtures"]=dict(receipt_pin("w20-prebuild-fixtures.json"),tests_run=18)
    need(sum(row["tests_run"] for row in fixtures.values())==81,"actual81 fixture count differs")

    retain("HOSTED_CHECKS.json",encoded({
        "status":"ORIGINAL81_FIXTURES_AND_SELECTED34_PARSER_AUTHENTICATED",
        "actual_hosted_fixture_count":81,"fixtures":fixtures,
        "parser":receipt_pin("w20-post14-34-parser.json"),
        "retention_executed_fixtures":False,"retention_executed_parser":False}))
    return fixtures

def inspect_closure_metadata(index,inventory,cfg,raws,bound,prebuild):
    read=lambda name:outer_read(index,"closure",name)
    identity=json.loads(read("artifact-source.json"))
    schema=B["closure_schema"]; counts=B["expected_counts"]
    need(identity["schema"]==schema["artifact_source_schema"]
         and identity["status"]==schema["status"]
         and identity["source_commit"]==B["source_commit"]
         and identity["main_base"]==B["comparison_base_commit"]
         and identity["inputs_sha256"]==B["inputs"]["sha256"]
         and identity["acceptance_inferred"] is False
         and identity["ledger_modified"] is False and identity["ledger_present"] is True,
         "full closure original identity/status differs")
    env=identity["environment"]
    need(env["GITHUB_REPOSITORY"]==B["repository"]
         and env["GITHUB_SHA"]==B["source_commit"]
         and env["GITHUB_REF_NAME"]==B["source_branch"]
         and env["GITHUB_RUN_ID"]==str(B["original_run_id"])
         and env["GITHUB_RUN_ATTEMPT"]==str(B["original_run_attempt"]),
         "full closure original environment differs")
    need(identity["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"]
         and len(identity["current_import_closure_sha256"])==counts["total_objects"],
         "full closure source map differs")
    need(set(inventory)==set(identity["preserved_files"])|{"artifact-source.json","lake.tar.zst"},
         "full closure outer member set differs")
    for name,record in identity["preserved_files"].items():
        need(inventory[name]==record,"full closure outer member pin differs: "+name)
    need(inventory["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
                                    "sha256":identity["archive_sha256"]},
         "opaque full inner compressed bytes differ")
    need(pin(read("evidence/INPUTS.json"))==
             {key:B["inputs"][key] for key in ("bytes","sha256","git_blob")}
         and pin(read("evidence/bundle.py"))==
             {key:B["bundle"][key] for key in ("bytes","sha256","git_blob")},
         "original producer/configuration bytes differ")
    source_names={name for name in inventory if name.startswith("sources/")}
    expected_sources={"sources/lean/"+module.replace(".","/")+".lean":fingerprint
                      for module,fingerprint in cfg["preservation_import_closure_sha256"].items()}
    need(set(expected_sources)==source_names,"full closure retained source set differs")
    for name,fingerprint in expected_sources.items():
        need(inventory[name]["sha256"]==fingerprint,"retained source hash differs: "+name)
    for relative,record in B["selected_source_files"].items():
        need(pin(read("sources/"+relative))==
                 {key:record[key] for key in ("bytes","sha256","git_blob")},
             "selected original source bytes differ: "+relative)
    for outer,published in (
        ("w20-downstream-verification.json","verification.json"),
        ("w20-prebuild-verification.json","prebuild-verification.json"),
        ("w20-resource-monitor.json","resource-monitor.json")):
        need(read("evidence/"+outer)==raws[published],
             "original immediate and published receipt bytes differ: "+published)
    original_bound=json.loads(read("evidence/w20-downstream-cache-binding.json"))
    need(original_bound["source_commit"]==B["source_commit"]
         and original_bound["inputs_sha256"]==B["inputs"]["sha256"],
         "original pre-report cache binding source differs")
    for field in ("authenticated_foundation_objects","foundation_output_files",
                  "prior_object_resources","prior_unreplayed_object_resources","unreplayed_reused_objects",
                  "unreplayed_output_files","prior_failed_source_cost_history",
                  "earlier_failed_source_cost_history","oldest_failed_source_cost_history",
                  "earliest_failed_source_cost_history","actual_original_ledgers"):
        need(original_bound[field]==bound[field],"original pre-report identity/resource field differs: "+field)
    for filename,field,hash_field in (
        ("w20-partial-retry-failed-source-history.json","prior_failed_source_cost_history","failed_source_history_sha256"),
        ("w20-partial-retry-earlier-failed-source-history.json","earlier_failed_source_cost_history","earlier_failed_source_history_sha256"),
        ("w20-partial-retry-oldest-failed-source-history.json","oldest_failed_source_cost_history","oldest_failed_source_history_sha256"),
        ("w20-partial-retry-earliest-failed-source-history.json","earliest_failed_source_cost_history","earliest_failed_source_history_sha256")):
        raw=read("evidence/"+filename)
        need(json.loads(raw)==bound[field] and pin(raw)["sha256"]==bound[hash_field],
             "exact historical failure record differs: "+filename)
    for label in ("prior","earlier","oldest","earliest"):
        for kind in ("resource","prebuild"):
            raw=read("evidence/w20-partial-retry-"+label+"-"+kind+".json")
            need(pin(raw)["sha256"]==bound[label+"_"+kind+"_sha256"],
                 "exact historical raw receipt differs")
    for filename,field in (
        ("w20-foundation157-intake.json","foundation_intake_sha256"),
        ("w20-foundation31-intake.json","original143_intake_sha256"),
        ("w20-partial-retry-intake.json","partial_retry_intake_sha256")):
        need(pin(read("evidence/"+filename))["sha256"]==bound[field],
             "exact current installation receipt differs")
    toolchain=read("evidence/lean-toolchain").decode("utf-8").strip()
    need(toolchain==B["accepted_schema"]["toolchain"],"original toolchain text differs")
    captures=[row["capture"] for row in prebuild["rows"]]+[prebuild["canonical_capture"]]
    for capture in captures:
        for channel in ("stdout","stderr"):
            record=capture[channel]
            original_name="evidence/w20-prebuild-logs/"+pathlib.PurePosixPath(record["path"]).name
            need(original_name in inventory and inventory[original_name]==byte_pin(record),
                 "complete original output capture differs: "+original_name)
    cache=json.loads(read("cache-files.json"))
    modules=set(cfg["preservation_import_closure_sha256"])
    need(cache["schema"]==1 and cache["status"]==schema["status"]
         and cache["archive_kind"]==schema["archive_kind"]
         and cache["ledger"]==B["accepted_schema"]["ledger_path"]
         and set(cache["modules"])==modules
         and len(cache["files"])==counts["full_closure_files"],
         "full closure declared cache schema differs")
    output_names=set()
    for module,names in cache["modules"].items():
        need(len(names)==7 and set(names)==expected_outputs(module),
             "full closure declared output set differs: "+module)
        need(not output_names&set(names),"duplicate declared module output")
        output_names.update(names)
    need(set(cache["files"])==output_names|{cache["ledger"]}
         and len(output_names)==counts["old_foundation_outputs"]+counts["new_selected_outputs"],
         "full closure declared file coverage differs")
    for name,record in cache["files"].items():
        safe(name)
        need(record["archive_type"]=="regular" and isinstance(record["source_mode"],int)
             and isinstance(record["bytes"],int) and record["bytes"]>=0,
             "full closure declared file metadata malformed")
    hosted=inspect_hosted_checks(index,inventory,cfg,original_bound)
    return identity,cache,toolchain,hosted

def inspect_compact(path,index,inventory,raws,old_ledger_raw,toolchain,prior):
    schema=B["accepted_schema"]; counts=B["expected_counts"]
    selected=set(B["selected_keys"])
    need(set(inventory)==set(schema["zip_members"]),
         "compact accepted ZIP member set differs")
    for name in schema["zip_members"]:
        if name!="lake.tar.zst":
            need(outer_read(index,"accepted",name)==raws[name],
                 "compact accepted raw receipt differs: "+name)
    identity=json.loads(raws["artifact-source.json"])
    accepted_row=next(row for row in B["artifacts"] if row["name"]=="accepted")
    need(identity["schema"]==schema["artifact_source_schema"] and identity["status"]==schema["status"]
         and identity["archive_kind"]==schema["archive_kind"]
         and identity["source_commit"]==B["source_commit"]
         and identity["repository"]==B["repository"] and identity["branch"]==B["source_branch"]
         and identity["run_id"]==B["original_run_id"] and identity["run_attempt"]==B["original_run_attempt"]
         and identity["artifact_name"]==accepted_row["artifact_name"]
         and identity["main_base"]==B["comparison_base_commit"]
         and identity["toolchain"]==toolchain
         and identity["objects"]==B["selected_objects"],
         "accepted original artifact identity differs")
    need(inventory["lake.tar.zst"]=={"bytes":schema["archive_bytes"],"sha256":schema["archive_sha256"]}
         and identity["archive_bytes"]==schema["archive_bytes"]
         and identity["archive_sha256"]==schema["archive_sha256"],
         "compact compressed byte pin differs")
    for name,fingerprint in identity["evidence_sha256"].items():
        need(name in inventory and inventory[name]["sha256"]==fingerprint,
             "compact raw evidence hash differs: "+name)
    artifact=json.loads(raws["artifact.json"])
    need(artifact["artifact_id"]==accepted_row["id"]
         and artifact["artifact_digest"]==accepted_row["sha256"]
         and artifact["archive_sha256"]==schema["archive_sha256"]
         and artifact["source_commit"]==B["source_commit"]
         and artifact["run_id"]==B["original_run_id"],"published accepted artifact identity differs")
    cache=json.loads(raws["cache-files.json"])
    need(cache["schema"]==schema["cache_manifest_schema"]
         and cache["archive_kind"]==schema["archive_kind"] and set(cache["modules"])==selected
         and cache["ledger"]==schema["ledger_path"] and len(cache["files"])==counts["compact_archive_files"]
         and cache["files"][cache["ledger"]]==schema["ledger_file"],
         "compact selected file schema differs")
    output_names=set()
    for module,names in cache["modules"].items():
        need(len(names)==7 and set(names)==expected_outputs(module) and not output_names&set(names),
             "compact selected output set differs")
        output_names.update(names)
    expected=cache["files"]
    need(set(expected)==output_names|{cache["ledger"]}
         and len(output_names)==counts["new_selected_outputs"]
         and sum(record["bytes"] for record in expected.values())==B["compact_uncompressed_bytes"]
         and B["compact_uncompressed_bytes"]<=128*(1<<20),
         "compact uncompressed scope differs")
    for name,record in expected.items():
        safe(name)
        need(record["archive_type"]=="regular" and 0<=record["bytes"]<=32*(1<<20)
             and isinstance(record["source_mode"],int),"compact file bound/type differs")
    need(not INNER_PASS["started"],"Refuse a second compact inner pass")
    fresh=set(B["object_key_validation"]["recompute_only"]); reused=set(prior["objects"])
    need(len(fresh)==1 and len(reused)==33 and fresh|reused==selected and not fresh&reused,
         "exact one-new/thirty-three-reused key scope differs")
    key_names={".lake/build/lib/lean/"+module.replace(".","/")+suffix
               for module in fresh for suffix in (".olean",".trace")}
    prior_paths={"lean/"+name for module in reused for name in expected_outputs(module)}
    need(set(prior["output_files"])==prior_paths and len(prior_paths)==231,
         "prior231 copied-output identity coverage differs")
    compressed=ROOT/"compact-accepted-lake.tar.zst"
    with compressed.open("xb") as target,zipfile.ZipFile(path) as archive,archive.open("lake.tar.zst") as stream:
        shutil.copyfileobj(stream,target,1<<20)
    # Sole inner reader. The full191 closure archive is never decompressed.
    seen={};key_bytes={};ledger_raw=None;output_pins={};new_output_pins={}
    process=subprocess.Popen(["timeout","--kill-after=5s","180s","zstd","-q","-d","-c",str(compressed)],
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
    INNER_PASS["started"]=True
    expanded=0
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in expected and member.name not in seen,
                     "unexpected compact inner member")
                record=expected[member.name]
                need(member.size==record["bytes"] and member.mode==record["source_mode"],
                     "compact inner size/mode differs")
                expanded+=member.size
                need(expanded<=B["compact_uncompressed_bytes"],"compact expansion exceeds exact bound")
                stream=tar.extractfile(member)
                need(stream is not None,"compact inner member unreadable")
                with stream:
                    raw=stream.read(member.size+1)
                if member.name==cache["ledger"]:
                    actual=retain("actual-ledger.json",raw)
                    ledger_raw=raw;INNER_PASS["actual_ledger_bytes_read"]=True
                else:
                    actual=retain("selected-output-bytes/"+member.name+".bin",raw)
                    output_pins["lean/"+member.name]=actual
                    INNER_PASS["selected_output_files_read"]+=1
                    old_pin=prior["output_files"].get("lean/"+member.name)
                    if old_pin is not None:
                        need(actual==old_pin,"prior231 original Git payload identity changed")
                    else:
                        new_output_pins["lean/"+member.name]=actual
                need(byte_pin(actual)==byte_pin(record),"compact original payload hash differs")
                seen[member.name]=byte_pin(actual)
                if member.name in key_names:
                    key_bytes[member.name]=raw
                INNER_PASS["member_headers_read"]=len(seen)
        trailing=0
        for block in iter(lambda:process.stdout.read(1<<20),b""):
            trailing+=len(block)
            need(trailing<=1<<20 and not block.strip(b"\0"),"unexpected compact trailing tar bytes")
        stderr=process.stderr.read(65536)
        need(process.wait(timeout=10)==0 and set(seen)==set(expected)
             and len(output_pins)==238 and len(new_output_pins)==7
             and expanded==B["compact_uncompressed_bytes"],"compact stream/member set incomplete")
    except BaseException:
        try:
            os.killpg(process.pid,signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait(timeout=10)
        raise
    finally:
        process.stdout.close();process.stderr.close()
        retain("INNER_MEMBER_HEADERS.json",encoded(seen))
    need(ledger_raw is not None and byte_pin(FILES["actual-ledger.json"])==byte_pin(schema["ledger_file"]),
         "actual compact saved ledger absent or changed")
    old=json.loads(old_ledger_raw);ledger=json.loads(ledger_raw)
    need(isinstance(old,dict) and isinstance(ledger,dict)
         and len(old)==counts["old_ledger_entries"] and len(ledger)==counts["new_ledger_entries"]
         and set(ledger)-set(old)==selected and set(old)<=set(ledger)
         and all(ledger[module]==key for module,key in old.items()),
         "actual saved ledger does not preserve exact composed baseline entries plus selected keys")
    objects={}
    for module in sorted(selected):
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        record=B["selected_objects"][module]
        source="lean/"+module.replace(".","/")+".lean"
        need(seen[stem+".olean"]["sha256"]==record["olean_sha256"]
             and seen[stem+".trace"]["sha256"]==record["trace_sha256"],
             "actual compact object/trace hash differs")
        if module in fresh:
            digest=hashlib.sha256(toolchain.encode("utf-8"))
            digest.update(key_bytes[stem+".olean"]);digest.update(key_bytes[stem+".trace"])
            key=digest.hexdigest()
            INNER_PASS["new_object_keys_computed"]+=1
        else:
            original=prior["objects"][module]
            need(original["source_sha256"]==B["selected_source_files"][source]["sha256"]
                 and original["olean_sha256"]==record["olean_sha256"]
                 and original["trace_sha256"]==record["trace_sha256"],
                 "original33 identity differs from compact actual bytes")
            key=original["actual_object_key"]
            INNER_PASS["reused_object_keys_validated"]+=1
        need(key==record["accepted_key"]==B["selected_keys"][module]==ledger.get(module),
             "canonical accepted key differs from actual new key or authenticated prior key")
        objects[module]={"actual_object_key":key,"source_sha256":B["selected_source_files"][source]["sha256"],
                         "olean_sha256":record["olean_sha256"],"trace_sha256":record["trace_sha256"],
                         **{suffix:seen[stem+suffix] for suffix in (".olean",".ilean",".trace")}}
    need(INNER_PASS["new_object_keys_computed"]==1
         and INNER_PASS["reused_object_keys_validated"]==33,
         "exact key computation/validation scope differs")
    INNER_PASS["completed"]=True
    retain("ACCEPTED_OUTPUT_FILES.json",encoded(output_pins))
    retain("NEW_OUTPUT_FILES.json",encoded(new_output_pins))
    retain("NEW_OBJECTS.json",encoded({module:objects[module] for module in fresh}))
    retain("COMPACT_FILE_AUTHENTICATION.json",encoded({
        "schema":"p196-original-compact-payload-authentication-v2",
        "status":"ACTUAL_SELECTED_BYTES_AND_LEDGER_AUTHENTICATED",
        "selected_objects":objects,"actual_inner_files":seen,
        "actual_saved_ledger":FILES["actual-ledger.json"],
        "exact_composed_baseline_ledger":B["prior_foundation"]["ledger"],
        "composed_baseline_entries_preserved":counts["old_ledger_entries"],
        "baseline_original_ledger_pins":B["original_actual_ledgers"],
        "new_canonical_entries":B["selected_keys"],"inner_stream_passes":1,
        "new_object_keys_computed":1,"prior_object_keys_compared_without_recomputation":33,
        "compact_output_byte_files_retained":238,"prior_payload_Git_identities_preserved":231,
        "new_payload_Git_identities":7,"accepted_output_index":FILES["ACCEPTED_OUTPUT_FILES.json"],
        "full_closure_inner_opened":False,"decompressor_stderr":stderr.decode("utf-8",errors="replace"),
        "compiler_invoked":False,"replay_invoked":False,"cache_installed":False,"live_ledger_modified":False}))
    return objects,seen,ledger


def finish_inspection(cfg,raws,bound,prebuild,resource,prior_objects,prior_costs,
                      closure_identity,closure_cache,selected_objects,compact_seen,ledger,prior,hosted):
    counts=B["expected_counts"]; selected=set(selected_objects); foundation=set(prior_objects)
    for name,record in bound["foundation_output_files"].items():
        declared=closure_cache["files"].get(name)
        need(declared is not None and all(declared[key]==record[key]
             for key in ("bytes","sha256","source_mode","archive_type")),
             "opaque full archive foundation metadata differs: "+name)
    for module,record in prior_objects.items():
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        need(cfg["preservation_import_closure_sha256"][module]==record["source_sha256"],
             "prior foundation source identity differs")
        for suffix in (".olean",".ilean",".trace"):
            need(byte_pin(closure_cache["files"][stem+suffix])==record[suffix],
                 "opaque full archive old object metadata differs")
    selected_paths=set().union(*(expected_outputs(module) for module in selected))
    need(len(selected_paths)==counts["new_selected_outputs"],"selected compact output coverage differs")
    for name in selected_paths:
        need(byte_pin(closure_cache["files"][name])==compact_seen[name],
             "full closure selected metadata differs from compact actual bytes")
        need(byte_pin(prebuild["precanonical_selected_output_files"]["lean/"+name])==compact_seen[name],
             "selected bytes changed after original prebuild/canonical handoff")
    need(byte_pin(closure_cache["files"][closure_cache["ledger"]])==
             byte_pin(B["accepted_schema"]["ledger_file"]),
         "opaque full closure ledger metadata differs from compact actual ledger")
    absent=bound["receipt_authenticated_unselected_keys"]
    need(len(absent)==7 and not set(absent)&set(ledger),
         "original seven documented absent ledger entries were synthesized")
    for module,value in bound["foundation_ledger_entries"].items():
        need(ledger.get(module)==value,"original foundation ledger entry changed")
    for module,record in prior["objects"].items():
        current=selected_objects[module]
        need(all(current[key]==record[key] for key in
                 ("actual_object_key","source_sha256","olean_sha256","trace_sha256")),
             "reused object differs from its original byte-authenticated identity")
    objects={**prior_objects,**selected_objects}; costs=dict(prior_costs)
    for module,record in selected_objects.items():
        costs[module]=dict(bound["current_object_resource_costs"][module])
        costs[module].update(
            source_sha256=record["source_sha256"],olean_sha256=record["olean_sha256"],
            trace_sha256=record["trace_sha256"],source_commit=B["source_commit"],
            run_id=B["original_run_id"],current_gate_selected=True,canonical_replayed=True,
            resource_receipt=B["raw_receipts"]["resource-monitor.json"],
            native_invocations=[row for row in resource["invocations"]
                if row.get("module")==module and row["kind"] in ("compile","replay")],
            failed_source_costs_included=False)
    need(len(objects)==len(costs)==counts["total_objects"]
         and all(objects[module]==prior_objects[module] and costs[module]==prior_costs[module]
                 for module in foundation),"inherited157 evidence changed during composition")
    retain("OBJECT_INVENTORY.json",encoded(objects))
    retain("OBJECT_RESOURCES.json",encoded(costs))
    retain("FULL_CLOSURE_METADATA_CHECK.json",encoded({
        "schema":"p196-opaque-full-closure-metadata-check-v1",
        "status":"OUTER_METADATA_MATCHES_COMPACT_SELECTED_BYTES_AND_PRIOR_FOUNDATIONS",
        "original_producer_status":closure_identity["status"],
        "compressed_archive_pin":{"bytes":closure_identity["archive_bytes"],
                                  "sha256":closure_identity["archive_sha256"]},
        "declared_module_count":len(closure_cache["modules"]),
        "declared_file_count":len(closure_cache["files"]),
        "selected_actual_byte_comparisons":counts["new_selected_outputs"],
        "prior_foundation_metadata_comparisons":counts["old_foundation_outputs"],
        "full_inner_opened":False,"full_inner_member_bytes_rehashed":False,
        "source_map":cfg["preservation_import_closure_sha256"],
        "declared_file_metadata":closure_cache["files"]}))
    summary={
        "schema":"p196-success-compact-and-inherited-foundation-authentication-v1",
        "status":"PASS_COMPACT_SELECTED_BYTES_LEDGER_AND_INHERITED_FOUNDATION_METADATA",
        "source_commit":B["source_commit"],"receipt_commit":B["receipt_commit"],
        "receipt_tree":B["receipt_tree"],"run_id":B["original_run_id"],"job_id":B["original_job_id"],
        "whole_original_workflow_conclusion":"success",
        "published_raw_pins":B["raw_receipts"],"external_raw_only_audit":B["external_raw_only_audit"],
        "counts":counts,"actual_selected_keys":B["selected_keys"],
        "actual_saved_ledger":FILES["actual-ledger.json"],"all_original_saved_entries_preserved":True,
        "documented_absences_preserved":sorted(absent),
        "selected_object_keys_recomputed_from_original_bytes":False,
        "new_object_keys_recomputed_from_original_bytes":1,
        "prior33_object_keys_compared_without_recomputation":True,
        "selected_compact_inner_passes":1,"actual_compact_output_bytes_retained":238,
        "prior231_output_Git_identities_preserved":True,
        "accepted_output_index":FILES["ACCEPTED_OUTPUT_FILES.json"],
        "new_output_index":FILES["NEW_OUTPUT_FILES.json"],
        "foundation_object_keys_recomputed":False,
        "full_closure_inner_opened":False,"full_closure_inner_bytes_rehashed":False,
        "full_closure_original_label":closure_identity["status"],
        "prior_foundation_composition":B["prior_foundation"]["composition"],
        "baseline_composed_ledger":B["prior_foundation"]["ledger"],
        "baseline_original_actual_ledgers":B["original_actual_ledgers"],
        "baseline_is_a_composition_not_a_single_original_archive_ledger":True,
        "prior157_resource_records_preserved_exactly":True,
        "prior33_unreplayed_records_preserved_exactly":True,
        "prior33_cost_origins":prior["cost_origins"],
        "current_selected_resource_records":bound["current_object_resource_costs"],
        "historical_failed_source_costs_kept_separate":True,
        "actual_hosted_fixture_count":81,"actual_hosted_fixture_records":hosted,
        "retention_executed_fixtures_or_parser":False,
        "compiler_or_checker_executed_by_retention":False,"cache_installed":False,
        "live_ledger_modified":False,"ledger_entries_synthesized":False,"ref_mutated":False,
        "acceptance_inferred_from_unaccepted_archive":False}
    retain("AUTHENTICATION.json",encoded(summary))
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

def publish(summary,inspection_error):
    need(subtree(B["receipt_tree"],B["retention_root"]) is None,
         "retention destination already exists in original successful publication")
    root_record={
        "schema":"p196-original-success-artifact-retention-v2",
        "status":("ORIGINAL_SUCCESS_BYTES_RETAINED_AND_COMPACT_AUTHENTICATED" if summary is not None
                  else "ORIGINAL_SUCCESS_BYTES_RETAINED_DETAIL_INSPECTION_FAILED"),
        "original_source_commit":B["source_commit"],"original_receipt_commit":B["receipt_commit"],
        "original_run_id":B["original_run_id"],"original_job_id":B["original_job_id"],
        "retention_job_source":os.environ["GITHUB_SHA"],"retention_job_run_id":os.environ["GITHUB_RUN_ID"],
        "original_conclusion":"success","files":dict(sorted(FILES.items())),
        "retention_root":B["retention_root"],"inspection_scope":B["inspection_scope"],
        "compact_authentication_passed":summary is not None,"inspection_error":inspection_error,
        "inner_pass":dict(INNER_PASS),"full_closure_inner_opened":False,
        "full_closure_inner_bytes_rehashed":False,"compiler_invoked":False,
        "replay_invoked":False,"cache_installed":False,"live_ledger_modified":False,
        "ref_mutated":False,"acceptance_inferred_from_partial_label":False}
    retain("RETENTION.json",encoded(root_record))
    for name,p in FILES.items():
        path=OUT.joinpath(*safe(name).parts)
        need(path.is_file() and not path.is_symlink() and path.stat().st_size==p["bytes"],
             "Complete retained file coverage is unavailable before publication: "+name)
    early={"status":"COMPLETE_RETAINED_FILE_MAP_READY_BEFORE_PUBLICATION",
        "retention_root":B["retention_root"],"retention_pin":FILES["RETENTION.json"],
        "base_tree":B["receipt_tree"],"parent":B["receipt_commit"],"file_count":len(FILES),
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
        "base_tree":B["receipt_tree"],"parent":B["receipt_commit"],"file_count":len(FILES)}
    print("RETENTION_BLOBS_COMPLETE "+json.dumps(recovery,sort_keys=True),flush=True)
    need(B["publication_tree_batch_size"]==100,"fixed tree batch size differs")
    tree=B["receipt_tree"]
    for start in range(0,len(elements),100):
        tree=api("/git/trees","POST",{"base_tree":tree,"tree":elements[start:start+100]})["sha"]
        progress={"status":"RETENTION_TREE_BATCH_CREATED","tree":tree,
            "completed_elements":min(start+100,len(elements)),"total_elements":len(elements),
            "original_base_tree":B["receipt_tree"],"retention_pin":FILES["RETENTION.json"]}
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
    commit=api("/git/commits","POST",{"message":"[skip ci] Retain original successful34 artifacts "+str(B["original_run_id"]),
        "tree":tree,"parents":[B["receipt_commit"]]})["sha"]
    readback=api("/git/commits/"+commit)
    need(readback["tree"]["sha"]==tree and [p["sha"] for p in readback["parents"]]==[B["receipt_commit"]],
         "unreferenced retention commit readback differs")
    result={"status":"UNREFERENCED_ORIGINAL_RETENTION_COMMIT_CREATED",
        "commit":commit,"tree":tree,"parent":B["receipt_commit"],"root":B["retention_root"],
        "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
        "compact_authentication_passed":summary is not None,"inspection_error":inspection_error,
        "key_receipts":{name:record for name,record in FILES.items()
            if name in ("AUTHENTICATION.json","OBJECT_INVENTORY.json","OBJECT_RESOURCES.json",
                        "actual-ledger.json","COMPACT_FILE_AUTHENTICATION.json",
                        "FULL_CLOSURE_METADATA_CHECK.json","RESOURCE_LINEAGE.json",
                        "ACCEPTED_OUTPUT_FILES.json","NEW_OUTPUT_FILES.json","NEW_OBJECTS.json",
                        "HOSTED_CHECKS.json","INNER_PASS.json","INNER_MEMBER_HEADERS.json",
                        "RESTORE_CHECK.json","ARCHIVES.json","OUTER_ARCHIVE_INDEX.json")},
        "inner_pass":dict(INNER_PASS),"full_closure_inner_opened":False,
        "full_closure_inner_bytes_rehashed":False,"ref_mutated":False,
        "compiler_invoked":False,"replay_invoked":False,"cache_installed":False,
        "live_ledger_modified":False,"acceptance_inferred_from_partial_label":False}
    (ROOT/"RETENTION_RESULT.json").write_bytes(encoded(result))
    print(json.dumps(result,sort_keys=True),flush=True)
    return result

def main():
    ensure_budget(80)
    need(shutil.which("zstd") is not None and shutil.which("timeout") is not None,
         "required bounded decompression utilities are unavailable")
    need(B["expected_counts"]["selected_modules"]==34
         and B["expected_counts"]["preserved_foundations"]==157
         and B["expected_counts"]["reused_selected_modules"]==33
         and B["expected_counts"]["prebuild_modules"]==1
         and B["expected_counts"]["new_selected_outputs"]==238
         and B["expected_counts"]["compact_archive_files"]==239,
         "fixed successful34 compact retention scope differs")
    retain("BINDING.json",BIND_RAW)
    retain("retention_only.py",pathlib.Path(__file__).read_bytes())
    retain("AUTHORING_INPUTS.json",git_read(B["authoring_packet"]))
    retain("EXTERNAL_RAW_ONLY_AUDIT.json",git_read(B["external_raw_only_audit"]))
    retain("ORIGINAL_JOB_METADATA.json",git_read(B["original_job_metadata"]))
    retain("OBJECT_KEY_API.py",git_read(B["object_key_api"]))
    original=api("/git/commits/"+B["source_commit"])
    need(original["tree"]["sha"]==B["source_tree"],"original source tree differs")
    publication=api("/git/commits/"+B["receipt_commit"])
    need(publication["tree"]["sha"]==B["receipt_tree"]
         and [parent["sha"] for parent in publication["parents"]]==[B["source_commit"]],
         "original successful publication tree/sole parent differs")
    run=api("/actions/runs/"+str(B["original_run_id"]))
    need(run["id"]==B["original_run_id"] and run["run_attempt"]==B["original_run_attempt"]
         and run["head_sha"]==B["source_commit"] and run["head_branch"]==B["source_branch"]
         and run["path"]==B["original_workflow"] and run["status"]=="completed"
         and run["conclusion"]=="success","original successful whole workflow differs")
    job=api("/actions/jobs/"+str(B["original_job_id"]))
    need(job["id"]==B["original_job_id"] and job["run_id"]==B["original_run_id"]
         and job["status"]=="completed" and job["conclusion"]=="success",
         "original successful job differs")
    steps={row["number"]:row for row in job["steps"]}
    need(set(steps)=={row["number"] for row in B["original_steps"]},
         "original job step set differs")
    for expected in B["original_steps"]:
        row=steps[expected["number"]]
        need(row["status"]=="completed" and row["name"]==expected["name"]
             and row["conclusion"]==expected["conclusion"],"original successful step outcome differs")
    retain("api/original-run.json",encoded(run))
    retain("api/original-job.json",encoded(job))
    retain("api/original-source-commit.json",encoded(original))
    retain("api/original-publication-commit.json",encoded(publication))
    cfg_raw=git_read(B["inputs"]);cfg=json.loads(cfg_raw)
    retain("raw/INPUTS.json",cfg_raw)
    retain("raw/original-job.log",git_read(B["original_job_log"]))
    retain("raw/original-bundle.py",git_read(B["bundle"]))
    raws=published_receipts()
    prior_objects,prior_costs,foundation_outputs,old_ledger_raw,prior=bind_prior_evidence(cfg)
    cumulative=original_json(B["cumulative_selected_resources"],"CUMULATIVE_SELECTED_RAW_PROJECTION.json")
    source_map=original_json(B["current191_source_hashes"],"SOURCE_HASHES.json")
    graph=original_json(B["inherited191_import_graph"],"INHERITED_IMPORT_GRAPH.json")
    need(source_map==cfg["preservation_import_closure_sha256"]
         and set(graph["imports"])==set(source_map),
         "retained191 source/graph scope differs")
    bound,prebuild,resource=authenticate_receipts(
        raws,cfg,prior_objects,prior_costs,foundation_outputs,prior,cumulative)
    paths={};inventories={};archive_rows=[]
    need({row["name"] for row in B["artifacts"]}=={"accepted","closure","evidence"}
         and len(B["artifacts"])==3,"exact three original artifacts are required")
    for row in B["artifacts"]:
        path=download(row)
        metadata=json.loads((OUT/"api"/(row["name"]+"-artifact.json")).read_bytes())
        need(metadata["name"]==row["artifact_name"],"original artifact name differs")
        inventory,members=zip_inventory(path)
        paths[row["name"]]=path;inventories[row["name"]]=inventory
        retain("ZIP_MEMBERS_"+row["name"]+".json",encoded(inventory))
        archive_rows.append(parts(path,row,members))
        print("Original ZIP authenticated:",row["name"],row["bytes"],row["sha256"],
              "members",members,flush=True)
    retain("ARCHIVES.json",encoded({
        "schema":"p196-original-actions-zip-parts-v1","original_source_commit":B["source_commit"],
        "original_run_id":B["original_run_id"],"original_status":"success","archives":archive_rows}))
    retain("reassemble.py",git_read(B["reassembler"]))
    command=[sys.executable,"-B",str(OUT/"reassemble.py"),"--output",str(ROOT/"reassembled")]
    check=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
    need(check.returncode==0,"original ZIP part reassembly failed")
    retain("RESTORE_CHECK.json",encoded({
        "schema":"p196-original-zip-restore-check-v1","command":command,"returncode":check.returncode,
        "stdout":check.stdout.decode("utf-8"),"stderr":check.stderr.decode("utf-8"),
        "reassembler":B["reassembler"],"compiler_invoked":False,
        "cache_installed":False,"live_ledger_modified":False}))
    inspection_error=None;summary=None
    try:
        index=preserve_outer_members(paths,inventories)
        identity,cache,toolchain,hosted=inspect_closure_metadata(
            index,inventories["closure"],cfg,raws,bound,prebuild)
        objects,seen,ledger=inspect_compact(
            paths["accepted"],index,inventories["accepted"],raws,old_ledger_raw,toolchain,prior)
        summary=finish_inspection(cfg,raws,bound,prebuild,resource,prior_objects,prior_costs,
                                  identity,cache,objects,seen,ledger,prior,hosted)
        print(json.dumps({"status":summary["status"],"counts":summary["counts"]},sort_keys=True),flush=True)
    except Exception as error:
        if (ROOT/"HTTP_ERROR.json").exists():
            raise
        inspection_error=type(error).__name__+": "+str(error)
        retain("INSPECTION_ERROR.json",encoded({
            "status":"ORIGINAL_ZIPS_AUTHENTICATED_DETAIL_INSPECTION_FAILED",
            "error":inspection_error,"original_bytes_preserved":True,
            "compact_acceptance_claimed":False,"full_closure_inner_opened":False}))
    retain("INNER_PASS.json",encoded(dict(INNER_PASS)))
    publish(summary,inspection_error)
    if inspection_error:
        raise RuntimeError("Original bytes are retained; detailed inspection needs review: "+inspection_error)

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        (ROOT/"RETENTION_FAILURE.json").write_bytes(encoded({
            "status":"RETENTION_STEP_FAILED","error":type(error).__name__+": "+str(error),
            "compiler_invoked":False,"cache_installed":False,"live_ledger_modified":False,
            "full_closure_inner_opened":False,"inner_pass":dict(INNER_PASS)}))
        raise
