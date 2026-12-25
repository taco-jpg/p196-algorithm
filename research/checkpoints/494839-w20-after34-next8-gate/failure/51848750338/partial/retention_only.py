#!/usr/bin/env python3
"""Retain only the original failed Next8 partial ZIP and authenticate five unreplayed objects."""
import base64, hashlib, json, math, os, pathlib, stat
import subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile
import signal, shutil, tarfile
import email.utils, time

ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-after34-next8-retention-51848750338"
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

def read_selected_inner(archive,cache,selected_outputs):
    """One streaming pass; hash only the selected35 payloads and actual ledger."""
    need(not INNER_PASS["started"],"Refuse a second inner archive pass")
    expected=cache["files"]
    need(len(selected_outputs)==B["new_output_count"]==35 and cache["ledger"] not in selected_outputs
         and all(name in expected for name in selected_outputs),"selected inner scope differs")
    need(sum(row["bytes"] for row in expected.values())<=512*(1<<20),
         "declared inner expansion exceeds bound")
    packed=ROOT/"original-partial-lake.tar.zst"
    with archive.open("lake.tar.zst") as source, packed.open("xb") as target:
        for block in iter(lambda:source.read(1<<20),b""):
            target.write(block)
    process=subprocess.Popen(["timeout","--kill-after=5s","180s","zstd","-q","-d","-c",str(packed)],
        stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
    INNER_PASS["started"]=True
    seen={};payload={};ledger_raw=None;expanded=0
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in expected and member.name not in seen,
                     "unsafe, duplicate or undeclared inner header")
                declared=expected[member.name]
                need(member.size==declared["bytes"] and member.mode==declared["source_mode"],
                     "inner header differs from original manifest")
                expanded+=member.size
                need(expanded<=512*(1<<20),"inner expansion exceeds bound")
                selected=member.name in selected_outputs
                is_ledger=member.name==cache["ledger"]
                row={"bytes":member.size,"mode":member.mode,"archive_type":"regular",
                     "declared_sha256":declared["sha256"],"bytes_hashed":selected or is_ledger}
                if selected or is_ledger:
                    stream=tar.extractfile(member)
                    need(stream is not None,"selected inner payload unavailable")
                    with stream:
                        raw=stream.read(member.size+1)
                    actual=pin(raw)
                    need(actual["bytes"]==declared["bytes"]
                         and actual["sha256"]==declared["sha256"],"selected inner hash differs")
                    row["actual_pin"]=actual
                    if selected:
                        payload[member.name]=raw
                        retain("selected-output-bytes/"+member.name+".bin",raw)
                        INNER_PASS["new_output_files_read"]+=1
                    else:
                        ledger_raw=raw;INNER_PASS["actual_ledger_bytes_read"]=True
                        retain("actual-ledger.json",raw)
                seen[member.name]=row
                INNER_PASS["member_headers_read"]=len(seen)
        tail=0
        for block in iter(lambda:process.stdout.read(1<<20),b""):
            tail+=len(block)
            need(tail<=1<<20 and not block.strip(b"\0"),"unexpected trailing archive data")
        error=process.stderr.read(65536)
        need(process.wait(timeout=10)==0,"bounded zstd process failed")
        need(set(seen)==set(expected) and len(payload)==B["new_output_count"]==35 and ledger_raw is not None,
             "inner header or selected payload set differs")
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
    INNER_PASS["completed"]=True
    return payload,ledger_raw,seen


def inspect_partial(path,inventory,cfg):
    """Preserve accepted191 and authenticate only completed fresh selected outputs."""
    with zipfile.ZipFile(path) as archive:
        read=archive.read
        identity=json.loads(read("artifact-source.json"))
        need(identity["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and identity["source_commit"]==B["source_commit"]
             and identity["inputs_sha256"]==B["inputs"]["sha256"],"partial identity differs")
        env=identity["environment"]
        need(env["GITHUB_RUN_ID"]==str(B["original_run_id"])
             and env["GITHUB_RUN_ATTEMPT"]==str(B["original_run_attempt"])
             and identity["acceptance_inferred"] is False and identity["ledger_modified"] is False
             and identity["archive_members_verified_before_and_after"] is True,"producer labels differ")
        need(identity["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"]
             and len(cfg["preservation_import_closure_sha256"])==B["original_preservation_source_count"],
             "source closure differs")
        need(set(inventory)==set(identity["preserved_files"])|{"artifact-source.json","lake.tar.zst"},
             "outer member set differs")
        for name,p in identity["preserved_files"].items():
            need(inventory[name]==p,"outer member hash differs: "+name)
        need(inventory["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
             "sha256":identity["archive_sha256"]},"inner archive identity differs")
        for module,fingerprint in cfg["preservation_import_closure_sha256"].items():
            need(inventory["sources/lean/"+module.replace(".","/")+".lean"]["sha256"]==fingerprint,
                 "original source bytes differ")
        need(pin(read("evidence/INPUTS.json"))=={k:B["inputs"][k] for k in ("bytes","sha256","git_blob")},
             "original INPUTS bytes differ")
        cache=json.loads(read("cache-files.json"))
        need(cache["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and cache["ledger"]==".lake/kernel-replay-ok.json"
             and 1338+B["new_output_count"]<=len(cache["files"])<=1338+B["new_output_count"]+7*len(B["expected_failed_modules"]),
             "original cache manifest differs")
        expected_prior_files={"actual-ledger.json","records/OBJECT_INVENTORY.json",
            "records/OBJECT_RESOURCES.json","records/FULL_CLOSURE_METADATA_CHECK.json",
            "records/SOURCE_HASHES.json","records/RESOURCE_LINEAGE.json",
            "records/AUTHENTICATION.json","records/ACCEPTED_OUTPUT_FILES.json"}
        foundation_binding=B["foundation191"]
        need(set(foundation_binding["files"])==expected_prior_files
             and foundation_binding["retained"]==cfg["foundation191"]["retained"]
             and foundation_binding["accepted"]==cfg["foundation191"]["accepted"]
             and foundation_binding["counts"]==cfg["foundation191"]["counts"]
             and foundation_binding["input"]==cfg["foundation191_inputs"]
             and cfg["foundation191"]["ready"] is True,"accepted191 input binding differs")
        prior={};prior_raw={}
        for name,p in foundation_binding["files"].items():
            need(cfg["foundation191"]["files"][name]==p,"immutable accepted191 pin differs")
            raw=git_blob({k:p[k] for k in ("bytes","sha256","git_blob")})
            retain("prior191/"+name,raw)
            prior[name]=json.loads(raw);prior_raw[name]=raw
        prior_inventory=prior["records/OBJECT_INVENTORY.json"]
        prior_resources=prior["records/OBJECT_RESOURCES.json"]
        prior_closure=prior["records/FULL_CLOSURE_METADATA_CHECK.json"]
        prior_outputs={name:row for name,row in prior_closure["declared_file_metadata"].items()
                       if name!=cache["ledger"]}
        prior_ledger=prior["actual-ledger.json"]
        prior_ledger_raw=prior_raw["actual-ledger.json"]
        def receipt(name):
            return json.loads(read("evidence/"+name))
        def receipt_pin(name):
            return FILES["raw/partial/evidence/"+name+".bin"]
        bound=receipt("w20-downstream-cache-binding.json")
        prebuild=receipt("w20-prebuild-verification.json")
        resource=receipt("w20-resource-monitor.json")
        intake=receipt("w20-foundation191-intake.json")
        source_binding=receipt("w20-downstream-input-binding.json")
        selected={p[5:-5].replace("/",".") for p in cfg["source_files"]}
        foundation=set(cfg["expected_existing191_sha256"])
        completed=set(B["completed_unreplayed_modules"])
        need(len(selected)==B["selected_modules"]==cfg["counts"]["selected"]["modules"]==8
             and set(B["selected_module_names"])==selected
             and len(foundation)==191 and not foundation&selected
             and len(prior_ledger)==6639 and len(prior_outputs)==1337
             and set(prior_inventory)==set(prior_resources)==foundation
             and prior["records/SOURCE_HASHES.json"]==cfg["expected_existing191_sha256"]
             and prior_closure["source_map"]==cfg["expected_existing191_sha256"]
             and prior_closure["declared_module_count"]==191
             and prior_closure["declared_file_count"]==1338
             and prior_closure["full_inner_opened"] is False
             and prior_closure["full_inner_member_bytes_rehashed"] is False,
             "original selected/191/6639 scope differs")
        need(len(completed)==B["selected_object_keys_to_compute"]
             and len(completed)==5 and completed<=selected
             and B["new_output_count"]==7*len(completed) and B["prior_unreplayed"] is None,
             "completed fresh object scope differs")
        need(set(cache["modules"])==foundation|selected,"declared module scope differs")
        def module_names(module):
            stem=module.replace(".","/")
            return ({".lake/build/lib/lean/"+stem+s
                     for s in (".olean",".olean.hash",".ilean",".ilean.hash",".trace")}
                    |{".lake/build/ir/"+stem+s for s in (".c",".c.hash")})
        expected_outputs={}
        for module in sorted(foundation):
            names=module_names(module)
            need(set(cache["modules"][module])==names and len(cache["modules"][module])==7,
                 "preserved seven-output membership differs")
            obj=prior_inventory[module]
            need(obj["source_sha256"]==cfg["expected_existing191_sha256"][module]
                 and prior_resources[module]["actual_object_key"]==obj["actual_object_key"],
                 "original source/object/cost identity differs")
            for name in names:
                current=cache["files"].get(name);old=prior_outputs.get(name)
                need(current is not None and old is not None
                     and {k:current[k] for k in ("bytes","sha256")}==
                         {k:old[k] for k in ("bytes","sha256")},
                     "declared preserved output hash differs: "+name)
                expected_outputs[name]=current
        need(len(expected_outputs)==1337,"prior1337 output count differs")
        for name,p in prior["records/ACCEPTED_OUTPUT_FILES.json"].items():
            need(name.startswith("lean/") and name[5:] in prior_outputs
                 and {k:p[k] for k in ("bytes","sha256")}==
                     {k:prior_outputs[name[5:]][k] for k in ("bytes","sha256")},
                 "accepted34 output metadata differs")
        need(len(prior["records/ACCEPTED_OUTPUT_FILES.json"])==238,
             "accepted34 output count differs")
        for value in (bound,prebuild,resource,intake,source_binding):
            need(value["source_commit"]==B["source_commit"],"raw receipt source differs")
        for value in (bound,prebuild,intake,source_binding):
            need(value["inputs_sha256"]==B["inputs"]["sha256"],"raw receipt INPUTS differs")
        need(prebuild["driver_sha256"]==resource["scope_driver_sha256"]==
                 cfg["support_files"]["gate/prebuild_verify.py"]["sha256"]
             and resource["scope_adapter_sha256"]==cfg["support_files"]["gate/prebuild_monitor.py"]["sha256"]
             and resource["monitor_sha256"]==cfg["support_files"]["gate/resource_monitor.py"]["sha256"]
             and resource["driver_receipt_sha256"]==
                 inventory["evidence/w20-prebuild-verification.json"]["sha256"],
             "original driver/adapter/monitor binding differs")
        need(bound["authenticated_foundation_objects"]==intake["objects"]==prior_inventory
             and bound["prior_object_resources"]==intake["prior_object_resources"]==
                 prebuild["prior_foundation_object_resources"]==
                 resource["prior_foundation_object_resources"]==prior_resources
             and bound["foundation_output_files"]==intake["foundation_output_files"]
             and set(intake["foundation_output_files"])==set(prior_outputs)
             and all({k:intake["foundation_output_files"][name][k]
                      for k in ("bytes","sha256","source_mode","archive_type")}==
                     {k:prior_outputs[name][k]
                      for k in ("bytes","sha256","source_mode","archive_type")}
                     for name in prior_outputs),
             "all191 original identities/output metadata/cost histories differ")
        need(intake["failed_source_cost_histories"]==
                 prior["records/RESOURCE_LINEAGE.json"]["failed_source_cost_histories"]
             and intake["failed_source_costs_applied_to_other_objects"] is False,
             "original191 failure histories differ")
        need(bound["foundation_intake_sha256"]==prebuild["intake_sha256"]==
                 resource["foundation_intake_sha256"]==
                 inventory["evidence/w20-foundation191-intake.json"]["sha256"]
             and intake["schema"]==1
             and intake["status"]=="accepted34-and-authenticated-foundation191-restored"
             and intake["helper_sha256"]==cfg["support_files"]["gate/foundation191.py"]["sha256"]
             and intake["foundation_input_sha256"]==cfg["foundation191_inputs"]["sha256"]
             and intake["installed_output_count"]==1337 and intake["full_closure_source_count"]==191
             and intake["full_closure_file_count"]==1338
             and intake["full_closure_ledger_written"] is True
             and intake["actual_saved_ledger_adopted"] is True
             and intake["ledger_composed_in_this_adoption"] is False
             and intake["selected_output_writes_permitted"]==238
             and intake["full191_inner_archive_opened"] is False
             and intake["ledger_entries_synthesized"] is False
             and intake["no_ledger_keys_synthesized"] is True
             and intake["original157_outputs_unchanged"] is True
             and intake["original157_resources_unchanged"] is True
             and intake["native_invocations"]==0 and intake["compiler_or_checker_executed"] is False,
             "actual191 adoption receipt differs")
        ledger_pin=foundation_binding["files"]["actual-ledger.json"]
        need(bound["prebuild_ledger_sha256"]==prebuild["ledger_before_sha256"]==
                 intake["actual_ledger_sha256"]==intake["ledger_after_closure_sha256"]==ledger_pin["sha256"]
             and bound["prebuild_ledger_entries"]==intake["actual_ledger_entries"]==6639,
             "actual original6639 ledger receipt binding differs")
        accepted={**intake["accepted_prior_module_keys"],**intake["accepted_module_keys"]}
        peers=intake["receipt_authenticated_unselected_keys"]
        need(len(intake["accepted_prior_module_keys"])==120 and len(intake["accepted_module_keys"])==34
             and len(accepted)==154 and accepted==bound["accepted_prior_module_keys"]
             and all(prior_ledger.get(m)==k==prior_inventory[m]["actual_object_key"]
                     for m,k in accepted.items())
             and len(peers)==7 and peers==bound["receipt_authenticated_unselected_keys"]
             and set(peers)<=foundation and all(m not in prior_ledger for m in peers)
             and intake["ledger_entries_for_closure"]==bound["foundation_ledger_entries"]==
                 {m:prior_ledger.get(m) for m in foundation}
             and {m for m in foundation if prior_ledger.get(m)!=prior_inventory[m]["actual_object_key"]}==set(peers),
             "154 authenticated keys or seven actual absences differ")
        need(pin(read("evidence/w20-prebuild-verification.json"))==B["expected_original_prebuild_receipt"]
             and pin(read("evidence/w20-resource-monitor.json"))==B["expected_original_resource_receipt"],
             "partial raw receipts differ from already retained original evidence")
        need(prebuild["schema"]==B["receipt_contract"]["prebuild_schema"]
             and resource["scope_schema"]==B["receipt_contract"]["monitor_schema"]
             and prebuild["status"]==B["expected_prebuild_status"]=="PREBUILD_FAILED_CANONICAL_NOT_RUN"
             and prebuild["phase"]==B["expected_prebuild_phase"]=="complete"
             and prebuild["errors"]==B["expected_prebuild_errors"]==[]
             and prebuild["active_target"]==B["expected_active_target"] is None
             and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
             and prebuild["prebuild_ledger_modified"] is False
             and prebuild["replay_keys_written_by_driver"] is False
             and prebuild["prebuild_target_count"]==B["expected_prebuild_targets"]==len(selected)
             and prebuild["preserved_foundation_count"]==191
             and prebuild["preserved_unreplayed_count"]==0
             and prebuild["preserved_unreplayed_modules"]==[]
             and prebuild["prior_unreplayed_object_resources"]=={}
             and prebuild["all_selected_modules_fresh"] is True,
             "original completed failed prebuild receipt differs")
        rows=prebuild["rows"]
        failed=set(B["expected_failed_modules"])
        need(len(rows)==8 and rows==B["expected_prebuild_rows"]
             and len(failed)==3 and selected==completed|failed and not completed&failed
             and len({row["module"] for row in rows})==len(rows)
             and prebuild["module_states"]==B["expected_module_states"]==
                 {**{m:"built-unreplayed" for m in completed},**{m:"prebuild-failed" for m in failed}}
             and set(prebuild["failed_or_blocked_modules"])==failed
             and B["expected_blocked_modules"]==[],
             "all eight completed original driver rows differ")
        uninvoked=set()
        selected_outputs={}
        expected_completed_paths={"lean/"+m.replace(".","/")+".lean" for m in completed}
        need(set(B["completed_unreplayed_source_pins"])==expected_completed_paths,
             "completed original source pin coverage differs")
        for module in sorted(completed):
            names=module_names(module)
            need(set(cache["modules"][module])==names and len(cache["modules"][module])==7,
                 "completed target lacks its seven outputs")
            source_path="lean/"+module.replace(".","/")+".lean"
            need(cfg["source_files"][source_path]==B["completed_unreplayed_source_pins"][source_path],
                 "completed original source pin differs")
            for name in names:
                selected_outputs[name]=cache["files"][name]
        failure_files={module:set(cache["modules"][module]) for module in sorted(failed)}
        need(all(names<=module_names(module) for module,names in failure_files.items()),
             "failed target has undeclared output names")
        failed_output_names=set().union(*failure_files.values())
        failed_outputs={module:{name:cache["files"][name] for name in sorted(names)}
                        for module,names in failure_files.items()}
        need(len(selected_outputs)==B["new_output_count"]
             and not set(selected_outputs)&set(expected_outputs)
             and not failed_output_names&(set(selected_outputs)|set(expected_outputs))
             and set(cache["files"])==set(expected_outputs)|set(selected_outputs)|failed_output_names|{cache["ledger"]},
             "undeclared or overlapping inner output scope")
        need({k:cache["files"][cache["ledger"]][k] for k in ("bytes","sha256")}==
             {k:ledger_pin[k] for k in ("bytes","sha256")},"declared saved ledger differs")
        preledger_raw=read("evidence/w20-foundation191-prebuild-ledger.json")
        need(preledger_raw==prior_ledger_raw and selected.isdisjoint(prior_ledger),
             "original prebuild ledger differs")
        streams={}
        for row in rows:
            if row["module"] not in completed:
                continue
            module=row["module"];completed_capture=row["capture"]
            need(row["status"]=="built-unreplayed" and row["returncode"]==0
                 and row["command"]==completed_capture["command"]==["lake","build",module]
                 and completed_capture["status"]=="returned" and completed_capture["returncode"]==0
                 and completed_capture["full_capture"] is True,
                 "completed compiler capture differs")
            expected={"lean/"+name:{k:selected_outputs[name][k] for k in ("bytes","sha256")}
                      for name in cache["modules"][module]}
            need(row["output_files"]==expected,"completed row output hashes differ")
            streams[module]={}
            for stream in ("stdout","stderr"):
                name="evidence/w20-prebuild-logs/"+module+"."+stream+".log"
                need(inventory[name]=={k:completed_capture[stream][k] for k in ("bytes","sha256")},
                     "completed full compiler stream differs")
                data=read(name).decode("utf-8",errors="replace")
                need("declaration uses 'sorry'" not in data and
                     "declaration uses \u2018sorry\u2019" not in data,
                     "completed stream reports sorry")
                streams[module][stream]=FILES["raw/partial/"+name+".bin"]
        for row in rows:
            module=row["module"]
            if module not in failed:
                continue
            capture=row["capture"]
            need(row["status"]=="prebuild-failed" and row["returncode"]==1
                 and row["command"]==capture["command"]==["lake","build",module]
                 and capture["status"]=="returned" and capture["returncode"]==1
                 and capture["full_capture"] is True,
                 "completed failed compiler capture differs")
            streams[module]={}
            for stream in ("stdout","stderr"):
                name="evidence/w20-prebuild-logs/"+module+"."+stream+".log"
                need(name in inventory and inventory[name]=={k:capture[stream][k] for k in ("bytes","sha256")},
                     "complete failed compiler stream differs")
                streams[module][stream]=FILES["raw/partial/"+name+".bin"]
        need("canonical_capture" not in prebuild
             and "evidence/w20-downstream-verification.json" not in inventory,
             "unexpected canonical invocation or receipt")
        toolchain_raw=read("evidence/lean-toolchain")
        need(pin(toolchain_raw)==B["toolchain"]
             and toolchain_raw==b"leanprover/lean4:v4.19.0\n","actual toolchain bytes differ")
        need(resource["status"]=="failed"
             and resource["driver_returncode"]==resource["canonical_returncode"]
             and isinstance(resource["driver_returncode"],int) and resource["driver_returncode"]!=0
             and resource["actual_canonical_returncode"] is None
             and resource["canonical_was_started"] is False
             and resource["replay_ledger_modified_by_monitor"] is False
             and resource["invocation_limit_seconds"]==resource["module_limit_seconds"]==1200
             and resource["memory_limit_bytes"]==6442450944
             and resource["driver_status"]==prebuild["status"],
             "actual failed resource/canonical boundary differs")
        invocations=resource["invocations"]
        need(len(invocations)==B["expected_native_compile_count"]==len(selected)==8
             and all(row["kind"]=="compile" for row in invocations)
             and len({row["module"] for row in invocations})==len(invocations)
             and {row["module"] for row in invocations}==selected
             and invocations==B["expected_resource_invocations"],
             "actual native compiler invocation scope differs")
        by_module={row["module"]:row for row in invocations}
        totals=resource["module_totals_seconds"]
        need(set(totals)==selected and totals==B["expected_module_totals_seconds"]
             and resource["auxiliary_totals_seconds"]=={},
             "actual compile-only module cost scope differs")
        for module,row in by_module.items():
            seconds=totals[module]
            need(isinstance(seconds,(int,float)) and not isinstance(seconds,bool)
                 and math.isfinite(seconds) and seconds>0
                 and seconds==row["elapsed_seconds"]
                 and row["target_key"]==module and row["samples"]>0
                 and row["end_boot_seconds"] is not None,
                 "actual invocation/cumulative cost differs")
            if module in completed:
                need(seconds<1200 and row["max_sampled_virtual_bytes"]<=6442450944
                     and row["max_observed_kernel_vm_peak_bytes"]<=6442450944,
                     "completed object exceeded its original bound")
        need(resource["violations"]==B["expected_resource_violations"]==[]
             and resource["termination"] is None,
             "original completed run has unexpected monitor termination or violations")
        old_totals={m:r["known_same_object_compile_replay_seconds"] for m,r in prior_resources.items()}
        combined_totals={m:totals.get(m,0.0)+old_totals.get(m,0.0)
                         for m in set(totals)|set(old_totals)}
        need(resource["known_prior_plus_current_module_seconds"]==combined_totals
             and resource["prior_same_object_compile_replay_seconds"]==old_totals
             and resource["prior_unreplayed_object_resources"]=={},
             "original191 resource histories changed")
        parser_name=B["receipt_contract"]["parser_receipt"]
        parser=receipt(parser_name)
        need(parser["schema"]==B["receipt_contract"]["parser_schema"]
             and parser["status"]=="passed" and parser["returncode"]==0
             and parser["source_commit"]==B["source_commit"]
             and parser["script"]==cfg["support_files"]["gate/verify_new_sources.py"]
             and parser["selected_sources_parsed"]==parser["registry_records_checked"]==len(selected)
             and parser["prior191_sources_reparsed"]==0
             and parser["inherited_import_records_reused"]==191
             and parser["endpoint_count"]==B["selected_endpoints"]
             and parser["required_closure_count"]==len(cfg["required_import_closure_sha256"])
             and parser["selected_source_sha256"]==
                 {p[5:-5].replace("/","."):v["sha256"] for p,v in cfg["source_files"].items()}
             and parser["registered_endpoint_declarations"]=={
                 module:[endpoint for project in cfg["projects"].values()
                         if module in project["modules"] for endpoint in project["endpoints"]]
                 for module in selected}
             and parser["endpoint_check_kind"]=="registered-public-theorem-declarations"
             and parser["inline_print_axioms_required"] is False
             and parser["topological_layers"]==cfg["topological_layers"]
             and parser["process_virtual_memory_limit_bytes"]==2147483648
             and parser["command_wall_limit_seconds"]==120
             and parser["native_compiler_invoked"] is False
             and parser["canonical_verifier_invoked"] is False
             and parser["archive_acquired"] is False and parser["archive_inner_read"] is False
             and parser["object_key_recomputed"] is False and parser["cache_installed"] is False
             and parser["ledger_written"] is False and parser["ref_mutated"] is False
             and source_binding["new_source_parser_receipt_sha256"]==
                 inventory["evidence/"+parser_name]["sha256"],
             "actual selected-only lexical parser record differs")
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
        value=receipt("w20-foundation191-fixtures.json")
        execution=receipt("w20-foundation191-fixtures-execution.json")
        need(value["schema"]=="p196-foundation191-python-fixtures-v1"
             and value["status"]=="passed" and value["tests_expected"]==value["tests_run"]==16
             and value["failures"]==value["errors"]==value["returncode"]==0
             and value["source_commit"]==B["source_commit"]
             and value["inputs_sha256"]==value["configured_inputs_sha256"]==B["inputs"]["sha256"]
             and value["helper_sha256"]==cfg["support_files"]["gate/foundation191.py"]["sha256"]
             and value["foundation157_sha256"]==cfg["support_files"]["gate/foundation157.py"]["sha256"]
             and value["foundation_inputs_sha256"]==cfg["foundation191_inputs"]["sha256"]
             and value["test_source_sha256"]==cfg["support_files"]["gate/test_foundation191.py"]["sha256"]
             and value["log_sha256"]==inventory["evidence/w20-foundation191-fixtures.log"]["sha256"]
             and value["process_virtual_memory_limit_bytes"]==value["memory_limit_bytes"]==2147483648
             and value["command_wall_limit_seconds"]==value["timeout_seconds"]==120
             and value["original_retained_bytes_authenticated"] is True
             and value["original_archives_reopened"] is False
             and value["object_keys_recomputed"] is False
             and value["compiler_or_checker_executed"] is False
             and value["live_cache_or_ledger_modified"] is False
             and value["live_cache_installation_invoked"] is False
             and value["installation_control_uses_intercepted_in_memory_cache"] is True,
             "actual foundation191 fixture differs")
        need(execution["schema"]=="p196-foundation191-fixture-execution-v1"
             and execution["status"]=="passed" and execution["returncode"]==0
             and execution["timed_out"] is False and execution["source_commit"]==B["source_commit"]
             and execution["inputs_sha256"]==B["inputs"]["sha256"]
             and execution["test_source_sha256"]==cfg["support_files"]["gate/test_foundation191.py"]["sha256"]
             and execution["receipt_sha256"]==inventory["evidence/w20-foundation191-fixtures.json"]["sha256"]
             and execution["log_sha256"]==inventory["evidence/w20-foundation191-fixtures-execution.log"]["sha256"]
             and execution["process_virtual_memory_limit_bytes"]==2147483648
             and execution["command_wall_limit_seconds"]==120,
             "actual foundation191 fixture execution differs")
        fixtures["w20-foundation191-fixtures"]=dict(receipt_pin("w20-foundation191-fixtures.json"),tests_run=16)
        value=receipt("w20-prebuild-fixtures.json")
        execution=receipt("w20-prebuild-fixtures-execution.json")
        need(value["schema"]==B["receipt_contract"]["prebuild_fixture_schema"]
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
        need(execution["schema"]==B["receipt_contract"]["prebuild_fixture_execution_schema"]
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
        need(sum(row["tests_run"] for row in fixtures.values())==B["expected_hosted_fixture_count"]==81,
             "actual81 fixture count differs")
        payload,actual_ledger_raw,headers=read_selected_inner(archive,cache,selected_outputs)
        need(actual_ledger_raw==prior_ledger_raw==preledger_raw
             and len(json.loads(actual_ledger_raw))==6639
             and selected.isdisjoint(json.loads(actual_ledger_raw)),
             "actual inner ledger differs or contains a selected key")
        ledger_evidence={"basis":"current_inner_bytes_compared_to_original_saved_ledger",
            "current_inner_ledger_bytes_read":True,"pin":pin(actual_ledger_raw),"entries":6639}
        new_objects={};new_resources={};new_outputs={}
        for name,data in payload.items():
            new_outputs["lean/"+name]=pin(data)
        for module in sorted(completed):
            stem=".lake/build/lib/lean/"+module.replace(".","/")
            olean,trace=payload[stem+".olean"],payload[stem+".trace"]
            h=hashlib.sha256(toolchain_raw.decode("utf-8").strip().encode())
            h.update(olean);h.update(trace)
            key=h.hexdigest()
            source_pin=cfg["source_files"]["lean/"+module.replace(".","/")+".lean"]
            obj={"actual_object_key":key,"source_sha256":source_pin["sha256"],
                 "source_git_blob":source_pin["git_blob"],
                 "olean_sha256":hashlib.sha256(olean).hexdigest(),
                 "trace_sha256":hashlib.sha256(trace).hexdigest(),
                 "status":"BUILT_UNREPLAYED_ACTUAL_OBJECT"}
            for extension in (".olean",".ilean",".trace"):
                obj[extension]=pin(payload[stem+extension])
            new_objects[module]=obj
            new_resources[module]={
                "actual_object_key":key,"source_sha256":obj["source_sha256"],
                "olean_sha256":obj["olean_sha256"],"trace_sha256":obj["trace_sha256"],
                "compile_replay_seconds":totals[module],
                "known_same_object_compile_replay_seconds":totals[module],
                "cost_kind":"observed_compile_only_in_original_failed_run",
                "original_source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
                "original_job_id":B["original_job_id"],
                "raw_resource":receipt_pin("w20-resource-monitor.json"),
                "original_invocation":by_module[module],
                "official_replay_performed":False,"accepted":False,
                "prior_costs_replaced":False,"failed_source_costs_applied":False}
            INNER_PASS["new_object_keys_computed"]+=1
        need(len(new_objects)==len(new_resources)==len(completed)
             and len(new_outputs)==B["new_output_count"]
             and len({obj["actual_object_key"] for obj in new_objects.values()})==len(completed),
             "new object/key/output count differs")
        all_objects=dict(prior_inventory);all_objects.update(new_objects)
        all_resources=dict(prior_resources);all_resources.update(new_resources)
        need(len(all_objects)==len(all_resources)==B["expected_preserved_object_count_after_intake"]==191+len(completed)
             and B["expected_preserved_output_count_after_intake"]==1337+len(new_outputs)
             and all(all_objects[m]==prior_inventory[m]
                     and all_resources[m]==prior_resources[m] for m in prior_inventory),
             "new object union changed an original191 record")
        failures={}
        for row in rows:
            module=row["module"]
            if module not in failed:
                continue
            failures[module]={
                "schema":"p196-original-completed-failed-compiler-history-v1",
                "status":"COMPLETED_COMPILER_RC1_NOT_ACCEPTED",
                "module":module,
                "source":cfg["source_files"]["lean/"+module.replace(".","/")+".lean"],
                "source_commit":B["source_commit"],"run_id":B["original_run_id"],
                "job_id":B["original_job_id"],"raw_resource":receipt_pin("w20-resource-monitor.json"),
                "raw_prebuild":receipt_pin("w20-prebuild-verification.json"),
                "raw_prebuild_status":prebuild["status"],"raw_prebuild_errors":prebuild["errors"],
                "raw_prebuild_row":row,"observed_compile_seconds":totals[module],
                "original_invocation":by_module[module],"resource_violations":resource["violations"],
                "actual_outer_streams":streams[module],"stream_completeness_claimed":True,
                "declared_output_files":failed_outputs[module],
                "failed_payload_bytes_read":False,"failed_module_object_adopted":False,
                "canonical_started":False,"ledger_modified":False,
                "budget_reset":False,"acceptance_inferred":False}
        need(B["earlier_selected_failure_summary"]==cfg["source_repair"]["original_failure_summary"]
             and B["earlier_source_repair_map"]==cfg["source_repair"]["repair_map"]
             and cfg["source_repair"]["original_completed_success_count"]==0,
             "earlier zero-success source failure lineage differs")
        retain("EARLIER_SELECTED_SOURCE_FAILURE.json",git_blob(B["earlier_selected_failure_summary"]))
        retain("EARLIER_SOURCE_REPAIR_MAP.json",git_blob(B["earlier_source_repair_map"]))
        history={"schema":"p196-after34-next8-original-failure-lineage-v1",
            "accepted191_resource_lineage":FILES["prior191/records/RESOURCE_LINEAGE.json"],
            "accepted191_resource_lineage_preserved_exactly":True,
            "earlier_selected_source_failure":FILES["EARLIER_SELECTED_SOURCE_FAILURE.json"],
            "earlier_source_repair_map":FILES["EARLIER_SOURCE_REPAIR_MAP.json"],
            "earlier_failed_source_commit":cfg["source_repair"]["original_failed_source_commit"],
            "earlier_failed_run_id":cfg["source_repair"]["original_failed_run_id"],
            "current_source_commit":B["source_commit"],"current_run_id":B["original_run_id"],
            "current_failures":failures,"failed_costs_applied_to_successful_objects":False,
            "budget_reset":False,"acceptance_inferred":False}
        for name,value in (("NEW_OBJECTS.json",new_objects),("NEW_OBJECT_RESOURCES.json",new_resources),
                           ("NEW_OUTPUT_FILES.json",new_outputs),("OBJECT_INVENTORY.json",all_objects),
                           ("OBJECT_RESOURCES.json",all_resources),
                           ("UNREPLAYED_OBJECTS.json",new_objects),
                           ("UNREPLAYED_OBJECT_RESOURCES.json",new_resources),
                           ("UNREPLAYED_OUTPUT_FILES.json",new_outputs),
                           ("CURRENT_FAILED_SOURCE_HISTORY.json",failures),
                           ("FAILED_SOURCE_HISTORY.json",history)):
            retain(name,encoded(value))
        summary={"schema":"p196-after34-next8-five-partial-original-authentication-v1",
            "status":"ORIGINAL_FIVE_NEW_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE",
            "source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
            "original_job_id":B["original_job_id"],"original_run_conclusion":"failure",
            "raw_prebuild_status":prebuild["status"],"raw_prebuild_errors":prebuild["errors"],
            "canonical_started":False,"actual_native_compile_count":len(invocations),"actual_native_replay_count":0,
            "new_successful_objects":sorted(completed),"new_selected_ledger_keys":[],
            "selected_module_count":len(selected),"not_invoked_modules":sorted(uninvoked),
            "failed_modules":sorted(failed),"interrupted_target":None,
            "all_selected_compilers_returned":True,"completed_driver_rows":rows,
            "preserved_foundation_count":191,"preserved_unreplayed_count":0,
            "authenticated_object_count_after_intake":len(all_objects),"unreplayed_object_count":len(new_objects),
            "prior_declared_output_count":1337,"new_authenticated_output_count":len(new_outputs),
            "declared_output_count_after_intake":1337+len(new_outputs),
            "all191_declared_output_hashes_match_authenticated_metadata":True,
            "all191_original_resource_histories_unchanged":True,
            "prior_resource_lineage_preserved_exactly":True,
            "ledger_evidence":ledger_evidence,
            "actual_hosted_fixture_count":81,"actual_fixture_records":fixtures,
            "actual_parser_record":receipt_pin(parser_name),
            "raw_cache_binding":receipt_pin("w20-downstream-cache-binding.json"),
            "raw_foundation191_intake":receipt_pin("w20-foundation191-intake.json"),
            "raw_prebuild":receipt_pin("w20-prebuild-verification.json"),
            "raw_resource":receipt_pin("w20-resource-monitor.json"),
            "original_compiler_streams":streams,"resource_violations":resource["violations"],
            "new_objects":FILES["NEW_OBJECTS.json"],
            "new_object_resources":FILES["NEW_OBJECT_RESOURCES.json"],
            "new_output_files":FILES["NEW_OUTPUT_FILES.json"],
            "unreplayed_objects":FILES["UNREPLAYED_OBJECTS.json"],
            "unreplayed_object_resources":FILES["UNREPLAYED_OBJECT_RESOURCES.json"],
            "unreplayed_output_files":FILES["UNREPLAYED_OUTPUT_FILES.json"],
            "object_inventory":FILES["OBJECT_INVENTORY.json"],
            "object_resources":FILES["OBJECT_RESOURCES.json"],
            "failed_source_history":FILES["FAILED_SOURCE_HISTORY.json"],
            "current_failed_source_history":FILES["CURRENT_FAILED_SOURCE_HISTORY.json"],
            "earlier_selected_source_failure":FILES["EARLIER_SELECTED_SOURCE_FAILURE.json"],
            "earlier_source_repair_map":FILES["EARLIER_SOURCE_REPAIR_MAP.json"],
            "inner_pass":dict(INNER_PASS),"actual_inner_header_count":len(headers),
            "object_key_api":B["object_key_api"],"toolchain":B["toolchain"],
            "inspection_scope":"One current partial ZIP only. Read35 successful payloads and the saved ledger in one bounded inner pass. Prior1337 and all failed output payloads are skipped without hash or key recomputation.",
            "evidence_artifact_acquired_by_this_workflow":False,
            "evidence_artifact_opened_by_this_workflow":False,
            "compiler_invoked_by_retention":False,"kernel_replay_invoked_by_retention":False,
            "cache_installed":False,"ledger_modified_by_retention":False,
            "failed_source_budget_reset":False,"acceptance_inferred":False}
        retain("PRESERVED_OUTPUT_METADATA.json",encoded(expected_outputs))
        retain("DIAGNOSTIC_SUMMARY.json",encoded(summary))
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
    commit=api("/git/commits","POST",{"message":"[skip ci] Retain original Next8 partial and five unreplayed objects 51848750338",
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
                        "EARLIER_SELECTED_SOURCE_FAILURE.json","EARLIER_SOURCE_REPAIR_MAP.json",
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

def main():
    need(B["schema"]=="p196-after34-next8-five-partial-only-retention-binding-v1"
         and len(B["artifacts"])==1 and B["artifacts"][0]["name"]=="partial"
         and B["artifacts"][0]["id"]==17872284351
         and B["excluded_evidence_artifact"]["artifact_id"]==17872099964
         and B["original_artifact_ids_never_requested"]==[17872099964]
         and B["selected_modules"]==B["expected_prebuild_targets"]==8
         and B["selected_endpoints"]==8 and B["expected_native_compile_count"]==8
         and B["selected_object_keys_to_compute"]==5 and B["new_output_count"]==35
         and len(B["expected_failed_modules"])==3 and B["expected_blocked_modules"]==[]
         and B["original_preserved_objects"]==191 and B["original_preserved_outputs"]==1337
         and B["original_saved_ledger_entries"]==6639
         and B["planned_inner_stream_passes"]==1 and B["prior_unreplayed"] is None,
         "fixed partial-only Next8 five-object custody contract differs")
    need(B["command_wall_limit_seconds"]==2640
         and B["process_virtual_memory_limit_bytes"]==2147483648
         and B["inner_decompressor_timeout_seconds"]==180
         and B["maximum_inner_payload_expansion_bytes"]==512*(1<<20)
         and B["compiler_invoked"] is False and B["kernel_replay_invoked"] is False
         and B["cache_installed"] is False and B["ledger_modified"] is False
         and B["ref_mutation_allowed"] is False and B["new_budget_granted"] is False,
         "retention boundaries differ")
    ensure_budget(30)
    need(shutil.which("zstd") is not None and shutil.which("timeout") is not None,
         "Required bounded decompression utilities are unavailable")
    retain("BINDING.json",BIND_RAW)
    retain("retention_only.py",pathlib.Path(__file__).read_bytes())
    original=api("/git/commits/"+B["source_commit"])
    need(original["tree"]["sha"]==B["source_tree"],"original source tree differs")
    run=api("/actions/runs/"+str(B["original_run_id"]))
    need(run["id"]==B["original_run_id"] and run["run_attempt"]==B["original_run_attempt"]==1
         and run["head_sha"]==B["source_commit"] and run["path"]==B["original_workflow"]
         and run["status"]=="completed" and run["conclusion"]=="failure",
         "original completed failed workflow differs")
    job=api("/actions/jobs/"+str(B["original_job_id"]))
    need(job["run_id"]==B["original_run_id"] and job["status"]=="completed"
         and job["conclusion"]=="failure","original failed job differs")
    steps={row["number"]:row for row in job["steps"]}
    need(set(steps)=={int(n) for n in B["original_step_outcomes"]}
         and len(steps)==len(B["original_steps"])==36
         and all(steps[int(n)]["conclusion"]==status for n,status in B["original_step_outcomes"].items())
         and all({k:steps[row["number"]][k] for k in ("number","name","status","conclusion")}==row
                 for row in B["original_steps"]),
         "original36 exact stage outcomes differ")
    retain("api/original-run.json",encoded(run))
    retain("api/original-job.json",encoded(job))
    cfg_raw=git_blob({k:B["inputs"][k] for k in ("bytes","sha256","git_blob")})
    cfg=json.loads(cfg_raw)
    retain("raw/ORIGINAL_INPUTS.json",cfg_raw)
    author_raw=git_blob(B["author_binding"])
    author=json.loads(author_raw)
    need(all(B.get(k)==v for k,v in author.items()),"original author binding was changed")
    retain("AUTHOR_BINDING.json",author_raw)
    retain("EXCLUDED_EVIDENCE_CUSTODY.json",encoded({
        "original_record":B["excluded_evidence_artifact"],
        "prior_connector_retrieval":B["prior_connector_retrieval"],
        "artifact_acquired_by_this_workflow":False,
        "artifact_opened_by_this_workflow":False,
        "digest_verified_by_this_workflow":False,
        "connector_file_fetched_by_this_workflow":False}))
    for name,p in B["original_metadata"].items():
        retain("raw/original-api-"+name+".json",git_blob(p))
    retain("raw/original-log-observation.json",git_blob(B["original_log_observation"]))
    retain("raw/original-job.log",git_blob(B["original_job_log"]))
    retain("OBJECT_KEY_API.py",git_blob(B["object_key_api"]))
    retain("original-toolchain.txt",git_blob(B["toolchain"]))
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
    outer_index={}
    for role,path in paths.items():
        records={}
        with zipfile.ZipFile(path) as archive:
            for name,expected in sorted(inventories[role].items()):
                if name=="lake.tar.zst":
                    records[name]=dict(expected,retention_path=None,inner_opened_during_outer_inventory=False)
                    continue
                raw=archive.read(name)
                need({k:pin(raw)[k] for k in ("bytes","sha256")}==expected,"outer readback differs")
                destination="raw/"+role+"/"+name+".bin"
                records[name]=dict(retain(destination,raw),retention_path=destination)
        outer_index[role]=records
    retain("OUTER_ARCHIVE_INDEX.json",encoded(outer_index))
    inspection_error=None
    try:
        summary=inspect_partial(paths["partial"],inventories["partial"],cfg)
        print(json.dumps(summary,sort_keys=True),flush=True)
    except Exception as error:
        if (ROOT/"HTTP_ERROR.json").exists():
            raise
        inspection_error=type(error).__name__+": "+str(error)
        retain("INSPECTION_ERROR.json",encoded({"status":"ORIGINAL_PARTIAL_ZIP_AUTHENTICATED_DETAIL_INSPECTION_FAILED",
            "error":inspection_error,"original_bytes_preserved":True,"acceptance_inferred":False}))
    retain("INNER_PASS.json",encoded(dict(INNER_PASS)))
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
            "inner_pass":dict(INNER_PASS),"acceptance_inferred":False}))
        raise
